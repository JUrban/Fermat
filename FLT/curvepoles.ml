(* ========================================================================= *)
(* The pole divisor without separability, the L-spaces of its multiples, and *)
(* curves over an algebraically closed field (no new constant).              *)
(*                                                                           *)
(* Over an algebraically closed k, a finite extension l of k(x), x           *)
(* transcendental, is a curve over k, since k is perfect                     *)
(* (CURVE_OVER_ALGCLOSED_TRANSCENDENTAL); every place of a curve has degree  *)
(* at least 1 (CURVE_PLACE_DEGREE_GE_1); the constants are k                 *)
(* (CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL), so a function without    *)
(* zeros and poles is a constant (CURVE_ORD_ZERO_CONSTANT_ALGCLOSED); an     *)
(* element of l outside k is transcendental                                  *)
(* (TRANSCENDENTAL_OVER_ALGEBRAICALLY_CLOSED), so k(x) maps to l with x      *)
(* going to it (RATFUNC_HOM_NONCONSTANT).                                    *)
(*                                                                           *)
(* For l' finite over l and distinct places w of l' over a place v of l,     *)
(* the sum of e(w) f(w) is at most [l':l] with no separability               *)
(* (CURVE_FUNDAMENTAL_INEQUALITY_GEN, Stichtenoth 1.3.3: approximation       *)
(* gives t_w of order 1 at w and lifts z_w,i of a residue basis, and the     *)
(* t_w^a z_w,i are independent by a digit argument at each place). Hence     *)
(* the pole divisor b of x has degree [l:k(x)] for every l finite over       *)
(* k(x) (CURVE_POLE_DIVISOR_DEGREE_GEN): at most, by the inequality at the   *)
(* place at infinity of k(x); at least, by the bound (m+1)[l:k(x)] <= ell(m  *)
(* b + c) (CURVE_LSPACE_POLE_LOWER_BOUND) with ell(D) <= deg D + ell(0).     *)
(* CURVE_POLE_DIVISOR_DEGREE (curvegenus.ml) assumes l separable over k(x);  *)
(* the corollaries for curves are CURVE_POLE_DIVISOR_DEGREE_LE, _GE, _CURVE, *)
(* _ALGCLOSED.                                                               *)
(*                                                                           *)
(* Multiplication by x maps L(m b) into L((m+1) b) and reflects it           *)
(* (CURVE_LSPACE_POLE_MUL); once ell(N b) grows linearly, L((m+1) b) is      *)
(* L(m b) + x L(m b) (CURVE_LSPACE_POLE_SPLIT, a dimension count:            *)
(* SUBMODULE_SUM_IMAGE_DIMENSION); over an algebraically closed k the        *)
(* functions regular where x is lie in the span of the x^j y with y in       *)
(* L(M1 b) (CURVE_POLE_SPAN: N deg b + 1 - ell(N b) is nondecreasing and     *)
(* bounded by the genus, so eventually constant; no Riemann-Roch).           *)
(*                                                                           *)
(* k(x) inside l is subfield_generated l (x INSERT IMAGE h (ring_carrier k)) *)
(* with the inclusion I; the pole divisor of x is a divisor b with dest_frag *)
(* b w = max (&0) (--(curve_ord l w x)); m b is frag_cmul (&m) b.            *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 34 theorems of this file are kept.  *)

needs "FLT/curvegenus.ml";;

(* ------------------------------------------------------------------------- *)
(* Curves over an algebraically closed field                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_OVER_ALGCLOSED_TRANSCENDENTAL = prove
 (`!k l (h:A->B) x.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> curve_over (k,l) h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
  EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]);;

let CURVE_PLACE_DEGREE_GE_1 = prove
 (`!k l (h:A->B) w.
        curve_over (k,l) h /\ curve_place (k,l) h w
        ==> 1 <= curve_place_degree (k,l) h w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `w:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Constants and L(0)                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL = prove
 (`!k l (h:A->B) x.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_OVER_ALGCLOSED_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_PLACE_EXISTS_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `w:B->bool`) THEN
  MATCH_MP_TAC CURVE_CONSTANTS_BASE THEN EXISTS_TAC `w:B->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_PLACE_RATIONAL_ALGCLOSED THEN EXISTS_TAC `x:B` THEN
  ASM_REWRITE_TAC[]);;

(* A function with no zeros and no poles is a constant                       *)
let CURVE_ORD_ZERO_CONSTANT_ALGCLOSED = prove
 (`!k l (h:A->B) t z.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        finite_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        z IN ring_carrier l /\
        (!w. curve_place (k,l) h w ==> curve_ord l w z = &0)
        ==> z IN IMAGE h (ring_carrier k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0; INT_ADD_RID] THEN
  ASM_SIMP_TAC[INT_LE_REFL]);;

let CURVE_LSPACE_ZERO_FINITE_CONSTANTS = prove
 (`!k l (h:A->B).
        field_extension (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h frag_0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MATCH_MP_TAC FINITELY_GENERATED_SUBMODULE_SPAN THEN
  EXISTS_TAC `{ring_1 l:B}` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `frag_0:(B->bool)frag`]
    CURVE_LSPACE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FIELD_IMP_NOETHERIAN_RING; MODULE_ALGEBRA_MODULE; FINITE_SING;
               MODULE_SPAN_ALGEBRA_MODULE; RING_SPAN_SING; RING_1] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXISTS_TAC `c:A` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RID THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:A`]
    FIELD_EXTENSION_CARRIER) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Maps from k(x): elements outside k are transcendental                     *)
(* ------------------------------------------------------------------------- *)

(* Over an algebraically closed k, an element of l outside h(k) is           *)
(* transcendental: otherwise k(x) would be a finite proper extension of k    *)
let TRANSCENDENTAL_OVER_ALGEBRAICALLY_CLOSED = prove
 (`!k l (h:A->B) x.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\ ~(x IN IMAGE h (ring_carrier k))
        ==> transcendental_over (k,l) h x`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[transcendental_over] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subfield_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `h:A->B`] ALGEBRAICALLY_CLOSED_FIELD_NO_PROPER_ALGEBRAIC_EXTENSION) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; RING_ISOMORPHISM] THEN
  ASM_MESON_TAC[]);;

(* A nonconstant g gives a k-algebra map k(x) -> l sending x to g            *)
let RATFUNC_HOM_NONCONSTANT = prove
 (`!k l (h:A->B) g.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        g IN ring_carrier l /\ ~(g IN IMAGE h (ring_carrier k))
        ==> ?u. ring_homomorphism (fraction_ring(poly_ring k (:1)),l) u /\
                (!c. c IN ring_carrier k
                     ==> u((ring_fractionate (poly_ring k (:1))
                             {y | ring_regular (poly_ring k (:1)) y} o
                            poly_const k) c) = h c) /\
                u(ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y}
                   (poly_var k one)) = g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:B`]
    TRANSCENDENTAL_OVER_ALGEBRAICALLY_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:B`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `u:(((1->num)->A)#((1->num)->A)->bool)->B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental inequality without separability                           *)
(* ------------------------------------------------------------------------- *)

(* Zero or of order at least N at a place: closed under finite sums          *)
let CURVE_APPROX_NEAR_SUM = prove
 (`!k l (h:A->B) w (N:int) s (f:K->B).
        curve_place (k,l) h w /\
        (!i. i IN s ==> f i = ring_0 l \/ N <= curve_ord l w (f i))
        ==> ring_sum l s f = ring_0 l \/ N <= curve_ord l w (ring_sum l s f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `\x:B. x = ring_0 l \/ N <= curve_ord l w x`;
                 `f:K->B`; `s:K->bool`] RING_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_APPROX_NEAR_ADD THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]);;

(* The digit argument at one place w over v: t of order 1 at w, u_i in w     *)
(* with independent residues; if the sum over a < e of t^a times the sum of  *)
(* j(d i a) u_i has order at least e, every d i a lies in the maximal ideal  *)
(* of v                                                                      *)
let CURVE_RESIDUE_LIFTS_DIGITS = prove
 (`!k l l' (h:A->B) (j:B->C) v w t (u:num->C) e f.
        field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!x. x IN v ==> j x IN w) /\
        (!x. x IN ring_carrier l
             ==> curve_ord l' w (j x) = &e * curve_ord l v x) /\
        t IN ring_carrier l' /\ curve_ord l' w t = &1 /\
        (!i. i < f ==> u i IN w) /\
        (!a. (!i. i < f ==> a i IN v) /\
             (ring_sum l' {i | i < f} (\i. ring_mul l' (j(a i)) (u i)) =
              ring_0 l' \/
              &1 <= curve_ord l' w
                     (ring_sum l' {i | i < f}
                       (\i. ring_mul l' (j(a i)) (u i))))
             ==> !i. i < f ==> a i = ring_0 l \/ &1 <= curve_ord l v (a i))
        ==> !d. (!i a. i < f /\ a < e ==> d i a IN v) /\
                (ring_sum l' {a | a < e}
                  (\a. ring_mul l' (ring_pow l' t a)
                        (ring_sum l' {i | i < f}
                          (\i. ring_mul l' (j(d i a)) (u i)))) = ring_0 l' \/
                 &e <= curve_ord l' w
                   (ring_sum l' {a | a < e}
                     (\a. ring_mul l' (ring_pow l' t a)
                           (ring_sum l' {i | i < f}
                             (\i. ring_mul l' (j(d i a)) (u i))))))
                ==> !i a. i < f /\ a < e
                          ==> d i a = ring_0 l \/ &1 <= curve_ord l v (d i a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "res" o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:num->B`)) THEN
  X_GEN_TAC `d:num->num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "T")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(t:C = ring_0 l')` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l' w (t:C) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. ring_pow l' (t:C) a IN ring_carrier l' /\
        ~(ring_pow l' t a = ring_0 l') /\
        curve_ord l' w (ring_pow l' t a) = &a`
  (LABEL_TAC "tp") THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `t:C`; `a:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN v ==> x IN ring_carrier l) /\
    (!y:C. y IN w ==> y IN ring_carrier l')`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?S:num->C. !a. S a = ring_sum l' {i | i < f}
         (\i. ring_mul l' ((j:B->C)((d:num->num->B) i a)) ((u:num->C) i))`
  (X_CHOOSE_THEN `S:num->C` (fun th ->
     RULE_ASSUM_TAC(REWRITE_RULE[GSYM th]) THEN REWRITE_TAC[GSYM th] THEN
     LABEL_TAC "S" th)) THENL
   [EXISTS_TAC `\a:num. ring_sum l' {i | i < f}
         (\i. ring_mul l' ((j:B->C)((d:num->num->B) i a)) ((u:num->C) i))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. (S:num->C) a IN ring_carrier l'` ASSUME_TAC THENL
   [USE_THEN "S" (fun th -> REWRITE_TAC[th; RING_SUM]); ALL_TAC] THEN
  SUBGOAL_THEN `!a. a < e ==> (S:num->C) a IN w` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "S" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a < e /\
        (!i. i < f ==> (d:num->num->B) i a = ring_0 l \/
                       &1 <= curve_ord l v (d i a))
        ==> (S:num->C) a = ring_0 l' \/ &e <= curve_ord l' w (S a)`
  (LABEL_TAC "Se") THENL
   [GEN_TAC THEN STRIP_TAC THEN USE_THEN "S" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `&e:int`; `&0:int`;
                   `(j:B->C)((d:num->num->B) i a)`; `(u:num->C) i`]
      CURVE_APPROX_NEAR_MUL) THEN
    REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(d:num->num->B) i a = ring_0 l \/
                    &1 <= curve_ord l v (d i a)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      STRIP_TAC THENL
       [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_0];
        DISJ2_TAC THEN ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`&e:int`; `&1:int`;
                       `curve_ord l v ((d:num->num->B) i a)`] INT_LE_LMUL) THEN
        ASM_REWRITE_TAC[INT_POS; INT_MUL_RID]];
      DISJ2_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a < e ==> !i. i < f ==> (d:num->num->B) i a = ring_0 l \/
                                &1 <= curve_ord l v (d i a)`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `a0:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN DISCH_TAC THEN
  USE_THEN "res" (MP_TAC o SPEC `\i:num. (d:num->num->B) i a0`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[]; USE_THEN "S" (fun th -> REWRITE_TAC[GSYM th])] THEN
  ABBREV_TAC
   `TS = ring_sum l' {a | a < e}
          (\a. ring_mul l' (ring_pow l' (t:C) a) ((S:num->C) a))` THEN
  REMOVE_THEN "S" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_sum l' ({a | a < e} DELETE a0)
     (\a. ring_mul l' (ring_pow l' (t:C) a) ((S:num->C) a)) = ring_0 l' \/
    &a0 + &1 <= curve_ord l' w
     (ring_sum l' ({a | a < e} DELETE a0)
       (\a. ring_mul l' (ring_pow l' t a) (S a)))`
  MP_TAC THENL
   [MATCH_MP_TAC CURVE_APPROX_NEAR_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN X_GEN_TAC `a:num` THEN
    STRIP_TAC THEN ASM_CASES_TAC `(a:num) < a0` THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `&a:int`; `&e:int`; `ring_pow l' (t:C) a`;
                     `(S:num->C) a`] CURVE_APPROX_NEAR_MUL) THEN
      ASM_REWRITE_TAC[INT_LE_REFL] THEN ANTS_TAC THENL
       [USE_THEN "Se" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "IH" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC(TAUT `(q ==> r) ==> (p \/ q ==> p \/ r)`) THEN
        UNDISCH_TAC `(a0:num) < e` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
        INT_ARITH_TAC];
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `&a:int`; `&0:int`; `ring_pow l' (t:C) a`;
                     `(S:num->C) a`] CURVE_APPROX_NEAR_MUL) THEN
      ASM_REWRITE_TAC[INT_LE_REFL] THEN ANTS_TAC THENL
       [DISJ2_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC(TAUT `(q ==> r) ==> (p \/ q ==> p \/ r)`) THEN
        UNDISCH_TAC `~((a:num) < a0)` THEN UNDISCH_TAC `~(a:num = a0)` THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_EQ] THEN
        INT_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l':C ring`;
                 `\a. ring_mul l' (ring_pow l' (t:C) a) ((S:num->C) a)`;
                 `{a:num | a < e}`; `a0:num`] RING_SUM_DELETE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(TS:C) IN ring_carrier l'` ASSUME_TAC THENL
   [EXPAND_TAC "TS" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `TS = ring_0 l' \/ &a0 + &1 <= curve_ord l' w (TS:C)`
  ASSUME_TAC THENL
   [USE_THEN "T" MP_TAC THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> (p \/ q ==> p \/ r)`) THEN
    UNDISCH_TAC `(a0:num) < e` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                 `w:C->bool`; `&a0 + &1:int`; `TS:C`;
                 `ring_sub l' TS
                   (ring_mul l' (ring_pow l' (t:C) a0) ((S:num->C) a0))`]
    CURVE_APPROX_NEAR_SUB) THEN
  ASM_REWRITE_TAC[RING_SUB] THEN
  SUBGOAL_THEN
   `ring_sub l' TS (ring_sub l' TS
      (ring_mul l' (ring_pow l' (t:C) a0) ((S:num->C) a0))) =
    ring_mul l' (ring_pow l' t a0) (S a0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE `ring_sub (r:C ring) a (ring_sub r a x) = x`) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  ASM_CASES_TAC `(S:num->C) a0 = ring_0 l'` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                 `w:C->bool`; `ring_pow l' (t:C) a0`; `(S:num->C) a0`]
    CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_MUL] THEN INT_ARITH_TAC);;

(* Lifts to w of a basis of the residue extension, in order form             *)
let CURVE_RESIDUE_LIFTS_EXIST = prove
 (`!k l l' (h:A->B) (j:B->C) v w f.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        residue_degree (subring_generated l v,subring_generated l' w) j
         {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} = f
        ==> ?u. (!i. i < f ==> u i IN w) /\
                (!a. (!i. i < f ==> a i IN v) /\
                     (ring_sum l' {i | i < f}
                       (\i. ring_mul l' (j(a i)) (u i)) = ring_0 l' \/
                      &1 <= curve_ord l' w
                       (ring_sum l' {i | i < f}
                         (\i. ring_mul l' (j(a i)) (u i))))
                     ==> !i. i < f
                             ==> a i = ring_0 l \/
                                 &1 <= curve_ord l v (a i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_RESTRICT_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated l (v:B->bool)`; `subring_generated l' (w:C->bool)`;
    `j:B->C`; `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`; `f:num`]
   RESIDUE_DEGREE_LIFTED_BASIS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->C` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ind")))) THEN
  EXISTS_TAC `u:num->C` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q")) THEN
  SUBGOAL_THEN
   `ring_sum l' {i | i < f} (\i. ring_mul l' ((j:B->C)(a i)) ((u:num->C) i))
    IN w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  USE_THEN "ind"
   (MP_TAC o SPEC `\i. if i < f then (a:num->B) i else ring_0 l`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
      SUBRING_GENERATED))))] THEN
    SUBGOAL_THEN
     `ring_sum (subring_generated l' w) {i | i < f}
       (\i. ring_mul l' ((j:B->C)(if i < f then (a:num->B) i else ring_0 l))
                        ((u:num->C) i)) =
      ring_sum l' {i | i < f} (\i. ring_mul l' (j(a i)) (u i))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum l' {i | i < f}
         (\i. ring_mul l' ((j:B->C)(if i < f then (a:num->B) i else ring_0 l))
                          ((u:num->C) i))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUBRING_GENERATED_IN THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[SUBSET];
        MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`;
                   `{y:C | y IN w /\
                           (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
                   `ring_sum l' {i | i < f}
                     (\i. ring_mul l' ((j:B->C)(a i)) ((u:num->C) i))`]
      CURVE_PLACE_IDEAL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "q" MP_TAC THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> (p \/ q ==> p \/ r)`) THEN
    MATCH_ACCEPT_TAC(INT_ARITH `!x:int. &1 <= x ==> &0 < x`);
    DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_IDEAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]]);;

(* Elements congruent to the lifts modulo the place are lifts too            *)
let CURVE_RESIDUE_LIFTS_CONG = prove
 (`!k l l' (h:A->B) (j:B->C) v w f (u:num->C) (z:num->C).
        ring_homomorphism (l,l') j /\ curve_place (k,l') (j o h) w /\
        (!x. x IN v ==> j x IN w) /\ v SUBSET ring_carrier l /\
        (!i. i < f ==> u i IN w) /\
        (!i. i < f
             ==> z i IN ring_carrier l' /\
                 (ring_sub l' (z i) (u i) = ring_0 l' \/
                  &1 <= curve_ord l' w (ring_sub l' (z i) (u i)))) /\
        (!a. (!i. i < f ==> a i IN v) /\
             (ring_sum l' {i | i < f} (\i. ring_mul l' (j(a i)) (u i)) =
              ring_0 l' \/
              &1 <= curve_ord l' w
                     (ring_sum l' {i | i < f}
                       (\i. ring_mul l' (j(a i)) (u i))))
             ==> !i. i < f ==> a i = ring_0 l \/ &1 <= curve_ord l v (a i))
        ==> (!i. i < f ==> z i IN w) /\
            (!a. (!i. i < f ==> a i IN v) /\
                 (ring_sum l' {i | i < f} (\i. ring_mul l' (j(a i)) (z i)) =
                  ring_0 l' \/
                  &1 <= curve_ord l' w
                    (ring_sum l' {i | i < f} (\i. ring_mul l' (j(a i)) (z i))))
                 ==> !i. i < f
                         ==> a i = ring_0 l \/ &1 <= curve_ord l v (a i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "res" o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:num->B`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:C. y IN w ==> y IN ring_carrier l'` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. y IN w ==> y = ring_0 l' \/ &0 <= curve_ord l' w y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < f ==> (z:num->C) i IN w` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `&0:int`; `(u:num->C) i`;
                   `ring_sub l' ((z:num->C) i) ((u:num->C) i)`]
      CURVE_APPROX_NEAR_ADD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_sub l' ((z:num->C) i) ((u:num->C) i)`))
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC(TAUT `(q ==> r) ==> (p \/ q ==> p \/ r)`) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add l' ((u:num->C) i) (ring_sub l' ((z:num->C) i) (u i)) = z i`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE `ring_add (r:C ring) u (ring_sub r z u) = z`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `(z:num->C) i`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `a:num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qz")) THEN
  USE_THEN "res" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. i < f ==> (j:B->C)((a:num->B) i) IN w /\ j(a i) IN ring_carrier l'`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l'
     (ring_sum l' {i | i < f}
       (\i. ring_mul l' ((j:B->C)((a:num->B) i)) ((z:num->C) i)))
     (ring_sum l' {i | i < f} (\i. ring_mul l' (j(a i)) ((u:num->C) i))) =
    ring_0 l' \/
    &1 <= curve_ord l' w
     (ring_sub l'
       (ring_sum l' {i | i < f} (\i. ring_mul l' (j(a i)) (z i)))
       (ring_sum l' {i | i < f} (\i. ring_mul l' (j(a i)) (u i))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub l'
       (ring_sum l' {i | i < f}
         (\i. ring_mul l' ((j:B->C)((a:num->B) i)) ((z:num->C) i)))
       (ring_sum l' {i | i < f} (\i. ring_mul l' (j(a i)) ((u:num->C) i))) =
      ring_sum l' {i | i < f}
       (\i. ring_mul l' (j(a i)) (ring_sub l' (z i) (u i)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l':C ring`;
                     `\i. ring_mul l' ((j:B->C)((a:num->B) i)) ((z:num->C) i)`;
                     `\i. ring_mul l' ((j:B->C)((a:num->B) i)) ((u:num->C) i)`;
                     `{i:num | i < f}`] RING_SUM_SUB) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[RING_MUL];
        ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_SUB_LDISTRIB THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `&0:int`; `&1:int`;
                   `(j:B->C)((a:num->B) i)`;
                   `ring_sub l' ((z:num->C) i) ((u:num->C) i)`]
      CURVE_APPROX_NEAR_MUL) THEN
    REWRITE_TAC[INT_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                 `w:C->bool`; `&1:int`;
                 `ring_sum l' {i | i < f}
                   (\i. ring_mul l' ((j:B->C)((a:num->B) i)) ((z:num->C) i))`;
                 `ring_sub l'
                   (ring_sum l' {i | i < f}
                     (\i. ring_mul l' ((j:B->C)((a:num->B) i)) ((z:num->C) i)))
                   (ring_sum l' {i | i < f}
                     (\i. ring_mul l' (j(a i)) ((u:num->C) i)))`]
    CURVE_APPROX_NEAR_SUB) THEN
  ASM_SIMP_TAC[RING_SUM; RING_SUB] THEN
  W(fun (_,w) -> let x = lhand(lhand(lhand w)) in
    SUBGOAL_THEN (mk_eq(x,rand(rand x))) SUBST1_TAC) THENL
   [MATCH_MP_TAC(RING_RULE `ring_sub (r:C ring) a (ring_sub r a x) = x`) THEN
    REWRITE_TAC[RING_SUM];
    DISCH_THEN ACCEPT_TAC]);;

(* A finite family that is independent over k has at most [l:k] members      *)
let INDEPENDENT_FAMILY_LE_EXTENSION_DEGREE_GEN = prove
 (`!(h:A->B) k l (s:K->bool) (b:K->B).
        finite_extension (k,l) h /\ FINITE s /\
        (!i. i IN s ==> b i IN ring_carrier l) /\
        (!c. (!i. i IN s ==> c i IN ring_carrier k) /\
             ring_sum l s (\i. ring_mul l (h(c i)) (b i)) = ring_0 l
             ==> !i. i IN s ==> c i = ring_0 k)
        ==> CARD s <= extension_degree (k,l) h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_1 k) = ring_1 l /\ h(ring_0 k) = ring_0 l /\
    h(ring_neg k (ring_1 k)) = ring_neg l (ring_1 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0;
                  RING_HOMOMORPHISM_NEG; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i IN s /\ j IN s /\ (b:K->B) i = b j ==> i = j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
    REFUTE_THEN ASSUME_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\m:K. if m = i then ring_1 k
            else if m = j then ring_neg k (ring_1 k) else ring_0 k:A`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o SPEC `i:K`) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `m:K` THEN DISCH_TAC THEN
      REPEAT COND_CASES_TAC THEN SIMP_TAC[RING_1; RING_NEG; RING_0];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l s
       (\m:K. ring_add l (if m = i then (b:K->B) i else ring_0 l)
                         (if m = j then ring_neg l (b j) else ring_0 l))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:K` THEN DISCH_TAC THEN
      ASM_CASES_TAC `m:K = i` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_RZERO];
        ALL_TAC] THEN
      ASM_CASES_TAC `m:K = j` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_ADD_LZERO; RING_1;
                     RING_NEG];
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:K` THEN
      DISCH_TAC THEN CONJ_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_NEG];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_NEG] THEN
    ASM_SIMP_TAC[RING_ADD_RNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_independent (k,l) (h:A->B) (IMAGE (b:K->B) s)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `IMAGE (b:K->B) s`]
      RING_INDEPENDENT_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `c:B->A` THEN STRIP_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC `(c:B->A) o (b:K->B)`) THEN
    REWRITE_TAC[o_THM; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `b:K->B`;
                   `\x. ring_mul l ((h:A->B)((c:B->A) x)) x`; `s:K->bool`]
      RING_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `IMAGE (b:K->B) s`]
    RING_INDEPENDENT_CARD_LE_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`b:K->B`; `s:K->bool`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC THEN SIMP_TAC[]]);;

(* A sum over a product of two initial segments as an iterated sum           *)
let RING_SUM_CROSS_LT = prove
 (`!r (f:num) (e:num) (g:num->num->A).
        (!i a. i < f /\ a < e ==> g i a IN ring_carrier r)
        ==> ring_sum r ({i | i < f} CROSS {a | a < e})
                     (\p. g (FST p) (SND p)) =
            ring_sum r {a | a < e} (\a. ring_sum r {i | i < f} (\i. g i a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `g:num->num->A`; `{i:num | i < f}`;
                 `{a:num | a < e}`] RING_SUM_SWAP) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:num | i < f}`; `\i:num. {a:num | a < e}`;
                 `g:num->num->A`] RING_SUM_SUM_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CROSS; IN_ELIM_THM] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;

(* Stichtenoth 1.3.3 with e, f and the residue lifts as parameters           *)
let CURVE_FUNDAMENTAL_INEQUALITY_LIFTS = prove
 (`!k l l' (h:A->B) (j:B->C) v s (ee:(C->bool)->num) (ff:(C->bool)->num)
     (u:(C->bool)->num->C).
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\ FINITE s /\
        (!w. w IN s
             ==> curve_place (k,l') (j o h) w /\
                 (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
                 (!x. x IN ring_carrier l
                      ==> curve_ord l' w (j x) = &(ee w) * curve_ord l v x) /\
                 (!i. i < ff w ==> u w i IN w) /\
                 (!a. (!i. i < ff w ==> a i IN v) /\
                      (ring_sum l' {i | i < ff w}
                        (\i. ring_mul l' (j(a i)) (u w i)) = ring_0 l' \/
                       &1 <= curve_ord l' w
                        (ring_sum l' {i | i < ff w}
                          (\i. ring_mul l' (j(a i)) (u w i))))
                      ==> !i. i < ff w
                              ==> a i = ring_0 l \/
                                  &1 <= curve_ord l v (a i)))
        ==> nsum s (\w. ee w * ff w) <= extension_degree (l,l') j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "W"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension (l,l') (j:B->C)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
            (!x. x IN v ==> j x IN w) /\
            (!y:C. y IN w ==> y IN ring_carrier l')`
  (LABEL_TAC "Wb") THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    USE_THEN "W" (fun th -> MP_TAC(SPEC `w:C->bool` th)) THEN
    REWRITE_TAC[ASSUME `(w:C->bool) IN s`] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[SUBSET];
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`] CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t. !w. w IN s
            ==> (t:(C->bool)->C) w IN ring_carrier l' /\
                curve_ord l' w (t w) = &1 /\
                !w'. w' IN s /\ ~(w' = w) ==> curve_ord l' w' (t w) = &0`
  (X_CHOOSE_THEN `t:(C->bool)->C` (LABEL_TAC "t")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `s:(C->bool)->bool`;
                   `\w':C->bool. if w' = w then &1:int else &0`]
      CURVE_PLACES_APPROX_ORD) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:C` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w i. w IN s /\ i < ff w
          ==> (u:(C->bool)->num->C) w i IN w /\ u w i IN ring_carrier l'`
  (LABEL_TAC "uw") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "W" (fun th -> MP_TAC(SPEC `w:C->bool` th)) THEN
    USE_THEN "Wb" (fun th -> MP_TAC(SPEC `w:C->bool` th)) THEN
    REWRITE_TAC[ASSUME `(w:C->bool) IN s`] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. !w i. w IN s /\ i < ff w
              ==> (z:(C->bool)->num->C) w i IN ring_carrier l' /\
                  (ring_sub l' (z w i) (u w i) = ring_0 l' \/
                   &1 <= curve_ord l' w (ring_sub l' (z w i) (u w i))) /\
                  (!w'. w' IN s /\ ~(w' = w)
                        ==> z w i = ring_0 l' \/
                            &(ee w') <= curve_ord l' w' (z w i))`
  (X_CHOOSE_THEN `z:(C->bool)->num->C` (LABEL_TAC "z")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `w:C->bool` THEN
    REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `s:(C->bool)->bool`;
                   `\w':C->bool. if w' = w then (u:(C->bool)->num->C) w i
                                 else ring_0 l'`;
                   `\w':C->bool. if w' = w then --(&1):int
                                 else --(&((ee:(C->bool)->num) w'))`]
      CURVE_PLACES_APPROX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w':C->bool` THEN DISCH_TAC THEN
      USE_THEN "Wb" (fun th -> MP_TAC(SPEC `w':C->bool` th)) THEN
      REWRITE_TAC[ASSUME `(w':C->bool) IN s`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
      USE_THEN "uw" (MP_TAC o SPECL [`w:C->bool`; `i:num`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x" o BETA_RULE)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "x" (MP_TAC o SPEC `w:C->bool`) THEN
      REWRITE_TAC[ASSUME `(w:C->bool) IN s`; INT_NEG_NEG];
      X_GEN_TAC `w':C->bool` THEN STRIP_TAC THEN
      USE_THEN "x" (MP_TAC o SPEC `w':C->bool`) THEN
      REWRITE_TAC[ASSUME `(w':C->bool) IN s`; ASSUME `~(w':C->bool = w)`;
                  INT_NEG_NEG] THEN
      SIMP_TAC[RING_SUB_RZERO; ASSUME `(x:C) IN ring_carrier l'`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> (!i. i < ff w ==> (z:(C->bool)->num->C) w i IN w) /\
            (!a. (!i. i < ff w ==> a i IN v) /\
                 (ring_sum l' {i | i < ff w}
                   (\i. ring_mul l' ((j:B->C)(a i)) (z w i)) = ring_0 l' \/
                  &1 <= curve_ord l' w
                   (ring_sum l' {i | i < ff w}
                     (\i. ring_mul l' (j(a i)) (z w i))))
                 ==> !i. i < ff w
                         ==> a i = ring_0 l \/ &1 <= curve_ord l v (a i))`
  (LABEL_TAC "zres") THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`; `(ff:(C->bool)->num) w`;
                   `(u:(C->bool)->num->C) w`; `(z:(C->bool)->num->C) w`]
      CURVE_RESIDUE_LIFTS_CONG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "W" (fun th -> MP_TAC(SPEC `w:C->bool` th)) THEN
    USE_THEN "Wb" (fun th -> MP_TAC(SPEC `w:C->bool` th)) THEN
    REWRITE_TAC[ASSUME `(w:C->bool) IN s`] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "z" (MP_TAC o SPECL [`w:C->bool`; `i:num`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `II = {w,p | w IN s /\
                p IN {i:num | i < (ff:(C->bool)->num) w} CROSS
                     {a:num | a < (ee:(C->bool)->num) w}}` THEN
  SUBGOAL_THEN `FINITE(II:(C->bool)#num#num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "II" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:C->bool i a.
       (w,i,a) IN (II:(C->bool)#num#num->bool) <=>
       w IN s /\ i < (ff:(C->bool)->num) w /\ a < (ee:(C->bool)->num) w`
  (LABEL_TAC "II") THENL
   [EXPAND_TAC "II" THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM; IN_CROSS; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`;
                 `II:(C->bool)#num#num->bool`;
                 `\x:(C->bool)#num#num.
                     ring_mul l' (ring_pow l' ((t:(C->bool)->C) (FST x))
                                              (SND(SND x)))
                                 ((z:(C->bool)->num->C) (FST x) (FST(SND x)))`]
    INDEPENDENT_FAMILY_LE_EXTENSION_DEGREE_GEN) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC(ARITH_RULE `a:num = b ==> b <= c ==> a <= c`) THEN
    ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
    TRANS_TAC EQ_TRANS
     `nsum s (\w:C->bool.
        nsum ({i:num | i < (ff:(C->bool)->num) w} CROSS
              {a:num | a < (ee:(C->bool)->num) w}) (\p. 1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_CROSS; FINITE_NUMSEG_LT;
               CARD_CROSS; CARD_NUMSEG_LT] THEN
      REWRITE_TAC[MULT_SYM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:(C->bool)->bool`;
                   `\w:C->bool. {i:num | i < (ff:(C->bool)->num) w} CROSS
                                {a:num | a < (ee:(C->bool)->num) w}`;
                   `\(w:C->bool) (p:num#num). 1`] NSUM_NSUM_PRODUCT) THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!x. x IN II
        ==> ring_mul l' (ring_pow l' ((t:(C->bool)->C) (FST x)) (SND(SND x)))
                        ((z:(C->bool)->num->C) (FST x) (FST(SND x))) IN
            ring_carrier l'`
  (LABEL_TAC "Ycar") THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    USE_THEN "II" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY X_GEN_TAC [`w:C->bool`; `i:num`; `a:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN
      USE_THEN "t" (fun th -> MP_TAC(SPEC `w:C->bool` th)) THEN
      REWRITE_TAC[ASSUME `(w:C->bool) IN s`] THEN SIMP_TAC[];
      USE_THEN "z" (fun th -> MP_TAC(SPECL [`w:C->bool`; `i:num`] th)) THEN
      REWRITE_TAC[ASSUME `(w:C->bool) IN s`;
                  ASSUME `i < (ff:(C->bool)->num) w`] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!d. (!x. x IN II ==> (d:(C->bool)#num#num->B) x IN v) /\
        ring_sum l' II
         (\x. ring_mul l' ((j:B->C)(d x))
               (ring_mul l' (ring_pow l' ((t:(C->bool)->C) (FST x))
                                         (SND(SND x)))
                            ((z:(C->bool)->num->C) (FST x) (FST(SND x))))) =
        ring_0 l'
        ==> !x. x IN II ==> d x = ring_0 l \/ &1 <= curve_ord l v (d x)`
  (LABEL_TAC "KC") THENL
   [X_GEN_TAC `d:(C->bool)#num#num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dv") (LABEL_TAC "rel")) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  USE_THEN "II" (fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY X_GEN_TAC [`w0:C->bool`; `i0:num`; `a0:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
   `!w p. w IN s /\
          p IN {i:num | i < (ff:(C->bool)->num) w} CROSS
               {a:num | a < (ee:(C->bool)->num) w}
          ==> (d:(C->bool)#num#num->B)(w,p) IN v /\
              (j:B->C)(d(w,p)) IN ring_carrier l' /\
              ring_pow l' ((t:(C->bool)->C) w) (SND p) IN ring_carrier l' /\
              (z:(C->bool)->num->C) w (FST p) IN ring_carrier l'`
  (LABEL_TAC "car") THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:C->bool`; `i:num`; `a:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(d:(C->bool)#num#num->B)(w,i,a) IN v` ASSUME_TAC THENL
     [USE_THEN "dv" MATCH_MP_TAC THEN
      USE_THEN "II" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "Wb" (MP_TAC o SPEC `w:C->bool`) THEN ASM_SMT_TAC[];
      MATCH_MP_TAC RING_POW THEN USE_THEN "t" (MP_TAC o SPEC `w:C->bool`) THEN
      ASM_SIMP_TAC[];
      USE_THEN "z" (MP_TAC o SPECL [`w:C->bool`; `i:num`]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `?R. !w. (R:(C->bool)->C) w =
            ring_sum l'
             ({i:num | i < (ff:(C->bool)->num) w} CROSS
              {a:num | a < (ee:(C->bool)->num) w})
             (\p. ring_mul l' ((j:B->C)((d:(C->bool)#num#num->B)(w,p)))
                   (ring_mul l' (ring_pow l' ((t:(C->bool)->C) w) (SND p))
                                ((z:(C->bool)->num->C) w (FST p))))`
  (X_CHOOSE_THEN `R:(C->bool)->C` (LABEL_TAC "R")) THENL
   [W(fun (_,w) -> let (_,bd) = dest_exists w in
                   let (wv,eq) = dest_forall bd in
                   EXISTS_TAC (mk_abs(wv,rand eq))) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN `ring_sum l' s (R:(C->bool)->C) = ring_0 l'` ASSUME_TAC THENL
   [USE_THEN "rel" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MP_TAC(ISPECL
     [`l':C ring`; `s:(C->bool)->bool`;
      `\w:C->bool. {i:num | i < (ff:(C->bool)->num) w} CROSS
                   {a:num | a < (ee:(C->bool)->num) w}`;
      `\(w:C->bool) (p:num#num).
          ring_mul l' ((j:B->C)((d:(C->bool)#num#num->B)(w,p)))
           (ring_mul l' (ring_pow l' ((t:(C->bool)->C) w) (SND p))
                        ((z:(C->bool)->num->C) w (FST p)))`]
      RING_SUM_SUM_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    USE_THEN "R" (fun th -> REWRITE_TAC[GSYM th; ETA_AX]) THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "II" THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN `!w. (R:(C->bool)->C) w IN ring_carrier l'` ASSUME_TAC THENL
   [USE_THEN "R" (fun th -> REWRITE_TAC[th; RING_SUM]); ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,l') ((j:B->C) o (h:A->B)) w0 /\
    (!x. x IN v ==> j x IN w0) /\ (!y:C. y IN w0 ==> y IN ring_carrier l')`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "Wb" (MP_TAC o SPEC `w0:C->bool`) THEN
    REWRITE_TAC[ASSUME `(w0:C->bool) IN s`];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!w. w IN s /\ ~(w = w0)
        ==> (R:(C->bool)->C) w = ring_0 l' \/
            &((ee:(C->bool)->num) w0) <= curve_ord l' w0 (R w)`
  (LABEL_TAC "Rq") THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    USE_THEN "R" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `a:num`] THEN STRIP_TAC THEN
    USE_THEN "car" (fun th ->
      MP_TAC(SPECL [`w:C->bool`; `(i:num),(a:num)`] th)) THEN
    REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND;
                ASSUME `(w:C->bool) IN s`; ASSUME `i < (ff:(C->bool)->num) w`;
                ASSUME `a < (ee:(C->bool)->num) w`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w0:C->bool`; `&0:int`; `&((ee:(C->bool)->num) w0):int`;
                   `(j:B->C)((d:(C->bool)#num#num->B)(w,i,a))`;
                   `ring_mul l' (ring_pow l' ((t:(C->bool)->C) w) a)
                                ((z:(C->bool)->num->C) w i)`]
      CURVE_APPROX_NEAR_MUL) THEN
    REWRITE_TAC[INT_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
     [DISJ2_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w0:C->bool`; `&0:int`; `&((ee:(C->bool)->num) w0):int`;
                   `ring_pow l' ((t:(C->bool)->C) w) a`;
                   `(z:(C->bool)->num->C) w i`]
      CURVE_APPROX_NEAR_MUL) THEN
    REWRITE_TAC[INT_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISJ2_TAC THEN
      USE_THEN "t" (fun th -> MP_TAC(SPEC `w:C->bool` th)) THEN
      REWRITE_TAC[ASSUME `(w:C->bool) IN s`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC) (MP_TAC o SPEC `w0:C->bool`))) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w0:C->bool`; `(t:(C->bool)->C) w`; `a:num`]
        CURVE_ORD_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
      USE_THEN "z" (fun th -> MP_TAC(SPECL [`w:C->bool`; `i:num`] th)) THEN
      REWRITE_TAC[ASSUME `(w:C->bool) IN s`;
                  ASSUME `i < (ff:(C->bool)->num) w`] THEN
      DISCH_THEN(MP_TAC o SPEC `w0:C->bool` o CONJUNCT2 o CONJUNCT2) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `(!i a. i < (ff:(C->bool)->num) w0 /\ a < (ee:(C->bool)->num) w0
           ==> (j:B->C)((d:(C->bool)#num#num->B)(w0,i,a)) IN
               ring_carrier l' /\
               d(w0,i,a) IN v) /\
    (!a. ring_pow l' ((t:(C->bool)->C) w0) a IN ring_carrier l') /\
    (!i. i < ff w0 ==> (z:(C->bool)->num->C) w0 i IN ring_carrier l')`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "car" (fun th ->
        MP_TAC(SPECL [`w0:C->bool`; `(i:num),(a:num)`] th)) THEN
      REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND;
                  ASSUME `(w0:C->bool) IN s`] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      GEN_TAC THEN MATCH_MP_TAC RING_POW THEN
      USE_THEN "t" (fun th -> MP_TAC(SPEC `w0:C->bool` th)) THEN
      REWRITE_TAC[ASSUME `(w0:C->bool) IN s`] THEN SIMP_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "z" (fun th -> MP_TAC(SPECL [`w0:C->bool`; `i:num`] th)) THEN
      REWRITE_TAC[ASSUME `(w0:C->bool) IN s`;
                  ASSUME `i < (ff:(C->bool)->num) w0`] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `(R:(C->bool)->C) w0 =
    ring_sum l' {a | a < (ee:(C->bool)->num) w0}
     (\a. ring_mul l' (ring_pow l' ((t:(C->bool)->C) w0) a)
           (ring_sum l' {i | i < (ff:(C->bool)->num) w0}
             (\i. ring_mul l' ((j:B->C)((d:(C->bool)#num#num->B)(w0,i,a)))
                              ((z:(C->bool)->num->C) w0 i))))`
  (LABEL_TAC "R0") THENL
   [USE_THEN "R" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`l':C ring`; `(ff:(C->bool)->num) w0`;
                   `(ee:(C->bool)->num) w0`;
                   `\i a. ring_mul l'
                           ((j:B->C)((d:(C->bool)#num#num->B)(w0,i,a)))
                           (ring_mul l' (ring_pow l' ((t:(C->bool)->C) w0) a)
                                        ((z:(C->bool)->num->C) w0 i))`]
      RING_SUM_CROSS_LT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l':C ring`;
                   `\i. ring_mul l'
                         ((j:B->C)((d:(C->bool)#num#num->B)(w0,i,a)))
                         ((z:(C->bool)->num->C) w0 i)`;
                   `ring_pow l' ((t:(C->bool)->C) w0) a`;
                   `{i:num | i < (ff:(C->bool)->num) w0}`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:C ring) x (ring_mul r y z) =
      ring_mul r y (ring_mul r x z)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
    REMOVE_THEN "R" (K ALL_TAC) THEN
    MP_TAC(ISPECL [`l':C ring`; `R:(C->bool)->C`; `s:(C->bool)->bool`;
                 `w0:C->bool`] RING_SUM_DELETE) THEN
  REWRITE_TAC[ASSUME `FINITE(s:(C->bool)->bool)`; ASSUME `(w0:C->bool) IN s`;
              ASSUME `!w. (R:(C->bool)->C) w IN ring_carrier l'`;
              ASSUME `ring_sum l' s (R:(C->bool)->C) = ring_0 l'`] THEN
  DISCH_THEN(LABEL_TAC "del") THEN
    SUBGOAL_THEN
   `(R:(C->bool)->C) w0 = ring_0 l' \/
    &((ee:(C->bool)->num) w0) <= curve_ord l' w0 (R w0)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `ring_sum l' (s DELETE w0) (R:(C->bool)->C) = ring_0 l' \/
      &((ee:(C->bool)->num) w0) <=
      curve_ord l' w0 (ring_sum l' (s DELETE w0) R)`
    MP_TAC THENL
     [MATCH_MP_TAC CURVE_APPROX_NEAR_SUM THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
      REWRITE_TAC[IN_DELETE;
                  ASSUME `curve_place (k,l') ((j:B->C) o (h:A->B)) w0`] THEN
      X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      USE_THEN "Rq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "del" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w0:C->bool`; `&((ee:(C->bool)->num) w0):int`;
                   `ring_sub l' (ring_0 l') ((R:(C->bool)->C) w0)`]
      CURVE_APPROX_NEAR_NEG) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC RING_SUB THEN
        REWRITE_TAC[RING_0;
                    ASSUME `!w. (R:(C->bool)->C) w IN ring_carrier l'`];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_neg l' (ring_sub l' (ring_0 l') ((R:(C->bool)->C) w0)) = R w0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_neg (r:C ring) (ring_sub r (ring_0 r) x) = x`) THEN
      REWRITE_TAC[ASSUME `!w. (R:(C->bool)->C) w IN ring_carrier l'`];
      REWRITE_TAC[]];
    ALL_TAC] THEN
    USE_THEN "R0" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w0:C->bool`; `(t:(C->bool)->C) w0`;
                 `(z:(C->bool)->num->C) w0`; `(ee:(C->bool)->num) w0`;
                 `(ff:(C->bool)->num) w0`] CURVE_RESIDUE_LIFTS_DIGITS) THEN
  ANTS_TAC THENL
   [USE_THEN "W" (fun th -> MP_TAC(SPEC `w0:C->bool` th)) THEN
    USE_THEN "t" (fun th -> MP_TAC(SPEC `w0:C->bool` th)) THEN
    USE_THEN "zres" (fun th -> MP_TAC(SPEC `w0:C->bool` th)) THEN
    REWRITE_TAC[ASSUME `(w0:C->bool) IN s`] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `\i a. (d:(C->bool)#num#num->B)(w0,i,a)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`i0:num`; `a0:num`]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `c:(C->bool)#num#num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cl") (LABEL_TAC "crel")) THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier l ==> (j:B->C) y IN ring_carrier l'`
  (LABEL_TAC "jc") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
  PURE_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:(C->bool)#num#num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`;
                 `IMAGE (c:(C->bool)#num#num->B)
                        {x | x IN II /\ ~(c x = ring_0 l)}`]
    VALUATION_SUBRING_FINITE_MINIMUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_RESTRICT THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IMAGE_EQ_EMPTY] THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `x0:(C->bool)#num#num` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:(C->bool)#num#num`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN `(c:(C->bool)#num#num->B) x1 IN ring_carrier l` ASSUME_TAC
  THENL [USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "KC" (MP_TAC o SPEC
   `\x. ring_div l ((c:(C->bool)#num#num->B) x) (c x1)`) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `x:(C->bool)#num#num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(c:(C->bool)#num#num->B) x = ring_0 l` THENL
       [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
        USE_THEN "min" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l' II
       (\x. ring_mul l' ((j:B->C)(ring_inv l ((c:(C->bool)#num#num->B) x1)))
             (ring_mul l' (j(c x))
               (ring_mul l' (ring_pow l' ((t:(C->bool)->C) (FST x))
                                         (SND(SND x)))
                            ((z:(C->bool)->num->C) (FST x)
                                                   (FST(SND x))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:(C->bool)#num#num` THEN
      DISCH_TAC THEN REWRITE_TAC[ring_div] THEN
      SUBGOAL_THEN `(c:(C->bool)#num#num->B) x IN ring_carrier l` ASSUME_TAC
      THENL [USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism (l,l') (j:B->C)`); RING_INV] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (r:C ring) (ring_mul r a b) y =
        ring_mul r b (ring_mul r a y)`) THEN
      USE_THEN "Ycar" (fun th ->
        ASSUME_TAC(MATCH_MP th (ASSUME `(x:(C->bool)#num#num) IN II`))) THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN
      USE_THEN "jc" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l':C ring`;
                   `\x. ring_mul l' ((j:B->C)((c:(C->bool)#num#num->B) x))
                         (ring_mul l' (ring_pow l' ((t:(C->bool)->C) (FST x))
                                                   (SND(SND x)))
                                      ((z:(C->bool)->num->C) (FST x)
                                         (FST(SND x))))`;
                   `(j:B->C)(ring_inv l ((c:(C->bool)#num#num->B) x1))`;
                   `II:(C->bool)#num#num->bool`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "jc" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_INV];
        X_GEN_TAC `x:(C->bool)#num#num` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
         [USE_THEN "jc" MATCH_MP_TAC THEN
          USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "Ycar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "crel" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN
    USE_THEN "jc" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x1:(C->bool)#num#num`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_div l ((c:(C->bool)#num#num->B) x1) (c x1) = ring_1 l`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_ORD_1) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN INT_ARITH_TAC);;

(* The sum of e f over distinct places of l1 over v is at most [l1:l], with  *)
(* no separability (CURVE_FUNDAMENTAL_INEQUALITY assumes it)                 *)
let CURVE_FUNDAMENTAL_INEQUALITY_GEN = prove
 (`!k l l' (h:A->B) (j:B->C) v s.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\ FINITE s /\
        (!w. w IN s
             ==> curve_place (k,l') (j o h) w /\
                 !x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
        ==> nsum s (\w. ramification_index
                         (subring_generated l v,subring_generated l' w) j
                         {y | y IN w /\
                              (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                        residue_degree
                         (subring_generated l v,subring_generated l' w) j
                         {y | y IN w /\
                              (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
            <= extension_degree (l,l') j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `?u. !w. w IN s
            ==> (!i. i < residue_degree
                          (subring_generated (l:B ring) (v:B->bool),
                           subring_generated (l':C ring) (w:C->bool)) (j:B->C)
                          {y | y IN w /\
                               (y = ring_0 l' \/ ~(ring_inv l' y IN w))}
                     ==> (u:(C->bool)->num->C) w i IN w) /\
                (!a. (!i. i < residue_degree
                               (subring_generated l v,subring_generated l' w) j
                               {y | y IN w /\
                                    (y = ring_0 l' \/ ~(ring_inv l' y IN w))}
                          ==> (a:num->B) i IN v) /\
                     (ring_sum l'
                       {i | i < residue_degree
                                 (subring_generated l v,subring_generated l' w)
                                 j {y | y IN w /\
                                        (y = ring_0 l' \/
                                         ~(ring_inv l' y IN w))}}
                       (\i. ring_mul l' (j(a i)) (u w i)) = ring_0 l' \/
                      &1 <= curve_ord l' w
                       (ring_sum l'
                         {i | i < residue_degree
                                   (subring_generated l v,
                                    subring_generated l' w)
                                   j {y | y IN w /\
                                          (y = ring_0 l' \/
                                           ~(ring_inv l' y IN w))}}
                         (\i. ring_mul l' (j(a i)) (u w i))))
                     ==> !i. i < residue_degree
                                  (subring_generated l v,
                                   subring_generated l' w) j
                                  {y | y IN w /\
                                       (y = ring_0 l' \/
                                        ~(ring_inv l' y IN w))}
                             ==> a i = ring_0 l \/
                                 &1 <= curve_ord l v (a i))`
  (X_CHOOSE_TAC `u:(C->bool)->num->C`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`;
                   `residue_degree
                     (subring_generated l v,subring_generated l' w) (j:B->C)
                     {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`]
      CURVE_RESIDUE_LIFTS_EXIST) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`; `v:B->bool`;
    `s:(C->bool)->bool`;
    `\w. ramification_index (subring_generated l v,subring_generated l' w)
          (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `\w. residue_degree (subring_generated l v,subring_generated l' w)
          (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `u:(C->bool)->num->C`] CURVE_FUNDAMENTAL_INEQUALITY_LIFTS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `u:(C->bool)->num->C`)) (concl th))) THEN
  REWRITE_TAC[ASSUME `(w:C->bool) IN s`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
    (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `x:B`] CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[]);;

(* The pullback of a place v has degree at most [l1:l] deg v                 *)
(* (CURVE_DIVISOR_DEGREE_PULLBACK_PLACE is the separable equality)           *)
let CURVE_DIVISOR_DEGREE_PULLBACK_PLACE_LE = prove
 (`!k l l' (h:A->B) (j:B->C) v.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v
        ==> curve_divisor_degree (k,l') (j o h)
             (curve_divisor_pullback (k,l,l') h j (frag_of v)) <=
            &(extension_degree (l,l') j) * &(curve_place_degree (k,l) h v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  ONCE_REWRITE_TAC[FRAG_MODULE
   `frag_of (v:B->bool) = frag_cmul (&1) (frag_of v)`] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK_SINGLE;
               CURVE_DIVISOR_DEGREE_ITERATE;
               CURVE_PLACE_RESTRICT_FIBER_FINITE;
               CURVE_DIVISOR_DEGREE_SINGLE; INT_MUL_LID] THEN
  REWRITE_TAC[INT_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_ISUM; CURVE_PLACE_RESTRICT_FIBER_FINITE] THEN
  REWRITE_TAC[INT_OF_NUM_LE] THEN
  TRANS_TAC LE_TRANS
   `nsum {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
              (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))}
         (\w. ramification_index
               (subring_generated l v,subring_generated l' w) j
               {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
              residue_degree
               (subring_generated l v,subring_generated l' w) j
               {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
    curve_place_degree (k,l) h v` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM NSUM_RMUL] THEN MATCH_MP_TAC EQ_IMP_LE THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `w:C->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_PLACE_DEGREE_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MULT_AC];
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                   `j:B->C`; `v:B->bool`;
                   `{w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
                         (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))}`]
      CURVE_FUNDAMENTAL_INEQUALITY_GEN) THEN
    ASM_SIMP_TAC[CURVE_PLACE_RESTRICT_FIBER_FINITE; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The degree of the pole divisor                                            *)
(* ------------------------------------------------------------------------- *)

(* The degree of the pole divisor of x is at most [l:k(x)] for any l finite  *)
(* over k(x): the fundamental inequality needs no separability               *)
let CURVE_POLE_DIVISOR_DEGREE_LE_GEN = prove
 (`!k l (h:A->B) x b.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x)))
        ==> curve_divisor_degree (k,l) h b <=
            &(extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
               I)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->A)#((1->num)->A)->bool)->B`
    (STRIP_ASSUME_TAC o REWRITE_RULE[o_THM])) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `h:A->B`] CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (fraction_ring(poly_ring (k:A ring) (:1)),
      subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))
     (g:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B) /\
    extension_degree (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B) =
    extension_degree
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`g:(((1->num)->A)#((1->num)->A)->bool)->B`; `I:B->B`;
        `fraction_ring(poly_ring (k:A ring) (:1))`;
        `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`] FINITE_EXTENSION_TRANS) THEN
      ASM_REWRITE_TAC[I_O_ID];
      MP_TAC(ISPECL
       [`g:(((1->num)->A)#((1->num)->A)->bool)->B`; `I:B->B`;
        `fraction_ring(poly_ring (k:A ring) (:1))`;
        `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`] EXTENSION_DEGREE_TOWER_LAW) THEN
      ASM_SIMP_TAC[I_O_ID; FINITE_IMP_FIELD_EXTENSION;
                   EXTENSION_DEGREE_ISOMORPHISM; MULT_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `frag_of (ratfunc_place_infty (k:A ring))`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pb")) THEN
  SUBGOAL_THEN
   `b = curve_divisor_pullback
         (k,fraction_ring(poly_ring (k:A ring) (:1)),l)
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
         (g:(((1->num)->A)#((1->num)->A)->bool)->B)
         (frag_of (ratfunc_place_infty k))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `b:(B->bool)frag`;
      `curve_divisor_pullback
        (k,fraction_ring(poly_ring (k:A ring) (:1)),l)
        (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
        (g:(((1->num)->A)#((1->num)->A)->bool)->B)
        (frag_of (ratfunc_place_infty k))`] CURVE_DIVISOR_EQ) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "pb" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[DEST_FRAG_OF] THEN
    ABBREV_TAC
     `v = {y | y IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))) /\
               (g:(((1->num)->A)#((1->num)->A)->bool)->B) y IN w}` THEN
    SUBGOAL_THEN
     `curve_place (k,fraction_ring(poly_ring (k:A ring) (:1)))
       (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} o poly_const k) v`
    ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN
      MP_TAC(ISPECL
       [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
        `ring_fractionate (poly_ring (k:A ring) (:1))
           {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
        `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `w:B->bool`]
       CURVE_PLACE_RESTRICT) THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `v:(((1->num)->A)#((1->num)->A)->bool)->bool`; `w:B->bool`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`]
     CURVE_ORD_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RATFUNC_X] THEN EXPAND_TAC "v" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `v = ratfunc_place_infty (k:A ring)` THENL
     [ASM_SIMP_TAC[RATFUNC_ORD_INFTY_X] THEN
      MATCH_ACCEPT_TAC(INT_ARITH
       `!n:num. max (&0:int) (--(&n * -- &1)) = &n * &1`);
      MP_TAC(ISPECL [`k:A ring`;
                     `v:(((1->num)->A)#((1->num)->A)->bool)->bool`]
        RATFUNC_ORD_X_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC(INT_ARITH
       `!x y:int. &0 <= x ==> max (&0) (--x) = y * &0`) THEN
      MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS]];
    MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `ratfunc_place_infty (k:A ring)`]
     CURVE_DIVISOR_DEGREE_PULLBACK_PLACE_LE) THEN
    ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE_INFTY; RATFUNC_PLACE_DEGREE_INFTY;
                 INT_MUL_RID]]);;

(* The degree of the pole divisor of x is at least [l:k(x)] for any l        *)
(* finite over k(x): place degrees are nonzero and L(0) is finite there      *)
let CURVE_POLE_DIVISOR_DEGREE_GE_GEN = prove
 (`!k l (h:A->B) x b.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x)))
        ==> &(extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
               I) <=
            curve_divisor_degree (k,l) h b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> ~(curve_place_degree (k,l) h w = 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h frag_0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_LSPACE_ZERO_FINITE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `b:(B->bool)frag`]
    CURVE_LSPACE_POLE_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(B->bool)frag` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lb")))) THEN
  ABBREV_TAC
   `n = extension_degree
         (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
         I` THEN
  ABBREV_TAC
   `e0 = module_dimension k
          (submodule_generated k (algebra_module (k,l) (h:A->B))
            (curve_lspace (k,l) h frag_0))` THEN
  SUBGOAL_THEN
   `!m. &((m + 1) * n) <=
        &m * curve_divisor_degree (k,l) (h:A->B) b +
        curve_divisor_degree (k,l) h c + &e0`
  (LABEL_TAC "mb") THENL
   [X_GEN_TAC `m:num` THEN
    SUBGOAL_THEN
     `frag_add (frag_cmul (&m) b) (c:(B->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    ASSUME_TAC THENL [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finitely_generated_module k
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_add (frag_cmul (&m) b) c)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "lb" (fun th -> MP_TAC(SPEC `m:num` th)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `frag_add (frag_cmul (&m) b) (c:(B->bool)frag)`]
      CURVE_LSPACE_DIMENSION_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL] THEN
      MATCH_MP_TAC INT_LE_ADD THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; CURVE_DIVISOR_DEGREE_CMUL] THEN
    UNDISCH_TAC
     `(m + 1) * n <=
      module_dimension k
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_add (frag_cmul (&m) b) c)))` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `D = curve_divisor_degree (k,l) (h:A->B) b` THEN
  ABBREV_TAC `C = curve_divisor_degree (k,l) (h:A->B) c + &e0` THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[INT_NOT_LE]) THEN
  SUBGOAL_THEN `!m. &m + &n <= C:int` MP_TAC THENL
   [X_GEN_TAC `m:num` THEN USE_THEN "mb" (MP_TAC o SPEC `m:num`) THEN
    MP_TAC(ISPECL [`&m:int`; `D:int`; `&n - &1:int`] INT_LE_LMUL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INT_POS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD; INT_ADD_RDISTRIB;
                INT_SUB_LDISTRIB; INT_MUL_LID; INT_MUL_RID] THEN
    INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `num_of_int(abs(C:int)) + 1`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC]);;

(* CURVE_POLE_DIVISOR_DEGREE without the separability of l over k(x)         *)
let CURVE_POLE_DIVISOR_DEGREE_GEN = prove
 (`!k l (h:A->B) x b.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x)))
        ==> curve_divisor_degree (k,l) h b =
            &(extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
               I)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_POLE_DIVISOR_DEGREE_LE_GEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_POLE_DIVISOR_DEGREE_GE_GEN THEN ASM_REWRITE_TAC[]]);;

let CURVE_POLE_DIVISOR_DEGREE_ALGCLOSED = prove
 (`!k l (h:A->B) x b.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x)))
        ==> curve_divisor_degree (k,l) h b =
            &(extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
               I)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_POLE_DIVISOR_DEGREE_GEN THEN
  ASM_REWRITE_TAC[]);;
