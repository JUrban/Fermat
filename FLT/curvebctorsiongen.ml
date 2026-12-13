(* ========================================================================= *)
(* The descent of n-torsion along a constant field extension without the     *)
(* finiteness of Pic0(l')[n], with no new constant. For k algebraically      *)
(* closed of characteristic 0, k' an algebraically closed extension and l' = *)
(* k'(l), a divisor d' of l' with n d' principal is, up to a principal       *)
(* divisor div(f0) of l', the lift of a divisor d of l with n d principal    *)
(* (curvebctorsion.ml proves it with Pic0(l')[n] finite).                    *)
(*                                                                           *)
(* Route: as in curvebctorsion.ml, p0 is the lift of a place of l, c0 = d' - *)
(* deg(d') p0, and for the least r with L(c0 + r p0) nonzero, L(c0 + r p0)   *)
(* is the line through some fr (CURVE_REDUCED_DIVISOR_EXISTS). Only the      *)
(* vanishing of a = c0 + r p0 + div(fr) at the places of l' over no place of *)
(* l changes (CURVE_BASE_CHANGE_NEW_PLACES_VANISH_DERIVATION): with f = g'   *)
(* fr^n (n d' = div(g')), ord_w f = n a(w) at such a place w. If a(w0) > 0,  *)
(* j x has a value t at w0 that is transcendental over k                     *)
(* (CURVE_BASE_CHANGE_NEW_PLACE_VALUE); a k-derivation of k' with del t = 1  *)
(* (DERIVATION_TRANSCENDENTAL_VALUE_ONE: a transcendence basis through t and *)
(* characteristic 0) extends to a derivation D of l' killing j(l) and        *)
(* preserving every place (CURVE_BASE_CHANGE_DERIVATION_EXTEND). Order       *)
(* bounds for D (CURVE_DERIVATION_ORD_LOWER_BOUND, at a uniformizer from     *)
(* j(l) at the places over places of l,                                      *)
(* CURVE_BASE_CHANGE_OLD_PLACE_UNIFORMIZER) put (D f)/f in L(a), so (D f) fr *)
(* / f lies in L(c0 + r p0) and D f = h'(c) f with c in k'. The eigen bound  *)
(* (CURVE_DERIVATION_ORD_EIGEN) then gives ord(j x - h' t) <= ord(D(j x - h' *)
(* t)) = ord(-1) = 0 at w0, against ord(j x - h' t) > 0. The descent is that *)
(* of curvebctorsion.ml (CURVE_BASE_CHANGE_DESCENT_DIVISOR,                  *)
(* CURVE_BASE_CHANGE_PRINCIPAL_DESCENT); f0 = 1/fr.                          *)
(*                                                                           *)
(* Every hypothesis is used; unlike in curvebctorsion.ml, ~(n = 0) is needed *)
(* (ord f = n a(w0) > 0 at the new place).                                   *)
(*                                                                           *)
(* Pic0(l')[n] =_c Pic0(l)[n] (CURVE_BASE_CHANGE_PIC0_TORSION_CARD): the     *)
(* lift of divisors along the canonical place map lp induces a homomorphism  *)
(* Pic0(l) -> Pic0(l') that is a bijection on n-torsion: onto by             *)
(* CURVE_BASE_CHANGE_TORSION_DESCENT_GEN, one-to-one by                      *)
(* CURVE_BASE_CHANGE_PRINCIPAL_DESCENT.                                      *)
(* ========================================================================= *)

needs "FLT/curvebctorsion.ml";;
needs "FLT/curvebcderiv.ml";;

(* ------------------------------------------------------------------------- *)
(* Derivations, order bounds and the main statement                          *)
(* ------------------------------------------------------------------------- *)

(* A k-derivation of k' with del t = 1 at an element t transcendental over   *)
(* k, in characteristic 0                                                    *)
let DERIVATION_TRANSCENDENTAL_VALUE_ONE = prove
 (`!k k' (i:A->C) t.
        field_extension (k,k') i /\ ring_char k = 0 /\
        transcendental_over (k,k') i t
        ==> ?del. derivation (k,k') i (ring_module k') del /\
                  del t = ring_1 k'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k':C ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  MP_TAC(ISPECL [`algebraic_matroid (k,k') (i:A->C)`; `{t:C}`]
    MATROID_INDEPENDENT_EXTENDS_TO_BASIS) THEN
  ASM_SIMP_TAC[ALGEBRAIC_MATROID_INDEPENDENT; ALGEBRAIC_MATROID_BASIS;
               ALGEBRAICALLY_INDEPENDENT_SING; SING_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [transcendence_basis]) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_SPANNING; ALGEBRAICALLY_INDEPENDENT_SPAN;
               ALGEBRAIC_SPAN_FIELD; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `~algebraic_over
      (subfield_generated k'
        (IMAGE (i:A->C) (ring_carrier k) UNION (b DELETE t)),k') (I:C->C) t`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `K1 = subfield_generated k'
          (IMAGE (i:A->C) (ring_carrier k) UNION (b DELETE t))` THEN
  SUBGOAL_THEN `field_extension (K1,k') (I:C->C)` ASSUME_TAC THENL
   [EXPAND_TAC "K1" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (K1,k') (I:C->C) t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated k' (t INSERT IMAGE (I:C->C) (ring_carrier K1)) =
    subfield_generated k' (IMAGE (i:A->C) (ring_carrier k) UNION b)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K1" THEN REWRITE_TAC[IMAGE_I; SUBFIELD_GENERATED_INSERT] THEN
    AP_TERM_TAC THEN UNDISCH_TAC `(t:C) IN b` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K1:C ring`; `k':C ring`; `I:C->C`; `t:C`]
    DERIVATION_EXISTS_TRANSCENDENTAL_SEPARABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subfield_generated k' (IMAGE (i:A->C) (ring_carrier k) UNION b)`;
      `k':C ring`; `I:C->C`] RING_CHAR_MONOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                 FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `del:C->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `del:C->C` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `K1:C ring`; `k':C ring`; `i:A->C`;
                       `I:C->C`] DERIVATION_BASE_SUBSET) THEN
  ASM_REWRITE_TAC[IMAGE_I; SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXPAND_TAC "K1" THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism;
                  RING_HOMOMORPHISM_IN_CARRIER];
    REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN ASM SET_TAC[]]);;

(* A derivation mapping the valuation ring of w into itself lowers orders    *)
(* at w by at most c when it does so at an element of order 1                *)
let CURVE_DERIVATION_ORD_LOWER_BOUND = prove
 (`!k l (h:A->B) (r:R ring) (g:R->B) D w t0 c f.
        curve_place (k,l) h w /\ ring_homomorphism (r,l) g /\
        derivation (r,l) g (ring_module l) D /\
        (!z. z IN w ==> D z IN w) /\
        t0 IN ring_carrier l /\ curve_ord l w t0 = &1 /\ &0 <= c /\
        (D t0 = ring_0 l \/ &1 - c <= curve_ord l w (D t0)) /\
        f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> D f = ring_0 l \/ curve_ord l w f - c <= curve_ord l w (D f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> concl th =
      `derivation (r,l) (g:R->B) (ring_module l) D`)) THEN
  SUBGOAL_THEN `~(t0:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (t0:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN w ==> x = ring_0 l \/ &0 <= curve_ord l w x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (D:B->B)(ring_pow l t0 n) = ring_0 l \/
        &n - c <= curve_ord l w (D(ring_pow l t0 n))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [DISJ1_TAC THEN REWRITE_TAC[ring_pow] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `l:B ring`; `g:R->B`; `D:B->B`; `t0:B`;
                   `n:num`] DERIVATION_RING_MODULE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
    EXISTS_TAC `&0 + (&n * &1 + (&1 - c)):int` THEN CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_POW; RING_MUL] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBRING_NUM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_POW THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t0:B`;
                 `f:B`] CURVE_ORD_UNIT_MUL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B) u = ring_0 l \/ &0 <= curve_ord l w (D u)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= curve_ord l w (f:B)` THENL
   [ABBREV_TAC `m = num_of_int(curve_ord l w (f:B))` THEN
    SUBGOAL_THEN `curve_ord l w (f:B) = &m` SUBST1_TAC THENL
     [EXPAND_TAC "m" THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      is_eq(rand(concl th)) && lhs(rand(concl th)) = `f:B`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_ADD THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
      EXISTS_TAC `&0 + (&m - c):int` THEN
      CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
      MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[RING_POW];
      MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
      EXISTS_TAC `&m * &1 + &0:int` THEN
      CONJ_TAC THENL
       [ALL_TAC; UNDISCH_TAC `&0:int <= c` THEN INT_ARITH_TAC] THEN
      MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[RING_POW] THEN
      MATCH_MP_TAC CURVE_APPROX_NEAR_POW THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_REWRITE_TAC[INT_LE_REFL]];
    ALL_TAC] THEN
  ABBREV_TAC `m = num_of_int(--curve_ord l w (f:B))` THEN
  SUBGOAL_THEN `curve_ord l w (f:B) = --(&m)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    MP_TAC(ISPEC `--curve_ord l w (f:B)` INT_OF_NUM_OF_INT) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `~(&0 <= curve_ord l w (f:B))` THEN INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_eq(rand(concl th)) && rand(rand(concl th)) = `u:B`)) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(&0 <= curve_ord l w (f:B))` THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l t0 m) ((D:B->B) f) = ring_0 l \/
    --c <= curve_ord l w (ring_mul l (ring_pow l t0 m) (D f))`
  MP_TAC THENL
   [SUBGOAL_THEN
     `ring_mul l (ring_pow l t0 m) ((D:B->B) f) =
      ring_sub l (D u) (ring_mul l f (D(ring_pow l t0 m)))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `u:B`)) THEN
      ASM_SIMP_TAC[RING_POW] THEN
      SUBGOAL_THEN `ring_pow l (t0:B) m IN ring_carrier l /\
                    (D:B->B) f IN ring_carrier l /\
                    (D:B->B) (ring_pow l t0 m) IN ring_carrier l`
      MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      UNDISCH_TAC `(f:B) IN ring_carrier l` THEN
      SPEC_TAC(`ring_pow l (t0:B) m`,`a:B`) THEN
      SPEC_TAC(`(D:B->B) f`,`b:B`) THEN
      SPEC_TAC(`(D:B->B) (ring_pow l t0 m)`,`e:B`) THEN
      REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_SUB THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN EXISTS_TAC `&0:int` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0:int <= c` THEN INT_ARITH_TAC;
      MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
      EXISTS_TAC `--(&m) + (&m - c):int` THEN
      CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
      MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[RING_POW; INT_LE_REFL]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(D:B->B) f = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ring_pow l (t0:B) m = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; FIELD_MUL_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_pow l (t0:B) m`; `(D:B->B) f`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t0:B`;
                 `m:num`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* If D f = a f with a in w and f of positive order at w, then D does not    *)
(* lower the order of any z of positive order at w                           *)
let CURVE_DERIVATION_ORD_EIGEN = prove
 (`!k l (h:A->B) (r:R ring) (g:R->B) D w f a z.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        ring_char l = 0 /\ ring_homomorphism (r,l) g /\
        derivation (r,l) g (ring_module l) D /\
        (!y. y IN w ==> D y IN w) /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\ &0 < curve_ord l w f /\
        a IN w /\ D f = ring_mul l a f /\
        z IN ring_carrier l /\ ~(z = ring_0 l) /\ &0 < curve_ord l w z /\
        ~(D z = ring_0 l)
        ==> curve_ord l w z <= curve_ord l w (D z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> concl th =
      `derivation (r,l) (g:R->B) (ring_module l) D`)) THEN
  SUBGOAL_THEN
   `!x:B. x IN w ==> x = ring_0 l \/ &0 <= curve_ord l w x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:int. &0 < x ==> ?n. x = &(SUC n)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(GSYM(ISPEC `x:int` INT_OF_NUM_EXISTS)) THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
    EXISTS_TAC `(n:num) - 1` THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0:int < &n` THEN REWRITE_TAC[INT_OF_NUM_LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k1:num` o C MATCH_MP
    (ASSUME `&0 < curve_ord l w (f:B)`)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m1:num` o C MATCH_MP
    (ASSUME `&0 < curve_ord l w (z:B)`)) THEN
  SUBGOAL_THEN `&(SUC m1) * &(SUC k1):int = &(SUC k1) * &(SUC m1)`
  ASSUME_TAC THENL [MATCH_ACCEPT_TAC INT_MUL_SYM; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (z:B) (SUC k1) IN ring_carrier l /\
    ~(ring_pow l z (SUC k1) = ring_0 l) /\
    ring_pow l (f:B) (SUC m1) IN ring_carrier l /\
    ~(ring_pow l f (SUC m1) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (z:B) (SUC k1))
      (ring_inv l (ring_pow l f (SUC m1))) IN w /\
    ring_mul l (ring_mul l (ring_pow l (z:B) (SUC k1))
                 (ring_inv l (ring_pow l f (SUC m1))))
               (ring_pow l f (SUC m1)) = ring_pow l z (SUC k1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_pow l (z:B) (SUC k1)`;
                     `ring_inv l (ring_pow l (f:B) (SUC m1))`]
        CURVE_ORD_MUL) THEN
      ASM_SIMP_TAC[RING_INV; RING_POW; FIELD_INV_EQ_0] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_pow l (f:B) (SUC m1)`] CURVE_ORD_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `z:B`; `SUC k1`] CURVE_ORD_POW) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `f:B`; `SUC m1`] CURVE_ORD_POW) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID]];
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_mul l (ring_pow l (z:B) (SUC k1))
                     (ring_inv l (ring_pow l f (SUC m1)))` THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier l /\ (D:B->B) u IN w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B)(ring_pow l f (SUC m1)) = ring_0 l \/
    &(SUC m1) * &(SUC k1) <= curve_ord l w (D(ring_pow l f (SUC m1)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `l:B ring`; `g:R->B`; `D:B->B`; `f:B`;
                   `m1:num`] DERIVATION_RING_MODULE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
    EXISTS_TAC
     `&0 + (&m1 * &(SUC k1) + (&0 + &(SUC k1))):int` THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_POW; RING_MUL] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBRING_NUM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_APPROX_NEAR_POW THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_REWRITE_TAC[INT_LE_REFL];
      MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[INT_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B)(ring_pow l z (SUC k1)) = ring_0 l \/
    &(SUC m1) * &(SUC k1) <= curve_ord l w (D(ring_pow l z (SUC k1)))`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_pow l (z:B) (SUC k1)`)) THEN
    ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_ADD THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
      EXISTS_TAC `&0 + &(SUC m1) * &(SUC k1):int` THEN
      CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
      MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[RING_POW];
      MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
      EXISTS_TAC `&(SUC m1) * &(SUC k1) + &0:int` THEN
      CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
      MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[RING_POW] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `f:B`; `SUC m1`] CURVE_ORD_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `l:B ring`; `g:R->B`; `D:B->B`; `z:B`;
                 `k1:num`] DERIVATION_RING_MODULE_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num l (SUC k1) = ring_0 (l:B ring)) /\
    ~(ring_pow l (z:B) k1 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0] THEN
    UNDISCH_TAC `ring_char(l:B ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[NOT_SUC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_OF_NUM; FIELD_MUL_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_of_num l (SUC k1):B`;
                 `ring_mul l (ring_pow l z k1) ((D:B->B) z)`]
    CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_OF_NUM; FIELD_MUL_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_pow l (z:B) k1`; `(D:B->B) z`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `SUC k1`] CURVE_ORD_NUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `z:B`; `k1:num`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  MATCH_MP_TAC(INT_ARITH
   `!a b c d:int. a = b + c ==> a <= &0 + b + d ==> c <= d`) THEN
  CONV_TAC INT_RING);;

(* A place of l' over a place v of l has an element of order 1 in j(l) (the  *)
(* lift of v is unramified)                                                  *)
let CURVE_BASE_CHANGE_OLD_PLACE_UNIFORMIZER = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v w.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        curve_over (k,l) h /\
        curve_place (k,l) h v /\ curve_place (k',l') h' w /\
        {y | y IN ring_carrier l /\ j y IN w} = v
        ==> ?t0. t0 IN ring_carrier l /\ curve_ord l' w (j t0) = &1`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
    CURVE_BASE_CHANGE_CANONICAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lp:(B->bool)->(D->bool)`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "lpo")
    (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "lpr") (LABEL_TAC "lpn")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `lp:(B->bool)->(D->bool)`]
    CURVE_BASE_CHANGE_LIFT_UNIQUE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "lpr" ACCEPT_TAC; USE_THEN "lpn" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:B->bool`; `w:D->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_ORD_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t0:B` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "lpo" (fun th -> ASM_SIMP_TAC[th]));;

(* With L(d) the line through fr over k' and f nonzero with ord_w f =        *)
(* n (d(w) + ord_w fr) at the places w of l' over no place of l, the         *)
(* divisor d + div(fr) vanishes at those places: a derivation of l' killing  *)
(* j(l) with D(j x) - D(h' t) = -1 acts on f by a constant, which the order  *)
(* of j x - h' t forbids                                                     *)
let CURVE_BASE_CHANGE_NEW_PLACES_VANISH_DERIVATION = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) n d fr f.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraically_closed_field k' /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ~(n = 0) /\
        fr IN curve_lspace (k',l') h' d /\ ~(fr = ring_0 l') /\
        (!y. y IN curve_lspace (k',l') h' d
             ==> ?a. a IN ring_carrier k' /\ y = ring_mul l' (h' a) fr) /\
        f IN ring_carrier l' /\ ~(f = ring_0 l') /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v
                  ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
             ==> curve_ord l' w f = &n * (dest_frag d w + curve_ord l' w fr))
        ==> !w. curve_place (k',l') h' w /\
                (!v. curve_place (k,l) h v
                     ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
                ==> dest_frag d w + curve_ord l' w fr = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 16 ths)) THEN
    LABEL_TAC "line" (el 16 ths) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list 2 (snd(chop_list 17 ths)))) THEN
    LABEL_TAC "fo" (el 19 ths)) THEN
  X_GEN_TAC `w0:D->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC o check (fun th ->
    is_exists(concl th) && type_of(fst(dest_exists(concl th))) = `:B`)) THEN
  SUBGOAL_THEN `field(l:B ring) /\ field(l':D ring) /\ field(k':C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (l,l') (j:B->D) /\
    ring_homomorphism (k',l') (h':C->D) /\ ring_homomorphism (k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(l':D ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fr:D) IN ring_carrier l'` ASSUME_TAC THENL
   [UNDISCH_TAC `(fr:D) IN curve_lspace (k',l') (h':C->D) d` THEN
    SIMP_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k',l') (h':C->D) w
        ==> &0 <= dest_frag d w + curve_ord l' w (fr:D)`
  (LABEL_TAC "apos") THENL
   [UNDISCH_TAC `(fr:D) IN curve_lspace (k',l') (h':C->D) d` THEN
    ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:D->bool`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  (ASM_CASES_TAC `dest_frag d (w0:D->bool) + curve_ord l' w0 (fr:D) = &0` THEN
   ASM_REWRITE_TAC[]) THEN
  SUBGOAL_THEN `&1 <= dest_frag d (w0:D->bool) + curve_ord l' w0 (fr:D)`
  ASSUME_TAC THENL
   [USE_THEN "apos" (MP_TAC o C MATCH_MP
      (ASSUME `curve_place (k',l') (h':C->D) w0`)) THEN
    UNDISCH_TAC
     `~(dest_frag d (w0:D->bool) + curve_ord l' w0 (fr:D) = &0)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `w0:D->bool`;
                 `x:B`] CURVE_BASE_CHANGE_NEW_PLACE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:C` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER o
    check (fun th -> concl th = `transcendental_over (k,k') (i:A->C) t`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`; `t:C`]
    DERIVATION_TRANSCENDENTAL_VALUE_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `del:C->C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `del:C->C`]
    CURVE_BASE_CHANGE_DERIVATION_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `de:D->D` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism (k,l') ((j:B->D) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l' ==> (de:D->D) y IN ring_carrier l'`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
      check (fun th -> concl th =
        `derivation (k,l') ((j:B->D) o (h:A->B)) (ring_module l') de`));
    ALL_TAC] THEN
  SUBGOAL_THEN `(de:D->D) f IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. a IN ring_carrier k' /\ (de:D->D) f = ring_mul l' ((h':C->D) a) f`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_inv l' (f:D) IN ring_carrier l' /\ ~(ring_inv l' f = ring_0 l')`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l' (ring_mul l' ((de:D->D) f) (ring_inv l' f)) fr IN
      curve_lspace (k',l') (h':C->D) d`
    MP_TAC THENL
     [REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      ASM_CASES_TAC `(de:D->D) f = ring_0 l'` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN
      DISJ2_TAC THEN X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                     `ring_mul l' ((de:D->D) f) (ring_inv l' f)`; `fr:D`]
        CURVE_ORD_MUL) THEN
      ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                     `(de:D->D) f`; `ring_inv l' (f:D)`] CURVE_ORD_MUL) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                     `f:D`] CURVE_ORD_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `curve_ord l' w (f:D) - (dest_frag d w + curve_ord l' w (fr:D)) <=
        curve_ord l' w ((de:D->D) f)`
      MP_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
      USE_THEN "apos" (MP_TAC o C MATCH_MP
        (ASSUME `curve_place (k',l') (h':C->D) w`)) THEN
      ASM_CASES_TAC
       `!v. curve_place (k,l) (h:A->B) v
            ==> ~({y | y IN ring_carrier l /\ (j:B->D) y IN w} = v)`
      THENL
       [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`]
          CURVE_ORD_EQ_1) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `t1:D` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `(t1:D) IN w` ASSUME_TAC THENL
         [MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
            CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
          ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `k:A ring`;
                       `(j:B->D) o (h:A->B)`; `de:D->D`; `w:D->bool`;
                       `t1:D`; `&1:int`; `f:D`]
                           CURVE_DERIVATION_ORD_LOWER_BOUND) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[INT_POS; INT_SUB_REFL] THEN DISJ2_TAC THEN
          MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
            CURVE_PLACE_ORD_NONNEG) THEN
          ASM_SIMP_TAC[];
          ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
        SUBGOAL_THEN
         `curve_ord l' w (f:D) =
          &n * (dest_frag d w + curve_ord l' w (fr:D))`
        ASSUME_TAC THENL
         [USE_THEN "fo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_CASES_TAC `dest_frag d (w:D->bool) + curve_ord l' w (fr:D) = &0`
        THENL
         [SUBGOAL_THEN `(de:D->D) f IN w` ASSUME_TAC THENL
           [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
              CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
            ASM_REWRITE_TAC[INT_MUL_RZERO; INT_LE_REFL];
            ALL_TAC] THEN
          MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                         `(de:D->D) f`] CURVE_PLACE_ORD_NONNEG) THEN
          ASM_REWRITE_TAC[INT_MUL_RZERO] THEN INT_ARITH_TAC;
          UNDISCH_TAC
           `~(dest_frag d (w:D->bool) + curve_ord l' w (fr:D) = &0)` THEN
          UNDISCH_TAC
           `curve_ord l' w (f:D) - &1 <= curve_ord l' w ((de:D->D) f)` THEN
          INT_ARITH_TAC];
        ALL_TAC] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `v:B->bool` STRIP_ASSUME_TAC o
        REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`;
                     `w:D->bool`] CURVE_BASE_CHANGE_OLD_PLACE_UNIFORMIZER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t1:B` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `k:A ring`;
                     `(j:B->D) o (h:A->B)`; `de:D->D`; `w:D->bool`;
                     `(j:B->D) t1`; `&0:int`; `f:D`]
        CURVE_DERIVATION_ORD_LOWER_BOUND) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[INT_LE_REFL] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "line" (MP_TAC o C MATCH_MP th)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:C` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h':C->D) a IN ring_carrier l'` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l' ((de:D->D) f) (ring_inv l' f) = (h':C->D) a`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
      MAP_EVERY EXISTS_TAC [`l':D ring`; `fr:D`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h':C->D) a IN w0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w0:D->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' ((j:B->D) x) ((h':C->D) t) IN ring_carrier l' /\
    (de:D->D) (ring_sub l' (j x) (h' t)) = ring_neg l' (ring_1 l') /\
    ~(ring_neg l' (ring_1 l') = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(j:B->D) x IN ring_carrier l' /\ (h':C->D) t IN ring_carrier l'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
       [EXISTS_TAC `l:B ring`; EXISTS_TAC `k':C ring`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB; RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`;
                   `ring_module (l':D ring)`; `de:D->D`] DERIVATION_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(j:B->D) x`; `(h':C->D) t`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_MODULE_FST_SND; group_div; RING_ADDITIVE_GROUP] THEN
    SUBGOAL_THEN `(de:D->D) ((j:B->D) x) = ring_0 l' /\
                  (de:D->D) ((h':C->D) t) = ring_1 l'`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
        ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
          RING_HOMOMORPHISM_1) THEN
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_NEG; RING_1]];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_sub l' ((j:B->D) x) ((h':C->D) t)` THEN
  SUBGOAL_THEN `~(z:D = ring_0 l')` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `(de:D->D) z = ring_neg l' (ring_1 l')` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`;
                   `ring_module (l':D ring)`; `de:D->D`] DERIVATION_0) THEN
    ASM_REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < curve_ord l' w0 (z:D)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < curve_ord l' w0 (f:D)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `curve_ord l' w0 (f:D) =
      &n * (dest_frag d w0 + curve_ord l' w0 (fr:D))`
    SUBST1_TAC THENL
     [USE_THEN "fo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC INT_LT_MUL THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `k:A ring`;
                 `(j:B->D) o (h:A->B)`; `de:D->D`; `w0:D->bool`; `f:D`;
                 `(h':C->D) a`; `z:D`] CURVE_DERIVATION_ORD_EIGEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(z:D) IN ring_carrier l'` THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w0:D->bool`;
                 `ring_1 l':D`] CURVE_ORD_NEG) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w0:D->bool`]
    CURVE_ORD_1) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `&0 < curve_ord l' w0 (z:D)` THEN INT_ARITH_TAC);;

let CURVE_BASE_CHANGE_TORSION_DESCENT_GEN = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) n d'.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraically_closed_field k' /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ~(n = 0) /\
        d' IN group_carrier
               (free_abelian_group {w | curve_place (k',l') h' w}) /\
        (?g'. g' IN ring_carrier l' /\ ~(g' = ring_0 l') /\
              !w. curve_place (k',l') h' w
                  ==> &n * dest_frag d' w = curve_ord l' w g')
        ==> ?d f0.
              d IN group_carrier
                    (free_abelian_group {v | curve_place (k,l) h v}) /\
              f0 IN ring_carrier l' /\ ~(f0 = ring_0 l') /\
              (?g. g IN ring_carrier l /\ ~(g = ring_0 l) /\
                   !v. curve_place (k,l) h v
                       ==> &n * dest_frag d v = curve_ord l v g) /\
              (!v w. curve_place (k,l) h v /\ curve_place (k',l') h' w /\
                     {y | y IN ring_carrier l /\ j y IN w} = v
                     ==> dest_frag d' w = dest_frag d v + curve_ord l' w f0) /\
              (!w. curve_place (k',l') h' w /\
                   (!v. curve_place (k,l) h v
                        ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
                   ==> dest_frag d' w = curve_ord l' w f0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC o check (fun th ->
    is_exists(concl th) && type_of(fst(dest_exists(concl th))) = `:B`)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x':D` STRIP_ASSUME_TAC o check (fun th ->
    is_exists(concl th) && type_of(fst(dest_exists(concl th))) = `:D` &&
    not(can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "curve_ord")) (concl th)))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g':D` STRIP_ASSUME_TAC o check (fun th ->
    is_exists(concl th) &&
    can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "curve_ord")) (concl th))) THEN
  SUBGOAL_THEN `field(l:B ring) /\ field(l':D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_over] o check (fun th ->
    concl th = `curve_over (k',l') (h':C->D)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
    CURVE_BASE_CHANGE_CANONICAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lp:(B->bool)->(D->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "lpp") (CONJUNCTS_THEN2 (LABEL_TAC "lpo")
    (CONJUNCTS_THEN2 (LABEL_TAC "lpi" o ONCE_REWRITE_RULE[GSYM I_THM])
     (CONJUNCTS_THEN2 (LABEL_TAC "lpr") (LABEL_TAC "lpn")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`; `lp:(B->bool)->(D->bool)`]
    CURVE_BASE_CHANGE_LIFT_UNIQUE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "lpr" ACCEPT_TAC; USE_THEN "lpn" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "lpu" o ONCE_REWRITE_RULE[GSYM I_THM])] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_PLACE_POLE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `p0 = (lp:(B->bool)->(D->bool)) p` THEN
  SUBGOAL_THEN `curve_place (k',l') (h':C->D) p0` ASSUME_TAC THENL
   [EXPAND_TAC "p0" THEN USE_THEN "lpp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{y | y IN ring_carrier l /\ (j:B->D) y IN p0} = p`
  ASSUME_TAC THENL
   [EXPAND_TAC "p0" THEN USE_THEN "lpr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place_degree (k',l') (h':C->D) p0 = 1` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `dg = curve_divisor_degree (k',l') (h':C->D) d'` THEN
  SUBGOAL_THEN
   `frag_sub d' (frag_cmul dg (frag_of p0)) IN
    group_carrier(free_abelian_group {w | curve_place (k',l') (h':C->D) w}) /\
    curve_divisor_degree (k',l') h' (frag_sub d' (frag_cmul dg (frag_of p0)))
    = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM; CURVE_DIVISOR_DEGREE_SUB;
                 CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_OF] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `x':D`;
                 `frag_sub d' (frag_cmul dg (frag_of (p0:D->bool)))`;
                 `p0:D->bool`] CURVE_REDUCED_DIVISOR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `fr:D`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "line"))))) THEN
  SUBGOAL_THEN
   `frag_add (frag_sub d' (frag_cmul dg (frag_of p0)))
             (frag_cmul (&r) (frag_of p0)) IN
    group_carrier(free_abelian_group {w | curve_place (k',l') (h':C->D) w})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `dd = frag_add (frag_sub d' (frag_cmul dg (frag_of p0)))
                  (frag_cmul (&r) (frag_of (p0:D->bool)))` THEN
  SUBGOAL_THEN `(fr:D) IN ring_carrier l'` ASSUME_TAC THENL
   [UNDISCH_TAC `(fr:D) IN curve_lspace (k',l') (h':C->D) dd` THEN
    SIMP_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l' (fr:D) n IN ring_carrier l' /\
    ~(ring_pow l' fr n = ring_0 l') /\
    ring_mul l' (g':D) (ring_pow l' fr n) IN ring_carrier l' /\
    ~(ring_mul l' (g':D) (ring_pow l' fr n) = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_MUL; FIELD_POW_EQ_0; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `n:num`;
                 `dd:(D->bool)frag`; `fr:D`;
                 `ring_mul l' (g':D) (ring_pow l' fr n)`]
    CURVE_BASE_CHANGE_NEW_PLACES_VANISH_DERIVATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(w:D->bool = p0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:B->bool` o check (fun th ->
        is_forall(concl th) &&
        type_of(fst(dest_forall(concl th))) = `:B->bool`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `g':D`; `ring_pow l' (fr:D) n`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `fr:D`; `n:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "dd" THEN
    REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_SUB; DEST_FRAG_CMUL; DEST_FRAG_OF]
        THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&n * dest_frag d' w = curve_ord l' w (g':D)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    INT_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "van")] THEN
  FIRST_ASSUM(MP_TAC o SPEC `fr:D` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors] o
    check (fun th -> concl th =
      `curve_has_principal_divisors (k',l') (h':C->D)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ff:(D->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frag_add d' ff IN
    group_carrier(free_abelian_group {w | curve_place (k',l') (h':C->D) w}) /\
    (!w. curve_place (k',l') h' w
         ==> dest_frag (frag_add d' ff) w =
             dest_frag d' w + curve_ord l' w fr)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; DEST_FRAG_ADD]; ALL_TAC] THEN
  ABBREV_TAC `bb = frag_add d' (ff:(D->bool)frag)` THEN
  SUBGOAL_THEN
   `!w. curve_place (k',l') (h':C->D) w /\
        (!v. curve_place (k,l) (h:A->B) v
             ==> ~({y | y IN ring_carrier l /\ (j:B->D) y IN w} = v))
        ==> dest_frag bb w = &0`
  (LABEL_TAC "bnew") THENL
   [X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(w:D->bool = p0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:B->bool` o check (fun th ->
        is_forall(concl th) &&
        type_of(fst(dest_forall(concl th))) = `:B->bool`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `dest_frag (dd:(D->bool)frag) w + curve_ord l' w (fr:D) = &0`
    MP_TAC THENL
     [USE_THEN "van" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "dd" THEN
    REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_SUB; DEST_FRAG_CMUL; DEST_FRAG_OF]
        THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `lp:(B->bool)->(D->bool)`;
                 `bb:(D->bool)frag`] CURVE_BASE_CHANGE_DESCENT_DIVISOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "lpi" (ACCEPT_TAC o REWRITE_RULE[I_THM]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:(B->bool)frag` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "r0"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `frag_cmul (&n) (r0:(B->bool)frag)`;
                 `frag_cmul (&n) (bb:(D->bool)frag)`]
    CURVE_BASE_CHANGE_PRINCIPAL_DESCENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE];
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE];
      MAP_EVERY X_GEN_TAC [`w:D->bool`; `v:B->bool`] THEN STRIP_TAC THEN
      USE_THEN "lpu" (MP_TAC o SPECL [`v:B->bool`; `w:D->bool`] o
        REWRITE_RULE[I_THM]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[DEST_FRAG_CMUL] THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "r0" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
      REWRITE_TAC[DEST_FRAG_CMUL] THEN
      SUBGOAL_THEN `dest_frag (bb:(D->bool)frag) w = &0` SUBST1_TAC THENL
       [USE_THEN "bnew" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[INT_MUL_RZERO]];
      REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
      EXISTS_TAC `ring_mul l' (g':D) (ring_pow l' fr n)` THEN
      SUBGOAL_THEN
       `ring_pow l' (fr:D) n IN ring_carrier l' /\
        ~(ring_pow l' fr n = ring_0 l')`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
      X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[DEST_FRAG_CMUL] THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                     `g':D`; `ring_pow l' (fr:D) n`] CURVE_ORD_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                     `fr:D`; `n:num`] CURVE_ORD_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `dest_frag (bb:(D->bool)frag) w = dest_frag d' w + curve_ord l' w fr`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[INT_ADD_LDISTRIB] THEN
      SUBGOAL_THEN `&n * dest_frag d' w = curve_ord l' w (g':D)`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REFL_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS; DEST_FRAG_CMUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g0:B` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`r0:(B->bool)frag`; `ring_inv l' fr:D`] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN CONJ_TAC THENL
   [EXISTS_TAC `g0:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:B->bool`; `w:D->bool`] THEN STRIP_TAC THEN
    USE_THEN "lpu" (MP_TAC o SPECL [`v:B->bool`; `w:D->bool`] o
      REWRITE_RULE[I_THM]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                   `(lp:(B->bool)->(D->bool)) v`; `fr:D`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `dest_frag (bb:(D->bool)frag) w = &0` MP_TAC THENL
     [USE_THEN "bnew" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `dest_frag (bb:(D->bool)frag) w = dest_frag d' w + curve_ord l' w fr`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `fr:D`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The n-torsion of Pic0 along the constant field extension                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_BASE_CHANGE_PIC0_TORSION_CARD =
  let pic0_torsion_coset_eq = prove
   (`!k l (h:A->B) n e.
          field l /\
          e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
          curve_divisor_degree (k,l) h e = &0
          ==> (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) e IN
               {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                    group_pow (curve_pic0 (k,l) h) x n =
                    group_id(curve_pic0 (k,l) h)} <=>
               frag_cmul (&n) e IN curve_principal_divisors (k,l) h)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
       (curve_principal_divisors (k,l) h INTER
        {c | curve_divisor_degree (k,l) h c = &0}) e IN
      group_carrier(curve_pic0 (k,l) h)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
      EXISTS_TAC `e:(B->bool)frag` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[curve_pic0] THEN
    REWRITE_TAC[GSYM(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `{d | curve_divisor_degree (k,l) (h:A->B) d = &0}`]
     RIGHT_COSET_SUBGROUP_GENERATED)] THEN
    MP_TAC(ISPECL
     [`subgroup_generated
        (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        {d | curve_divisor_degree (k,l) h d = &0}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {c | curve_divisor_degree (k,l) h c = &0}`;
      `e:(B->bool)frag`; `n:num`] QUOTIENT_GROUP_POW_EQ_ID) THEN
    ASM_SIMP_TAC[CURVE_PIC0_NORMAL; CURVE_DIVISOR_DEGREE_ZERO; IN_ELIM_THM;
                 GROUP_POW_SUBGROUP_GENERATED; FREE_ABELIAN_GROUP_POW] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; CURVE_DIVISOR_DEGREE_CMUL;
                    INT_MUL_RZERO]) in
  let lift_values = prove
   (`!k l k' l' (h:A->B) (h':C->D) (lp:(B->bool)->(D->bool)) d.
          (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
          (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
                 lp P = lp Q ==> P = Q) /\
          d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
          ==> frag_extend (\v. frag_of (lp v)) d IN
              group_carrier(free_abelian_group {w | curve_place (k',l') h' w})
                  /\
              (!v. curve_place (k,l) h v
                   ==> dest_frag (frag_extend (\v. frag_of (lp v)) d) (lp v) =
                       dest_frag d v) /\
              (!w. (!v. curve_place (k,l) h v ==> ~(lp v = w))
                   ==> dest_frag (frag_extend (\v. frag_of (lp v)) d) w = &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FRAG_EXTEND_FRAG_OF_IN THEN
      EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w}` THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC DEST_FRAG_EXTEND_FRAG_OF_INJ THEN
      EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC DEST_FRAG_EXTEND_FRAG_OF_NOT_IMAGE
          THEN
      EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]]) in
  let lift_principal = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D)
      (lp:(B->bool)->(D->bool)) d.
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
          (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
                 ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
          (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
                 lp P = lp Q ==> P = Q) /\
          (!w. curve_place (k',l') h' w /\
               (!v. curve_place (k,l) h v ==> ~(lp v = w))
               ==> (!v. curve_place (k,l) h v
                        ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))) /\
          d IN curve_principal_divisors (k,l) h
          ==> frag_extend (\v. frag_of (lp v)) d IN
              curve_principal_divisors (k',l') h'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[curve_principal_divisors; IN_ELIM_THM])
        THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `lp:(B->bool)->(D->bool)`;
                   `d:(B->bool)frag`] lift_values) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_monomorphism(l,l') (j:B->D)` MP_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
        THEN
    STRIP_TAC THEN
    REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]
        THEN
    EXISTS_TAC `(j:B->D) x` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SMT_TAC[RING_0];
      X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `?v. curve_place (k,l) (h:A->B) v /\ lp v = (w:D->bool)`
          THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `v:B->bool` (CONJUNCTS_THEN ASSUME_TAC))
           THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                       `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
          CURVE_BASE_CHANGE_NEW_PLACE_ORD) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[]]]) in
  let lift_pic0_map = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D)
      (lp:(B->bool)->(D->bool)).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraically_closed_field k /\ algebraically_closed_field k' /\
          curve_over (k,l) h /\ curve_over (k',l') h' /\
          (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
          (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
                 ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
          (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
                 lp P = lp Q ==> P = Q) /\
          (!w. curve_place (k',l') h' w /\
               (!v. curve_place (k,l) h v ==> ~(lp v = w))
               ==> (!v. curve_place (k,l) h v
                        ==> ~({y | y IN ring_carrier l /\ j y IN w} = v)))
          ==> group_homomorphism (curve_pic0 (k,l) h,curve_pic0 (k',l') h')
               (\c. right_coset
                     (free_abelian_group {w | curve_place (k',l') h' w})
                     (curve_principal_divisors (k',l') h' INTER
                      {e | curve_divisor_degree (k',l') h' e = &0})
                     (frag_extend (\v. frag_of (lp v)) (@d. d IN c))) /\
              (!d. d IN group_carrier
                         (free_abelian_group {w | curve_place (k,l) h w}) /\
                   curve_divisor_degree (k,l) h d = &0
                   ==> (\c. right_coset
                             (free_abelian_group {w | curve_place (k',l') h'
                                 w})
                             (curve_principal_divisors (k',l') h' INTER
                              {e | curve_divisor_degree (k',l') h' e = &0})
                             (frag_extend (\v. frag_of (lp v)) (@d. d IN c)))
                       (right_coset
                         (free_abelian_group {w | curve_place (k,l) h w})
                         (curve_principal_divisors (k,l) h INTER
                          {e | curve_divisor_degree (k,l) h e = &0}) d) =
                       right_coset
                        (free_abelian_group {w | curve_place (k',l') h' w})
                        (curve_principal_divisors (k',l') h' INTER
                         {e | curve_divisor_degree (k',l') h' e = &0})
                        (frag_extend (\v. frag_of (lp v)) d))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC CURVE_PIC0_MAP THEN
    SUBGOAL_THEN
     `!v. curve_place (k,l) (h:A->B) v ==> curve_place_degree (k,l) h v = 1`
    ASSUME_TAC THENL
     [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `curve_over (k,l) (h:A->B)` THEN REWRITE_TAC[curve_over] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k',l') (h':C->D) w
          ==> curve_place_degree (k',l') h' w = 1`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `curve_over (k',l') (h':C->D)` THEN
      REWRITE_TAC[curve_over] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[field_extension];
      ASM_SMT_TAC[field_extension];
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  CONJUNCT2(SPEC_ALL FREE_ABELIAN_GROUP); FRAG_EXTEND_0;
                  FRAG_EXTEND_NEG; FRAG_EXTEND_ADD] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FRAG_EXTEND_FRAG_OF_IN THEN
      EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w}` THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `lp:(B->bool)->(D->bool)`;
                     `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_LIFT) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC lift_principal THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `l:B ring`; `h:A->B`; `i:A->C`; `j:B->D`] THEN
           ASM_REWRITE_TAC[]]) in
  let lift_onto_torsion = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D)
      (lp:(B->bool)->(D->bool)) n d'.
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraically_closed_field k /\ ring_char k = 0 /\
          algebraically_closed_field k' /\
          (?x. transcendental_over (k,l) h x /\
               finite_extension
                (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                I) /\
          (?x. transcendental_over (k',l') h' x /\
               finite_extension
                (subfield_generated l' (x INSERT IMAGE h' (ring_carrier
                    k')),l')
                I) /\
          curve_over (k,l) h /\ curve_over (k',l') h' /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          ~(n = 0) /\
          (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
          (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
                 lp P = lp Q ==> P = Q) /\
          (!v. curve_place (k,l) h v
               ==> {y | y IN ring_carrier l /\ j y IN lp v} = v) /\
          (!w. curve_place (k',l') h' w /\
               (!v. curve_place (k,l) h v ==> ~(lp v = w))
               ==> (!v. curve_place (k,l) h v
                        ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))) /\
          d' IN group_carrier(free_abelian_group {w | curve_place (k',l') h'
              w}) /\
          frag_cmul (&n) d' IN curve_principal_divisors (k',l') h'
          ==> ?d. d IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                  curve_divisor_degree (k,l) h d = &0 /\
                  frag_cmul (&n) d IN curve_principal_divisors (k,l) h /\
                  frag_sub d' (frag_extend (\v. frag_of (lp v)) d) IN
                  curve_principal_divisors (k',l') h'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o
      REWRITE_RULE[curve_principal_divisors; IN_ELIM_THM; DEST_FRAG_CMUL] o
      check (fun th -> concl th =
       `frag_cmul (&n) (d':(D->bool)frag) IN curve_principal_divisors (k',l')
           (h':C->D)`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `g':D`
        STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `n:num`;
                   `d':(D->bool)frag`] CURVE_BASE_CHANGE_TORSION_DESCENT_GEN)
                       THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` (X_CHOOSE_THEN `f0:D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "old") (LABEL_TAC "new")))))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `lp:(B->bool)->(D->bool)`;
                   `d:(B->bool)frag`] lift_values) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_has_principal_divisors (k,l) (h:A->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_HAS_PRINCIPAL_DIVISORS_TRANSCENDENTAL THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `frag_cmul (&n) d IN curve_principal_divisors (k,l) (h:A->B)`
    ASSUME_TAC THENL
     [REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM; DEST_FRAG_CMUL] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[FREE_ABELIAN_GROUP_POW; GROUP_POW];
        EXISTS_TAC `g:B` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                    `frag_cmul (&n) (d:(B->bool)frag)`]
        CURVE_PRINCIPAL_DIVISOR_DEGREE) THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_ENTIRE; INT_OF_NUM_EQ];
      REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[FREE_ABELIAN_GROUP_CLOSURE];
        EXISTS_TAC `f0:D` THEN ASM_REWRITE_TAC[DEST_FRAG_SUB] THEN
        X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
        ASM_CASES_TAC `?v. curve_place (k,l) (h:A->B) v /\ lp v = (w:D->bool)`
            THENL
         [FIRST_X_ASSUM(X_CHOOSE_THEN `v:B->bool` (CONJUNCTS_THEN ASSUME_TAC))
             THEN
          FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
          USE_THEN "old" (MP_TAC o SPECL
           [`v:B->bool`; `(lp:(B->bool)->(D->bool)) v`]) THEN
          ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
          SUBGOAL_THEN `!v. curve_place (k,l) (h:A->B) v ==> ~(lp v =
              (w:D->bool))`
          ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN
           `!v. curve_place (k,l) (h:A->B) v
                ==> ~({y | y IN ring_carrier l /\ (j:B->D) y IN w} = v)`
          ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
          USE_THEN "new" (MP_TAC o SPEC `w:D->bool`) THEN
          ASM_SIMP_TAC[] THEN INT_ARITH_TAC]]]) in
  let lift_class_inj = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D)
      (lp:(B->bool)->(D->bool)) d1 d2.
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraically_closed_field k /\ ring_char k = 0 /\
          algebraically_closed_field k' /\
          (?x. transcendental_over (k,l) h x /\
               finite_extension
                (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                I) /\
          (?x. transcendental_over (k',l') h' x /\
               finite_extension
                (subfield_generated l' (x INSERT IMAGE h' (ring_carrier
                    k')),l')
                I) /\
          curve_over (k,l) h /\ curve_over (k',l') h' /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
          (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
                 lp P = lp Q ==> P = Q) /\
          (!v. curve_place (k,l) h v
               ==> {y | y IN ring_carrier l /\ j y IN lp v} = v) /\
          (!w. curve_place (k',l') h' w /\
               (!v. curve_place (k,l) h v ==> ~(lp v = w))
               ==> (!v. curve_place (k,l) h v
                        ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))) /\
          d1 IN group_carrier
                 (free_abelian_group {w | curve_place (k,l) h w}) /\
          d2 IN group_carrier
                 (free_abelian_group {w | curve_place (k,l) h w}) /\
          curve_divisor_degree (k,l) h d1 = &0 /\
          curve_divisor_degree (k,l) h d2 = &0 /\
          right_coset (free_abelian_group {w | curve_place (k',l') h' w})
           (curve_principal_divisors (k',l') h' INTER
            {e | curve_divisor_degree (k',l') h' e = &0})
           (frag_extend (\v. frag_of (lp v)) d1) =
          right_coset (free_abelian_group {w | curve_place (k',l') h' w})
           (curve_principal_divisors (k',l') h' INTER
            {e | curve_divisor_degree (k',l') h' e = &0})
           (frag_extend (\v. frag_of (lp v)) d2)
          ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d1 =
              right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d2`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
                   `d1:(B->bool)frag`; `d2:(B->bool)frag`] GROUP_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_div; CONJUNCT2(SPEC_ALL FREE_ABELIAN_GROUP);
                FRAG_MODULE
                 `!x y:(B->bool)frag. frag_add x (frag_neg y) = frag_sub x y`]
    THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `lp:(B->bool)->(D->bool)`;
                   `frag_sub d1 d2:(B->bool)frag`] lift_values) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `lp:(B->bool)->(D->bool)`;
                   `d1:(B->bool)frag`] lift_values) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `lp:(B->bool)->(D->bool)`;
                   `d2:(B->bool)frag`] lift_values) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    UNDISCH_TAC
     `right_coset (free_abelian_group {w | curve_place (k',l') (h':C->D) w})
       (curve_principal_divisors (k',l') h' INTER
        {e | curve_divisor_degree (k',l') h' e = &0})
       (frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) d1) =
      right_coset (free_abelian_group {w | curve_place (k',l') h' w})
       (curve_principal_divisors (k',l') h' INTER
        {e | curve_divisor_degree (k',l') h' e = &0})
       (frag_extend (\v. frag_of (lp v)) d2)` THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; CURVE_PIC0_SUBGROUP] THEN
    REWRITE_TAC[group_div; CONJUNCT2(SPEC_ALL FREE_ABELIAN_GROUP);
                IN_INTER; IN_ELIM_THM; GSYM FRAG_EXTEND_SUB;
                CURVE_DIVISOR_DEGREE_SUB;
                FRAG_MODULE
                 `!x y:(B->bool)frag. frag_add x (frag_neg y) = frag_sub x y`;
                FRAG_MODULE
                 `!x y:(D->bool)frag. frag_add x (frag_neg y) = frag_sub x y`]
    THEN ASM_REWRITE_TAC[INT_SUB_REFL] THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_BASE_CHANGE_PRINCIPAL_DESCENT THEN
    MAP_EVERY EXISTS_TAC
     [`k':C ring`; `l':D ring`; `h':C->D`; `i:A->C`; `j:B->D`;
      `frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v))
                   (frag_sub d1 d2)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `?v0. curve_place (k,l) (h:A->B) v0 /\
                        (lp:(B->bool)->(D->bool)) v0 = w` STRIP_ASSUME_TAC
                            THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      SUBGOAL_THEN `v0:B->bool = v` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `!v. curve_place (k,l) (h:A->B) v
                       ==> ~({y | y IN ring_carrier l /\ (j:B->D) y IN w} = v)`
      THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `v:B->bool`
          THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]) in
  prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) n.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraically_closed_field k' /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I)
                  /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ~(n = 0)
        ==> {x | x IN group_carrier(curve_pic0 (k',l') h') /\
                 group_pow (curve_pic0 (k',l') h') x n =
                 group_id(curve_pic0 (k',l') h')} =_c
            {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id(curve_pic0 (k,l) h)}`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
           CURVE_BASE_CHANGE_CANONICAL_LIFT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `lp:(B->bool)->(D->bool)` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!v. curve_place (k,l) (h:A->B) v ==> curve_place_degree (k,l) h v = 1`
    ASSUME_TAC THENL
     [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `curve_over (k,l) (h:A->B)` THEN REWRITE_TAC[curve_over] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k',l') (h':C->D) w
          ==> curve_place_degree (k',l') h' w = 1`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `curve_over (k',l') (h':C->D)` THEN
      REWRITE_TAC[curve_over] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                   `lp:(B->bool)->(D->bool)`] lift_pic0_map) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC th THEN
      SPEC_TAC(rand(concl(CONJUNCT1 th)),
               `Fm:((B->bool)frag->bool)->((D->bool)frag->bool)`)) THEN
    GEN_TAC THEN DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT2 th) THEN
      MP_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]
                         (CONJUNCT1 th))) THEN
    STRIP_TAC THEN
    ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN REWRITE_TAC[eq_c; IN_ELIM_THM] THEN
    EXISTS_TAC `Fm:((B->bool)frag->bool)->((D->bool)frag->bool)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]);
      ALL_TAC] THEN
    X_GEN_TAC `y:(D->bool)frag->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `?d'. d' IN group_carrier
                    (free_abelian_group {w | curve_place (k',l') (h':C->D) w})
                        /\
             curve_divisor_degree (k',l') h' d' = &0 /\
             y = right_coset (free_abelian_group {w | curve_place (k',l') h'
                 w})
                  (curve_principal_divisors (k',l') h' INTER
                   {e | curve_divisor_degree (k',l') h' e = &0}) d'`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `(y:(D->bool)frag->bool) IN group_carrier(curve_pic0 (k',l')
             (h':C->D))`
        THEN ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `n:num`;
                     `d':(D->bool)frag`] pic0_torsion_coset_eq) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                     `lp:(B->bool)->(D->bool)`; `n:num`; `d':(D->bool)frag`]
             lift_onto_torsion) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
         (curve_principal_divisors (k,l) h INTER
          {e | curve_divisor_degree (k,l) h e = &0}) d` THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                     `d:(B->bool)frag`] pic0_torsion_coset_eq) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `lp:(B->bool)->(D->bool)`;
                     `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_LIFT) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `lp:(B->bool)->(D->bool)`;
                     `d:(B->bool)frag`] lift_values) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RIGHT_COSET_EQ; CURVE_PIC0_SUBGROUP]
          THEN
      REWRITE_TAC[group_div; CONJUNCT2(SPEC_ALL FREE_ABELIAN_GROUP);
                  IN_INTER; IN_ELIM_THM; CURVE_DIVISOR_DEGREE_SUB;
                  FRAG_MODULE
                   `!x y:(D->bool)frag. frag_add x (frag_neg y) = frag_sub x
                       y`]
      THEN ASM_REWRITE_TAC[INT_SUB_REFL];
      MAP_EVERY X_GEN_TAC [`x1:(B->bool)frag->bool`; `x2:(B->bool)frag->bool`]
      THEN STRIP_TAC THEN
      UNDISCH_TAC
       `(x1:(B->bool)frag->bool) IN group_carrier(curve_pic0 (k,l) (h:A->B))`
           THEN
      UNDISCH_TAC
       `(x2:(B->bool)frag->bool) IN group_carrier(curve_pic0 (k,l) (h:A->B))`
           THEN
      ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `d2:(B->bool)frag`
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag`
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)) THEN
      MATCH_MP_TAC lift_class_inj THEN
      MAP_EVERY EXISTS_TAC
       [`k':C ring`; `l':D ring`; `h':C->D`; `i:A->C`; `j:B->D`;
        `lp:(B->bool)->(D->bool)`] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d1:(B->bool)frag` th) THEN
                              MP_TAC(SPEC `d2:(B->bool)frag` th)) THEN
      ASM_REWRITE_TAC[] THEN SMT_TAC[]]);;
