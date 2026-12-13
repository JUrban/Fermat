(* ========================================================================= *)
(* Curves over a field.                                                      *)
(*                                                                           *)
(* curve_over (k,l) h: principal divisors, places of nonzero degree, and the *)
(* Kahler module of l over k free of rank 1. It implies the two properties   *)
(* the L(D) theorems use (CURVE_OVER_IMP), and with l finite over some k(x)  *)
(* every L(D) is finite dimensional in one step (CURVE_OVER_LSPACE_FINITE).  *)
(* For x transcendental and l separable over k(x) the Kahler module is free  *)
(* on dx (KAHLER_MODULE_RANK_ONE_TRANSCENDENTAL), so l is a curve over k     *)
(* when it is finite and separable over k(x) (CURVE_OVER_TRANSCENDENTAL),    *)
(* when k is perfect and l finite over k(x)                                  *)
(* (CURVE_OVER_TRANSCENDENTAL_PERFECT), and for k(x) itself                  *)
(* (CURVE_OVER_RATFUNC). With principal divisors and a place of degree 1 the *)
(* constants of l are k (CURVE_CONSTANTS_BASE: L(0) is the image of k), in   *)
(* particular over an algebraically closed k                                 *)
(* (CURVE_CONSTANTS_BASE_ALGCLOSED).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

needs "FLT/curveprincipal.ml";;
needs "FLT/curvelspace.ml";;
needs "FLT/curveseparating.ml";;

(* ------------------------------------------------------------------------- *)
(* The constant                                                              *)
(* ------------------------------------------------------------------------- *)

(* Principal divisors, finite residue fields (for every place, as            *)
(* curve_place_degree nonzero) and the Kahler module free of rank 1 over l   *)
(* (isomorphic to l as an l-module).                                         *)
let curve_over = new_definition
 `curve_over (k:A ring,l:B ring) (h:A->B) <=>
        curve_has_principal_divisors (k,l) h /\
        (!w. curve_place (k,l) h w ==> ~(curve_place_degree (k,l) h w = 0)) /\
        ?f. module_isomorphism l (kahler_module (k,l) h,ring_module l) f`;;

(* ------------------------------------------------------------------------- *)
(* The Kahler module of l over k                                             *)
(* ------------------------------------------------------------------------- *)

let TRIVIAL_EXTENSION_SQUARE_ZERO = prove
 (`!(l:B ring) d.
        d IN ring_carrier(trivial_extension_ring l (ring_module l)) /\
        FST d = ring_0 l
        ==> ring_mul (trivial_extension_ring l (ring_module l)) d d =
            ring_0 (trivial_extension_ring l (ring_module l))`,
  REWRITE_TAC[FORALL_PAIR_THM; TRIVIAL_EXTENSION_RING_MODULE; IN_CROSS;
              PAIR_EQ; FST; SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0]);;

let TRIVIAL_EXTENSION_UNIT_FIELD = prove
 (`!(l:B ring) z.
        field l /\
        z IN ring_carrier(trivial_extension_ring l (ring_module l)) /\
        ~(FST z = ring_0 l)
        ==> ring_unit (trivial_extension_ring l (ring_module l)) z`,
  REWRITE_TAC[FORALL_PAIR_THM; TRIVIAL_EXTENSION_RING_MODULE; IN_CROSS;
              FST] THEN
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_UNIT_TRIVIAL_EXTENSION o snd) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[FIELD_UNIT]);;

(* Newton data for a lift lf of m into l[e] over j and a separable w: the    *)
(* image of the minimal polynomial of w has a simple root over w.            *)
let TRIVIAL_EXTENSION_LIFT_NEWTON = prove
 (`!(m:A ring) (l:B ring) j lf w.
        field_extension (m,l) j /\ algebraic_over (m,l) j w /\
        separable_element (m,l) j w /\
        ring_homomorphism (m,trivial_extension_ring l (ring_module l)) lf /\
        (!a. a IN ring_carrier m ==> FST(lf a) = j a)
        ==> lf o minimal_polynomial (m,l) j w IN
            ring_carrier(poly_ring (trivial_extension_ring l (ring_module l))
                                   (:1)) /\
            !u. u IN ring_carrier(trivial_extension_ring l (ring_module l)) /\
                FST u = w
                ==> FST(poly_eval (trivial_extension_ring l (ring_module l))
                         (lf o minimal_polynomial (m,l) j w) u) =
                    ring_0 l /\
                    ring_unit (trivial_extension_ring l (ring_module l))
                     (poly_eval (trivial_extension_ring l (ring_module l))
                       (poly_deriv (trivial_extension_ring l (ring_module l))
                         (lf o minimal_polynomial (m,l) j w)) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`] TRIVIAL_EXTENSION_UNIT_FIELD) THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_module (l:B ring)`]
    RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST) THEN
  REWRITE_TAC[MODULE_RING_MODULE] THEN
  ABBREV_TAC `t = trivial_extension_ring (l:B ring) (ring_module l)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `m:A ring`; `l:B ring`; `w:B`]
    MINIMAL_POLYNOMIAL) THEN
  UNDISCH_TAC `separable_element (m,l) (j:A->B) w` THEN
  ASM_REWRITE_TAC[separable_element] THEN
  ABBREV_TAC `p = minimal_polynomial (m,l) (j:A->B) w` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `poly_eval l ((j:A->B) o (p:(1->num)->A)) w = ring_0 l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A ring`; `l:B ring`; `j:A->B`; `\v:1. (w:B)`;
                   `p:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
    ASM_REWRITE_TAC[poly_eval] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries m (p:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_POLY_RING_CARRIER; RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lf:A->B#B) o (p:(1->num)->A) IN ring_carrier(poly_ring t (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_POLY_RING_CARRIER; SUBSET_UNIV] THEN
    MATCH_MP_TAC RING_POLYNOMIAL_COMPOSE THEN EXISTS_TAC `m:A ring` THEN
    ASM_SMT_TAC[IN_POLY_RING_CARRIER];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(FST:B#B->B) o (lf:A->B#B) o (p:(1->num)->A) = (j:A->B) o p`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_SMT_TAC[ring_powerseries];
    ALL_TAC] THEN
  X_GEN_TAC `u:B#B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`t:(B#B) ring`; `l:B ring`; `u:B#B`; `FST:B#B->B`;
                 `(lf:A->B#B) o (p:(1->num)->A)`]
    POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[POLY_EVAL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries t ((lf:A->B#B) o (p:(1->num)->A))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_POLY_RING_CARRIER; RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deriv t ((lf:A->B#B) o (p:(1->num)->A)) IN
    ring_carrier(poly_ring t (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`t:(B#B) ring`; `l:B ring`; `u:B#B`; `FST:B#B->B`;
                 `poly_deriv t ((lf:A->B#B) o (p:(1->num)->A))`]
    POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`t:(B#B) ring`; `l:B ring`; `FST:B#B->B`;
                 `(lf:A->B#B) o (p:(1->num)->A)`]
    POLY_DERIV_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`m:A ring`; `l:B ring`; `j:A->B`; `p:(1->num)->A`]
    POLY_DERIV_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC POLY_SEPARABLE_ROOT_DERIV THEN ASM_REWRITE_TAC[]);;

(* A lift extends to the subring generated by a separable element, and the   *)
(* root over a separable element is unique.                                  *)
let TRIVIAL_EXTENSION_LIFT_SIMPLE = prove
 (`!(m:A ring) (l:B ring) j lf w.
        field_extension (m,l) j /\ algebraic_over (m,l) j w /\
        separable_element (m,l) j w /\
        ring_homomorphism (m,trivial_extension_ring l (ring_module l)) lf /\
        (!a. a IN ring_carrier m ==> FST(lf a) = j a)
        ==> ?lf'. ring_homomorphism
                   (subring_generated l (w INSERT IMAGE j (ring_carrier m)),
                    trivial_extension_ring l (ring_module l)) lf' /\
                  (!a. a IN ring_carrier m ==> lf'(j a) = lf a) /\
                  (!y. y IN ring_carrier
                         (subring_generated l
                            (w INSERT IMAGE j (ring_carrier m)))
                       ==> FST(lf' y) = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A ring`; `l:B ring`; `j:A->B`; `lf:A->B#B`; `w:B`]
    TRIVIAL_EXTENSION_LIFT_NEWTON) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_module (l:B ring)`]
    RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST) THEN
  REWRITE_TAC[MODULE_RING_MODULE] THEN
  MP_TAC(ISPEC `l:B ring` TRIVIAL_EXTENSION_SQUARE_ZERO) THEN
  ABBREV_TAC `t = trivial_extension_ring (l:B ring) (ring_module l)` THEN
  ABBREV_TAC `P = (lf:A->B#B) o minimal_polynomial (m,l) (j:A->B) w` THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "fst") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nd")) THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_over]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:B,ring_0(l:B ring)) IN ring_carrier t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_REWRITE_TAC[TRIVIAL_EXTENSION_RING_MODULE; IN_CROSS; RING_0];
    ALL_TAC] THEN
  REMOVE_THEN "nd" (MP_TAC o SPEC `(w:B,ring_0(l:B ring))`) THEN
  ASM_REWRITE_TAC[FST] THEN
  ABBREV_TAC `A0 = poly_eval t (P:(1->num)->B#B) (w,ring_0(l:B ring))` THEN
  ABBREV_TAC
   `A1 = poly_eval t (poly_deriv t (P:(1->num)->B#B))
                     (w,ring_0(l:B ring))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(A0:B#B) IN ring_carrier t /\ (A1:B#B) IN ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A0"; "A1"] THEN REWRITE_TAC[POLY_EVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv t A1 IN ring_carrier t /\
    ring_mul t A1 (ring_inv t A1) = ring_1 t:B#B`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:B#B. z IN ring_carrier t ==> FST z IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `d = ring_neg t (ring_mul t A0 (ring_inv t A1)):B#B` THEN
  SUBGOAL_THEN `(d:B#B) IN ring_carrier t` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `FST(d:B#B) = ring_0 l` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    USE_THEN "fst" (fun th ->
      ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_NEG th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_NEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul t d d = ring_0 t:B#B` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add t (w,ring_0(l:B ring)) d IN ring_carrier t /\
    FST(ring_add t (w,ring_0(l:B ring)) d) = (w:B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD] THEN
    USE_THEN "fst" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    ASM_SIMP_TAC[FST; RING_ADD_RZERO];
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_add t (w,ring_0(l:B ring)) d:B#B` THEN
  SUBGOAL_THEN `poly_eval t (P:(1->num)->B#B) u = ring_0 t` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t:(B#B) ring`; `P:(1->num)->B#B`;
                   `(w:B,ring_0(l:B ring))`; `d:B#B`]
      POLY_EVALUATE_TAYLOR) THEN
    ASM_REWRITE_TAC[GSYM poly_eval] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B#B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    MATCH_MP_TAC(INST [`ring_inv t A1:B#B`,`v:B#B`]
     (REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul t A1 v = ring_1 t /\ e = ring_neg t (ring_mul t A0 v)
      ==> ring_add t (ring_add t A0 (ring_mul t A1 e))
                     (ring_mul t (ring_0 t) g):B#B = ring_0 t`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A ring`; `l:B ring`; `t:(B#B) ring`; `j:A->B`;
                 `lf:A->B#B`; `w:B`; `u:B#B`]
    SIMPLE_ALGEBRAIC_EXTEND_HOMOMORPHISM_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lf':B->B#B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `lf':B->B#B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(FST:B#B->B) o (lf':B->B#B)`; `I:B->B`;
    `subring_generated l ((w:B) INSERT IMAGE (j:A->B) (ring_carrier m))`;
    `l:B ring`; `(w:B) INSERT IMAGE (j:A->B) (ring_carrier m)`]
    RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED) THEN
  SIMP_TAC[SUBRING_GENERATED_IDEMPOT; SUBSET_REFL; o_THM; I_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `t:(B#B) ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;

let TRIVIAL_EXTENSION_LIFT_ROOT_UNIQUE = prove
 (`!(m:A ring) (l:B ring) j lf w u1 u2.
        field_extension (m,l) j /\ algebraic_over (m,l) j w /\
        separable_element (m,l) j w /\
        ring_homomorphism (m,trivial_extension_ring l (ring_module l)) lf /\
        (!a. a IN ring_carrier m ==> FST(lf a) = j a) /\
        u1 IN ring_carrier(trivial_extension_ring l (ring_module l)) /\
        u2 IN ring_carrier(trivial_extension_ring l (ring_module l)) /\
        FST u1 = w /\ FST u2 = w /\
        poly_eval (trivial_extension_ring l (ring_module l))
          (lf o minimal_polynomial (m,l) j w) u1 =
        ring_0 (trivial_extension_ring l (ring_module l)) /\
        poly_eval (trivial_extension_ring l (ring_module l))
          (lf o minimal_polynomial (m,l) j w) u2 =
        ring_0 (trivial_extension_ring l (ring_module l))
        ==> u1 = u2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A ring`; `l:B ring`; `j:A->B`; `lf:A->B#B`; `w:B`]
    TRIVIAL_EXTENSION_LIFT_NEWTON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `u1:B#B`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_module (l:B ring)`]
    RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST) THEN
  REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN(LABEL_TAC "fst") THEN
  MP_TAC(ISPEC `l:B ring` TRIVIAL_EXTENSION_SQUARE_ZERO) THEN DISCH_TAC THEN
  ABBREV_TAC `t = trivial_extension_ring (l:B ring) (ring_module l)` THEN
  ABBREV_TAC `P = (lf:A->B#B) o minimal_polynomial (m,l) (j:A->B) w` THEN
  ABBREV_TAC `A1 = poly_eval t (poly_deriv t (P:(1->num)->B#B)) u1` THEN
  SUBGOAL_THEN `(A1:B#B) IN ring_carrier t` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[POLY_EVAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv t A1 IN ring_carrier t /\
    ring_mul t (ring_inv t A1) A1 = ring_1 t:B#B`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL_LINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub t u2 u1 IN ring_carrier t /\
    FST(ring_sub t u2 u1) = ring_0 (l:B ring) /\
    ring_add t u1 (ring_sub t u2 u1) = u2:B#B`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN
    USE_THEN "fst" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    MP_TAC(RING_RULE `ring_add t u1 (ring_sub t u2 u1) = (u2:B#B)`) THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_sub t u2 u1:B#B` THEN
  SUBGOAL_THEN `ring_mul t d d = ring_0 t:B#B` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`t:(B#B) ring`; `P:(1->num)->B#B`; `u1:B#B`; `d:B#B`]
      POLY_EVALUATE_TAYLOR) THEN
  ASM_REWRITE_TAC[GSYM poly_eval] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B#B` (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o SYM))) THEN
  MATCH_MP_TAC(INST [`ring_inv t A1:B#B`,`v:B#B`]
   (REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul t v A1 = ring_1 t /\
    ring_add t (ring_add t (ring_0 t) (ring_mul t A1 d))
               (ring_mul t (ring_0 t) g) = ring_0 t /\
    ring_add t u1 d = u2
    ==> u1 = (u2:B#B)`))) THEN
  ASM_REWRITE_TAC[]);;

(* A lift sends an algebraic element to a root of the lifted minimal         *)
(* polynomial.                                                               *)
let TRIVIAL_EXTENSION_LIFT_ROOT = prove
 (`!(m:A ring) (l:B ring) j s lf lf' y.
        field_extension (m,l) j /\ algebraic_over (m,l) j y /\
        ring_homomorphism (m,trivial_extension_ring l (ring_module l)) lf /\
        IMAGE j (ring_carrier m) SUBSET ring_carrier(subring_generated l s) /\
        y IN ring_carrier(subring_generated l s) /\
        ring_homomorphism
         (subring_generated l s,trivial_extension_ring l (ring_module l))
         lf' /\
        (!a. a IN ring_carrier m ==> lf'(j a) = lf a)
        ==> poly_eval (trivial_extension_ring l (ring_module l))
              (lf o minimal_polynomial (m,l) j y) (lf' y) =
            ring_0 (trivial_extension_ring l (ring_module l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `t = trivial_extension_ring (l:B ring) (ring_module l)` THEN
  MP_TAC(ISPECL [`j:A->B`; `m:A ring`; `l:B ring`; `y:B`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = minimal_polynomial (m,l) (j:A->B) y` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism (m,subring_generated l s) (j:A->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A ring`; `subring_generated l (s:B->bool)`; `(:1)`;
                 `j:A->B`; `\v:1. (y:B)`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ev = poly_extend (m,subring_generated l s) (j:A->B) (\v:1. y)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A ring`; `l:B ring`; `(:1)`; `j:A->B`; `\v:1. (y:B)`;
                 `ev:((1->num)->A)->B`; `p:(1->num)->A`]
    POLY_EXTEND_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]; ALL_TAC] THEN
    EXPAND_TAC "ev" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[POLY_EXTEND_CONST];
      ASM_SIMP_TAC[POLY_EXTEND_VAR]];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`m:A ring`; `t:(B#B) ring`; `(:1)`; `lf:A->B#B`;
                 `\v:1. (lf':B->B#B) y`;
                 `(lf':B->B#B) o (ev:((1->num)->A)->B)`; `p:(1->num)->A`]
    POLY_EXTEND_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subring_generated l (s:B->bool)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "ev" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[POLY_EXTEND_CONST];
      ASM_SIMP_TAC[POLY_EXTEND_VAR]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A ring`; `t:(B#B) ring`; `lf:A->B#B`;
                 `\v:1. (lf':B->B#B) y`; `p:(1->num)->A`]
    POLY_EXTEND_EVALUATE) THEN
  ASM_REWRITE_TAC[poly_eval; o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `ring_0 l = (ev:((1->num)->A)->B) p` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`subring_generated l (s:B->bool)`; `t:(B#B) ring`;
                 `lf':B->B#B`] RING_HOMOMORPHISM_0) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBRING_GENERATED)]);;

(* The lift of k(x) with x |-> x + e (via B1 k(x),                           *)
(* RATFUNC_SUBFIELD_ISOMORPHISM).                                            *)
let TRIVIAL_EXTENSION_LIFT_TRANSCENDENTAL = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ transcendental_over (k,l) h x
        ==> ?lf. ring_homomorphism
                     (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),
                      trivial_extension_ring l (ring_module l)) lf /\
                    (!a. a IN ring_carrier
                               (subfield_generated l
                                  (x INSERT IMAGE h (ring_carrier k)))
                         ==> FST(lf a) = a) /\
                    (!c. c IN ring_carrier k
                         ==> lf(h c) = (h c,ring_0 l)) /\
                    lf x = (x,ring_1 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM; ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((((1->num)->A)#((1->num)->A))->bool)->B`
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN
     `g':B->((((1->num)->A)#((1->num)->A))->bool)` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,trivial_extension_ring l (ring_module l))
                      (\c. (h:A->B) c,ring_0(l:B ring))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\c. (h:A->B) c,ring_0(l:B ring)) = (\y:B. y,ring_0(l:B ring)) o h`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_module (l:B ring)`]
      RING_HOMOMORPHISM_TRIVIAL_EXTENSION_INCLUSION) THEN
    REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_module (l:B ring)`]
    RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST) THEN
  REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_TAC THEN
  ABBREV_TAC `t = trivial_extension_ring (l:B ring) (ring_module l)` THEN
  MP_TAC(ISPECL [`k:A ring`; `t:(B#B) ring`; `(:1)`;
                 `\c. (h:A->B) c,ring_0(l:B ring)`;
                 `\v:1. (x:B),ring_1(l:B ring)`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
    ASM_REWRITE_TAC[TRIVIAL_EXTENSION_RING_MODULE; IN_CROSS; RING_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `ph = poly_extend (k,t) (\c. (h:A->B) c,ring_0(l:B ring))
                     (\v:1. (x:B),ring_1(l:B ring))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `((x:B),ring_1(l:B ring)) IN ring_carrier t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_REWRITE_TAC[TRIVIAL_EXTENSION_RING_MODULE; IN_CROSS; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k
         ==> (ph:((1->num)->A)->B#B) (poly_const k c) =
             ((h:A->B) c,ring_0(l:B ring))) /\
    (!i:1. ph (poly_var k i) = ((x:B),ring_1(l:B ring)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[POLY_EXTEND_CONST];
      ASM_SIMP_TAC[POLY_EXTEND_VAR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring k (:1))
        ==> FST((ph:((1->num)->A)->B#B) q) =
            poly_extend (k,l) (h:A->B) (\v:1. x) q`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(1->num)->A` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`; `\v:1. (x:B)`;
                   `(FST:B#B->B) o (ph:((1->num)->A)->B#B)`;
                   `q:(1->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    ASM_SIMP_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `t:(B#B) ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `t:(B#B) ring`;
                 `ph:((1->num)->A)->B#B`] FRACTION_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR] THEN
    X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(ph:((1->num)->A)->B#B) q`]
      TRIVIAL_EXTENSION_UNIT_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      UNDISCH_TAC `transcendental_over (k,l) (h:A->B) x` THEN
      REWRITE_TAC[transcendental_over; algebraic_over] THEN
      ASM_SMT_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN
      `ps:((((1->num)->A)#((1->num)->A))->bool)->B#B`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring k (:1))
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} q IN
            ring_carrier(fraction_ring(poly_ring (k:A ring) (:1)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[fraction_ring] THEN
    SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; RING_MULTSYS_REGULAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring k (:1),fraction_ring(poly_ring (k:A ring) (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y})`
  ASSUME_TAC THENL
   [REWRITE_TAC[fraction_ring] THEN
    SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; RING_MULTSYS_REGULAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (fraction_ring(poly_ring k (:1)),l)
      (g:((((1->num)->A)#((1->num)->A))->bool)->B)`
  ASSUME_TAC THENL
   [SUBST1_TAC(SYM(CONJUNCT1(ISPEC
      `g:((((1->num)->A)#((1->num)->A))->bool)->B` I_O_ID))) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring k (:1))
        ==> (g:((((1->num)->A)#((1->num)->A))->bool)->B)
              (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} q) =
            poly_extend (k,l) (h:A->B) (\v:1. x) q`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(1->num)->A` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`; `\v:1. (x:B)`;
      `(g:((((1->num)->A)#((1->num)->A))->bool)->B) o
       ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y}`;
      `q:(1->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    ASM_SIMP_TAC[o_THM; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i:1` THEN SUBGOAL_THEN `i = one` SUBST1_TAC THENL
       [MESON_TAC[one]; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1)))
        ==> FST((ps:((((1->num)->A)#((1->num)->A))->bool)->B#B) y) =
            (g:((((1->num)->A)#((1->num)->A))->bool)->B) y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (k:A ring) (:1)`;
      `{y | ring_regular (poly_ring (k:A ring) (:1)) y}`; `l:B ring`;
      `(FST:B#B->B) o (ps:((((1->num)->A)#((1->num)->A))->bool)->B#B)`;
      `g:((((1->num)->A)#((1->num)->A))->bool)->B`]
     RING_LOCALIZATION_HOMOMORPHISM_UNIQUE) THEN
    REWRITE_TAC[GSYM fraction_ring; o_THM; RING_MULTSYS_REGULAR] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `t:(B#B) ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `(ps:((((1->num)->A)#((1->num)->A))->bool)->B#B) o
    (g':B->((((1->num)->A)#((1->num)->A))->bool))` THEN
  REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g':B->((((1->num)->A)#((1->num)->A))->bool)) a IN
      ring_carrier(fraction_ring(poly_ring (k:A ring) (:1)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g':B->((((1->num)->A)#((1->num)->A))->bool)) ((h:A->B) c) =
      ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} (poly_const k c)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[POLY_CONST]; ASM_SIMP_TAC[POLY_CONST]];
    SUBGOAL_THEN
     `(g':B->((((1->num)->A)#((1->num)->A))->bool)) x =
      ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} (poly_var (k:A ring) one)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[POLY_VAR; IN_UNIV]; ASM_SIMP_TAC[POLY_VAR; IN_UNIV]]]);;

(* A map that agrees locally with ring homomorphisms is one.                 *)
let RING_HOMOMORPHISM_LOCAL = prove
 (`!r r' (f:A->B).
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> ?s g. ring_homomorphism (subring_generated r s,r') g /\
                         x IN ring_carrier(subring_generated r s) /\
                         y IN ring_carrier(subring_generated r s) /\
                         !z. z IN ring_carrier(subring_generated r s)
                             ==> f z = g z)
        ==> ring_homomorphism (r,r') f`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "loc") THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPECL [`x:A`; `x:A`]);
    USE_THEN "loc" (MP_TAC o SPECL [`ring_0 r:A`; `ring_0 r:A`]);
    USE_THEN "loc" (MP_TAC o SPECL [`ring_1 r:A`; `ring_1 r:A`]);
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPECL [`x:A`; `x:A`]);
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPECL [`x:A`; `y:A`]);
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPECL [`x:A`; `y:A`])] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0; RING_1]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` (X_CHOOSE_THEN `g:A->B`
    STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[RING_0_IN_SUBRING_GENERATED; RING_1_IN_SUBRING_GENERATED;
               RING_NEG_IN_SUBRING_GENERATED; RING_ADD_IN_SUBRING_GENERATED;
               RING_MUL_IN_SUBRING_GENERATED] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_SMUL_RIGHT = prove
 (`!r (M:B group#(A->B->B)) m.
        module r M /\ m IN group_carrier(FST M)
        ==> module_homomorphism r (ring_module r,M) (\c. SND M c m)`,
  (* Library/modules.ml *)
  ACCEPT_TAC MODULE_HOMOMORPHISM_RING_MODULE_SMUL);;

(* A k-derivation D of l with D x = 1, glued from the lifts.                 *)
let DERIVATION_EXISTS_TRANSCENDENTAL_SEPARABLE = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> ?D. derivation (k,l) h (ring_module l) D /\ D x = ring_1 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      TRIVIAL_EXTENSION_LIFT_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `K0 = subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  ABBREV_TAC `t = trivial_extension_ring (l:B ring) (ring_module l)` THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:B->B#B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `field_extension (K0:B ring,l) I` ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (K0:B ring) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier l
          ==> algebraic_over (K0,l) I y /\ separable_element (K0,l) I y`
  ASSUME_TAC THENL
   [UNDISCH_TAC `separable_extension (K0:B ring,l) I` THEN
    REWRITE_TAC[separable_extension; algebraic_extension] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `sg = \y:B. @u:B#B. u IN ring_carrier t /\ FST u = y /\
                       poly_eval t (s0 o minimal_polynomial (K0,l) I y) u =
                       ring_0 t` THEN
  SUBGOAL_THEN
   `!R lf. ring_homomorphism (subring_generated l R,t) lf /\
           IMAGE I (ring_carrier K0) SUBSET
           ring_carrier(subring_generated l R) /\
           (!a. a IN ring_carrier K0 ==> lf a = s0 a) /\
           (!w. w IN ring_carrier(subring_generated l R) ==> FST(lf w) = w)
           ==> !w. w IN ring_carrier(subring_generated l R)
                   ==> (sg:B->B#B) w = lf w`
  (LABEL_TAC "key") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K0:B ring`; `l:B ring`; `I:B->B`; `R:B->bool`;
                   `s0:B->B#B`; `lf:B->B#B`; `w:B`]
                       TRIVIAL_EXTENSION_LIFT_ROOT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[I_THM]; DISCH_TAC] THEN
    EXPAND_TAC "sg" THEN REWRITE_TAC[] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `u:B#B` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`K0:B ring`; `l:B ring`; `I:B->B`; `s0:B->B#B`;
                     `w:B`; `u:B#B`; `(lf:B->B#B) w`]
        TRIVIAL_EXTENSION_LIFT_ROOT_UNIQUE) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[I_THM] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z. y IN ring_carrier l /\ z IN ring_carrier l
          ==> ?R lf. ring_homomorphism (subring_generated l R,t) lf /\
                     y IN ring_carrier(subring_generated l R) /\
                     z IN ring_carrier(subring_generated l R) /\
                     IMAGE I (ring_carrier K0) SUBSET
                     ring_carrier(subring_generated l R) /\
                     (!a. a IN ring_carrier K0 ==> lf a = (s0:B->B#B) a) /\
                     (!w. w IN ring_carrier(subring_generated l R)
                          ==> FST(lf w) = w)`
  (LABEL_TAC "pair") THENL
   [MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`K0:B ring`; `l:B ring`; `I:B->B`; `s0:B->B#B`; `y:B`]
      TRIVIAL_EXTENSION_LIFT_SIMPLE) THEN
    ASM_SIMP_TAC[I_THM] THEN
    ABBREV_TAC
     `R1 = subring_generated l ((y:B) INSERT IMAGE I (ring_carrier K0))` THEN
    DISCH_THEN(X_CHOOSE_THEN `lf1:B->B#B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(y:B) IN ring_carrier R1 /\
      IMAGE I (ring_carrier K0) SUBSET ring_carrier (R1:B ring) /\
      ring_carrier R1 SUBSET ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "R1" THEN
      REWRITE_TAC[IMAGE_I; RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_INSERT];
        REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_INSERT] THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `field (R1:B ring)` ASSUME_TAC THENL
     [EXPAND_TAC "R1" THEN MATCH_MP_TAC FIELD_SIMPLE_ALGEBRAIC_EXTENSION THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (R1:B ring,l) I` ASSUME_TAC THENL
     [EXPAND_TAC "R1" THEN
      MATCH_MP_TAC FIELD_EXTENSION_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (K0:B ring,R1) I` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `K0:B ring`; `R1:B ring`; `l:B ring`]
        FIELD_EXTENSION_INTO_INTERMEDIATE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `separable_element (R1,l:B ring) I z /\ algebraic_over (R1,l) I z`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `K0:B ring`; `R1:B ring`;
                       `l:B ring`; `z:B`] SEPARABLE_ELEMENT_INTERMEDIATE) THEN
        ASM_SIMP_TAC[I_O_ID];
        DISCH_TAC THEN MATCH_MP_TAC SEPARABLE_ELEMENT_IMP_ALGEBRAIC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R1:B ring`; `l:B ring`; `I:B->B`; `lf1:B->B#B`; `z:B`]
      TRIVIAL_EXTENSION_LIFT_SIMPLE) THEN
    ASM_SIMP_TAC[I_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `lf2:B->B#B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`(z:B) INSERT IMAGE I (ring_carrier (R1:B ring))`; `lf2:B->B#B`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_carrier (R1:B ring) SUBSET
      ring_carrier(subring_generated l (z INSERT IMAGE I (ring_carrier R1)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[IMAGE_I; SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      ASM SET_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[IMAGE_I]) THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z. y IN ring_carrier l /\ z IN ring_carrier l
          ==> ?R lf. ring_homomorphism (subring_generated l R,t) lf /\
                     y IN ring_carrier(subring_generated l R) /\
                     z IN ring_carrier(subring_generated l R) /\
                     (!w. w IN ring_carrier(subring_generated l R)
                          ==> (sg:B->B#B) w = lf w) /\
                     (!a. a IN ring_carrier K0 ==> lf a = (s0:B->B#B) a) /\
                     (!w. w IN ring_carrier(subring_generated l R)
                          ==> FST(lf w) = w)`
  (LABEL_TAC "cl") THENL
   [MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
    REMOVE_THEN "pair" (MP_TAC o SPECL [`y:B`; `z:B`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:B->bool` (X_CHOOSE_THEN `lf:B->B#B`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`R:B->bool`; `lf:B->B#B`] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "key" (MP_TAC o SPECL [`R:B->bool`; `lf:B->B#B`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,t) (sg:B->B#B)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_LOCAL THEN
    USE_THEN "cl" (fun th -> SMT_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:B. y IN ring_carrier l ==> FST((sg:B->B#B) y) = y) /\
    (!a:B. a IN ring_carrier K0 ==> (sg:B->B#B) a = s0 a)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "cl" (MP_TAC o SPECL [`y:B`; `y:B`]) THEN
    (ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `R:B->bool` (X_CHOOSE_THEN `lf:B->B#B`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier K0 /\
    !c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier K0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE] THEN
    ASM_SMT_TAC[transcendental_over; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `SND o (sg:B->B#B)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_DERIVATION THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[o_THM]]);;

(* l separable over k(x), not necessarily finite                             *)
let KAHLER_MODULE_RANK_ONE_TRANSCENDENTAL = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> ?f. module_isomorphism l (kahler_module (k,l) h,ring_module l) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    DERIVATION_EXISTS_TRANSCENDENTAL_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (k,subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `K0 = subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism (K0,l:B ring) I` ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(kahler_module (k,l) (h:A->B))) =
    module_span l (kahler_module (k,l) h)
     {kahler_d (k,l) h y | y | y IN ring_carrier K0}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K0:B ring`; `l:B ring`; `I:B->B`]
      TRIVIAL_KAHLER_MODULE_SEPARABLE_EXTENSION) THEN
    ASM_REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `K0:B ring`; `l:B ring`; `h:A->B`; `I:B->B`]
      KAHLER_MODULE_FIRST_FUNDAMENTAL) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM; MODULE_EPIMORPHISM_GEN] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT2) (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[group_kernel] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_module (l:B ring)`;
                 `D:B->B`] KAHLER_LIFT) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  ABBREV_TAC `f = kahler_lift (k,l) (h:A->B) (ring_module l) D` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] DERIVATION_KAHLER_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `kahler_d (k,l) (h:A->B) x IN group_carrier(FST(kahler_module (k,l) h))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP DERIVATION_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `kahler_module (k,l) (h:A->B)`;
                 `kahler_d (k,l) (h:A->B) x`]
    MODULE_HOMOMORPHISM_SMUL_RIGHT) THEN
  ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                 `SND(kahler_module (k,l) (h:A->B))`] MODULE_1_SMUL) THEN
  MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                 `SND(kahler_module (k,l) (h:A->B))`] MODULE_0_SMUL) THEN
  REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier K0
        ==> SND(kahler_module (k,l) (h:A->B)) (D y) (kahler_d (k,l) h x) =
            kahler_d (k,l) h y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `kahler_module (k,l) (h:A->B)`;
      `kahler_d (k,l) (h:A->B)`;
      `(\c:B. SND(kahler_module (k,l) (h:A->B)) c (kahler_d (k,l) h x)) o
       (D:B->B)`]
      SUBFIELD_OF_DERIVATION_EQUALITIES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MODULE_KAHLER_MODULE] THEN
      MATCH_MP_TAC DERIVATION_COMPOSE THEN
      EXISTS_TAC `ring_module (l:B ring)` THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`;
      `{y | y IN ring_carrier l /\
            kahler_d (k,l) (h:A->B) y =
            ((\c:B. SND(kahler_module (k,l) (h:A->B)) c
                         (kahler_d (k,l) h x)) o (D:B->B)) y}`;
      `(x:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
      SUBFIELD_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  o_THM] THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `ring_module (l:B ring)`; `D:B->B`]
        DERIVATION_ALGEBRA_MAP) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `kahler_module (k,l) (h:A->B)`;
                     `kahler_d (k,l) (h:A->B)`] DERIVATION_ALGEBRA_MAP) THEN
      ASM_SIMP_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; o_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (K0:B ring) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `f:((B->B)->bool)->B` THEN
  MP_TAC(ISPECL
   [`l:B ring`; `kahler_module (k,l) (h:A->B)`; `ring_module (l:B ring)`;
    `f:((B->B)->bool)->B`;
    `\c:B. SND(kahler_module (k,l) (h:A->B)) c (kahler_d (k,l) h x)`]
    MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
      `SND(kahler_module (k,l) (h:A->B))`;
      `FST(kahler_module (k,l) (h:A->B))`;
      `SND(kahler_module (k,l) (h:A->B))`;
      `(\c:B. SND(kahler_module (k,l) (h:A->B)) c (kahler_d (k,l) h x)) o
       (f:((B->B)->bool)->B)`;
      `\z:(B->B)->bool. z`;
      `{kahler_d (k,l) (h:A->B) y | y | y IN ring_carrier K0}`]
      MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
    REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE; MODULE_HOMOMORPHISM_ID; o_THM] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `ring_module (l:B ring)` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
        X_GEN_TAC `y:B` THEN REPEAT DISCH_TAC THEN
        SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
         [ASM SET_TAC[]; ASM_SIMP_TAC[]]];
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
     [MODULE_HOMOMORPHISM_GEN] o
     check (fun th -> rand(concl th) = `f:((B->B)->bool)->B`)) THEN
    DISCH_THEN(MP_TAC o SPECL [`c:B`; `kahler_d (k,l) (h:A->B) x`]) THEN
    ASM_SIMP_TAC[RING_MODULE_FST_SND; RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Curves over k                                                             *)
(* ------------------------------------------------------------------------- *)

(* The bridge to the hypotheses of the L(D) theorems                         *)
let CURVE_OVER_IMP = prove
 (`!k l (h:A->B).
        curve_over (k,l) h
        ==> curve_has_principal_divisors (k,l) h /\
            (!w. curve_place (k,l) h w
                 ==> ~(curve_place_degree (k,l) h w = 0))`,
  SIMP_TAC[curve_over]);;

(* Every L(D) is finite dimensional for a curve finite over some k(x)        *)
let CURVE_OVER_LSPACE_FINITE = prove
 (`!k l (h:A->B) x d.
        field_extension (k,l) h /\ curve_over (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_LSPACE_FINITE THEN
  ASM_SIMP_TAC[CURVE_OVER_IMP] THEN MATCH_MP_TAC CURVE_LSPACE_ZERO_FINITE THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]);;

let CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD = prove
 (`!k l (h:A->B) x w.
        field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w
        ==> ~(curve_place_degree (k,l) h w = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord (l:B ring) w (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[INT_POS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_PLACE_UNIT_ORD) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `t:B`] CURVE_PLACE_DEGREE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let CURVE_OVER_TRANSCENDENTAL = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> curve_over (k,l) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  REWRITE_TAC[curve_over] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      CURVE_HAS_PRINCIPAL_DIVISORS_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`]
      CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      KAHLER_MODULE_RANK_ONE_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[]]);;

let CURVE_OVER_TRANSCENDENTAL_PERFECT = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ perfect_field k /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> curve_over (k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    FUNCTION_FIELD_SEPARATING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    CURVE_OVER_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_OVER_RATFUNC = prove
 (`!k:A ring.
        field k
        ==> curve_over (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)`,
  let lemma = MESON[MODULE_ISOMORPHISM_COMPOSE]
   `!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        (?f. module_isomorphism r (M,N) f) /\
        (?g. module_isomorphism r (N,P) g)
        ==> ?f. module_isomorphism r (M,P) f` in
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_over] THEN
  ASM_SIMP_TAC[RATFUNC_HAS_PRINCIPAL_DIVISORS;
               RATFUNC_PLACE_DEGREE_NONZERO] THEN
  MATCH_MP_TAC(ISPECL
   [`fraction_ring(poly_ring (k:A ring) (:1))`;
    `kahler_module (k,fraction_ring(poly_ring (k:A ring) (:1)))
      (ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k)`;
    `free_module (fraction_ring(poly_ring (k:A ring) (:1))) (:1)`;
    `ring_module (fraction_ring(poly_ring (k:A ring) (:1)))`] lemma) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(:1)`]
      KAHLER_MODULE_RATIONAL_FUNCTION_FIELD) THEN
    MESON_TAC[];
    MP_TAC(ISPECL
     [`fraction_ring(poly_ring (k:A ring) (:1))`; `one`;
      `\i:1. ring_module(fraction_ring(poly_ring (k:A ring) (:1)))`]
      ISOMORPHIC_SUM_MODULE_SING) THEN
    REWRITE_TAC[free_module; UNIV_1] THEN
    REWRITE_TAC[sum_module; ring_module; isomorphic_module]]);;

let FUNCTION_FIELD_FINITELY_GENERATED = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> finitely_generated_extension (k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `I:B->B`; `k:A ring`;
    `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `l:B ring`] FINITELY_GENERATED_EXTENSION_TRANS) THEN
  ASM_SIMP_TAC[I_O_ID; FINITE_IMP_FINITELY_GENERATED_EXTENSION] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[finitely_generated_extension] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    EXISTS_TAC `{x:B}` THEN REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      ONCE_REWRITE_TAC[SET_RULE `(s:B->bool) UNION {x} = x INSERT s`] THEN
      REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT]]]);;

(* ------------------------------------------------------------------------- *)
(* Constants                                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_CONSTANTS_BASE = prove
 (`!k l (h:A->B) v.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        curve_place (k,l) h v /\ curve_place_degree (k,l) h v = 1
        ==> curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `curve_lspace (k,l) (h:A->B) (frag_sub frag_0 (frag_of v)) = {ring_0 l}`
  MP_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_EQ_0 THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_0;
                    CURVE_DIVISOR_DEGREE_OF] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[FRAG_MODULE `frag_sub frag_0 (x:A frag) = frag_neg x`] THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_NEG;
                FRAG_SUPPORT_OF; SING_SUBSET] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CURVE_LSPACE_SUB_OF]] THEN
  REWRITE_TAC[DEST_FRAG_0; INT_ADD_RID] THEN DISCH_THEN(LABEL_TAC "zero") THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:B` THEN
  REWRITE_TAC[IN_IMAGE; curve_lspace; IN_ELIM_THM; DEST_FRAG_0;
              INT_ADD_RID] THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:A`]
      FIELD_EXTENSION_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:A`]
      CURVE_ORD_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_LE_REFL]] THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  ASM_CASES_TAC `y:B = ring_0 l` THENL
   [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `ring_0 k:A` THEN
    ASM_REWRITE_TAC[RING_0] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  ABBREV_TAC `a = curve_eval (k,l) (h:A->B) v y` THEN
  EXISTS_TAC `a:A` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:A`]
      FIELD_EXTENSION_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. curve_place (k,l) (h:A->B) w ==> y IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `y = (h:A->B) a` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `y:B`;
                 `a:A`] CURVE_EVAL_EQ_CONST) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "zero" (MP_TAC o SPEC `ring_sub l y ((h:A->B) a)` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING; curve_lspace; DEST_FRAG_0;
              INT_ADD_RID] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUB] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l y ((h:A->B) a)`] CURVE_PLACE_ORD_NONNEG) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]);;
