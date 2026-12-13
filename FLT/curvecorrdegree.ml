(* ========================================================================= *)
(* Three theorems on correspondences of divisors, with no new constant. For  *)
(* field maps j1, j2 : l -> l' agreeing on k, the correspondence of a        *)
(* divisor d is the pushforward along j2 of its pullback along j1. The image *)
(* of n v is [l':l] n v when every place of l' over v along j1 restricts to  *)
(* v along j2, with inertia degree 1 along both maps; for automorphisms g of *)
(* l' and s, t of l with g o j1 = j2 o s and g o j2 = j1 o t on l, if q is   *)
(* in the support of the image of p, then IMAGE s p is in the support of the *)
(* image of IMAGE t q; and a correspondence (f0,f1) of l0 into l that        *)
(* factors as f0 = u o g0, f1 = u o g1 on l0 through a finite separable u :  *)
(* e -> l is [l:e] times the correspondence (g0,g1) of l0 into e.            *)
(*                                                                           *)
(* Route: CURVE_CORRESPONDENCE_SINGLE writes the image of n v as a frag sum  *)
(* over the fibre of v along j1; with both inertia degrees 1 every summand   *)
(* is n e_w times v, and the sum of the e_w is [l':l] by                     *)
(* CURVE_FUNDAMENTAL_IDENTITY (ITERATE_FRAG_CMUL_OF collects the sum). For   *)
(* the support, CURVE_CORRESPONDENCE_SINGLE_SUPPORT_EXISTS gives a place r   *)
(* of l' over p along j1 and over q along j2, and CURVE_PLACE_IMAGE_PAIR2,   *)
(* applied to (j1,j2,s) and to (j2,j1,t), puts IMAGE g r over IMAGE t q      *)
(* along j1 and over IMAGE s p along j2. For the factorization, pullbacks    *)
(* and pushforwards depend only on the maps on the carrier                   *)
(* (RAMIFICATION_INDEX_EQ_ON_CARRIER, curvebifibre.ml's                      *)
(* RESIDUE_DEGREE_EQ_ON_CARRIER, CURVE_DIVISOR_PULLBACK_CONG,                *)
(* CURVE_DIVISOR_PUSHFORWARD_CONG), so f0 and f1 become u o g0 and u o g1;   *)
(* CURVE_DIVISOR_PULLBACK_TRANS and CURVE_DIVISOR_PUSHFORWARD_TRANS split    *)
(* the maps, and CURVE_DIVISOR_PUSHFORWARD_PULLBACK with the fundamental     *)
(* identity for u gives the factor [l:e].                                    *)
(*                                                                           *)
(* Some hypotheses are kept where the proofs do not need them:               *)
(* algebraic_extension (l,l') j2, j2(h c) = j1(h c) and                      *)
(* curve_has_principal_divisors in the first theorem; both                   *)
(* curve_has_principal_divisors and g(j1(h c)) = j1(h c) in the second; in   *)
(* the third, field_extension and curve_over for e and l, finite_extension   *)
(* (l0,l) f0, algebraic_extension (l0,l) f1, the conditions on k other than  *)
(* g0(h0 c) = he c and g1(h0 c) = he c, and the membership of d in the       *)
(* divisor group.                                                            *)
(* ========================================================================= *)

needs "FLT/curvebifibre.ml";;

(* ------------------------------------------------------------------------- *)
(* The image of a single place                                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_CORRESPONDENCE_SINGLE_FINRANK = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) v n.
        field_extension (k,l) h /\ finite_extension (l,l') j1 /\
        separable_extension (l,l') j1 /\ algebraic_extension (l,l') j2 /\
        (!c. c IN ring_carrier k ==> j2(h c) = j1(h c)) /\
        curve_has_principal_divisors (k,l') (j1 o h) /\
        curve_place (k,l) h v /\
        (!w. curve_place (k,l') (j1 o h) w /\
             (!x. x IN ring_carrier l ==> (j1 x IN w <=> x IN v))
             ==> {x | x IN ring_carrier l /\ j2 x IN w} = v /\
                 residue_degree
                  (subring_generated l {x | x IN ring_carrier l /\ j2 x IN w},
                   subring_generated l' w)
                  j2
                  {y | y IN w /\
                         (y = ring_0 l' \/ ~(ring_inv l' y IN w))} = 1 /\
                 residue_degree (subring_generated l v,subring_generated l' w)
                  j1
                  {y | y IN w /\
                         (y = ring_0 l' \/ ~(ring_inv l' y IN w))} = 1)
        ==> curve_divisor_pushforward (l,l') j2
             (curve_divisor_pullback (k,l,l') h j1
               (frag_cmul n (frag_of v))) =
            frag_cmul (&(extension_degree (l,l') j1))
             (frag_cmul n (frag_of v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `j2:B->C`; `v:B->bool`; `n:int`]
    CURVE_CORRESPONDENCE_SINGLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `v:B->bool`] CURVE_FUNDAMENTAL_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[REAL_OF_NUM_ISUM] THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_cmul (a:int) (frag_cmul b (x:(B->bool)frag)) =
    frag_cmul (b * a) x`; GSYM ISUM_LMUL] THEN
  MATCH_MP_TAC ITERATE_FRAG_CMUL_OF THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
  ASM_REWRITE_TAC[INT_MUL_RID; MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Correspondences factoring through a finite separable map                  *)
(* ------------------------------------------------------------------------- *)

(* the pullback depends only on the map on the carrier of l                  *)
let CURVE_DIVISOR_PULLBACK_CONG = prove
 (`!k l l' (h:A->B) (j:B->C) j' d.
        field_extension (k,l) h /\ (!x. x IN ring_carrier l ==> j x = j' x)
        ==> curve_divisor_pullback (k,l,l') h j d =
            curve_divisor_pullback (k,l,l') h j' d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_divisor_pullback] THEN
  SUBGOAL_THEN
   `!w. {x | x IN ring_carrier l /\ (j:B->C) x IN w} =
        {x | x IN ring_carrier l /\ j' x IN w}`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                 `(j':B->C) o (h:A->B)`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[FIELD_EXTENSION_CARRIER];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])] THEN
  AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RAMIFICATION_INDEX_EQ_ON_CARRIER THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)) THEN
  REWRITE_TAC[]);;

(* the pushforward depends only on the map on the carrier of l               *)
let CURVE_DIVISOR_PUSHFORWARD_CONG = prove
 (`!l l' (j:B->C) j' d.
        (!x. x IN ring_carrier l ==> j x = j' x)
        ==> curve_divisor_pushforward (l,l') j d =
            curve_divisor_pushforward (l,l') j' d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_divisor_pushforward] THEN
  SUBGOAL_THEN
   `!w. {x | x IN ring_carrier l /\ (j:B->C) x IN w} =
        {x | x IN ring_carrier l /\ j' x IN w}`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RESIDUE_DEGREE_EQ_ON_CARRIER THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET)) THEN
  REWRITE_TAC[]);;

let CURVE_CORRESPONDENCE_FACTOR_FINRANK = prove
 (`!k l0 e l (h0:A->B) (he:A->C) (hl:A->D) (f0:B->D) (f1:B->D) (g0:B->C)
   (g1:B->C) (u:C->D) d.
        field_extension (k,l0) h0 /\ field_extension (k,e) he /\
        field_extension (k,l) hl /\
        curve_over (k,e) he /\ curve_over (k,l) hl /\
        finite_extension (l0,l) f0 /\ algebraic_extension (l0,l) f1 /\
        finite_extension (l0,e) g0 /\ algebraic_extension (l0,e) g1 /\
        finite_extension (e,l) u /\ separable_extension (e,l) u /\
        (!c. c IN ring_carrier k
             ==> f0(h0 c) = hl c /\ f1(h0 c) = hl c /\
                 g0(h0 c) = he c /\ g1(h0 c) = he c /\ u(he c) = hl c) /\
        (!x. x IN ring_carrier l0 ==> u(g0 x) = f0 x) /\
        (!x. x IN ring_carrier l0 ==> u(g1 x) = f1 x) /\
        d IN group_carrier(free_abelian_group {v | curve_place (k,l0) h0 v})
        ==> curve_divisor_pushforward (l0,l) f1
             (curve_divisor_pullback (k,l0,l) h0 f0 d) =
            frag_cmul (&(extension_degree (e,l) u))
             (curve_divisor_pushforward (l0,e) g1
               (curve_divisor_pullback (k,l0,e) h0 g0 d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (l0:B ring,e) (g0:B->C) /\
    field_extension (e:C ring,l) (u:C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,e) ((g0:B->C) o (h0:A->B))`
  ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:B ring`; `l:D ring`; `h0:A->B`; `f0:B->D`;
                 `(u:C->D) o (g0:B->C)`; `d:(B->bool)frag`]
    CURVE_DIVISOR_PULLBACK_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`l0:B ring`; `l:D ring`; `f1:B->D`; `(u:C->D) o (g1:B->C)`;
                 `curve_divisor_pullback (k,l0,l) (h0:A->B)
                   ((u:C->D) o (g0:B->C)) d`]
    CURVE_DIVISOR_PUSHFORWARD_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:B ring`; `e:C ring`; `l:D ring`; `h0:A->B`;
                 `g0:B->C`; `u:C->D`; `d:(B->bool)frag`]
    CURVE_DIVISOR_PULLBACK_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:B ring`; `e:C ring`; `l:D ring`; `h0:A->B`;
                 `g1:B->C`; `u:C->D`;
                 `curve_divisor_pullback (k,e,l) ((g0:B->C) o (h0:A->B))
                   (u:C->D) (curve_divisor_pullback (k,l0,e) h0 g0 d)`]
    CURVE_DIVISOR_PUSHFORWARD_TRANS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:D ring`;
                   `(u:C->D) o (g1:B->C) o (h0:A->B)`;
                   `(u:C->D) o (g0:B->C) o (h0:A->B)`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[o_THM]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `l:D ring`;
                   `(g0:B->C) o (h0:A->B)`; `u:C->D`;
                   `curve_divisor_pullback (k,l0,e) (h0:A->B) (g0:B->C) d`]
      CURVE_DIVISOR_PULLBACK) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `l:D ring`; `(g0:B->C) o (h0:A->B)`;
                 `u:C->D`;
                 `curve_divisor_pullback (k,l0,e) (h0:A->B) (g0:B->C) d`]
    CURVE_DIVISOR_PUSHFORWARD_PULLBACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `v:C->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC CURVE_FUNDAMENTAL_IDENTITY THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l0:B ring`; `e:C ring`; `h0:A->B`;
                     `g0:B->C`; `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR]);;
