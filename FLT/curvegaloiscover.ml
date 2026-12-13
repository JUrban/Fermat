(* ========================================================================= *)
(* Galois covers of curves. The stabilizer of a place in the Galois group of *)
(* a finite Galois extension has order e f, and in a tower the stabilizers   *)
(* differ by e f of the middle place; the sum over the Galois group of the   *)
(* translates of a divisor is the pullback of its pushforward; for a Galois  *)
(* cover of the x-line the places of l over x = j0 are the restrictions of   *)
(* one place W0 along the embeddings, with their orders counted by the       *)
(* embeddings; over an algebraically closed field an automorphism fixing     *)
(* every place is the identity.                                              *)
(*                                                                           *)
(* Stabilizers (CURVE_GALOIS_STABILIZER_CARD): the Galois group acts         *)
(* transitively on the fibre (CURVE_PLACE_GALOIS_TRANSITIVE), e and f are    *)
(* constant on it, and the fundamental identity n = e f g with               *)
(* orbit-stabilizer gives |Stab| = e f; the tower case follows by            *)
(* multiplicativity of e and f. The Galois sum compares values: the          *)
(* translates move values along IMAGE s, each place of the fibre is hit      *)
(* |Stab| = e f times (ISUM_GROUP_ORBIT).                                    *)
(*                                                                           *)
(* The cover (CURVE_GALOIS_COVER_PLACES, k algebraically closed, m finite    *)
(* Galois over k(t), embeddings g : l -> m with g x = t): k(t) has one zero  *)
(* of t - j0, of order 1 (CURVE_SUBFIELD_ZERO_UNIQUE), so ord_W0(t - j0) = e *)
(* = |Stab(W0)|; any two embeddings differ by an element of Gal(m/k(t))      *)
(* (GALOIS_GROUP_EXTEND_HOMOMORPHISM), corrected by Gal(m/g(l)) through      *)
(* Galois transitivity over g(l); orbit-stabilizer for Stab(W0) acting on    *)
(* the embeddings counts those with a given restriction                      *)
(* (CURVE_GALOIS_EMBEDDING_COUNT).                                           *)
(*                                                                           *)
(* Automorphisms (CURVE_AUTOMORPHISM_FIXING_PLACES): if s fixes every place, *)
(* s f and f have the same orders, so s f = c_f f with c_f constant          *)
(* (CURVE_ORD_EQ_CONST_MUL), and s(f + 1) = s f + 1 forces c_f = 1 for f not *)
(* constant. Semilinear automorphisms acting alike on places are equal       *)
(* (CURVE_SEMILINEAR_EQ_OF_PLACES_GEN, no base-automorphism hypothesis).     *)
(*                                                                           *)
(* The Galois group is galois_group (l,m) j (elements permute the carrier,   *)
(* so the identity is s = I); an automorphism s acts on places by IMAGE s    *)
(* and on divisors by frag_extend (frag_of o IMAGE s); an embedding is a     *)
(* ring homomorphism g with g(h c) = hm c on k, and a count of embeddings    *)
(* counts the extensional ones (ring_homomorphism_extensions); k(t) is       *)
(* subfield_generated m (t INSERT IMAGE hm (ring_carrier k)) with I; the     *)
(* restriction along g is {y | y IN ring_carrier l /\ g y IN w}; e and f are *)
(* ANT's ramification_index and residue_degree. Some hypotheses are kept     *)
(* where the proofs do not need them.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 30 theorems of this file are kept.  *)

needs "FLT/curvepushpull.ml";;
needs "FLT/curvezeros.ml";;

(* ------------------------------------------------------------------------- *)
(* Orbits, stabilizers and sums over a Galois group                          *)
(* ------------------------------------------------------------------------- *)

(* the coefficients of a frag moved along a bijection f with inverse g       *)
let DEST_FRAG_EXTEND_BIJECTIVE = prove
 (`!(f:A->A) g (d:A frag) x.
        (!y. g(f y) = y) /\ (!y. f(g y) = y)
        ==> dest_frag (frag_extend (frag_of o f) d) x = dest_frag d (g x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`x:A`; `d:A frag`] THEN
  MATCH_MP_TAC(MESON[SUBSET_UNIV]
   `(!c:A frag. frag_support c SUBSET (:A) ==> P c) ==> (!c. P c)`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM;
              DEST_FRAG_0; DEST_FRAG_SUB; DEST_FRAG_OF; IN_UNIV] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `a:A` THEN X_GEN_TAC `x:A` THEN
  SUBGOAL_THEN `x = (f:A->A) a <=> (g:A->A) x = a` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[]]);;

(* a sum over a finite group of a function of the translates of x            *)
let ISUM_GROUP_ORBIT = prove
 (`!G s (a:A->X->X) x (q:X->int).
        FINITE(group_carrier G) /\ group_action G s a /\ x IN s
        ==> isum (group_carrier G) (\g. q(a g x)) =
            &(CARD(group_stabilizer G a x)) * isum (group_orbit G s a x) q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\g:A. (a:A->X->X) g x`; `\g:A. (q:X->int)((a:A->X->X) g x)`;
                 `group_carrier G:A->bool`] ISUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_ORBIT; SIMPLE_IMAGE] THEN
  REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `isum {y | y IN group_carrier G /\ (a:A->X->X) y x = a g x}
         (\y. (q:X->int)(a g x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_CONST; FINITE_RESTRICT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `a:A->X->X`; `g:A`; `x:X`]
    GROUP_ACTION_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_SIMP_TAC[FINITE_GROUP_STABILIZER] THEN
  MP_TAC(ISPECL [`G:A group`; `a:A->X->X`; `x:X`]
    GROUP_STABILIZER_SUBSET_CARRIER) THEN
  REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[GROUP_MUL_LCANCEL]);;

(* a sum over a group is invariant under inversion                           *)
let ISUM_GROUP_INV = prove
 (`!G (f:A->int).
        isum (group_carrier G) (\g. f(group_inv G g)) =
        isum (group_carrier G) f`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`group_inv G:A->A`; `f:A->int`; `group_carrier G:A->bool`]
    ISUM_IMAGE) THEN
  ANTS_TAC THENL [MESON_TAC[GROUP_INV_INV]; ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
  MESON_TAC[GROUP_INV; GROUP_INV_INV]);;

(* the Galois group of m/l permutes the places of m                          *)
let CURVE_GALOIS_PLACE_IMAGE_EQ = prove
 (`!k l m (h:A->B) (j:B->C) s w.
        field_extension (k,l) h /\ ring_homomorphism (l,m) j /\
        s IN group_carrier(galois_group (l,m) j)
        ==> (curve_place (k,m) (j o h) (IMAGE s w) <=>
             curve_place (k,m) (j o h) w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t w. t IN group_carrier(galois_group (l,m) (j:B->C)) /\
          curve_place (k,m) (j o (h:A->B)) w
          ==> curve_place (k,m) (j o h) (IMAGE t w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(j:B->C) o (h:A->B)`; `t:C->C`;
                   `I:A->A`; `w:C->bool`] CURVE_PLACE_IMAGE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM; o_THM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  EQ_TAC THENL [DISCH_TAC; ASM_MESON_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  SUBGOAL_THEN `w = IMAGE (inverse s) (IMAGE (s:C->C) w)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM IMAGE_o; o_DEF; IMAGE_ID]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GALOIS_GROUP_INVERSE]);;

(* the orbit of a place c of m under the Galois group of m/l is the fibre    *)
(* over the place v of l below c                                             *)
let CURVE_GALOIS_ORBIT_FIBRE = prove
 (`!k l m (h:A->B) (j:B->C) v c.
        field_extension (k,l) h /\ finite_extension (l,m) j /\
        galois_extension (l,m) j /\ curve_place (k,m) (j o h) c /\
        (!x. x IN ring_carrier l ==> (j x IN c <=> x IN v))
        ==> IMAGE (\s. IMAGE s c) (group_carrier(galois_group (l,m) j)) =
            {w | curve_place (k,m) (j o h) w /\
                 !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,m:C ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:C->bool) SUBSET ring_carrier m` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `w:C->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `s:C->C`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_automorphism m (s:C->C)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier l ==> (s:C->C)((j:B->C) x) = j x`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_FIXES]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(j:B->C) o (h:A->B)`;
                     `s:C->C`; `I:A->A`; `c:C->bool`] CURVE_PLACE_IMAGE) THEN
      ASM_SIMP_TAC[RING_AUTOMORPHISM_I; I_THM; o_THM];
      MP_TAC(ISPECL [`l:B ring`; `m:C ring`; `j:B->C`; `s:C->C`;
                     `c:C->bool`] CURVE_PLACE_RESTRICT_GALOIS) THEN
      ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                   `c:C->bool`; `w:C->bool`]
      CURVE_PLACE_GALOIS_TRANSITIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      MESON_TAC[]]]);;

(* the pushforward of a divisor at v is a sum over the places over v         *)
let CURVE_DIVISOR_PUSHFORWARD_FIBRE = prove
 (`!k l l' (h:A->B) (j:B->C) d v.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k,l') (j o h) w})
        ==> dest_frag (curve_divisor_pushforward (l,l') j d) v =
            isum {w | curve_place (k,l') (j o h) w /\
                      !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}
                 (\w. dest_frag d w *
                      &(residue_degree
                         (subring_generated l v,subring_generated l' w) j
                         {y | y IN w /\
                              (y = ring_0 l' \/ ~(ring_inv l' y IN w))}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_APPLY] THEN
  SUBGOAL_THEN `(v:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_support d SUBSET {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w}`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `d IN group_carrier
       (free_abelian_group {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w})`
    THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `fib = {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
               !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}` THEN
  TRANS_TAC EQ_TRANS
   `isum (frag_support d)
     (\w. if w IN fib
          then dest_frag d w *
               &(residue_degree
                  (subring_generated l v,subring_generated l' w) (j:B->C)
                  {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
          else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN `curve_place (k,l') ((j:B->C) o (h:A->B)) w` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `{x | x IN ring_carrier l /\ (j:B->C) x IN w} = v` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(w:C->bool) IN fib` (fun th -> REWRITE_TAC[th]) THEN
      EXPAND_TAC "fib" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (fun th -> is_eq(concl th) && rand(concl th) = `v:B->bool`)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      SUBGOAL_THEN `~((w:C->bool) IN fib)` (fun th -> REWRITE_TAC[th]) THEN
      EXPAND_TAC "fib" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC `~({x | x IN ring_carrier l /\ (j:B->C) x IN w} = v)` THEN
      REWRITE_TAC[] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET]];
    REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ISUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; frag_support] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    MESON_TAC[INT_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Stabilizers in Galois covers; the Galois sum of a divisor                 *)
(* ------------------------------------------------------------------------- *)

(* The stabilizer of a place c of m in the Galois group of a finite          *)
(* Galois extension m/l has order e f (internal; d1, d6 and d8 use it)       *)
let CURVE_GALOIS_STABILIZER_CARD = prove
 (`!k l m (h:A->B) (j:B->C) c.
        field_extension (k,l) h /\ finite_extension (l,m) j /\
        galois_extension (l,m) j /\ curve_place (k,m) (j o h) c
        ==> CARD {s | s IN group_carrier
                        (galois_group (l,m) j) /\
                 IMAGE s c = c} =
            ramification_index
             (subring_generated l
               {y | y IN ring_carrier l /\ j y IN c},
              subring_generated m c) j
             {y | y IN c /\
                  (y = ring_0 m \/ ~(ring_inv m y IN c))} *
            residue_degree
             (subring_generated l
               {y | y IN ring_carrier l /\ j y IN c},
              subring_generated m c) j
             {y | y IN c /\
                  (y = ring_0 m \/ ~(ring_inv m y IN c))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->C) y IN c}` THEN
  SUBGOAL_THEN `!x. x IN ring_carrier l ==> ((j:B->C) x IN c <=> x IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `m:C ring` THEN ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `c:C->bool`] CURVE_GALOIS_ORBIT_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `fib = {w | curve_place (k,m) ((j:B->C) o (h:A->B)) w /\
               !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}` THEN
  SUBGOAL_THEN `FINITE (fib:(C->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "fib" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT_FIBER_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:C->bool) IN fib` ASSUME_TAC THENL
   [EXPAND_TAC "fib" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(l:B ring,m:C ring) (j:B->C)`; `(:C->bool)`;
                 `IMAGE:(C->C)->(C->bool)->(C->bool)`; `c:C->bool`]
    ORBIT_STABILIZER_MUL) THEN
  MP_TAC(ISPECL [`galois_group(l:B ring,m:C ring) (j:B->C)`; `(:C->bool)`;
                 `IMAGE:(C->C)->(C->bool)->(C->bool)`; `c:C->bool`]
    GROUP_ORBIT) THEN
  REWRITE_TAC[GALOIS_GROUP_ACTION; IN_UNIV; SIMPLE_IMAGE] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `m:C ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_stabilizer] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_FUNDAMENTAL_IDENTITY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_SEPARABLE_EXTENSION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `e0 = ramification_index (subring_generated l v,subring_generated m c)
          (j:B->C) {y | y IN c /\ (y = ring_0 m \/ ~(ring_inv m y IN c))}` THEN
  ABBREV_TAC
   `f0 = residue_degree (subring_generated l v,subring_generated m c)
          (j:B->C) {y | y IN c /\ (y = ring_0 m \/ ~(ring_inv m y IN c))}` THEN
  SUBGOAL_THEN
   `nsum fib
     (\w. ramification_index (subring_generated l v,subring_generated m w)
           (j:B->C) {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN w))} *
          residue_degree (subring_generated l v,subring_generated m w)
           j {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN w))}) =
    nsum fib (\w:C->bool. e0 * f0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN EXPAND_TAC "fib" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `c:C->bool`; `w:C->bool`]
      CURVE_RAMIFICATION_INDEX_GALOIS) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `c:C->bool`; `w:C->bool`]
      CURVE_INERTIA_DEGREE_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_CONST] THEN
  SUBGOAL_THEN `~(CARD(fib:(C->bool)->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `(c:C->bool) IN fib` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) && is_binary "*" (lhs(concl th)))) THEN
  ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let CURVE_GALOIS_STABILIZER_TOWER = prove
 (`!k l l' m (h:A->B) (j:B->C) (j':C->D) c.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        field_extension (k,m) (j' o j o h) /\
        finite_extension (l,l') j /\ finite_extension (l',m) j' /\
        finite_extension (l,m) (j' o j) /\ galois_extension (l,m) (j' o j) /\
        curve_place (k,m) (j' o j o h) c
        ==> ramification_index
             (subring_generated l
               {y | y IN ring_carrier l /\ j y IN
                {z | z IN ring_carrier l' /\ j' z IN c}},
              subring_generated l' {z | z IN ring_carrier l' /\ j' z IN c}) j
             {y | y IN {z | z IN ring_carrier l' /\ j' z IN c} /\
                  (y = ring_0 l' \/
                   ~(ring_inv l' y IN
                     {z | z IN ring_carrier l' /\ j' z IN c}))} *
            residue_degree
             (subring_generated l
               {y | y IN ring_carrier l /\ j y IN
                {z | z IN ring_carrier l' /\ j' z IN c}},
              subring_generated l' {z | z IN ring_carrier l' /\ j' z IN c}) j
             {y | y IN {z | z IN ring_carrier l' /\ j' z IN c} /\
                  (y = ring_0 l' \/
                   ~(ring_inv l' y IN
                     {z | z IN ring_carrier l' /\ j' z IN c}))} *
            CARD {s | s IN group_carrier
                        (galois_group (l',m) j') /\
                 IMAGE s c = c} =
            CARD {s | s IN group_carrier
                        (galois_group (l,m) (j' o j)) /\
                 IMAGE s c = c}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l:B ring,l':C ring) j /\
                field_extension (l':C ring,m:D ring) j'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,l':C ring) j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension (l':C ring,m:D ring) j'` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`j:B->C`; `j':C->D`; `l:B ring`; `l':C ring`;
                         `m:D ring`] GALOIS_EXTENSION_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `m:D ring`; `(j:B->C) o (h:A->B)`;
                 `j':C->D`; `c:D->bool`] CURVE_GALOIS_STABILIZER_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `h:A->B`;
                 `(j':C->D) o (j:B->C)`; `c:D->bool`]
    CURVE_GALOIS_STABILIZER_CARD) THEN
  ASM_REWRITE_TAC[GSYM o_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `j':C->D`; `c:D->bool`]
    CURVE_PLACE_RESTRICT_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `w = {z | z IN ring_carrier l' /\ (j':C->D) z IN c}` THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->C) y IN w}` THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l' ==> ((j':C->D) y IN c <=> y IN w)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l') ((j:B->C) o (h:A->B)) w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `m:D ring` THEN ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `l':C ring` THEN ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `m:D ring`; `h:A->B`;
                 `j:B->C`; `j':C->D`; `v:B->bool`; `w:C->bool`; `c:D->bool`]
    CURVE_RAMIFICATION_INDEX_TRANS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `m:D ring`; `h:A->B`;
                 `j:B->C`; `j':C->D`; `v:B->bool`; `w:C->bool`; `c:D->bool`]
    CURVE_INERTIA_DEGREE_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[MULT_AC]);;

let CURVE_DIVISOR_GALOIS_SUM = prove
 (`!k l l' (h:A->B) (j:B->C) d.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        finite_extension (l,l') j /\ galois_extension (l,l') j /\
        curve_has_principal_divisors (k,l') (j o h) /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k,l') (j o h) w})
        ==> iterate frag_add (group_carrier(galois_group (l,l') j))
             (\s. frag_extend (frag_of o IMAGE s) d) =
            curve_divisor_pullback (k,l,l') h j
             (curve_divisor_pushforward (l,l') j d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group (l:B ring,l':C ring) j))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,l':C ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_support d SUBSET {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w}`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `d IN group_carrier
       (free_abelian_group {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w})`
    THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FRAG_EQ] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `w:C->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `curve_divisor_pushforward (l,l') (j:B->C) d`]
    CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SPEC `w:C->bool` o CONJUNCT2) THEN
  ASM_SIMP_TAC[DEST_FRAG_SUM] THEN
  SUBGOAL_THEN
   `isum (group_carrier(galois_group (l,l') (j:B->C)))
         (\s. dest_frag (frag_extend (frag_of o IMAGE s) d) w) =
    isum (group_carrier(galois_group (l,l') j)) (\s. dest_frag d (IMAGE s w))`
  SUBST1_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`galois_group (l:B ring,l':C ring) (j:B->C)`;
      `\s:C->C. dest_frag (d:(C->bool)frag) (IMAGE s w)`]
       ISUM_GROUP_INV)) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC DEST_FRAG_EXTEND_BIJECTIVE THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    ASM_REWRITE_TAC[GSYM IMAGE_o; o_DEF; IMAGE_ID];
    ALL_TAC] THEN
  ASM_CASES_TAC `curve_place (k,l') ((j:B->C) o (h:A->B)) w` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    BETA_TAC THEN REFUTE_THEN ASSUME_TAC THEN
    UNDISCH_TAC `~curve_place (k,l') ((j:B->C) o (h:A->B)) w` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `s:C->C`; `w:C->bool`] CURVE_GALOIS_PLACE_IMAGE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `frag_support d SUBSET
      {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; frag_support] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `v = {x | x IN ring_carrier l /\ (j:B->C) x IN w}` THEN
  SUBGOAL_THEN `!x. x IN ring_carrier l ==> ((j:B->C) x IN w <=> x IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `l':C ring` THEN ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `d:(C->bool)frag`; `v:B->bool`]
    CURVE_DIVISOR_PUSHFORWARD_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_GALOIS_ORBIT_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`galois_group (l:B ring,l':C ring) (j:B->C)`;
                 `(:C->bool)`; `IMAGE:(C->C)->(C->bool)->(C->bool)`;
                 `w:C->bool`; `dest_frag (d:(C->bool)frag)`]
    ISUM_GROUP_ORBIT) THEN
  ASM_REWRITE_TAC[GALOIS_GROUP_ACTION; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`galois_group (l:B ring,l':C ring) (j:B->C)`;
                 `(:C->bool)`; `IMAGE:(C->C)->(C->bool)->(C->bool)`;
                 `w:C->bool`] GROUP_ORBIT) THEN
  REWRITE_TAC[GALOIS_GROUP_ACTION; IN_UNIV; SIMPLE_IMAGE] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[group_stabilizer] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `w:C->bool`] CURVE_GALOIS_STABILIZER_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `fib = {u | curve_place (k,l') ((j:B->C) o (h:A->B)) u /\
               !x. x IN ring_carrier l ==> (j x IN u <=> x IN v)}` THEN
  SUBGOAL_THEN
   `isum fib (\u. dest_frag d u *
                  &(residue_degree
                     (subring_generated l v,subring_generated l' u) (j:B->C)
                     {y | y IN u /\
                          (y = ring_0 l' \/ ~(ring_inv l' y IN u))})) =
    isum fib (\u. dest_frag d u *
                  &(residue_degree
                     (subring_generated l v,subring_generated l' w) j
                     {y | y IN w /\
                          (y = ring_0 l' \/ ~(ring_inv l' y IN w))}))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN EXPAND_TAC "fib" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `u:C->bool` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`; `u:C->bool`]
      CURVE_INERTIA_DEGREE_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ISUM_RMUL; GSYM INT_OF_NUM_MUL; ETA_AX] THEN
  REWRITE_TAC[INT_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* k(t) inside m: the zero of t - j0                                         *)
(* ------------------------------------------------------------------------- *)

(* k(x) inside l as a curve over k, generated by x (as                       *)
(* CURVE_SUBFIELD_GENERATED_FACTS of curvehurwitz.ml, without the finiteness *)
(* of l over k(x))                                                           *)
let CURVE_SUBFIELD_GENERATED_BASICS = prove
 (`!k l (h:A->B) x kx.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        kx = subfield_generated l (x INSERT IMAGE h (ring_carrier k))
        ==> field kx /\
            field_extension (k,kx) h /\ field_extension (kx,l) I /\
            transcendental_over (k,kx) h x /\
            subfield_generated kx (x INSERT IMAGE h (ring_carrier k)) = kx /\
            finite_extension (kx,kx) I /\ extension_degree (kx,kx) I = 1 /\
            (!y. y IN ring_carrier kx ==> y IN ring_carrier l) /\
            x IN ring_carrier kx /\
            (!a. a IN ring_carrier k ==> h a IN ring_carrier kx) /\
            (!y z. ring_sub kx y z = ring_sub l y z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `field(l:B ring) /\ (x:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension; TRANSCENDENTAL_OVER_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x INSERT IMAGE (h:A->B) (ring_carrier k)) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      FIELD_EXTENSION_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x INSERT IMAGE (h:A->B) (ring_carrier k)) SUBSET
    ring_carrier(subfield_generated l (x INSERT IMAGE h (ring_carrier k)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT;
               FINITE_EXTENSION_ISOMORPHISM; RING_ISOMORPHISM_I;
               EXTENSION_DEGREE_REFL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `ring_carrier(subfield_generated l
                      (x INSERT IMAGE (h:A->B) (ring_carrier k)))`;
                   `x:B`] TRANSCENDENTAL_OVER_SUBFIELD) THEN
    ASM_SIMP_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
                 SUBFIELD_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    MP_TAC(ISPECL [`l:B ring`; `x INSERT IMAGE (h:A->B) (ring_carrier k)`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    SET_TAC[];
    ASM SET_TAC[];
    ASM SET_TAC[];
    REWRITE_TAC[ring_sub; SUBFIELD_GENERATED]]);;

(* Over an algebraically closed k, k(x) has exactly one place at which x - a *)
(* has positive order, and x - a has order 1 there                           *)
let CURVE_SUBFIELD_ZERO_UNIQUE = prove
 (`!k l (h:A->B) x a v v'.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\ a IN ring_carrier k /\
        curve_place
         (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k))) h v /\
        &0 < curve_ord
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k))) v
              (ring_sub l x (h a)) /\
        curve_place
         (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k))) h v' /\
        &0 < curve_ord
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k))) v'
              (ring_sub l x (h a))
        ==> v' = v /\
            curve_ord
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k))) v
             (ring_sub l x (h a)) = &1`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `kx = subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `kx:B ring`]
    CURVE_SUBFIELD_GENERATED_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `kx:B ring`; `h:A->B`; `x:B`; `a:A`]
    CURVE_ZEROS_SUM_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(v:B->bool) IN s /\ (v':B->bool) IN s /\
    (!w:B->bool. w IN s ==> &1 <= curve_ord kx w (ring_sub l x ((h:A->B) a)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_ARITH `!x:int. &1 <= x <=> &0 < x`] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    is_iff(snd(dest_forall(concl th))))) THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `v':B->bool = v` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`{v:B->bool, v'}`; `s:(B->bool)->bool`;
      `\w:B->bool. curve_ord kx w (ring_sub l x ((h:A->B) a))`]
      ISUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[ISUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
                 NOT_IN_EMPTY; INSERT_SUBSET; EMPTY_SUBSET; IN_DIFF;
                 ISUM_SING] THEN
    ASM_SIMP_TAC[INT_ARITH `&1 <= x ==> &0 <= x:int`] THEN
    MATCH_MP_TAC(INT_ARITH
     `!a b:int. &1 <= a /\ &1 <= b ==> ~(a + b <= &1)`) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`\w:B->bool. curve_ord kx w (ring_sub l x ((h:A->B) a))`;
      `&1:int`; `s:(B->bool)->bool`] ISUM_POS_BOUND) THEN
    ASM_SIMP_TAC[INT_LE_REFL; INT_ARITH `&1 <= x ==> &0 <= x:int`] THEN
    DISCH_THEN(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH `!y:int. &1 <= y ==> y <= &1 ==> y = &1`) THEN
    ASM_SIMP_TAC[]]);;

(* A place w of m at a zero of t - j0: t is transcendental, w restricts to   *)
(* the zero of t - j0 on k(t), ord_w(t - j0) is e(w over k(t)) and f(w over  *)
(* k(t)) = 1                                                                 *)
let CURVE_SUBFIELD_ZERO_PLACE = prove
 (`!k m (hm:A->C) t j0 w.
        algebraically_closed_field k /\ field_extension (k,m) hm /\
        t IN ring_carrier m /\ j0 IN ring_carrier k /\
        finite_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        curve_place (k,m) hm w /\ &0 < curve_ord m w (ring_sub m t (hm j0))
        ==> transcendental_over (k,m) hm t /\
            curve_place
             (k,subfield_generated m (t INSERT IMAGE hm (ring_carrier k))) hm
             {y | y IN ring_carrier
                        (subfield_generated m
                          (t INSERT IMAGE hm (ring_carrier k))) /\
                  I y IN w} /\
            &0 < curve_ord
                  (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)))
                  {y | y IN ring_carrier
                             (subfield_generated m
                               (t INSERT IMAGE hm (ring_carrier k))) /\
                       I y IN w}
                  (ring_sub m t (hm j0)) /\
            curve_ord m w (ring_sub m t (hm j0)) =
            &(ramification_index
               (subring_generated
                 (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)))
                 {y | y IN ring_carrier
                            (subfield_generated m
                              (t INSERT IMAGE hm (ring_carrier k))) /\
                      I y IN w},
                subring_generated m w) I
               {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN w))}) /\
            residue_degree
             (subring_generated
               (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)))
               {y | y IN ring_carrier
                          (subfield_generated m
                            (t INSERT IMAGE hm (ring_carrier k))) /\
                    I y IN w},
              subring_generated m w) I
             {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN w))} = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(m:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `transcendental_over (k,m) (hm:A->C) t` ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSCENDENTAL_OVER_ALGEBRAICALLY_CLOSED THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `&0 < curve_ord m w (ring_sub m t ((hm:A->C) j0))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`c:A`; `j0:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`;
                   `ring_sub k c j0:A`] CURVE_ORD_CONST) THEN
    ASM_SIMP_TAC[RING_SUB] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `kt = subfield_generated m (t INSERT IMAGE (hm:A->C) (ring_carrier k))` THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `kt:C ring`]
    CURVE_SUBFIELD_GENERATED_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `algebraic_extension (kt:C ring,m:C ring) I` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  ABBREV_TAC `v = {y | y IN ring_carrier kt /\ I y IN (w:C->bool)}` THEN
  SUBGOAL_THEN `curve_place (k,kt) (hm:A->C) v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    MP_TAC(ISPECL [`k:A ring`; `kt:C ring`; `m:C ring`; `hm:A->C`; `I:C->C`;
                   `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. y IN ring_carrier kt ==> (I y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub m t ((hm:A->C) j0) IN ring_carrier kt`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub m t ((hm:A->C) j0) = ring_sub kt t (hm j0)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `kt:C ring`; `m:C ring`; `hm:A->C`; `I:C->C`;
                 `v:C->bool`; `w:C->bool`; `ring_sub m t ((hm:A->C) j0)`]
    CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN REWRITE_TAC[I_THM] THEN
  SUBGOAL_THEN `curve_place_degree (k,m) (hm:A->C) w = 1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `w:C->bool`]
      CURVE_PLACE_RATIONAL_ALGCLOSED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `kt:C ring`; `m:C ring`; `hm:A->C`; `I:C->C`;
                 `v:C->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_RATIONAL) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `kt:C ring`; `m:C ring`; `hm:A->C`; `I:C->C`;
                 `v:C->bool`; `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  ABBREV_TAC
   `e = ramification_index (subring_generated kt v,subring_generated m w)
         (I:C->C) {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN w))}` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < curve_ord kt v (ring_sub m t ((hm:A->C) j0))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < curve_ord m w (ring_sub m t ((hm:A->C) j0))` THEN
    ASM_REWRITE_TAC[INT_MUL_POS_LT] THEN
    UNDISCH_TAC `0 < e` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `j0:A`;
                 `v:C->bool`; `v:C->bool`] CURVE_SUBFIELD_ZERO_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_MUL_RID]);;

(* The stabilizer of such a w in Gal(m/k(t)) has order ord_w(t - j0)         *)
let CURVE_GALOIS_COVER_STABILIZER_CARD = prove
 (`!k m (hm:A->C) t j0 w.
        algebraically_closed_field k /\ field_extension (k,m) hm /\
        t IN ring_carrier m /\ j0 IN ring_carrier k /\
        finite_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        galois_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        curve_place (k,m) hm w /\ &0 < curve_ord m w (ring_sub m t (hm j0))
        ==> curve_ord m w (ring_sub m t (hm j0)) =
            &(CARD {s | s IN group_carrier
                              (galois_group
                               (subfield_generated m
                                (t INSERT IMAGE hm (ring_carrier k)),m) I) /\
                       IMAGE s w = w})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `j0:A`;
                 `w:C->bool`] CURVE_SUBFIELD_ZERO_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `kt = subfield_generated m (t INSERT IMAGE (hm:A->C) (ring_carrier k))` THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `kt:C ring`]
    CURVE_SUBFIELD_GENERATED_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `kt:C ring`; `m:C ring`; `hm:A->C`; `I:C->C`;
                 `w:C->bool`] CURVE_GALOIS_STABILIZER_CARD) THEN
  ASM_REWRITE_TAC[I_O_ID; MULT_CLAUSES] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Embeddings over k(t)                                                      *)
(* ------------------------------------------------------------------------- *)

(* Permutations are injective: membership in an image and in a stable set    *)
let PERMUTES_IMAGE_STABLE_IN = prove
 (`!(s:A->A) u w z. s permutes u /\ IMAGE s w = w ==> (s z IN w <=> z IN w)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th])
      THEN
  REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[PERMUTES_INJECTIVE]);;

let PERMUTES_IN_IMAGE_GEN = prove
 (`!(s:A->A) u w z. s permutes u ==> (s z IN IMAGE s w <=> z IN w)`,
  REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[PERMUTES_INJECTIVE]);;

(* A k-embedding g of l into m with g x = t: m is finite and Galois over     *)
(* g(l), k(t) lies in g(l), and Gal(m/g(l)) lies in Gal(m/k(t))              *)
let CURVE_GALOIS_EMBEDDING_FACTS = prove
 (`!k l m (h:A->B) (hm:A->C) x t g.
        field_extension (k,l) h /\ field_extension (k,m) hm /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        galois_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        ring_homomorphism (l,m) g /\
        (!c. c IN ring_carrier k ==> g(h c) = hm c) /\ g x = t
        ==> field_extension (l,m) g /\ finite_extension (l,m) g /\
            galois_extension (l,m) g /\
            ring_carrier
             (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)))
            SUBSET IMAGE g (ring_carrier l) /\
            (!s. s IN group_carrier(galois_group (l,m) g)
                 ==> s IN group_carrier
                      (galois_group
                        (subfield_generated m
                          (t INSERT IMAGE hm (ring_carrier k)),m) I))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `kt = subfield_generated m (t INSERT IMAGE (hm:A->C) (ring_carrier k))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ field(m:C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l:B ring,m:C ring) g` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MP_TAC(ISPECL [`l:B ring`; `m:C ring`; `g:B->C`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 l:B`) THEN
    MP_TAC(ISPECL [`l:B ring`; `m:C ring`; `g:B->C`] RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:B->C`; `l:B ring`; `m:C ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `gl = subfield_generated m (IMAGE (g:B->C) (ring_carrier l))` THEN
  SUBGOAL_THEN `ring_carrier gl = IMAGE (g:B->C) (ring_carrier l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "gl" THEN ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier kt SUBSET IMAGE (g:B->C) (ring_carrier l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "kt" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXISTS_TAC `(h:A->B) c` THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group (l,m) (g:B->C))
        ==> s IN group_carrier(galois_group (kt,m) (I:C->C))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C->C` THEN EXPAND_TAC "kt" THEN
    ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(h:A->B) c`) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (gl:C ring,m:C ring) I` ASSUME_TAC THENL
   [EXPAND_TAC "gl" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `kt:C ring`; `m:C ring`;
                 `IMAGE (g:B->C) (ring_carrier l)`]
    FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:C->C`; `kt:C ring`; `m:C ring`;
                 `IMAGE (g:B->C) (ring_carrier l)`]
    GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:B->C`; `I:C->C`; `l:B ring`; `gl:C ring`; `m:C ring`]
    FINITE_EXTENSION_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:B->C`; `I:C->C`; `l:B ring`; `gl:C ring`; `m:C ring`]
    EXTENSION_DEGREE_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(galois_group (l,m) (g:B->C)) =
    group_carrier(galois_group (gl,m) (I:C->C))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GALOIS_GROUP; FORALL_IN_IMAGE; I_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[GALOIS_EXTENSION_EQ_CARD] THEN
  UNDISCH_TAC `galois_extension (gl:C ring,m:C ring) I` THEN
  ASM_SIMP_TAC[GALOIS_EXTENSION_EQ_CARD]);;

(* Two such embeddings differ on l by an element of Gal(m/k(t))              *)
let CURVE_GALOIS_EMBEDDING_CONJUGATE = prove
 (`!k l m (h:A->B) (hm:A->C) x t g g'.
        field_extension (k,l) h /\ field_extension (k,m) hm /\
        x IN ring_carrier l /\
        galois_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        ring_homomorphism (l,m) g /\
        (!c. c IN ring_carrier k ==> g(h c) = hm c) /\ g x = t /\
        ring_homomorphism (l,m) g' /\
        (!c. c IN ring_carrier k ==> g'(h c) = hm c) /\ g' x = t
        ==> ?r. r IN group_carrier
                      (galois_group
                        (subfield_generated m
                          (t INSERT IMAGE hm (ring_carrier k)),m) I) /\
                !y. y IN ring_carrier l ==> g' y = r(g y)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `kt = subfield_generated m (t INSERT IMAGE (hm:A->C) (ring_carrier k))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ field(m:C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`g:B->C`; `l:B ring`; `m:C ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `gl = subfield_generated m (IMAGE (g:B->C) (ring_carrier l))` THEN
  SUBGOAL_THEN `ring_carrier gl = IMAGE (g:B->C) (ring_carrier l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "gl" THEN ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `g1:C->B` o GEN_REWRITE_RULE I
    [ring_isomorphism]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `t INSERT IMAGE (hm:A->C) (ring_carrier k) SUBSET
    IMAGE (g:B->C) (ring_carrier l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXISTS_TAC `(h:A->B) c` THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier kt SUBSET IMAGE (g:B->C) (ring_carrier l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "kt" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (gl:C ring,m:C ring) ((g':B->C) o (g1:C->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g1:C->B) t = x /\
    !c. c IN ring_carrier k ==> (g1:C->B)((hm:A->C) c) = (h:A->B) c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(g:B->C) x = t` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPEC `c:A` (ASSUME
       `!c. c IN ring_carrier k ==> (g:B->C)((h:A->B) c) = (hm:A->C) c`)) THEN
      REWRITE_TAC[ASSUME `(c:A) IN ring_carrier k`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:C. z IN ring_carrier kt ==> ((g':B->C) o (g1:C->B)) z = z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(g':B->C) o (g1:C->B)`; `I:C->C`; `gl:C ring`;
                   `m:C ring`; `t INSERT IMAGE (hm:A->C) (ring_carrier k)`]
      RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
    SUBGOAL_THEN
     `subfield_generated gl (t INSERT IMAGE (hm:A->C) (ring_carrier k)) = kt`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["gl"; "kt"] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "gl" THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      EXPAND_TAC "gl" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
      X_GEN_TAC `z:C` THEN REWRITE_TAC[IN_INSERT; o_THM] THEN
      DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC o CONJUNCT2) THENL
       [ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [galois_extension]) THEN
  MP_TAC(ISPECL [`I:C->C`; `(g':B->C) o (g1:C->B)`; `kt:C ring`; `m:C ring`;
                 `IMAGE (g:B->C) (ring_carrier l)`]
    GALOIS_GROUP_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[IMAGE_I; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:C->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:C->C` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(g:B->C) y`) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Restrictions of places along embeddings                                   *)
(* ------------------------------------------------------------------------- *)

(* The restriction of a place w of m along g is a place of l, ord_w(t - j0)  *)
(* = e ord(x - j0), and the stabilizer of w in Gal(m/g(l)) has order e       *)
let CURVE_GALOIS_EMBEDDING_PLACE = prove
 (`!k l m (h:A->B) (hm:A->C) x t j0 g w.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ field_extension (k,m) hm /\
        x IN ring_carrier l /\ j0 IN ring_carrier k /\
        finite_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        galois_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        ring_homomorphism (l,m) g /\
        (!c. c IN ring_carrier k ==> g(h c) = hm c) /\ g x = t /\
        curve_place (k,m) hm w
        ==> curve_place (k,l) h {y | y IN ring_carrier l /\ g y IN w} /\
            0 < ramification_index
                 (subring_generated l {y | y IN ring_carrier l /\ g y IN w},
                  subring_generated m w) g
                 {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN w))} /\
            curve_ord m w (ring_sub m t (hm j0)) =
            &(ramification_index
               (subring_generated l {y | y IN ring_carrier l /\ g y IN w},
                subring_generated m w) g
               {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN w))}) *
            curve_ord l {y | y IN ring_carrier l /\ g y IN w}
              (ring_sub l x (h j0)) /\
            CARD {s | s IN group_carrier(galois_group (l,m) g) /\
                      IMAGE s w = w} =
            ramification_index
             (subring_generated l {y | y IN ring_carrier l /\ g y IN w},
              subring_generated m w) g
             {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                 `x:B`; `t:C`; `g:B->C`] CURVE_GALOIS_EMBEDDING_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,m) ((g:B->C) o (h:A->B)) = curve_place (k,m) (hm:A->C) /\
    curve_place_degree (k,m) ((g:B->C) o (h:A->B)) =
    curve_place_degree (k,m) (hm:A->C)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(g:B->C) o (h:A->B)`; `hm:A->C`]
      CURVE_PLACE_CONG) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension (l:B ring,m:C ring) g` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:C) IN ring_carrier m` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:B->C) x = t` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l x ((h:A->B) j0) IN ring_carrier l /\
    (g:B->C)(ring_sub l x (h j0)) = ring_sub m t (hm j0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:A->B) j0 IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    MP_TAC(ISPECL [`l:B ring`; `m:C ring`; `g:B->C`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (g:B->C) y IN w}` THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `g:B->C`;
                   `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier l ==> ((g:B->C) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `g:B->C`;
                 `v:B->bool`; `w:C->bool`; `ring_sub l x ((h:A->B) j0)`]
    CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `g:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place_degree (k,m) (hm:A->C) w = 1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `w:C->bool`]
      CURVE_PLACE_RATIONAL_ALGCLOSED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `g:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `g:B->C`;
                 `w:C->bool`] CURVE_GALOIS_STABILIZER_CARD) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES]);;

(* Two restrictions of w agree iff the embeddings differ by an element of    *)
(* the stabilizer of w in Gal(m/k(t))                                        *)
let CURVE_GALOIS_RESTRICT_EQ = prove
 (`!k l m (h:A->B) (hm:A->C) x t g g' w.
        field_extension (k,l) h /\ field_extension (k,m) hm /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        galois_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        ring_homomorphism (l,m) g /\
        (!c. c IN ring_carrier k ==> g(h c) = hm c) /\ g x = t /\
        ring_homomorphism (l,m) g' /\
        (!c. c IN ring_carrier k ==> g'(h c) = hm c) /\ g' x = t /\
        curve_place (k,m) hm w
        ==> ({y | y IN ring_carrier l /\ g y IN w} =
             {y | y IN ring_carrier l /\ g' y IN w} <=>
             ?s. s IN group_carrier
                       (galois_group
                         (subfield_generated m
                           (t INSERT IMAGE hm (ring_carrier k)),m) I) /\
                 IMAGE s w = w /\
                 !y. y IN ring_carrier l ==> g' y = s(g y))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `kt = subfield_generated m (t INSERT IMAGE (hm:A->C) (ring_carrier k))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ field(m:C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:C->C. s IN group_carrier(galois_group (kt,m) I)
             ==> s permutes ring_carrier m /\ ring_automorphism m s /\
                 s t = t /\
                 (!c. c IN ring_carrier k ==> s((hm:A->C) c) = hm c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C->C` THEN EXPAND_TAC "kt" THEN
    ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED; FORALL_IN_INSERT;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:C->bool) SUBSET ring_carrier m` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                   `x:B`; `t:C`; `g:B->C`; `g':B->C`]
      CURVE_GALOIS_EMBEDDING_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:C->C` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                   `x:B`; `t:C`; `g:B->C`] CURVE_GALOIS_EMBEDDING_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `(r:C->C) IN group_carrier(galois_group (kt,m) I)`)) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!f:C->C. (!c. c IN ring_carrier k ==> f((hm:A->C) c) = hm c)
               ==> curve_place (k,m) (f o hm) = curve_place (k,m) hm`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(f:C->C) o (hm:A->C)`;
                     `hm:A->C`] CURVE_PLACE_CONG) THEN
      ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (k,m) (hm:A->C) {z | z IN ring_carrier m /\ (r:C->C) z IN w}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `m:C ring`; `hm:A->C`;
                     `r:C->C`; `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC ALGEBRAIC_EXTENSION_ISOMORPHISM THEN
      ASM_SMT_TAC[ring_automorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (k,m) ((g:B->C) o (h:A->B)) = curve_place (k,m) (hm:A->C)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(g:B->C) o (h:A->B)`;
                     `hm:A->C`] CURVE_PLACE_CONG) THEN
      ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{y | y IN ring_carrier l /\
           (g:B->C) y IN {z | z IN ring_carrier m /\ (r:C->C) z IN w}} =
      {y | y IN ring_carrier l /\ g y IN w}`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
      ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `g:B->C`;
                   `w:C->bool`;
                   `{z | z IN ring_carrier m /\ (r:C->C) z IN w}`]
      CURVE_PLACE_GALOIS_TRANSITIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:C->C` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`g:B->C`; `q:C->C`; `l:B ring`; `m:C ring`]
      IN_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `(r:C->C) o (q:C->C)` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`galois_group (kt,m) (I:C->C)`; `r:C->C`; `q:C->C`]
        GROUP_MUL) THEN
      REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[IMAGE_o] THEN
      MATCH_MP_TAC CURVE_PLACE_RESTRICT_AUTOMORPHISM THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM]];
    DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `(s:C->C) IN group_carrier(galois_group (kt,m) I)`)) THEN
    STRIP_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PERMUTES_IMAGE_STABLE_IN THEN
    EXISTS_TAC `ring_carrier m:C->bool` THEN ASM_REWRITE_TAC[]]);;

(* Every place of l at a zero of x - j0 is the restriction of W0 along some  *)
(* embedding                                                                 *)
let CURVE_GALOIS_RESTRICT_SURJ = prove
 (`!k l m (h:A->B) (hm:A->C) x t j0 iota W0 w.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        field_extension (k,m) hm /\
        x IN ring_carrier l /\ j0 IN ring_carrier k /\
        finite_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        galois_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        ring_homomorphism (l,m) iota /\
        (!c. c IN ring_carrier k ==> iota(h c) = hm c) /\ iota x = t /\
        curve_place (k,m) hm W0 /\
        &0 < curve_ord m W0 (ring_sub m t (hm j0)) /\
        curve_place (k,l) h w /\ &0 < curve_ord l w (ring_sub l x (h j0))
        ==> ?g. ring_homomorphism (l,m) g /\
                (!c. c IN ring_carrier k ==> g(h c) = hm c) /\
                g x = t /\
                {y | y IN ring_carrier l /\ g y IN W0} = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ field(m:C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:C) IN ring_carrier m` ASSUME_TAC THENL
   [UNDISCH_TAC `(iota:B->C) x = t` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                 `x:B`; `t:C`; `iota:B->C`] CURVE_GALOIS_EMBEDDING_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `iota:B->C`;
                 `w:B->bool`] CURVE_PLACE_RESTRICT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:C->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `curve_place (k,m) (hm:A->C) W` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(iota:B->C) o (h:A->B)`;
                   `hm:A->C`] CURVE_PLACE_CONG) THEN
    ASM_SIMP_TAC[o_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                 `x:B`; `t:C`; `j0:A`; `iota:B->C`; `W:C->bool`]
    CURVE_GALOIS_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < curve_ord m W (ring_sub m t ((hm:A->C) j0))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_MUL_POS_LT; INT_OF_NUM_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `j0:A`;
                 `W:C->bool`] CURVE_SUBFIELD_ZERO_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `j0:A`;
                 `W0:C->bool`] CURVE_SUBFIELD_ZERO_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `kt = subfield_generated m (t INSERT IMAGE (hm:A->C) (ring_carrier k))` THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `kt:C ring`]
    CURVE_SUBFIELD_GENERATED_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `j0:A`;
                 `{y | y IN ring_carrier kt /\ I y IN (W:C->bool)}`;
                 `{y | y IN ring_carrier kt /\ I y IN (W0:C->bool)}`]
    CURVE_SUBFIELD_ZERO_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `kt:C ring`; `m:C ring`; `hm:A->C`; `I:C->C`;
                 `W:C->bool`; `W0:C->bool`] CURVE_PLACE_GALOIS_TRANSITIVE) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m:C ring`; `t INSERT IMAGE (hm:A->C) (ring_carrier k)`;
                 `s:C->C`] IN_GALOIS_GROUP_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  EXISTS_TAC `(s:C->C) o (iota:B->C)` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `m:C ring` THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[o_THM];
    ASM_REWRITE_TAC[o_THM];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> concl th = `IMAGE (s:C->C) W = W0`)) THEN
    UNDISCH_TAC `{x | x IN ring_carrier l /\ (iota:B->C) x IN W} = w` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`s:C->C`; `ring_carrier m:C->bool`]
      PERMUTES_IN_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th; o_THM])]);;

(* ------------------------------------------------------------------------- *)
(* Counting embeddings                                                       *)
(* ------------------------------------------------------------------------- *)

(* The stabilizer of w acts on the extensional embeddings with the           *)
(* restriction of g, transitively, with stabilizer that of w in Gal(m/g(l))  *)
let CURVE_GALOIS_EMBEDDING_COUNT = prove
 (`!k l m (h:A->B) (hm:A->C) x t g w.
        field_extension (k,l) h /\ field_extension (k,m) hm /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        galois_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        ring_homomorphism (l,m) g /\
        (!c. c IN ring_carrier k ==> g(h c) = hm c) /\ g x = t /\
        curve_place (k,m) hm w
        ==> CARD {g' | g' IN ring_homomorphism_extensions (k,l,m) (h,hm) /\
                       g' x = t /\
                       {y | y IN ring_carrier l /\ g' y IN w} =
                       {y | y IN ring_carrier l /\ g y IN w}} *
            CARD {s | s IN group_carrier(galois_group (l,m) g) /\
                      IMAGE s w = w} =
            CARD {s | s IN group_carrier
                             (galois_group
                               (subfield_generated m
                                 (t INSERT IMAGE hm (ring_carrier k)),m) I) /\
                      IMAGE s w = w}`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `kt = subfield_generated m (t INSERT IMAGE (hm:A->C) (ring_carrier k))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\ field(m:C ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:C->C. s IN group_carrier(galois_group (kt,m) I)
             ==> s permutes ring_carrier m /\ ring_automorphism m s /\
                 s t = t /\
                 (!c. c IN ring_carrier k ==> s((hm:A->C) c) = hm c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C->C` THEN EXPAND_TAC "kt" THEN
    ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED; FORALL_IN_INSERT;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:C->bool) SUBSET ring_carrier m` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                 `x:B`; `t:C`; `g:B->C`] CURVE_GALOIS_EMBEDDING_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `st = {s | s IN group_carrier(galois_group (kt,m) I) /\
              IMAGE s (w:C->bool) = w}` THEN
  SUBGOAL_THEN `st subgroup_of galois_group (kt:C ring,m:C ring) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group (kt:C ring,m:C ring) I`;
                   `{u:C->bool | u SUBSET ring_carrier m}`;
                   `\s (u:C->bool). IMAGE (s:C->C) u`; `w:C->bool`]
      SUBGROUP_OF_GROUP_STABILIZER) THEN
    EXPAND_TAC "st" THEN REWRITE_TAC[group_stabilizer] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[group_action; IN_ELIM_THM; GALOIS_GROUP; IMAGE_I;
                    IMAGE_o] THEN
    REWRITE_TAC[GSYM IN_GALOIS_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (st:(C->C)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group (kt:C ring,m:C ring) I)` THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN EXPAND_TAC "st" THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = {g':B->C | g' IN ring_homomorphism_extensions (k,l,m)
                                    ((h:A->B),(hm:A->C)) /\
              g' x = t /\
              {y | y IN ring_carrier l /\ g' y IN w} =
              {y | y IN ring_carrier l /\ (g:B->C) y IN w}}` THEN
  SUBGOAL_THEN
   `!s f. s IN st /\ f IN S
          ==> RESTRICTION (ring_carrier l) ((s:C->C) o (f:B->C)) IN S`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:C->C`; `f:B->C`] THEN
    MAP_EVERY EXPAND_TAC ["S"; "st"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `(s:C->C) IN group_carrier(galois_group (kt,m) I)`)) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[ring_homomorphism_extensions; IN_ELIM_THM] o
      check (fun th -> concl th =
       `(f:B->C) IN ring_homomorphism_extensions (k,l,m)
                     ((h:A->B),(hm:A->C))`)) THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
      ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `m:C ring` THEN
      ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      UNDISCH_TAC
       `{y | y IN ring_carrier l /\ (f:B->C) y IN w} =
        {y | y IN ring_carrier l /\ (g:B->C) y IN w}` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `y:B` THEN ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PERMUTES_IMAGE_STABLE_IN THEN
      EXISTS_TAC `ring_carrier m:C->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:B->C. f IN S ==> RESTRICTION (ring_carrier l) f = f`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->C` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; ring_homomorphism_extensions] THEN
    SIMP_TAC[RESTRICTION_FIXPOINT];
    ALL_TAC] THEN
  SUBGOAL_THEN `RESTRICTION (ring_carrier l) (g:B->C) IN S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS; RESTRICTION] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->C. f IN S
             ==> ?s. s IN st /\
                     RESTRICTION (ring_carrier l)
                      ((s:C->C) o RESTRICTION (ring_carrier l) (g:B->C)) = f`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->C` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; ring_homomorphism_extensions] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                   `x:B`; `t:C`; `g:B->C`; `f:B->C`; `w:C->bool`]
      CURVE_GALOIS_RESTRICT_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:C->C` THEN CONJ_TAC THENL
     [EXPAND_TAC "st" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `ring_carrier l:B->bool` THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION; o_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:C->C. (s IN st /\
              RESTRICTION (ring_carrier l)
               (s o RESTRICTION (ring_carrier l) (g:B->C)) =
              RESTRICTION (ring_carrier l) g) <=>
             s IN group_carrier(galois_group (l,m) g) /\ IMAGE s w = w`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C->C` THEN EXPAND_TAC "st" THEN
    SIMP_TAC[IN_ELIM_THM; RESTRICTION_EXTENSION; o_THM; RESTRICTION] THEN
    EQ_TAC THEN STRIP_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
       `(s:C->C) IN group_carrier(galois_group (kt,m) I)`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[IN_GALOIS_GROUP];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = subgroup_generated (galois_group (kt:C ring,m:C ring) I) st` THEN
  SUBGOAL_THEN `group_carrier P = (st:(C->C)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action P S
     (\s (f:B->C). RESTRICTION (ring_carrier l) ((s:C->C) o f))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_action] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    REWRITE_TAC[GALOIS_GROUP; I_O_ID] THEN ASM_SIMP_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:(C->C)group`; `S:(B->C)->bool`;
                 `\s (f:B->C). RESTRICTION (ring_carrier l) ((s:C->C) o f)`;
                 `RESTRICTION (ring_carrier l) (g:B->C)`]
    ORBIT_STABILIZER_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_orbit P S
     (\s (f:B->C). RESTRICTION (ring_carrier l) ((s:C->C) o f))
     (RESTRICTION (ring_carrier l) (g:B->C)) = S`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_ORBIT] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `f:B->C` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_stabilizer] THEN ASM_REWRITE_TAC[]);;

(* n e = N and e d = N with e > 0 give d = n                                 *)
let INT_OF_NUM_MUL_CANCEL_EQ = prove
 (`!n e N (d:int). (n:num) * e = N /\ &e * d = &N /\ 0 < e ==> d = &n`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INT_RING `!e d n:int. ~(e = &0) /\ e * d = e * n ==> d = n`)
      THEN
  EXISTS_TAC `&e:int` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_MUL] THEN
  UNDISCH_TAC `(n:num) * e = N` THEN UNDISCH_TAC `0 < e` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A Galois cover of the x-line: the places over x = j0                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_GALOIS_COVER_PLACES = prove
 (`!k l m (h:A->B) (hm:A->C) x t j0 iota W0.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        field_extension (k,m) hm /\
        x IN ring_carrier l /\ t IN ring_carrier m /\ j0 IN ring_carrier k /\
        ring_homomorphism (l,m) iota /\
        (!c. c IN ring_carrier k ==> iota(h c) = hm c) /\ iota x = t /\
        finite_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        galois_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        (!g. ring_homomorphism (l,m) g /\
             (!c. c IN ring_carrier k ==> g(h c) = hm c) /\
             g x = t
             ==> algebraic_extension (l,m) g) /\
        curve_place (k,m) hm W0 /\ &0 < curve_ord m W0 (ring_sub m t (hm j0))
        ==> curve_ord m W0 (ring_sub m t (hm j0)) =
            &(CARD {s | s IN group_carrier
                              (galois_group
                               (subfield_generated m
                                (t INSERT IMAGE hm (ring_carrier k)),m) I) /\
                       IMAGE s W0 = W0}) /\
            (!g. ring_homomorphism (l,m) g /\
                 (!c. c IN ring_carrier k ==> g(h c) = hm c) /\
                 g x = t
                 ==> &0 < curve_ord l {y | y IN ring_carrier l /\ g y IN W0}
                            (ring_sub l x (h j0))) /\
            (!w. curve_place (k,l) h w /\
                 &0 < curve_ord l w (ring_sub l x (h j0))
                 ==> ?g. ring_homomorphism (l,m) g /\
                         (!c. c IN ring_carrier k ==> g(h c) = hm c) /\
                         g x = t /\
                         {y | y IN ring_carrier l /\ g y IN W0} = w) /\
            (!g g'. ring_homomorphism (l,m) g /\
                    (!c. c IN ring_carrier k ==> g(h c) = hm c) /\
                    g x = t /\
                    ring_homomorphism (l,m) g' /\
                    (!c. c IN ring_carrier k ==> g'(h c) = hm c) /\
                    g' x = t
                    ==> ({y | y IN ring_carrier l /\ g y IN W0} =
                         {y | y IN ring_carrier l /\ g' y IN W0} <=>
                         ?s. s IN group_carrier(galois_group
                                                (subfield_generated m
                                                 (t INSERT IMAGE hm
                                                  (ring_carrier k)),m) I) /\
                             IMAGE s W0 = W0 /\
                             !y. y IN ring_carrier l ==> g' y = s(g y))) /\
            (!g. ring_homomorphism (l,m) g /\
                 (!c. c IN ring_carrier k ==> g(h c) = hm c) /\
                 g x = t
                 ==> curve_ord l {y | y IN ring_carrier l /\ g y IN W0}
                     (ring_sub l x (h j0)) =
                     &(CARD {g' | g' IN
                                  ring_homomorphism_extensions (k,l,m)
                                      (h,hm) /\
                                  g' x = t /\
                                  {y | y IN ring_carrier l /\ g' y IN W0} =
                                  {y | y IN ring_carrier l /\ g y IN W0}}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_GALOIS_COVER_STABILIZER_CARD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:B->C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                   `x:B`; `t:C`; `j0:A`; `g:B->C`; `W0:C->bool`]
      CURVE_GALOIS_EMBEDDING_PLACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `&0 < curve_ord m W0 (ring_sub m t ((hm:A->C) j0))` THEN
    ASM_REWRITE_TAC[INT_MUL_POS_LT; INT_OF_NUM_LT] THEN
    REWRITE_TAC[CONJUNCT1 LT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                   `x:B`; `t:C`; `j0:A`; `iota:B->C`; `W0:C->bool`;
                   `w:B->bool`] CURVE_GALOIS_RESTRICT_SURJ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:B->C`; `g':B->C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                   `x:B`; `t:C`; `g:B->C`; `g':B->C`; `W0:C->bool`]
      CURVE_GALOIS_RESTRICT_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:B->C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                 `x:B`; `t:C`; `j0:A`; `g:B->C`; `W0:C->bool`]
    CURVE_GALOIS_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `hm:A->C`;
                 `x:B`; `t:C`; `g:B->C`; `W0:C->bool`]
    CURVE_GALOIS_EMBEDDING_COUNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `j0:A`;
                 `W0:C->bool`] CURVE_GALOIS_COVER_STABILIZER_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC INT_OF_NUM_MUL_CANCEL_EQ THEN ASM_SMT_TAC[]);;
