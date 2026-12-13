(* ========================================================================= *)
(* Residue data at the places of a function field, the coefficient predicate *)
(* for a perfect k, the residue theorem on k(x) at the parameters x - a, and *)
(* adapted separating elements.                                              *)
(*                                                                           *)
(* The constants:                                                            *)
(* - curve_local_residue_data (k,l) h w t res: res is k-linear into the      *)
(*   residue field of w, zero on O_w, and res f = [t f] when t f is in O_w;  *)
(* - curve_canonical_residue_data: also res t^-(n+1) = 0 for n >= 1;         *)
(* - curve_coefficient_residue_data: also res(c t^-(n+1)) = 0 for n >= 1 and *)
(*   every Hensel approximant c of order n + 1 (over a perfect k: unique at  *)
(*   every place);                                                           *)
(* - curve_residue_sum (k,l) h R om a: the sum over the places of the        *)
(*   traces to k of R w (a w times the coefficient of om on d(curve_         *)
(*   uniformizer l w)).                                                      *)
(* The residue field of w is quotient_ring (subring_generated l w) m, m the  *)
(* maximal ideal, as in curveresidue.ml; the uniformizer t is explicit and   *)
(* the theorems take t = curve_uniformizer l w.                              *)
(*                                                                           *)
(* Canonical data are unique at rational places                              *)
(* (CURVE_CANONICAL_RESIDUE_DATA_UNIQUE) and exist at every place of any     *)
(* field extension (CURVE_CANONICAL_RESIDUE_DATA_EXISTS: res x = [t P x],    *)
(* P the projection onto {x | t x in O_w} along a k-complement containing    *)
(* every t^-(n+1)). Over a perfect k the coefficient data are unique at      *)
(* every place, of any degree, by Hensel approximants                        *)
(* (CURVE_HENSEL_APPROXIMANT_EXISTS, _CONGRUENT,                             *)
(* CURVE_COEFFICIENT_RESIDUE_DATA_UNIQUE), and at a rational place they are  *)
(* the canonical data (CURVE_COEFFICIENT_RESIDUE_DATA_RATIONAL).             *)
(* Uniformizers congruent modulo m_w^(M+2) give the same residue for poles   *)
(* of order at most M (CURVE_CANONICAL_RESIDUE_CLOSE_UNIFORMIZERS). On k(x), *)
(* k algebraically closed, the residues at the parameters x - a of G of      *)
(* degree at most -2 sum to 0, by partial fractions                          *)
(* (RATFUNC_RESIDUES_SUM_ZERO); and an adapted separating element exists     *)
(* (CURVE_ADAPTED_ELEMENT_EXISTS). The theorems on residues of differentials *)
(* with no residue theorem are here too.                                     *)
(*                                                                           *)
(* A family of residue data is R : (B->bool)->B->B->bool.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 80 theorems of this file are kept.  *)

needs "FLT/curvekahler.ml";;

(* ------------------------------------------------------------------------- *)
(* The constants: local, canonical and coefficient residue data, and         *)
(* the residue sum                                                           *)
(* ------------------------------------------------------------------------- *)

let curve_local_residue_data = new_definition
 `curve_local_residue_data (k:A ring,l:B ring) (h:A->B) (w:B->bool) (t:B)
                           (res:B->B->bool) <=>
        let m = {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} in
        let q = quotient_ring (subring_generated l w) m in
        (!x. x IN ring_carrier l ==> res x IN ring_carrier q) /\
        (!x y. x IN ring_carrier l /\ y IN ring_carrier l
               ==> res(ring_add l x y) = ring_add q (res x) (res y)) /\
        (!c x. c IN ring_carrier k /\ x IN ring_carrier l
               ==> res(ring_mul l (h c) x) =
                   ring_mul q (ring_coset (subring_generated l w) m (h c))
                              (res x)) /\
        (!x. x IN w ==> res x = ring_0 q) /\
        (!x. x IN ring_carrier l /\ ring_mul l t x IN w
             ==> res x =
                 ring_coset (subring_generated l w) m (ring_mul l t x))`;;

let curve_canonical_residue_data = new_definition
 `curve_canonical_residue_data (k:A ring,l:B ring) (h:A->B) (w:B->bool) (t:B)
                               (res:B->B->bool) <=>
        curve_local_residue_data (k,l) h w t res /\
        !n. 1 <= n
            ==> res(ring_inv l (ring_pow l t (n + 1))) =
                ring_0(quotient_ring (subring_generated l w)
                        {y | y IN w /\
                             (y = ring_0 l \/ ~(ring_inv l y IN w))})`;;

let curve_residue_sum = new_definition
 `curve_residue_sum (k:A ring,l:B ring) (h:A->B) (R:(B->bool)->B->B->bool)
                    (om:(B->B)->bool) (a:(B->bool)->B) =
        ring_sum k {w | curve_place (k,l) h w}
         (\w. let m = {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} in
              algebra_trace
               (k,quotient_ring (subring_generated l w) m)
               (ring_coset (subring_generated l w) m o h)
               (R w (ring_mul l (a w)
                      (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                        om))))`;;

(* ------------------------------------------------------------------------- *)
(* Residue data unfolded; the residue field; elements of order 1             *)
(* ------------------------------------------------------------------------- *)

let CURVE_CANONICAL_RESIDUE_DATA_MAXIMAL = prove
 (`!k l (h:A->B) w t res m.
        curve_place (k,l) h w /\ maximal_ideal (subring_generated l w) m
        ==> (curve_canonical_residue_data (k,l) h w t res <=>
             (!x. x IN ring_carrier l
                  ==> res x IN
                      ring_carrier(quotient_ring (subring_generated l w) m)) /\
             (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                    ==> res(ring_add l x y) =
                        ring_add (quotient_ring (subring_generated l w) m)
                         (res x) (res y)) /\
             (!c x. c IN ring_carrier k /\ x IN ring_carrier l
                    ==> res(ring_mul l (h c) x) =
                        ring_mul (quotient_ring (subring_generated l w) m)
                         (ring_coset (subring_generated l w) m (h c))
                         (res x)) /\
             (!x. x IN w
                  ==> res x =
                      ring_0(quotient_ring (subring_generated l w) m)) /\
             (!x. x IN ring_carrier l /\ ring_mul l t x IN w
                  ==> res x =
                      ring_coset (subring_generated l w) m
                       (ring_mul l t x)) /\
             (!n. 1 <= n
                  ==> res(ring_inv l (ring_pow l t (n + 1))) =
                      ring_0(quotient_ring (subring_generated l w) m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[curve_canonical_residue_data; curve_local_residue_data;
              LET_DEF; LET_END_DEF; GSYM CONJ_ASSOC]);;

(* The residue field of a place and the class map                            *)
let CURVE_RESIDUE_CLASS = prove
 (`!k l (h:A->B) w m.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        maximal_ideal (subring_generated l w) m
        ==> field(quotient_ring (subring_generated l w) m) /\
            m SUBSET w /\
            (!x. x IN w
                 ==> ring_coset (subring_generated l w) m x IN
                     ring_carrier(quotient_ring (subring_generated l w) m)) /\
            (!x y. x IN w /\ y IN w
                   ==> ring_coset (subring_generated l w) m
                        (ring_add l x y) =
                       ring_add (quotient_ring (subring_generated l w) m)
                        (ring_coset (subring_generated l w) m x)
                        (ring_coset (subring_generated l w) m y)) /\
            (!x y. x IN w /\ y IN w
                   ==> ring_coset (subring_generated l w) m
                        (ring_mul l x y) =
                       ring_mul (quotient_ring (subring_generated l w) m)
                        (ring_coset (subring_generated l w) m x)
                        (ring_coset (subring_generated l w) m y)) /\
            ring_coset (subring_generated l w) m (ring_1 l) =
            ring_1(quotient_ring (subring_generated l w) m) /\
            (!x. x IN w
                 ==> (ring_coset (subring_generated l w) m x =
                      ring_0(quotient_ring (subring_generated l w) m) <=>
                      x IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `m:B->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `m:B->bool`; `x:B`]
    RING_COSET_EQ_IDEAL) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

(* An element of order 1 and its inverse                                     *)
let CURVE_ORD_ONE_INV = prove
 (`!k l (h:A->B) w t.
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1
        ==> t IN w /\ ~(t = ring_0 l) /\
            ring_inv l t IN ring_carrier l /\ ~(ring_inv l t = ring_0 l) /\
            curve_ord l w (ring_inv l t) = --(&1) /\
            ~(ring_inv l t IN w) /\
            ring_mul l t (ring_inv l t) = ring_1 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `curve_ord l w (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN INT_ARITH_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_inv l (t:B)`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* For t of order 1: t w is in m, and t^-1 m is in w                         *)
let CURVE_ORD_ONE_MUL_IDEAL = prove
 (`!k l (h:A->B) w m t x.
        curve_place (k,l) h w /\ maximal_ideal (subring_generated l w) m /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\ x IN w
        ==> ring_mul l t x IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_ORD_ONE_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:B) IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`; `t:B`] CURVE_PLACE_IDEAL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Canonical data exist at every place                                       *)
(* ------------------------------------------------------------------------- *)

(* A proof-local copy of Library/representations.ml MODULE_SPAN_INTER_       *)
(* DISJOINT_INDEPENDENT (that file is outside the closure): the spans of     *)
(* disjoint parts of an independent set meet in 0                            *)
let SUBMODULE_SPAN_DISJOINT_INTER_ZERO = prove
 (`!r G (e:A->B->B) s t.
        field r /\ module r (G,e) /\ module_independent r (G,e) (s UNION t) /\
        DISJOINT s t
        ==> module_span r (G,e) s INTER module_span r (G,e) t = {group_id G}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SING_SUBSET; IN_INTER] THEN
    SUBGOAL_THEN `!u. group_id G IN module_span r (G,e:A->B->B) u`
     (fun th -> REWRITE_TAC[th]) THEN
    GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `module_span r (G,e:A->B->B) u`] SUBMODULE_CLOSED) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!c. FINITE c
        ==> c SUBSET (t:B->bool)
            ==> !x:B. x IN module_span r (G,e:A->B->B) s /\
                      x IN module_span r (G,e) c
                      ==> x = group_id G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{}:B->bool`;
                     `{group_id G:B}`] MODULE_SPAN_MINIMAL) THEN
      ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:B`; `c:B->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(x:B) IN module_span r (G,e:A->B->B) c` THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G /\ ~((y:B) IN s UNION c)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`;
                   `y:B`; `x:B`] MODULE_SPAN_EXCHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN module_span r (G,e:A->B->B) (s UNION c)`
    MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
       `(y:B) IN t ==> t SUBSET u ==> y IN u`) o check (fun th ->
         concl th =
         `(y:B) IN module_span (r:A ring) (G,e:A->B->B) ((x:B) INSERT c)`))
      THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_INSERT] THEN
      X_GEN_TAC `z:B` THEN STRIP_TAC THENL
       [ASM_MESON_TAC[MODULE_SPAN_MONO; SUBSET; SUBSET_UNION];
        MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_independent r (G,e:A->B->B) ((y:B) INSERT (s UNION c))`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_INDEPENDENT_MONO THEN
      EXISTS_TAC `(s:B->bool) UNION t` THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_INDEPENDENT_MATROID; MATROID_INDEPENDENT_INSERT;
                 MODULE_MATROID] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_SING] THEN X_GEN_TAC `x:B` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `t:B->bool`; `x:B`]
    MODULE_SPAN_FINITARY) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* A complement of span b containing u, for b UNION u independent            *)
let SUBMODULE_COMPLEMENT_SUPERSET = prove
 (`!r G (e:A->B->B) b u.
        field r /\ module r (G,e) /\
        module_independent r (G,e) (b UNION u) /\ DISJOINT b u
        ==> ?c. submodule r (G,e) c /\ u SUBSET c /\
                module_span r (G,e) b INTER c = {group_id G} /\
                group_setmul G (module_span r (G,e) b) c = group_carrier G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b UNION u:B->bool`]
    MODULE_INDEPENDENT_EXTENDS_TO_BASIS) THEN
  ASM_REWRITE_TAC[module_basis] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(d:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `b UNION (d DIFF b) = d:B->bool` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `module_span r (G,e:A->B->B) (d DIFF b)` THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `d DIFF b:B->bool` THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM SET_TAC[];
    MATCH_MP_TAC SUBMODULE_SPAN_DISJOINT_INTER_ZERO THEN
    ASM_REWRITE_TAC[SET_RULE `DISJOINT (b:B->bool) (d DIFF b)`];
    ASM_SIMP_TAC[GSYM MODULE_SPAN_UNION]]);;

(* The elements x with z x in w form a k-subspace of l                       *)
let CURVE_SUBMODULE_MUL_PREIMAGE = prove
 (`!k l (h:A->B) w z.
        ring_homomorphism(k,l) h /\ w subring_of l /\
        (!c. c IN ring_carrier k ==> h c IN w) /\ z IN ring_carrier l
        ==> submodule k (ring_additive_group l,(\a x. ring_mul l (h a) x))
                      {x | x IN ring_carrier l /\ ring_mul l z x IN w}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP; SUBSET;
              IN_ELIM_THM] THEN
  SIMP_TAC[] THEN
  ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL; RING_MUL_RZERO;
               RING_MUL_RNEG; RING_ADD_LDISTRIB; IN_SUBRING_0;
               IN_SUBRING_NEG; IN_SUBRING_ADD] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `z:B`; `(h:A->B) a`; `x:B`]
   (RING_RULE `!r (z:B) u x. ring_mul r z (ring_mul r u x) =
                             ring_mul r u (ring_mul r z x)`)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[]);;

(* Membership of t^a t^-b in w, for t of order 1                             *)
let CURVE_ORD_ONE_POW_INV = prove
 (`!k l (h:A->B) w t a b.
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1
        ==> ring_mul l (ring_pow l t a) (ring_inv l (ring_pow l t b)) IN
            ring_carrier l /\
            (ring_mul l (ring_pow l t a) (ring_inv l (ring_pow l t b)) IN w <=>
             b <= a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_ORD_ONE_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. ring_pow l (t:B) j IN ring_carrier l /\
        ~(ring_pow l t j = ring_0 l) /\
        curve_ord l w (ring_pow l t j) = &j`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `j:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l (ring_pow l (t:B) b) IN ring_carrier l /\
    ~(ring_inv l (ring_pow l t b) = ring_0 l) /\
    curve_ord l w (ring_inv l (ring_pow l t b)) = --(&b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_pow l (t:B) b`] CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l t a) (ring_inv l (ring_pow l (t:B) b)) IN
    ring_carrier l /\
    ~(ring_mul l (ring_pow l t a) (ring_inv l (ring_pow l (t:B) b)) =
      ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_mul l (ring_pow l t a)
                   (ring_inv l (ring_pow l (t:B) b))`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_pow l (t:B) a`; `ring_inv l (ring_pow l (t:B) b)`]
    CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&0:int <= x + --y <=> y <= x`; INT_OF_NUM_LE]);;

(* The t^-(n+1), n >= 1, are k-independent over any independent subset b     *)
(* of S = {x | t x in w}: t^-(N+1) is outside the span of b and the earlier  *)
(* ones, which lies in the subspace t^-N O_w                                 *)
let CURVE_INVERSE_POWERS_INDEPENDENT = prove
 (`!k l (h:A->B) w t b.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        b SUBSET {x | x IN ring_carrier l /\ ring_mul l t x IN w} /\
        module_independent k
         (ring_additive_group l,(\a x. ring_mul l (h a) x)) b
        ==> module_independent k
             (ring_additive_group l,(\a x. ring_mul l (h a) x))
             (b UNION IMAGE (\n. ring_inv l (ring_pow l t (n + 1)))
                            {n:num | 1 <= n})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_ORD_ONE_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_additive_group(l:B ring)`;
                 `\a x. ring_mul l ((h:A->B) a) (x:B)`] MODULE_MATROID) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `module_independent k
     (ring_additive_group l,(\a x. ring_mul l ((h:A->B) a) x)) b` THEN
  ASM_SIMP_TAC[MODULE_INDEPENDENT_MATROID] THEN DISCH_TAC THEN
  ABBREV_TAC
   `mm = module_matroid k
          (ring_additive_group l,(\a x. ring_mul l ((h:A->B) a) (x:B)))` THEN
  SUBGOAL_THEN
   `!N. matroid_independent mm
         (b UNION IMAGE (\n. ring_inv l (ring_pow l (t:B) (n + 1)))
                        {n:num | 1 <= n /\ n <= N})`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [SUBGOAL_THEN `{n:num | 1 <= n /\ n <= 0} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ARITH_TAC;
        ASM_REWRITE_TAC[IMAGE_CLAUSES; UNION_EMPTY]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{n:num | 1 <= n /\ n <= SUC N} = SUC N INSERT {n | 1 <= n /\ n <= N}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IMAGE_CLAUSES;
                SET_RULE `(b:B->bool) UNION (x INSERT s) =
                          x INSERT (b UNION s)`;
                MATROID_INDEPENDENT_INSERT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_POW]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `module_span k (ring_additive_group l,(\a x. ring_mul l ((h:A->B) a) x))
       (b UNION IMAGE (\n. ring_inv l (ring_pow l (t:B) (n + 1)))
                      {n:num | 1 <= n /\ n <= N}) SUBSET
      {x | x IN ring_carrier l /\ ring_mul l (ring_pow l t (SUC N)) x IN w}`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_SUBMODULE_MUL_PREIMAGE THEN
        ASM_SIMP_TAC[RING_POW];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_UNION; IN_IMAGE; IN_ELIM_THM;
                  RING_ADDITIVE_GROUP] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THENL
       [MP_TAC(ISPEC `x:B` (REWRITE_RULE[SUBSET; IN_ELIM_THM] (ASSUME
          `(b:B->bool) SUBSET
           {x | x IN ring_carrier l /\ ring_mul l t x IN w}`))) THEN
        ASM_REWRITE_TAC[ring_pow] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; `t:B`; `ring_pow l (t:B) N`; `x:B`]
         (RING_RULE `!r (a:B) b c. ring_mul r (ring_mul r a b) c =
                                   ring_mul r b (ring_mul r a c)`)) THEN
        ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                       `SUC N`; `x' + 1`] CURVE_ORD_ONE_POW_INV) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RING_INV; RING_POW] THEN
        UNDISCH_TAC `x' <= (N:num)` THEN ARITH_TAC];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_inv l (ring_pow l (t:B) (SUC N + 1))`)
          THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                     `SUC N`; `SUC N + 1`] CURVE_ORD_ONE_POW_INV) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `~(SUC N + 1 <= SUC N)`]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [MATROID_INDEPENDENT_FINITARY] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[RING_INV; RING_POW] THEN
    MP_TAC(REWRITE_RULE[SUBSET; IN_ELIM_THM] (ASSUME
     `(b:B->bool) SUBSET
      {x | x IN ring_carrier l /\ ring_mul l t x IN w}`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. ring_inv l (ring_pow l (t:B) (n + 1))`;
                 `{n:num | 1 <= n}`;
                 `s INTER IMAGE (\n. ring_inv l (ring_pow l (t:B) (n + 1)))
                                {n:num | 1 <= n}`] FINITE_SUBSET_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_FINITE] o
    check (fun th -> concl th = `FINITE(K:num->bool)`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC MATROID_INDEPENDENT_MONO THEN
  EXISTS_TAC
   `b UNION IMAGE (\n. ring_inv l (ring_pow l (t:B) (n + 1)))
                  {n:num | 1 <= n /\ n <= N}` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_UNION] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:B) IN b` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(x:B) IN s INTER IMAGE (\n. ring_inv l (ring_pow l (t:B) (n + 1)))
                           {n:num | 1 <= n}`
  MP_TAC THENL
   [REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o GEN_REWRITE_RULE I [SUBSET] o
      check (fun th -> try lhand(concl th) = `s:B->bool`
                       with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[IN_UNION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `K SUBSET {n:num | 1 <= n}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* A k-complement c of S = {x | t x in w} in l containing every t^-(n+1),    *)
(* n >= 1 (a basis of S with the t^-(n+1), extended to a basis of l)         *)
let CURVE_RESIDUE_COMPLEMENT = prove
 (`!k l (h:A->B) w t.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1
        ==> ?c. submodule k (ring_additive_group l,(\a x. ring_mul l (h a) x))
                          c /\
                (!n. 1 <= n ==> ring_inv l (ring_pow l t (n + 1)) IN c) /\
                (!x. x IN c /\ ring_mul l t x IN w ==> x = ring_0 l) /\
                (!x. x IN ring_carrier l
                     ==> ?s y. s IN ring_carrier l /\ ring_mul l t s IN w /\
                               y IN c /\ x = ring_add l s y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_ORD_ONE_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_SUBMODULE_MUL_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_additive_group(l:B ring)`;
                 `\a x. ring_mul l ((h:A->B) a) (x:B)`] MODULE_MATROID) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`module_matroid k
      (ring_additive_group l,(\a x. ring_mul l ((h:A->B) a) (x:B)))`;
    `{x | x IN ring_carrier l /\ ring_mul l t x IN (w:B->bool)}`]
   MATROID_SUBSET_CONTAINS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_span k (ring_additive_group l,(\a x. ring_mul l ((h:A->B) a) x))
     {x | x IN ring_carrier l /\ ring_mul l t x IN w} =
    {x | x IN ring_carrier l /\ ring_mul l t x IN (w:B->bool)}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_independent k
     (ring_additive_group l,(\a x. ring_mul l ((h:A->B) a) x)) b`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_INDEPENDENT_MATROID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `b:B->bool`] CURVE_INVERSE_POWERS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `DISJOINT (b:B->bool)
     (IMAGE (\n. ring_inv l (ring_pow l (t:B) (n + 1))) {n:num | 1 <= n})`
  ASSUME_TAC THENL
   [REWRITE_TAC[SET_RULE
     `DISJOINT (b:B->bool) (IMAGE (f:num->B) s) <=>
      !n. n IN s ==> ~(f n IN b)`; IN_ELIM_THM] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(n + 1 <= 1)` ASSUME_TAC THENL
     [UNDISCH_TAC `1 <= n` THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPEC `ring_inv l (ring_pow l (t:B) (n + 1))`
     (REWRITE_RULE[SUBSET; IN_ELIM_THM] (ASSUME
       `(b:B->bool) SUBSET
        {x | x IN ring_carrier l /\ ring_mul l t x IN w}`))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `1`; `n + 1`] CURVE_ORD_ONE_POW_INV) THEN
    ASM_SIMP_TAC[RING_POW_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_additive_group(l:B ring)`;
                 `\a x. ring_mul l ((h:A->B) a) (x:B)`; `b:B->bool`;
                 `IMAGE (\n. ring_inv l (ring_pow l (t:B) (n + 1)))
                        {n:num | 1 <= n}`]
    SUBMODULE_COMPLEMENT_SUPERSET) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:B->bool` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `IMAGE (\n. ring_inv l (ring_pow l (t:B) (n + 1))) {n:num | 1 <= n}
      SUBSET c` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_additive_group(l:B ring)`;
                     `\a x. ring_mul l ((h:A->B) a) (x:B)`; `c:B->bool`]
        SUBMODULE_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `{x | x IN ring_carrier l /\ ring_mul l t x IN w} INTER c =
      {ring_0 (l:B ring)}` THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `group_setmul (ring_additive_group l)
       {x | x IN ring_carrier l /\ ring_mul l t x IN w} c =
      ring_carrier (l:B ring)` THEN
    REWRITE_TAC[group_setmul; RING_ADDITIVE_GROUP; EXTENSION;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

(* At every place of any field extension; any t of order 1                   *)
let CURVE_CANONICAL_RESIDUE_DATA_EXISTS = prove
 (`!k l (h:A->B) w t.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ curve_ord l w t = &1
        ==> ?res. curve_canonical_residue_data (k,l) h w t res`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_RESIDUE_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "inv")
       (CONJUNCTS_THEN2 (LABEL_TAC "zero") (LABEL_TAC "decomp"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:B->bool`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_RESIDUE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_ORD_ONE_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
     (fun th -> concl th = `(w:B->bool) SUBSET ring_carrier l`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_additive_group(l:B ring)`;
                 `\a x. ring_mul l ((h:A->B) a) (x:B)`; `c:B->bool`]
    SUBMODULE_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      MODULE_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module];
    ALL_TAC] THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. (x:B) IN w
        ==> ring_coset (subring_generated l w) m (ring_mul l t x) =
            ring_0(quotient_ring (subring_generated l w) m)`
  (LABEL_TAC "cz") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul l t (x:B) IN w` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC CURVE_ORD_ONE_MUL_IDEAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `w:B->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = \x:B. @s. s IN ring_carrier l /\ ring_mul l t s IN w /\
                  ?y. y IN c /\ x = ring_add l s y` THEN
  SUBGOAL_THEN
   `!x s y. s IN ring_carrier l /\ ring_mul l t s IN w /\ y IN c /\
            x = ring_add l s y
            ==> (P:B->B) x = s`
  (LABEL_TAC "P") THENL
   [SUBGOAL_THEN
     `!s y s' y'. s IN ring_carrier (l:B ring) /\ ring_mul l t s IN w /\
                  y IN c /\
                  s' IN ring_carrier l /\ ring_mul l t s' IN w /\ y' IN c /\
                  ring_add l s y = ring_add l s' y'
                  ==> s = s'`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier l /\ (y':B) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `s:B`; `s':B`] RING_SUB_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REMOVE_THEN "zero" MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `s:B`; `y:B`; `s':B`; `y':B`]
         (RING_RULE
           `!r (s:B) y s' y'.
              ring_add r s y = ring_add r s' y'
              ==> ring_sub r s s' = ring_add r y' (ring_neg r y)`)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[RING_SUB_LDISTRIB; IN_SUBRING_SUB]];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "P" THEN BETA_TAC THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `s':B` THEN BETA_TAC THEN
    EQ_TAC THENL
     [STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`y':B`; `y:B`] THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "zero" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l
        ==> (P:B->B) x IN ring_carrier l /\ ring_mul l t (P x) IN w /\
            ring_sub l x (P x) IN c`
  (LABEL_TAC "Pin") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "decomp" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:B) IN ring_carrier l`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `y:B`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "P" (MP_TAC o SPECL [`x:B`; `s:B`; `y:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B`; `y:B`]
     (RING_RULE `!r (s:B) y. ring_sub r (ring_add r s y) s = y`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x:B. ring_coset (subring_generated l w) m (ring_mul l t ((P:B->B) x))`
       THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `\x:B. ring_coset (subring_generated l w) m
                         (ring_mul l t ((P:B->B) x))`;
                 `m:B->bool`] CURVE_CANONICAL_RESIDUE_DATA_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "Pin" (MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "Pin" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:B) IN ring_carrier l`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:B) IN ring_carrier l`))) THEN
    SUBGOAL_THEN
     `(P:B->B) (ring_add l x y) = ring_add l (P x) (P y)`
    SUBST1_TAC THENL
     [USE_THEN "P" MATCH_MP_TAC THEN
      EXISTS_TAC `ring_add l (ring_sub l x ((P:B->B) x))
                             (ring_sub l y (P y))` THEN
      ASM_SIMP_TAC[RING_ADD; RING_ADD_LDISTRIB; IN_SUBRING_ADD] THEN
      MP_TAC(ISPECL [`l:B ring`; `x:B`; `y:B`; `(P:B->B) x`; `(P:B->B) y`]
       (RING_RULE `!r (x:B) y a b.
          ring_add r x y =
          ring_add r (ring_add r a b)
                     (ring_add r (ring_sub r x a) (ring_sub r y b))`)) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_ADD_LDISTRIB]];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "Pin" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:B) IN ring_carrier l`))) THEN
    SUBGOAL_THEN `(h:A->B) a IN w /\ (h:A->B) a IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l t (ring_mul l ((h:A->B) a) (P x)) =
      ring_mul l (h a) (ring_mul l t ((P:B->B) x))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `t:B`; `(h:A->B) a`; `(P:B->B) x`]
       (RING_RULE `!r (z:B) u x. ring_mul r z (ring_mul r u x) =
                                 ring_mul r u (ring_mul r z x)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:B->B) (ring_mul l ((h:A->B) a) x) = ring_mul l (h a) (P x)`
    SUBST1_TAC THENL
     [USE_THEN "P" MATCH_MP_TAC THEN
      EXISTS_TAC `ring_mul l ((h:A->B) a) (ring_sub l x ((P:B->B) x))` THEN
      ASM_SIMP_TAC[RING_MUL; IN_SUBRING_MUL] THEN
      MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`; `x:B`; `(P:B->B) x`]
       (RING_RULE `!r (u:B) x p.
          ring_mul r u x =
          ring_add r (ring_mul r u p) (ring_mul r u (ring_sub r x p))`)) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ ring_mul l t x IN w`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
         (fun th -> concl th = `(w:B->bool) SUBSET ring_carrier l`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(P:B->B) x = x` SUBST1_TAC THENL
     [USE_THEN "P" MATCH_MP_TAC THEN EXISTS_TAC `ring_0 l:B` THEN
      ASM_SIMP_TAC[RING_ADD_RZERO];
      USE_THEN "cz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "P" MATCH_MP_TAC THEN EXISTS_TAC `ring_0 l:B` THEN
    ASM_SIMP_TAC[RING_ADD_RZERO];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(P:B->B) (ring_inv l (ring_pow l t (n + 1))) = ring_0 l`
    SUBST1_TAC THENL
     [USE_THEN "P" MATCH_MP_TAC THEN
      EXISTS_TAC `ring_inv l (ring_pow l (t:B) (n + 1))` THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_ADD_LZERO; RING_INV;
                   RING_POW];
      USE_THEN "cz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Residues of differentials                                                 *)
(* ------------------------------------------------------------------------- *)

(* Conversely, y in w is h(eval y) or close to it                            *)
let CURVE_EVAL_CLOSE = prove
 (`!k l (h:A->B) w y.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ y IN w
        ==> y = h(curve_eval (k,l) h w y) \/
            &0 < curve_ord l w (ring_sub l y (h(curve_eval (k,l) h w y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `y = (h:A->B)(curve_eval (k,l) h w y)` THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISJ2_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`;
                 `curve_eval (k,l) (h:A->B) w y`] CURVE_EVAL_EQ_CONST) THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
     (fun th -> concl th = `(w:B->bool) SUBSET ring_carrier l`)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding the residue predicates                                          *)
(* ------------------------------------------------------------------------- *)

(* The five clauses of local residue data, m and the residue field named     *)
let CURVE_LOCAL_RESIDUE_DATA_CLAUSES = prove
 (`!k l (h:A->B) w t res m qr.
        curve_local_residue_data (k,l) h w t res /\
        m = {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} /\
        qr = quotient_ring (subring_generated l w) m
        ==> (!x. x IN ring_carrier l ==> res x IN ring_carrier qr) /\
            (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                   ==> res(ring_add l x y) = ring_add qr (res x) (res y)) /\
            (!c x. c IN ring_carrier k /\ x IN ring_carrier l
                   ==> res(ring_mul l (h c) x) =
                       ring_mul qr (ring_coset (subring_generated l w) m (h c))
                                   (res x)) /\
            (!x. x IN w ==> res x = ring_0 qr) /\
            (!x. x IN ring_carrier l /\ ring_mul l t x IN w
                 ==> res x =
                     ring_coset (subring_generated l w) m (ring_mul l t x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[curve_local_residue_data] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF]);;

(* Canonical residue data: the local clauses and the poles of order n + 1    *)
let CURVE_CANONICAL_RESIDUE_DATA_CLAUSES = prove
 (`!k l (h:A->B) w t res m qr.
        curve_canonical_residue_data (k,l) h w t res /\
        m = {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} /\
        qr = quotient_ring (subring_generated l w) m
        ==> curve_local_residue_data (k,l) h w t res /\
            (!x. x IN ring_carrier l ==> res x IN ring_carrier qr) /\
            (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                   ==> res(ring_add l x y) = ring_add qr (res x) (res y)) /\
            (!c x. c IN ring_carrier k /\ x IN ring_carrier l
                   ==> res(ring_mul l (h c) x) =
                       ring_mul qr (ring_coset (subring_generated l w) m (h c))
                                   (res x)) /\
            (!x. x IN w ==> res x = ring_0 qr) /\
            (!x. x IN ring_carrier l /\ ring_mul l t x IN w
                 ==> res x =
                     ring_coset (subring_generated l w) m (ring_mul l t x)) /\
            (!n. 1 <= n
                 ==> res(ring_inv l (ring_pow l t (n + 1))) = ring_0 qr)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[curve_canonical_residue_data] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `res:B->B->bool`; `m:B->bool`; `qr:(B->bool)ring`]
    CURVE_LOCAL_RESIDUE_DATA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Orders, w and m_w                                                         *)
(* ------------------------------------------------------------------------- *)

(* The residue field of a place: classes of elements of w, equal classes     *)
let CURVE_RESIDUE_FIELD_BASICS = prove
 (`!k l (h:A->B) w m.
        curve_place (k,l) h w /\
        m = {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}
        ==> maximal_ideal (subring_generated l w) m /\
            ring_ideal (subring_generated l w) m /\
            ring_carrier(subring_generated l w) = w /\
            (!x. x IN w
                 ==> ring_coset (subring_generated l w) m x IN
                     ring_carrier(quotient_ring (subring_generated l w) m)) /\
            (!x y. x IN w /\ y IN w
                   ==> (ring_coset (subring_generated l w) m x =
                        ring_coset (subring_generated l w) m y <=>
                        ring_sub l x y IN m))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l w) = (w:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (w:B->bool)`;
                   `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
                   `x:B`; `y:B`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED]]);;

(* Membership in w through the order (0 included)                            *)
let CURVE_PLACE_MEM_ORD_ZERO = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w
        ==> (x IN w <=>
             x IN ring_carrier l /\ (x = ring_0 l \/ &0 <= curve_ord l w x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISJ2_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[]]);;

(* Membership in the maximal ideal through the order (0 included)            *)
let CURVE_PLACE_MAXIMAL_MEM_ORD = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w
        ==> (x IN {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} <=>
             x IN ring_carrier l /\ (x = ring_0 l \/ &1 <= curve_ord l w x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ASM_CASES_TAC `(x:B) IN w` THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
          `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`; `x:B`]
       CURVE_PLACE_IDEAL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` (fun th -> REWRITE_TAC[th]) THENL
     [ASM SET_TAC[]; REWRITE_TAC[INT_ARITH `!x:int. &0 < x <=> &1 <= x`]];
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_PLACE_MEM_ORD_ZERO) THEN
    ASM_REWRITE_TAC[] THEN
    MESON_TAC[INT_ARITH `!x:int. &1 <= x ==> &0 <= x`]]);;

(* Powers of an element of order 1 and their inverses                        *)
let CURVE_ORD_ONE_POW = prove
 (`!k l (h:A->B) w t n.
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1
        ==> ring_pow l t n IN ring_carrier l /\
            ~(ring_pow l t n = ring_0 l) /\
            curve_ord l w (ring_pow l t n) = &n /\
            ring_inv l (ring_pow l t n) IN ring_carrier l /\
            ~(ring_inv l (ring_pow l t n) = ring_0 l) /\
            curve_ord l w (ring_inv l (ring_pow l t n)) = --(&n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `~(t = ring_0 (l:B ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CURVE_ORD_0]) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_pow l (t:B) n`] CURVE_ORD_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `t:B`; `n:num`] CURVE_ORD_POW) THEN
  ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_POW_EQ_0; FIELD_INV_EQ_0] THEN
  REWRITE_TAC[INT_MUL_RID] THEN SIMP_TAC[]);;

(* Order bounds of the form x = 0 or N <= ord x: weakening                   *)
let CURVE_ORD_BOUND_MONO = prove
 (`!(l:B ring) w x (M:int) (N:int).
        (x = ring_0 l \/ N <= curve_ord l w x) /\ M <= N
        ==> x = ring_0 l \/ M <= curve_ord l w x`,
  MESON_TAC[INT_LE_TRANS]);;

(* Order bounds: products                                                    *)
let CURVE_ORD_BOUND_MUL = prove
 (`!k l (h:A->B) w (M:int) (N:int) (P:int) x y.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ y IN ring_carrier l /\
        (x = ring_0 l \/ M <= curve_ord l w x) /\
        (y = ring_0 l \/ N <= curve_ord l w y) /\ P <= M + N
        ==> ring_mul l x y = ring_0 l \/ P <= curve_ord l w (ring_mul l x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC CURVE_ORD_BOUND_MONO THEN EXISTS_TAC `M + N:int` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]);;

(* Order bounds: sums                                                        *)
let CURVE_ORD_BOUND_ADD = prove
 (`!k l (h:A->B) w (M:int) (N:int) (P:int) x y.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ y IN ring_carrier l /\
        (x = ring_0 l \/ M <= curve_ord l w x) /\
        (y = ring_0 l \/ N <= curve_ord l w y) /\ P <= M /\ P <= N
        ==> ring_add l x y = ring_0 l \/ P <= curve_ord l w (ring_add l x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC CURVE_APPROX_NEAR_ADD THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC CURVE_ORD_BOUND_MONO THEN ASM_MESON_TAC[]);;

(* Order bounds: elements of known order                                     *)
let CURVE_ORD_BOUND_OF_ORD = prove
 (`!(l:B ring) w x (M:int) (N:int).
        curve_ord l w x = N /\ M <= N
        ==> x = ring_0 l \/ M <= curve_ord l w x`,
  MESON_TAC[]);;

(* t^n y lies in w exactly when y = 0 or -n <= ord y                         *)
let CURVE_ORD_ONE_POW_MUL_IN_EQ = prove
 (`!k l (h:A->B) w t n y.
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\ y IN ring_carrier l
        ==> (ring_mul l (ring_pow l t n) y IN w <=>
             y = ring_0 l \/ --(&n) <= curve_ord l w y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `n:num`] CURVE_ORD_ONE_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CURVE_PLACE_MEM_ORD_ZERO th]) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  ASM_CASES_TAC `y = ring_0 (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_pow l (t:B) n`; `y:B`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* Removing c t^-(n+1) with c = t^(n+1) y mod m_w lowers the pole order      *)
let CURVE_POLE_ORDER_STEP = prove
 (`!k l (h:A->B) w t n y c.
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\ y IN ring_carrier l /\ c IN ring_carrier l /\
        (ring_sub l (ring_mul l (ring_pow l t (n + 1)) y) c = ring_0 l \/
         &1 <= curve_ord l w
                (ring_sub l (ring_mul l (ring_pow l t (n + 1)) y) c))
        ==> ring_mul l (ring_pow l t n)
             (ring_sub l y (ring_mul l c (ring_inv l (ring_pow l t (n + 1)))))
            IN w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `n + 1`] CURVE_ORD_ONE_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `n:num`] CURVE_ORD_ONE_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub l y (ring_mul l c (ring_inv l (ring_pow l t (n + 1)))) =
    ring_mul l (ring_sub l (ring_mul l (ring_pow l t (n + 1)) y) c)
               (ring_inv l (ring_pow l (t:B) (n + 1)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `ring_pow l (t:B) (n + 1)`]
      FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r (a:B) b y c. ring_mul r a b = ring_1 r
                      ==> ring_sub r y (ring_mul r c b) =
                          ring_mul r (ring_sub r (ring_mul r a y) c) b`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CURVE_PLACE_MEM_ORD_ZERO th]) THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `&n:int`; `&1 + --(&(n + 1)):int`] CURVE_ORD_BOUND_MUL)
                           THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW; RING_INV; INT_LE_REFL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                         `&1:int`; `--(&(n + 1)):int`] CURVE_ORD_BOUND_MUL)
                             THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW; RING_INV; INT_LE_REFL];
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC]);;

(* Residue data ignore a summand with residue 0                              *)
let CURVE_LOCAL_RESIDUE_SPLIT = prove
 (`!k l (h:A->B) w t res m qr x z.
        curve_local_residue_data (k,l) h w t res /\
        m = {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} /\
        qr = quotient_ring (subring_generated l w) m /\
        x IN ring_carrier l /\ z IN ring_carrier l /\ res z = ring_0 qr
        ==> res x = res(ring_sub l x z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `res:B->B->bool`; `m:B->bool`; `qr:(B->bool)ring`]
    CURVE_LOCAL_RESIDUE_DATA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x = ring_add l z (ring_sub l x (z:B))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [MATCH_MP_TAC(RING_RULE `!r (a:B) y. y = ring_add r a (ring_sub r y a)`)
       THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB] THEN MATCH_MP_TAC RING_ADD_LZERO THEN
  ASM_SIMP_TAC[RING_SUB]);;

(* A unit plus an element of m_w is a unit                                   *)
let CURVE_ORD_ZERO_ADD = prove
 (`!k l (h:A->B) w x y.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ ~(x = ring_0 l) /\
        curve_ord l w x = &0 /\ y IN ring_carrier l /\
        (y = ring_0 l \/ &1 <= curve_ord l w y)
        ==> ~(ring_add l x y = ring_0 l) /\
            curve_ord l w (ring_add l x y) = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_CASES_TAC `y = ring_0 (l:B ring)` THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= curve_ord l w (y:B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w (ring_add l x y) = curve_ord l w (x:B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_ORD_ADD_STRICT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_ADD_EQ_0] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_ORD_NEG) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Close uniformizers                                                        *)
(* ------------------------------------------------------------------------- *)

(* Close uniformizers: t'^j - t^j has order at least M + 1 + j               *)
let CURVE_ORD_ONE_POW_CLOSE = prove
 (`!k l (h:A->B) w t t' M.
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1 /\
        t' IN ring_carrier l /\ curve_ord l w t' = &1 /\
        (ring_sub l t' t = ring_0 l \/
         &M + &2 <= curve_ord l w (ring_sub l t' t))
        ==> !j. ring_sub l (ring_pow l t' j) (ring_pow l t j) = ring_0 l \/
                &M + &1 + &j <=
                curve_ord l w (ring_sub l (ring_pow l t' j) (ring_pow l t j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_SUB_REFL; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `j:num`] CURVE_ORD_ONE_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub l (ring_pow l t' (SUC j)) (ring_pow l t (SUC j)) =
    ring_add l (ring_mul l t' (ring_sub l (ring_pow l t' j) (ring_pow l t j)))
               (ring_mul l (ring_pow l t j) (ring_sub l t' (t:B)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `!r (x:B) y a b.
        ring_sub r (ring_mul r x a) (ring_mul r y b) =
        ring_add r (ring_mul r x (ring_sub r a b))
                   (ring_mul r b (ring_sub r x y))`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `&1 + &M + &1 + &j:int`; `&j + &M + &2:int`]
    CURVE_ORD_BOUND_ADD) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                         `&1:int`; `&M + &1 + &j:int`] CURVE_ORD_BOUND_MUL)
                             THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; INT_LE_REFL];
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                         `&j:int`; `&M + &2:int`] CURVE_ORD_BOUND_MUL) THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; INT_LE_REFL];
    INT_ARITH_TAC;
    INT_ARITH_TAC]);;

(* Close uniformizers: t^-j - t'^-j has order at least M + 1 - j             *)
let CURVE_ORD_ONE_INV_POW_CLOSE = prove
 (`!k l (h:A->B) w t t' M j.
        curve_place (k,l) h w /\ t IN ring_carrier l /\ curve_ord l w t = &1 /\
        t' IN ring_carrier l /\ curve_ord l w t' = &1 /\
        (ring_sub l t' t = ring_0 l \/
         &M + &2 <= curve_ord l w (ring_sub l t' t))
        ==> ring_sub l (ring_inv l (ring_pow l t j))
                       (ring_inv l (ring_pow l t' j)) = ring_0 l \/
            &M + &1 - &j <=
            curve_ord l w (ring_sub l (ring_inv l (ring_pow l t j))
                                      (ring_inv l (ring_pow l t' j)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `t':B`; `M:num`] CURVE_ORD_ONE_POW_CLOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:num`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t':B`;
                 `j:num`] CURVE_ORD_ONE_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `j:num`] CURVE_ORD_ONE_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub l (ring_inv l (ring_pow l t j)) (ring_inv l (ring_pow l t' j)) =
    ring_mul l (ring_sub l (ring_pow l t' j) (ring_pow l t j))
     (ring_mul l (ring_inv l (ring_pow l t j))
                 (ring_inv l (ring_pow l (t':B) j)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `ring_pow l (t:B) j`] FIELD_MUL_RINV) THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_pow l (t':B) j`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r (a:B) b ia ib.
        ring_mul r b ib = ring_1 r ==> ring_mul r a ia = ring_1 r
        ==> ring_sub r ia ib =
            ring_mul r (ring_sub r b a) (ring_mul r ia ib)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `&M + &1 + &j:int`; `--(&j) + --(&j):int`]
    CURVE_ORD_BOUND_MUL) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW; RING_INV] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                         `--(&j):int`; `--(&j):int`] CURVE_ORD_BOUND_MUL) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; INT_LE_REFL];
    INT_ARITH_TAC]);;

(* Close uniformizers: canonical data agree on poles of order at most M      *)
let CURVE_CANONICAL_RESIDUE_CLOSE = prove
 (`!k l (h:A->B) w t t' res res' M.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        t' IN ring_carrier l /\ curve_ord l w t' = &1 /\
        (ring_sub l t' t = ring_0 l \/
         &M + &2 <= curve_ord l w (ring_sub l t' t)) /\
        curve_canonical_residue_data (k,l) h w t res /\
        curve_canonical_residue_data (k,l) h w t' res'
        ==> !y. y IN ring_carrier l /\
                (y = ring_0 l \/ --(&M) <= curve_ord l w y)
                ==> res y = res' y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!u:B. u IN w ==> u IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`
      THEN
  ABBREV_TAC `qr = quotient_ring (subring_generated l w) (m:B->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_RESIDUE_FIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t':B`;
                 `res':B->B->bool`; `m:B->bool`; `qr:(B->bool)ring`]
    CURVE_CANONICAL_RESIDUE_DATA_CLAUSES) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `res:B->B->bool`; `m:B->bool`; `qr:(B->bool)ring`]
    CURVE_CANONICAL_RESIDUE_DATA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "a1") (CONJUNCTS_THEN2 (LABEL_TAC "a2")
    (CONJUNCTS_THEN2 (LABEL_TAC "a3") (CONJUNCTS_THEN2 (LABEL_TAC "a4")
     (CONJUNCTS_THEN2 (LABEL_TAC "a5") (LABEL_TAC "a6"))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "b1") (CONJUNCTS_THEN2 (LABEL_TAC "b2")
    (CONJUNCTS_THEN2 (LABEL_TAC "b3") (CONJUNCTS_THEN2 (LABEL_TAC "b4")
     (CONJUNCTS_THEN2 (LABEL_TAC "b5") (LABEL_TAC "b6"))))))) THEN
  SUBGOAL_THEN
   `!j y. j <= M /\ y IN ring_carrier l /\ ring_mul l (ring_pow l t j) y IN w
          ==> (res:B->B->bool) y = res' y`
  ASSUME_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `y:B` THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `M:num`; `y:B`] CURVE_ORD_ONE_POW_MUL_IN_EQ) THEN
    ASM_REWRITE_TAC[]] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `y:B` THEN REWRITE_TAC[ring_pow] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:B) IN w` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_mul l (ring_1 l) (y:B) IN w` THEN
      ASM_SIMP_TAC[RING_MUL_LID];
      ALL_TAC] THEN
    USE_THEN "a4" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(y:B) IN w`)]) THEN
    USE_THEN "b4" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(y:B) IN w`)]);
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  ASM_CASES_TAC `j = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ONE]) THEN
    SUBGOAL_THEN `ring_mul l t (y:B) IN w` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_mul l (ring_pow l t 1) (y:B) IN w` THEN
      ASM_SIMP_TAC[RING_POW_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `y = ring_0 l \/ --(&1) <= curve_ord l w (y:B)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                     `1`; `y:B`] CURVE_ORD_ONE_POW_MUL_IN_EQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l (ring_sub l t' t) (y:B) IN m` ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CURVE_PLACE_MAXIMAL_MEM_ORD
          th]) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC] THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                           `&M + &2:int`; `--(&1):int`] CURVE_ORD_BOUND_MUL)
                               THEN
      ASM_SIMP_TAC[RING_SUB] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l t' (y:B) IN w` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul l t' (y:B) =
        ring_add l (ring_mul l t y) (ring_mul l (ring_sub l t' t) y)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r (t:B) t' y. ring_mul r t' y =
                ring_add r (ring_mul r t y)
                           (ring_mul r (ring_sub r t' t) y)`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `ring_mul l (ring_sub l t' t) (y:B) IN m` THEN
        EXPAND_TAC "m" THEN SIMP_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    USE_THEN "a5" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(y:B) IN ring_carrier l`)
            (ASSUME `ring_mul l t (y:B) IN w`))]) THEN
    USE_THEN "b5" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(y:B) IN ring_carrier l`)
            (ASSUME `ring_mul l t' (y:B) IN w`))]) THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_mul l t' y) (ring_mul l t y) =
      ring_mul l (ring_sub l t' t) (y:B)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r (t:B) t' y. ring_sub r (ring_mul r t' y) (ring_mul r t y) =
                       ring_mul r (ring_sub r t' t) y`) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= j /\ j <= M` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD1]) THEN
  ABBREV_TAC `a = curve_eval (k,l) (h:A->B) w
                   (ring_mul l (ring_pow l t (j + 1)) y)` THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\
    ring_sub l (h a) (ring_mul l (ring_pow l t (j + 1)) y) IN (m:B->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
    MATCH_MP_TAC CURVE_EVAL_IN_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN w /\ h a IN ring_carrier l` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t':B`;
                 `j + 1`] CURVE_ORD_ONE_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `j + 1`] CURVE_ORD_ONE_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) a) (ring_inv l (ring_pow l t (j + 1))) IN
    ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated l w) m ((h:A->B) a) IN ring_carrier qr`
  ASSUME_TAC THENL [EXPAND_TAC "qr" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(res:B->B->bool)(ring_mul l ((h:A->B) a)
                       (ring_inv l (ring_pow l t (j + 1)))) = ring_0 qr`
  ASSUME_TAC THENL
   [USE_THEN "a3" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(a:A) IN ring_carrier k`)
            (ASSUME
              `ring_inv l (ring_pow l (t:B) (j + 1)) IN ring_carrier l`))])
    THEN
    USE_THEN "a6" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `1 <= j`)]) THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(res':B->B->bool)(ring_mul l ((h:A->B) a)
                        (ring_inv l (ring_pow l t (j + 1)))) = ring_0 qr`
  ASSUME_TAC THENL
   [USE_THEN "b3" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(a:A) IN ring_carrier k`)
            (ASSUME
              `ring_inv l (ring_pow l (t:B) (j + 1)) IN ring_carrier l`))])
    THEN
    SUBGOAL_THEN
     `(res':B->B->bool)(ring_inv l (ring_pow l t (j + 1))) = ring_0 qr`
    SUBST1_TAC THENL
     [USE_THEN "b6" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME `1 <= j`))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t':B`;
                     `res':B->B->bool`; `m:B->bool`; `qr:(B->bool)ring`;
                     `ring_inv l (ring_pow l t (j + 1)):B`;
                     `ring_inv l (ring_pow l t' (j + 1)):B`]
        CURVE_LOCAL_RESIDUE_SPLIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "b4" MATCH_MP_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CURVE_PLACE_MEM_ORD_ZERO th])
          THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      MATCH_MP_TAC CURVE_ORD_BOUND_MONO THEN
      EXISTS_TAC `&M + &1 - &(j + 1):int` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
          CURVE_ORD_ONE_INV_POW_CLOSE) THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `j + 1 <= M` THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
        INT_ARITH_TAC];
      MATCH_MP_TAC RING_MUL_RZERO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t':B`;
                 `res':B->B->bool`; `m:B->bool`; `qr:(B->bool)ring`; `y:B`;
                 `ring_mul l ((h:A->B) a) (ring_inv l (ring_pow l t (j + 1)))`]
    CURVE_LOCAL_RESIDUE_SPLIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `res:B->B->bool`; `m:B->bool`; `qr:(B->bool)ring`; `y:B`;
                 `ring_mul l ((h:A->B) a) (ring_inv l (ring_pow l t (j + 1)))`]
    CURVE_LOCAL_RESIDUE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  MATCH_MP_TAC CURVE_POLE_ORDER_STEP THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_APPROX_NEAR_SUB_SYM) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
  UNDISCH_TAC
   `ring_sub l ((h:A->B) a) (ring_mul l (ring_pow l t (j + 1)) y) IN m` THEN
  EXPAND_TAC "m" THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CURVE_PLACE_MAXIMAL_MEM_ORD th])
      THEN
  SIMP_TAC[]);;

(* Uniformizers congruent modulo m_w^(M+2) give the same residue for a       *)
(* differential with poles of order at most M (a rational place)             *)
let CURVE_CANONICAL_RESIDUE_CLOSE_UNIFORMIZERS = prove
 (`!k l (h:A->B) x w t t' res res' M om.
        perfect_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ curve_place_degree (k,l) h w = 1 /\
        t IN ring_carrier l /\ curve_ord l w t = &1 /\
        t' IN ring_carrier l /\ curve_ord l w t' = &1 /\
        (ring_sub l t' t = ring_0 l \/
         &M + &2 <= curve_ord l w (ring_sub l t' t)) /\
        curve_canonical_residue_data (k,l) h w t res /\
        curve_canonical_residue_data (k,l) h w t' res' /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        (curve_kahler_coeff (k,l) h t om = ring_0 l \/
         --(&M) <= curve_ord l w (curve_kahler_coeff (k,l) h t om))
        ==> res(curve_kahler_coeff (k,l) h t om) =
            res'(curve_kahler_coeff (k,l) h t' om)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!u:B. u IN w ==> u IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`; `t:B`]
    CURVE_UNIFORMIZER_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!f:B. f IN ring_carrier l ==> D f IN ring_carrier l`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP DERIVATION_IN_CARRIER
     (ASSUME `derivation (k,l) (h:A->B) (ring_module l) D`)) THEN
    REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l t' (t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:B->B)(ring_sub l t' t) = ring_0 l \/
    &M + &1 <= curve_ord l w (D(ring_sub l t' t))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(D:B->B)(ring_sub l t' t) =
      curve_kahler_coeff (k,l) h t (kahler_d (k,l) (h:A->B) (ring_sub l t' t))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC
     `kahler_d (k,l) (h:A->B) (ring_sub l t' t) =
      group_id(FST(kahler_module (k,l) h))`
    THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `kahler_d (k,l) (h:A->B) t`] KAHLER_MODULE_SMUL_0) THEN
      ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                     `t:B`; `ring_0 l:B`]
        CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
      ASM_REWRITE_TAC[RING_0];
      DISJ2_TAC] THEN
    SUBGOAL_THEN `~(ring_sub l t' t = ring_0 (l:B ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `~(kahler_d (k,l) (h:A->B) (ring_sub l t' t) =
          group_id(FST(kahler_module (k,l) h)))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DERIVATION_0 THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      MATCH_MP_TAC DERIVATION_KAHLER_D THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&M + &2 <= curve_ord l w (ring_sub l t' (t:B))`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `t:B`; `ring_sub l t' (t:B)`]
      CURVE_ORD_DIFF_D_LOWER_GEN) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `e = (D:B->B)(ring_sub l t' t)` THEN
  SUBGOAL_THEN `(e:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(D:B->B) t' = ring_add l (ring_1 l) e` ASSUME_TAC THENL
   [SUBGOAL_THEN `t' = ring_add l t (ring_sub l t' (t:B))`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [MATCH_MP_TAC(RING_RULE
       `!r (t:B) t'. t' = ring_add r t (ring_sub r t' t)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP DERIVATION_ADD
     (ASSUME `derivation (k,l) (h:A->B) (ring_module l) D`)) THEN
    REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_1 l:B`; `e:B`] CURVE_ORD_ZERO_ADD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `k:A ring` CURVE_ORD_1) THEN
      EXISTS_TAC `h:A->B` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CURVE_ORD_BOUND_MONO THEN EXISTS_TAC `&M + &1:int` THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_add l (ring_1 l) (e:B)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_ADD; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `kahler_d (k,l) (h:A->B) t' =
    SND(kahler_module (k,l) h) u (kahler_d (k,l) h t)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `t:B`; `kahler_d (k,l) (h:A->B) t'`]
      CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `g = curve_kahler_coeff (k,l) (h:A->B) t om` THEN
  ABBREV_TAC `g' = curve_kahler_coeff (k,l) (h:A->B) t' om` THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier l /\ (g':B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["g"; "g'"] THEN
    REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `g = ring_mul l g' (u:B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `t':B`; `om:(B->B)->bool`]
      CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g':B`; `u:B`;
                   `kahler_d (k,l) (h:A->B) t`] KAHLER_MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    EXPAND_TAC "g" THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `t:B`; `ring_mul l g' (u:B)`]
      CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `g' = ring_0 l \/ --(&M) <= curve_ord l w (g':B)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `g' = ring_mul l g (ring_inv l (u:B))` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                         `--(&M):int`; `&0:int`] CURVE_ORD_BOUND_MUL) THEN
    ASM_SIMP_TAC[RING_INV; INT_ADD_RID; INT_LE_REFL] THEN
    MATCH_MP_TAC CURVE_ORD_BOUND_OF_ORD THEN EXISTS_TAC `&0:int` THEN
    REWRITE_TAC[INT_LE_REFL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[INT_NEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l g' (e:B) IN w` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CURVE_PLACE_MEM_ORD_ZERO th])
       THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                         `--(&M):int`; `&M + &1:int`] CURVE_ORD_BOUND_MUL) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`
      THEN
  ABBREV_TAC `qr = quotient_ring (subring_generated l w) (m:B->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t':B`;
                 `res':B->B->bool`; `m:B->bool`; `qr:(B->bool)ring`]
    CURVE_CANONICAL_RESIDUE_DATA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `t':B`; `res:B->B->bool`; `res':B->B->bool`; `M:num`]
    CURVE_CANONICAL_RESIDUE_CLOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `g:B`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t':B`;
                 `res':B->B->bool`; `m:B->bool`; `qr:(B->bool)ring`;
                 `g:B`; `ring_mul l g' (e:B)`] CURVE_LOCAL_RESIDUE_SPLIT) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  UNDISCH_TAC `g = ring_mul l g' (u:B)` THEN EXPAND_TAC "u" THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!r (g:B) e. ring_sub r (ring_mul r g (ring_add r (ring_1 r) e))
                           (ring_mul r g e) = g`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Generic ring and field identities                                         *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_ADD_SUPPORT = prove
 (`!r (f:K->A) g s t.
        FINITE t /\ t SUBSET s /\
        (!x. x IN s ==> f x IN ring_carrier r /\ g x IN ring_carrier r) /\
        (!x. x IN s /\ ~(x IN t) ==> f x = ring_0 r /\ g x = ring_0 r)
        ==> ring_sum r s (\x. ring_add r (f x) (g x)) =
            ring_add r (ring_sum r s f) (ring_sum r s g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!ff:K->A. (!x. x IN s /\ ~(x IN t) ==> ff x = ring_0 r)
              ==> ring_sum r s ff = ring_sum r t ff`
  (fun th -> MP_TAC(ISPEC `\x. ring_add r ((f:K->A) x) (g x)` th) THEN
             MP_TAC(ISPEC `f:K->A` th) THEN MP_TAC(ISPEC `g:K->A` th))
  THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_0] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC RING_SUM_ADD THEN ASM SET_TAC[]);;

let RING_SUB_ADD_RCANCEL = prove
 (`!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
             ==> ring_add r (ring_sub r x y) y = x`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_SUB_SUB_SWAP = prove
 (`!r u v w x:A.
        u IN ring_carrier r /\ v IN ring_carrier r /\
        w IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_sub r (ring_sub r u v) (ring_sub r w x) =
            ring_sub r (ring_sub r u w) (ring_sub r v x)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let FIELD_PARTIAL_FRACTION_STEP = prove
 (`!f:A ring u v fq' f1 g p p' hd.
        field f /\ u IN ring_carrier f /\ v IN ring_carrier f /\
        fq' IN ring_carrier f /\
        f1 IN ring_carrier f /\ g IN ring_carrier f /\
        p IN ring_carrier f /\ p' IN ring_carrier f /\ hd IN ring_carrier f /\
        ~(u = ring_0 f) /\ ~(v = ring_0 f) /\
        fq' = ring_mul f v f1 /\
        ring_mul f (ring_mul f u fq') g = p /\
        ring_sub f p (ring_mul f hd f1) = ring_mul f u p'
        ==> ring_mul f fq'
             (ring_sub f g (ring_mul f hd (ring_inv f (ring_mul f u v)))) =
            p'`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_SUB_MUL_DIV_CANCEL = prove
 (`!f:A ring x y.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(y = ring_0 f)
        ==> ring_sub f x (ring_mul f (ring_mul f x (ring_inv f y)) y) =
            ring_0 f`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_INV_SUB_SHIFT = prove
 (`!f:A ring u x ha hd.
        field f /\ u IN ring_carrier f /\ x IN ring_carrier f /\
        ha IN ring_carrier f /\ hd IN ring_carrier f /\
        ~(u = ring_0 f) /\ ~(x = ring_0 f) /\ x = ring_add f u ha
        ==> ring_sub f (ring_mul f hd (ring_inv f u))
                       (ring_mul f hd (ring_inv f x)) =
            ring_mul f (ring_mul f hd ha)
                       (ring_mul f (ring_inv f u) (ring_inv f x))`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_MUL_SOLVE = prove
 (`!f:A ring a g p.
        field f /\ a IN ring_carrier f /\ g IN ring_carrier f /\
        p IN ring_carrier f /\ ~(a = ring_0 f) /\ ring_mul f a g = p
        ==> g = ring_mul f (ring_inv f a) p`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_MUL_MUL_INV_CANCEL = prove
 (`!f:A ring x y.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(x = ring_0 f)
        ==> ring_mul f x (ring_mul f y (ring_inv f x)) = y`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* k[x] and k(x): roots, places at x - a, degrees                            *)
(* ------------------------------------------------------------------------- *)

let POLY_X_MINUS_DIVIDES_EQ = prove
 (`!(k:A ring) a q.
        a IN ring_carrier k /\ q IN ring_carrier(poly_ring k (:1))
        ==> (ring_divides (poly_ring k (:1))
              (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))
              q <=>
             poly_eval k q a = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a) =
    poly_sub k (poly_var k one) (poly_const (k:A ring) a)`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_DIVIDES_X_MINUS_ROOT_EQ THEN ASM_REWRITE_TAC[]);;

let POLY_ROOT_MULTIPLICITY_FACTOR = prove
 (`!(k:A ring) a q.
        field k /\ a IN ring_carrier k /\
        q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1)))
        ==> ?e q1. q1 IN ring_carrier(poly_ring k (:1)) /\
                   q = ring_mul (poly_ring k (:1))
                        (ring_pow (poly_ring k (:1))
                          (ring_sub (poly_ring k (:1)) (poly_var k one)
                                    (poly_const k a)) e) q1 /\
                   ~(poly_eval k q1 a = ring_0 k)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  WF_INDUCT_TAC `poly_deg (k:A ring) (q:(1->num)->A)` THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `poly_eval k q (a:A) = ring_0 k` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`0`; `q:(1->num)->A`] THEN
    ASM_SIMP_TAC[RING_POW_0; RING_MUL_LID]] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `q:(1->num)->A`] POLY_X_MINUS_DIVIDES_EQ)
      THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q2:(1->num)->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  SUBGOAL_THEN `~(q2 = ring_0(poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(q = ring_0(poly_ring (k:A ring) (:1)))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `q2:(1->num)->A`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const (k:A ring) a)`;
      `q2:(1->num)->A`] RATFUNC_POLY_DEG_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `poly_deg k
        (ring_sub (poly_ring k (:1)) (poly_var k one)
          (poly_const (k:A ring) a)) = 1` THEN
      ASM_REWRITE_TAC[RATFUNC_POLY_DEG_0_1] THEN ARITH_TAC;
      ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `q1:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`SUC e`; `q1:(1->num)->A`] THEN
  ASM_REWRITE_TAC[ring_pow] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW]);;

let RATFUNC_PLACE_POINT_MEM = prove
 (`!(k:A ring) b p q g.
        field k /\ b IN ring_carrier k /\
        p IN ring_carrier(poly_ring k (:1)) /\
        q IN ring_carrier(poly_ring k (:1)) /\
        ~(poly_eval k q b = ring_0 k) /\
        g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ring_mul (fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} q) g =
        ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} p
        ==> g IN ratfunc_place k
                  (ring_sub (poly_ring k (:1)) (poly_var k one)
                            (poly_const k b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const (k:A ring) b)`]
    CURVE_PLACE_RATFUNC_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `~(q = ring_0(poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(poly_eval k q (b:A) = ring_0 k)` THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_EVAL_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`; `q:(1->num)->A`; `0`]
    RATFUNC_ORD_POINT_POLY) THEN
  ASM_REWRITE_TAC[RING_POW_0; ADD_CLAUSES; RING_DIVIDES_1] THEN
  ASM_SIMP_TAC[RING_POW_1; POLY_X_MINUS_DIVIDES_EQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)`;
    `ratfunc_place (k:A ring)
      (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k b))`;
    `ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (q:(1->num)->A)`]
    CURVE_PLACE_UNIT_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (q:(1->num)->A)`;
    `g:((1->num)->A)#((1->num)->A)->bool`;
    `ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (p:(1->num)->A)`]
    FIELD_MUL_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RATFUNC_POLY_IN_RATFUNC_PLACE THEN ASM_REWRITE_TAC[]);;

let RATFUNC_CONST_NONZERO = prove
 (`!(k:A ring) c.
        field k /\ c IN ring_carrier k
        ==> (ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c IN
            ring_carrier(fraction_ring(poly_ring k (:1))) /\
            ((ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c =
             ring_0(fraction_ring(poly_ring k (:1))) <=>
             c = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_const k (c:A):(1->num)->A`]
    RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[POLY_CONST] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[POLY_RING_CLAUSES; POLY_CONST_EQ_0]);;

let RATFUNC_DEGREE_CONST_MUL = prove
 (`!(k:A ring) c g.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        g IN ring_carrier(fraction_ring(poly_ring k (:1)))
        ==> ratfunc_degree k
             (ring_mul (fraction_ring(poly_ring k (:1)))
               ((ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
               g) =
            ratfunc_degree k g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_const (k:A ring) c:(1->num)->A`]
    RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[POLY_CONST] THEN STRIP_TAC THEN
  ASM_CASES_TAC `g = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; o_THM] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_const (k:A ring) c)`;
    `g:((1->num)->A)#((1->num)->A)->bool`] RATFUNC_DEGREE_MUL) THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_CONST_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RATFUNC_DEGREE_POLY; POLY_CONST; POLY_DEG_CONST] THEN
  INT_ARITH_TAC);;

let RATFUNC_DEGREE_INV_POW_X_MINUS = prove
 (`!(k:A ring) a e.
        field k /\ a IN ring_carrier k
        ==> ratfunc_degree k
             (ring_inv (fraction_ring(poly_ring k (:1)))
               (ring_pow (fraction_ring(poly_ring k (:1)))
                 (ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y}
                    (ring_sub (poly_ring k (:1)) (poly_var k one)
                              (poly_const k a))) e)) =
            --(&e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `x = ring_sub (poly_ring k (:1)) (poly_var k one)
                 (poly_const (k:A ring) a)` THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
    `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:(1->num)->A`; `e:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_pow (poly_ring k (:1)) (x:(1->num)->A) e`]
    RATFUNC_FRACTIONATE_POLY) THEN
  ASM_SIMP_TAC[RING_POW] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RATFUNC_DEGREE_INV; RATFUNC_DEGREE_POLY; RING_POW] THEN
  REWRITE_TAC[INT_NEG_EQ; INT_NEG_NEG; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:(1->num)->A`; `e:num`] POLY_DEG_POW) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POLYNOMIAL] THEN
  ARITH_TAC);;

let RATFUNC_DEGREE_ADD_BOUND = prove
 (`!(k:A ring) n f g.
        field k /\
        f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        (f = ring_0(fraction_ring(poly_ring k (:1))) \/
         ratfunc_degree k f <= n) /\
        (g = ring_0(fraction_ring(poly_ring k (:1))) \/
         ratfunc_degree k g <= n)
        ==> ring_add (fraction_ring(poly_ring k (:1))) f g =
            ring_0(fraction_ring(poly_ring k (:1))) \/
            ratfunc_degree k (ring_add (fraction_ring(poly_ring k (:1))) f g)
            <= n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `f = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THEN
  ASM_SIMP_TAC[RING_ADD_LZERO] THEN
  ASM_CASES_TAC `g = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_add (fraction_ring(poly_ring k (:1))) f g =
    ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:((1->num)->A)#((1->num)->A)->bool`;
                 `g:((1->num)->A)#((1->num)->A)->bool`] RATFUNC_DEGREE_ADD)
                     THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_disj o concl))) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let RATFUNC_DEGREE_SUB_BOUND = prove
 (`!(k:A ring) n f g.
        field k /\
        f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        (f = ring_0(fraction_ring(poly_ring k (:1))) \/
         ratfunc_degree k f <= n) /\
        (g = ring_0(fraction_ring(poly_ring k (:1))) \/
         ratfunc_degree k g <= n)
        ==> ring_sub (fraction_ring(poly_ring k (:1))) f g =
            ring_0(fraction_ring(poly_ring k (:1))) \/
            ratfunc_degree k (ring_sub (fraction_ring(poly_ring k (:1))) f g)
            <= n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MATCH_MP_TAC RATFUNC_DEGREE_ADD_BOUND THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; RATFUNC_DEGREE_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Traces of canonical residue data at a rational place                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_CANONICAL_RESIDUE_TRACE = prove
 (`!k l (h:A->B) w t res.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        t IN ring_carrier l /\ ~(t = ring_0 l) /\
        curve_canonical_residue_data (k,l) h w t res
        ==> (!u v. u IN ring_carrier l /\ v IN ring_carrier l
                   ==> algebra_trace
                        (k,quotient_ring (subring_generated l w)
                            {y | y IN w /\
                                 (y = ring_0 l \/ ~(ring_inv l y IN w))})
                        (ring_coset (subring_generated l w)
                            {y | y IN w /\
                                 (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
                        (res(ring_add l u v)) =
                       ring_add k
                        (algebra_trace
                          (k,quotient_ring (subring_generated l w)
                              {y | y IN w /\
                                   (y = ring_0 l \/ ~(ring_inv l y IN w))})
                          (ring_coset (subring_generated l w)
                              {y | y IN w /\
                                   (y = ring_0 l \/ ~(ring_inv l y IN w))} o
                           h)
                          (res u))
                        (algebra_trace
                          (k,quotient_ring (subring_generated l w)
                              {y | y IN w /\
                                   (y = ring_0 l \/ ~(ring_inv l y IN w))})
                          (ring_coset (subring_generated l w)
                              {y | y IN w /\
                                   (y = ring_0 l \/ ~(ring_inv l y IN w))} o
                           h)
                          (res v))) /\
            (!c u. c IN ring_carrier k /\ u IN ring_carrier l
                   ==> algebra_trace
                        (k,quotient_ring (subring_generated l w)
                            {y | y IN w /\
                                 (y = ring_0 l \/ ~(ring_inv l y IN w))})
                        (ring_coset (subring_generated l w)
                            {y | y IN w /\
                                 (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
                        (res(ring_mul l (h c) u)) =
                       ring_mul k c
                        (algebra_trace
                          (k,quotient_ring (subring_generated l w)
                              {y | y IN w /\
                                   (y = ring_0 l \/ ~(ring_inv l y IN w))})
                          (ring_coset (subring_generated l w)
                              {y | y IN w /\
                                   (y = ring_0 l \/ ~(ring_inv l y IN w))} o
                           h)
                          (res u))) /\
            (!u. u IN w
                 ==> algebra_trace
                      (k,quotient_ring (subring_generated l w)
                          {y | y IN w /\
                               (y = ring_0 l \/ ~(ring_inv l y IN w))})
                      (ring_coset (subring_generated l w)
                          {y | y IN w /\
                               (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
                      (res u) =
                     ring_0 k) /\
            algebra_trace
             (k,quotient_ring (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
             (ring_coset (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
             (res(ring_inv l t)) =
            ring_1 k /\
            (!n. 1 <= n
                 ==> algebra_trace
                      (k,quotient_ring (subring_generated l w)
                          {y | y IN w /\
                               (y = ring_0 l \/ ~(ring_inv l y IN w))})
                      (ring_coset (subring_generated l w)
                          {y | y IN w /\
                               (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
                      (res(ring_inv l (ring_pow l t (n + 1)))) =
                     ring_0 k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_canonical_residue_data; curve_local_residue_data] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`]
    CURVE_PLACE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`]
    CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ALGEBRA_TRACE_ADD];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`ring_coset (subring_generated l w)
        {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o
       (h:A->B)`;
      `k:A ring`;
      `quotient_ring (subring_generated l w)
        {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
      `c:A`; `(res:B->B->bool) u`] ALGEBRA_TRACE_SCALAR) THEN
    ASM_SIMP_TAC[o_THM];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ALGEBRA_TRACE_0];
    SUBGOAL_THEN `ring_inv l (t:B) IN ring_carrier l /\
                  ring_mul l t (ring_inv l t) = ring_1 l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `ring_inv l t:B` th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B)(ring_1 k) = ring_1 l` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_coset (subring_generated l w)
        {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o
       (h:A->B)`;
      `k:A ring`;
      `quotient_ring (subring_generated l w)
        {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
      `ring_1 k:A`] ALGEBRA_TRACE_NORM_BASE) THEN
    ASM_REWRITE_TAC[RING_1; o_THM; RING_OF_NUM_1] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ALGEBRA_TRACE_0]]);;

(* ------------------------------------------------------------------------- *)
(* Partial fractions and the residue sum on k(x)                             *)
(* ------------------------------------------------------------------------- *)

let RATFUNC_PARTIAL_FRACTION_STEP = prove
 (`!(k:A ring) a p q g.
        field k /\ a IN ring_carrier k /\
        p IN ring_carrier(poly_ring k (:1)) /\
        q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1))) /\ poly_eval k q a = ring_0 k /\
        g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ring_mul (fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} q) g =
        ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} p
        ==> ?e d p' q'.
              d IN ring_carrier k /\
              p' IN ring_carrier(poly_ring k (:1)) /\
              q' IN ring_carrier(poly_ring k (:1)) /\
              ~(q' = ring_0(poly_ring k (:1))) /\
              poly_deg k q = poly_deg k q' + 1 /\
              (!b. b IN ring_carrier k /\ ~(poly_eval k q b = ring_0 k)
                   ==> ~(poly_eval k q' b = ring_0 k)) /\
              ring_mul (fraction_ring(poly_ring k (:1)))
               (ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y} q')
               (ring_sub (fraction_ring(poly_ring k (:1))) g
                 (ring_mul (fraction_ring(poly_ring k (:1)))
                   ((ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y} o
                     poly_const k) d)
                   (ring_inv (fraction_ring(poly_ring k (:1)))
                     (ring_pow (fraction_ring(poly_ring k (:1)))
                       (ring_fractionate (poly_ring k (:1))
                          {y | ring_regular (poly_ring k (:1)) y}
                          (ring_sub (poly_ring k (:1)) (poly_var k one)
                                    (poly_const k a)))
                       (SUC e))))) =
              ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} p'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `q:(1->num)->A`]
    POLY_ROOT_MULTIPLICITY_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:num` (X_CHOOSE_THEN `q1:(1->num)->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "qeq")
     ASSUME_TAC)))) THEN
  ABBREV_TAC
   `xa = ring_sub (poly_ring k (:1)) (poly_var k one)
                  (poly_const (k:A ring) a)` THEN
  ASM_CASES_TAC `e0 = 0` THENL
   [UNDISCH_TAC `poly_eval k q (a:A) = ring_0 k` THEN
    REMOVE_THEN "qeq" SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_0; RING_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
    MATCH_MP (MESON[num_CASES] `~(n = 0) ==> ?m. n = SUC m`)) THEN
  ABBREV_TAC
   `q' = ring_mul (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) xa e)
                  (q1:(1->num)->A)` THEN
  SUBGOAL_THEN `(q':(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "q'" THEN ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `q = ring_mul (poly_ring k (:1)) xa (q':(1->num)->A)`
   (fun th -> REMOVE_THEN "qeq" (K ALL_TAC) THEN SUBST_ALL_TAC th)
  THENL
   [REMOVE_THEN "qeq" SUBST1_TAC THEN EXPAND_TAC "q'" THEN
    REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q' = ring_0(poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul (poly_ring k (:1)) xa q' =
                   ring_0(poly_ring (k:A ring) (:1)))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = ring_mul k (poly_eval k p (a:A)) (ring_inv k (poly_eval k q1 a))` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN SIMP_TAC[RING_MUL; RING_INV; POLY_EVAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`; `a:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_eval k (ring_sub (poly_ring k (:1)) p
                  (ring_mul (poly_ring k (:1)) (poly_const k d) q1)) (a:A) =
    ring_0 k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                   BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   POLY_CONST; POLY_EVAL_CONST; RING_MUL]) THEN
    EXPAND_TAC "d" THEN MATCH_MP_TAC FIELD_SUB_MUL_DIV_CANCEL THEN
    ASM_REWRITE_TAC[POLY_EVAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`;
    `ring_sub (poly_ring k (:1)) p
       (ring_mul (poly_ring k (:1)) (poly_const k d) (q1:(1->num)->A))`]
    POLY_X_MINUS_DIVIDES_EQ) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; POLY_CONST; ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `p':(1->num)->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`e:num`; `d:A`; `p':(1->num)->A`; `q':(1->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `xa:(1->num)->A`; `q':(1->num)->A`]
      RATFUNC_POLY_DEG_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `poly_deg k (xa:(1->num)->A) = 1` THEN
      ASM_REWRITE_TAC[RATFUNC_POLY_DEG_0_1] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    X_GEN_TAC `b:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`; `b:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(poly_eval k (ring_mul (poly_ring k (:1)) xa q')
                     (b:A) = ring_0 k)` THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
    MESON_TAC[RING_MUL_RZERO; POLY_EVAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
    `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
    `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`] RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
    `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `xa:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  MP_TAC(ISPECL [`k:A ring`; `q1:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  MP_TAC(ISPECL [`k:A ring`; `q':(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  MP_TAC(ISPECL [`k:A ring`; `p':(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_const k (d:A):(1->num)->A`]
    RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[POLY_CONST] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `~(ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} xa =
      ring_0(fraction_ring(poly_ring (k:A ring) (:1))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATFUNC_FRACTIONATE_POLY] THEN DISCH_TAC THEN
    UNDISCH_TAC `poly_deg k (xa:(1->num)->A) = 1` THEN
    ASM_REWRITE_TAC[RATFUNC_POLY_DEG_0_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} q' =
    ring_mul (fraction_ring(poly_ring k (:1)))
     (ring_pow (fraction_ring(poly_ring k (:1)))
       (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} xa) e)
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y} q1)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) xa e)
               (q1:(1->num)->A) = q'` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (fraction_ring(poly_ring k (:1)))
     (ring_mul (fraction_ring(poly_ring k (:1)))
       (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} xa)
       (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} q')) g =
    ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} p`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check
     (fun th -> is_eq(concl th) &&
                aconv (rand(concl th))
                 `ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring (k:A ring) (:1)) y} p`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} p)
     (ring_mul (fraction_ring(poly_ring k (:1)))
       (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} (poly_const k d))
       (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} q1)) =
    ring_mul (fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} xa)
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y} p')`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM
     `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring (k:A ring) (:1)) y}` o check
     (fun th -> is_eq(concl th) && lhs(concl th) =
        `ring_sub (poly_ring k (:1)) p
          (ring_mul (poly_ring k (:1)) (poly_const k d)
                    (q1:(1->num)->A))`)) THEN
    ASM_SIMP_TAC[RING_MUL; POLY_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow; o_THM] THEN
  MATCH_MP_TAC FIELD_PARTIAL_FRACTION_STEP THEN
  MAP_EVERY EXISTS_TAC
   [`ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} (q1:(1->num)->A)`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} (p:(1->num)->A)`] THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]);;

let RATFUNC_POLE_IN_PLACE = prove
 (`!(k:A ring) a b d e.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(b = a) /\ d IN ring_carrier k
        ==> ring_mul (fraction_ring(poly_ring k (:1)))
             ((ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k) d)
             (ring_inv (fraction_ring(poly_ring k (:1)))
               (ring_pow (fraction_ring(poly_ring k (:1)))
                 (ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y}
                    (ring_sub (poly_ring k (:1)) (poly_var k one)
                              (poly_const k a))) e)) IN
            ratfunc_place k
             (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `xa = ring_sub (poly_ring k (:1)) (poly_var k one)
                  (poly_const (k:A ring) a)` THEN
  SUBGOAL_THEN `~(xa = ring_0(poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `poly_deg k (xa:(1->num)->A) = 1` THEN
    ASM_REWRITE_TAC[RATFUNC_POLY_DEG_0_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC RATFUNC_PLACE_POINT_MEM THEN
  MAP_EVERY EXISTS_TAC
   [`poly_const k (d:A):(1->num)->A`;
    `ring_pow (poly_ring k (:1)) (xa:(1->num)->A) e`] THEN
  ASM_SIMP_TAC[POLY_CONST; RING_POW] THEN
  MP_TAC(ISPECL [`k:A ring`; `xa:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_const k (d:A):(1->num)->A`]
    RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[POLY_CONST] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} xa =
      ring_0(fraction_ring(poly_ring (k:A ring) (:1))))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `poly_deg k (xa:(1->num)->A) = 1` THEN
    ASM_REWRITE_TAC[RATFUNC_POLY_DEG_0_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(:1)`; `b:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
    ASM_SIMP_TAC[FIELD_POW_EQ_0; POLY_EVAL] THEN
    EXPAND_TAC "xa" THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                   POLY_VAR_UNIV; POLY_CONST; POLY_EVAL_VAR; POLY_EVAL_CONST;
                   RING_SUB_EQ_0]);
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW; o_THM];
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
      `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y}`] RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[o_THM] THEN MATCH_MP_TAC FIELD_MUL_MUL_INV_CANCEL THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]]);;

let RATFUNC_POLE_DEGREE = prove
 (`!(k:A ring) a d e.
        field k /\ a IN ring_carrier k /\ d IN ring_carrier k
        ==> ring_sub (fraction_ring(poly_ring k (:1)))
             (ring_mul (fraction_ring(poly_ring k (:1)))
               ((ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y} o poly_const k) d)
               (ring_inv (fraction_ring(poly_ring k (:1)))
                 (ring_pow (fraction_ring(poly_ring k (:1)))
                   (ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y}
                      (ring_sub (poly_ring k (:1)) (poly_var k one)
                                (poly_const k a))) (SUC e))))
             (ring_mul (fraction_ring(poly_ring k (:1)))
               ((ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                (if e = 0 then d else ring_0 k))
               (ring_inv (fraction_ring(poly_ring k (:1)))
                 (ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y}
                    (poly_var k one)))) =
            ring_0(fraction_ring(poly_ring k (:1))) \/
            ratfunc_degree k
             (ring_sub (fraction_ring(poly_ring k (:1)))
               (ring_mul (fraction_ring(poly_ring k (:1)))
                 ((ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y} o poly_const k) d)
                 (ring_inv (fraction_ring(poly_ring k (:1)))
                   (ring_pow (fraction_ring(poly_ring k (:1)))
                     (ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y}
                        (ring_sub (poly_ring k (:1)) (poly_var k one)
                                  (poly_const k a))) (SUC e))))
               (ring_mul (fraction_ring(poly_ring k (:1)))
                 ((ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                  (if e = 0 then d else ring_0 k))
                 (ring_inv (fraction_ring(poly_ring k (:1)))
                   (ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y}
                      (poly_var k one))))) <= --(&2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_X_INV) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a) =
      ring_0(poly_ring (k:A ring) (:1)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `poly_deg k (ring_sub (poly_ring k (:1)) (poly_var k one)
                           (poly_const (k:A ring) a)) = 1` THEN
    ASM_REWRITE_TAC[RATFUNC_POLY_DEG_0_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `1`] RATFUNC_DEGREE_INV_POW_X_MINUS) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const (k:A ring) a)`]
    RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_1] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_fractionate (poly_ring k (:1))
     {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) =
    ring_add (fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y}
       (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a)))
     ((ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)) a)`
  MP_TAC THENL
   [REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
      `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y}`] RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      ASM_SIMP_TAC[th; POLY_VAR_UNIV; POLY_CONST]) THEN
    MP_TAC(ISPECL [`k:A ring`; `poly_const (k:A ring) a:(1->num)->A`]
      RATFUNC_FRACTIONATE_POLY) THEN
    ASM_REWRITE_TAC[POLY_CONST] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_SUB_ADD_RCANCEL];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y}
         (ring_sub (poly_ring k (:1)) (poly_var k one)
                   (poly_const (k:A ring) a))` THEN
  ABBREV_TAC
   `xx = ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y}
         (poly_var (k:A ring) one)` THEN
  ABBREV_TAC
   `hh = ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)` THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> (hh:A->((1->num)->A)#((1->num)->A)->bool) c IN
            ring_carrier(fraction_ring(poly_ring k (:1)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hh:A->((1->num)->A)#((1->num)->A)->bool) (ring_0 k) =
    ring_0(fraction_ring(poly_ring k (:1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `e = 0` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `ring_pow (fraction_ring(poly_ring k (:1))) u (SUC 0) =
      (u:((1->num)->A)#((1->num)->A)->bool)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN
       `ring_sub (fraction_ring(poly_ring k (:1)))
         (ring_mul (fraction_ring(poly_ring k (:1)))
           ((hh:A->((1->num)->A)#((1->num)->A)->bool) d)
           (ring_inv (fraction_ring(poly_ring k (:1))) u))
         (ring_mul (fraction_ring(poly_ring k (:1))) (hh d)
           (ring_inv (fraction_ring(poly_ring k (:1))) xx)) =
        ring_mul (fraction_ring(poly_ring k (:1)))
         (ring_mul (fraction_ring(poly_ring k (:1))) (hh d) (hh a))
         (ring_mul (fraction_ring(poly_ring k (:1)))
           (ring_inv (fraction_ring(poly_ring k (:1))) u)
           (ring_inv (fraction_ring(poly_ring k (:1))) xx))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC FIELD_INV_SUB_SHIFT THEN
        REPEAT CONJ_TAC THEN TRY(ACCEPT_TAC th) THEN ASM_SIMP_TAC[];
        ALL_TAC]) THEN
    SUBGOAL_THEN
     `ring_mul (fraction_ring(poly_ring k (:1)))
       ((hh:A->((1->num)->A)#((1->num)->A)->bool) d) (hh a) =
      hh(ring_mul k d a)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
        `hh:A->((1->num)->A)#((1->num)->A)->bool`] RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    ASM_CASES_TAC `ring_mul k d (a:A) = ring_0 k` THENL
     [DISJ1_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_INV];
      DISJ2_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_mul k d (a:A)`;
      `ring_mul (fraction_ring(poly_ring k (:1)))
        (ring_inv (fraction_ring(poly_ring k (:1))) u)
        (ring_inv (fraction_ring(poly_ring (k:A ring) (:1))) xx)`]
      RATFUNC_DEGREE_CONST_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `ring_inv (fraction_ring(poly_ring (k:A ring) (:1))) u`;
      `ring_inv (fraction_ring(poly_ring (k:A ring) (:1))) xx`]
      RATFUNC_DEGREE_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `(hh:A->((1->num)->A)#((1->num)->A)->bool) d IN
      ring_carrier(fraction_ring(poly_ring k (:1))) /\
      ring_inv (fraction_ring(poly_ring k (:1)))
       (ring_pow (fraction_ring(poly_ring k (:1))) u (SUC e)) IN
      ring_carrier(fraction_ring(poly_ring k (:1)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL; RING_0] THEN
    ASM_CASES_TAC `d:A = ring_0 k` THENL
     [DISJ1_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      DISJ2_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `d:A`;
      `ring_inv (fraction_ring(poly_ring k (:1)))
        (ring_pow (fraction_ring(poly_ring (k:A ring) (:1))) u (SUC e))`]
      RATFUNC_DEGREE_CONST_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_POW]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `SUC e`]
      RATFUNC_DEGREE_INV_POW_X_MINUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_LE_NEG2; INT_OF_NUM_LE] THEN ASM_ARITH_TAC]);;

let RATFUNC_POLE_RESIDUE_SUM = prove
 (`!k (rs:A->(((1->num)->A)#((1->num)->A)->bool)->A) a d e.
        field k /\ a IN ring_carrier k /\ d IN ring_carrier k /\
        (!a c g. a IN ring_carrier k /\ c IN ring_carrier k /\
                 g IN ring_carrier(fraction_ring(poly_ring k (:1)))
                 ==> rs a (ring_mul (fraction_ring(poly_ring k (:1)))
                            ((ring_fractionate (poly_ring k (:1))
                               {y | ring_regular (poly_ring k (:1)) y} o
                              poly_const k) c) g) =
                     ring_mul k c (rs a g)) /\
        (!a g. a IN ring_carrier k /\
               g IN ratfunc_place k
                     (ring_sub (poly_ring k (:1)) (poly_var k one)
                               (poly_const k a))
               ==> rs a g = ring_0 k) /\
        (!a. a IN ring_carrier k
             ==> rs a (ring_inv (fraction_ring(poly_ring k (:1)))
                        (ring_fractionate (poly_ring k (:1))
                           {y | ring_regular (poly_ring k (:1)) y}
                           (ring_sub (poly_ring k (:1)) (poly_var k one)
                                     (poly_const k a)))) =
                 ring_1 k) /\
        (!a n. a IN ring_carrier k /\ 1 <= n
               ==> rs a (ring_inv (fraction_ring(poly_ring k (:1)))
                          (ring_pow (fraction_ring(poly_ring k (:1)))
                            (ring_fractionate (poly_ring k (:1))
                               {y | ring_regular (poly_ring k (:1)) y}
                               (ring_sub (poly_ring k (:1)) (poly_var k one)
                                         (poly_const k a)))
                            (n + 1))) =
                   ring_0 k)
        ==> ring_sum k (ring_carrier k)
             (\b. rs b
                   (ring_mul (fraction_ring(poly_ring k (:1)))
                     ((ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) d)
                     (ring_inv (fraction_ring(poly_ring k (:1)))
                       (ring_pow (fraction_ring(poly_ring k (:1)))
                         (ring_fractionate (poly_ring k (:1))
                            {y | ring_regular (poly_ring k (:1)) y}
                            (ring_sub (poly_ring k (:1)) (poly_var k one)
                                      (poly_const k a)))
                         (SUC e))))) =
            (if e = 0 then d else ring_0 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sc")
   (CONJUNCTS_THEN2 (LABEL_TAC "van") (CONJUNCTS_THEN2 (LABEL_TAC "p1")
    (LABEL_TAC "pn"))))))) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const (k:A ring) a)`]
    RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (ring_carrier k)
     (\b:A. if b = a then (if e = 0 then d else ring_0 k) else ring_0 k)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_CASES_TAC `e = 0` THEN
    ASM_REWRITE_TAC[RING_SUM_DELTA; RING_0; COND_ID]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "sc" (fun th -> W(fun (asl,w) ->
      MP_TAC(PART_MATCH (lhand o rand) th (lhand w)))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `e = 0` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_RID] THEN
      USE_THEN "p1" (fun th -> ASM_SIMP_TAC[th; RING_MUL_RID]);
      FIRST_X_ASSUM(X_CHOOSE_THEN `e':num` SUBST1_TAC o
        MATCH_MP (MESON[num_CASES] `~(n = 0) ==> ?m. n = SUC m`)) THEN
      REWRITE_TAC[ARITH_RULE `SUC(SUC n) = SUC n + 1`] THEN
      USE_THEN "pn" (fun th ->
        ASM_SIMP_TAC[th; RING_MUL_RZERO; ARITH_RULE `1 <= SUC n`])];
    USE_THEN "van" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RATFUNC_POLE_IN_PLACE THEN ASM_REWRITE_TAC[]]);;

let RATFUNC_NOROOT_COEFF = prove
 (`!(k:A ring) p q g c.
        algebraically_closed_field k /\
        p IN ring_carrier(poly_ring k (:1)) /\
        q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1))) /\
        (!a. a IN ring_carrier k ==> ~(poly_eval k q a = ring_0 k)) /\
        g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ring_mul (fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} q) g =
        ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} p /\
        c IN ring_carrier k /\
        (ring_sub (fraction_ring(poly_ring k (:1))) g
          (ring_mul (fraction_ring(poly_ring k (:1)))
            ((ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
            (ring_inv (fraction_ring(poly_ring k (:1)))
              (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y}
                 (poly_var k one)))) =
         ring_0(fraction_ring(poly_ring k (:1))) \/
         ratfunc_degree k
          (ring_sub (fraction_ring(poly_ring k (:1))) g
            (ring_mul (fraction_ring(poly_ring k (:1)))
              ((ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
              (ring_inv (fraction_ring(poly_ring k (:1)))
                (ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y}
                   (poly_var k one))))) <= --(&2))
        ==> c = ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_X_INV) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `poly_deg k (q:(1->num)->A) = 0` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraically_closed_field] o
      check (fun th -> concl th = `algebraically_closed_field (k:A ring)`))
          THEN
    DISCH_THEN(MP_TAC o SPEC `q:(1->num)->A` o CONJUNCT2) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_DEG_EQ_0; RING_POLYNOMIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `~(c0:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(poly_const k (c0:A) = ring_0(poly_ring k (:1)))` THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_CONST_EQ_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `c:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] RATFUNC_CONST_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `c0:A`] RATFUNC_CONST_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (fraction_ring(poly_ring k (:1)))
     ((ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
     (ring_inv (fraction_ring(poly_ring k (:1)))
       (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y}
          (poly_var (k:A ring) one))) IN
    ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))) /\
    ~(ring_mul (fraction_ring(poly_ring k (:1)))
       ((ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
       (ring_inv (fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y}
            (poly_var (k:A ring) one))) =
      ring_0(fraction_ring(poly_ring k (:1)))) /\
    ratfunc_degree k
     (ring_mul (fraction_ring(poly_ring k (:1)))
       ((ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
       (ring_inv (fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y}
            (poly_var (k:A ring) one)))) = --(&1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RATFUNC_DEGREE_CONST_MUL] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = ring_mul (fraction_ring(poly_ring k (:1)))
         ((ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
         (ring_inv (fraction_ring(poly_ring k (:1)))
           (ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y}
              (poly_var (k:A ring) one)))` THEN
  SUBGOAL_THEN `g = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `--(&1):int`;
      `ring_sub (fraction_ring(poly_ring k (:1))) g
         (y:((1->num)->A)#((1->num)->A)->bool)`;
      `y:((1->num)->A)#((1->num)->A)->bool`]
      RATFUNC_DEGREE_ADD_BOUND) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; INT_LE_REFL] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
      MESON_TAC[INT_LE_TRANS; INT_ARITH `--(&2):int <= --(&1)`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_ADD_RCANCEL] THEN
    MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c0:A`;
      `g:((1->num)->A)#((1->num)->A)->bool`] RATFUNC_DEGREE_CONST_MUL) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[RATFUNC_DEGREE_POLY] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_SIMP_TAC[RING_SUB_LZERO; RING_NEG_EQ_0; RATFUNC_DEGREE_NEG] THEN
  INT_ARITH_TAC);;

let RATFUNC_COEFF_STEP = prove
 (`!(k:A ring) g z c d.
        field k /\
        g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        z IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        (ring_sub (fraction_ring(poly_ring k (:1))) g
          (ring_mul (fraction_ring(poly_ring k (:1)))
            ((ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
            (ring_inv (fraction_ring(poly_ring k (:1)))
              (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y}
                 (poly_var k one)))) =
         ring_0(fraction_ring(poly_ring k (:1))) \/
         ratfunc_degree k
          (ring_sub (fraction_ring(poly_ring k (:1))) g
            (ring_mul (fraction_ring(poly_ring k (:1)))
              ((ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
              (ring_inv (fraction_ring(poly_ring k (:1)))
                (ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y}
                   (poly_var k one))))) <= --(&2)) /\
        (ring_sub (fraction_ring(poly_ring k (:1))) z
          (ring_mul (fraction_ring(poly_ring k (:1)))
            ((ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} o poly_const k) d)
            (ring_inv (fraction_ring(poly_ring k (:1)))
              (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y}
                 (poly_var k one)))) =
         ring_0(fraction_ring(poly_ring k (:1))) \/
         ratfunc_degree k
          (ring_sub (fraction_ring(poly_ring k (:1))) z
            (ring_mul (fraction_ring(poly_ring k (:1)))
              ((ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o poly_const k) d)
              (ring_inv (fraction_ring(poly_ring k (:1)))
                (ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y}
                   (poly_var k one))))) <= --(&2))
        ==> ring_sub (fraction_ring(poly_ring k (:1)))
             (ring_sub (fraction_ring(poly_ring k (:1))) g z)
             (ring_mul (fraction_ring(poly_ring k (:1)))
               ((ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                (ring_sub k c d))
               (ring_inv (fraction_ring(poly_ring k (:1)))
                 (ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y}
                    (poly_var k one)))) =
            ring_0(fraction_ring(poly_ring k (:1))) \/
            ratfunc_degree k
             (ring_sub (fraction_ring(poly_ring k (:1)))
               (ring_sub (fraction_ring(poly_ring k (:1))) g z)
               (ring_mul (fraction_ring(poly_ring k (:1)))
                 ((ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                  (ring_sub k c d))
                 (ring_inv (fraction_ring(poly_ring k (:1)))
                   (ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y}
                      (poly_var k one))))) <= --(&2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_X_INV) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] RATFUNC_CONST_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] RATFUNC_CONST_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `ring_mul (fraction_ring(poly_ring (k:A ring) (:1)))
     ((ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
      (ring_sub k c d))
     (ring_inv (fraction_ring(poly_ring k (:1)))
       (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y}
          (poly_var (k:A ring) one))) =
    ring_sub (fraction_ring(poly_ring (k:A ring) (:1)))
     (ring_mul (fraction_ring(poly_ring (k:A ring) (:1)))
       ((ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
       (ring_inv (fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y}
            (poly_var (k:A ring) one))))
     (ring_mul (fraction_ring(poly_ring (k:A ring) (:1)))
       ((ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} o poly_const k) d)
       (ring_inv (fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y}
            (poly_var (k:A ring) one))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC RING_SUB_RDISTRIB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (fraction_ring(poly_ring (k:A ring) (:1)))
     ((ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
     (ring_inv (fraction_ring(poly_ring k (:1)))
       (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y}
          (poly_var (k:A ring) one))) IN
    ring_carrier (fraction_ring(poly_ring (k:A ring) (:1))) /\
    ring_mul (fraction_ring(poly_ring (k:A ring) (:1)))
      ((ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k) d)
      (ring_inv (fraction_ring(poly_ring k (:1)))
        (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y}
           (poly_var (k:A ring) one))) IN
    ring_carrier (fraction_ring(poly_ring (k:A ring) (:1)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC
   `aa = ring_mul (fraction_ring(poly_ring (k:A ring) (:1)))
          ((ring_fractionate (poly_ring k (:1))
             {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
          (ring_inv (fraction_ring(poly_ring k (:1)))
            (ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y}
               (poly_var (k:A ring) one)))` THEN
  ABBREV_TAC
   `bb = ring_mul (fraction_ring(poly_ring (k:A ring) (:1)))
          ((ring_fractionate (poly_ring k (:1))
             {y | ring_regular (poly_ring k (:1)) y} o poly_const k) d)
          (ring_inv (fraction_ring(poly_ring k (:1)))
            (ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y}
               (poly_var (k:A ring) one)))` THEN
  ASM_SIMP_TAC[RING_SUB_SUB_SWAP] THEN
  MATCH_MP_TAC RATFUNC_DEGREE_SUB_BOUND THEN
  ASM_SIMP_TAC[RING_SUB]);;

let RATFUNC_RESIDUES_SUM_GEN = prove
 (`!k (rs:A->(((1->num)->A)#((1->num)->A)->bool)->A).
        algebraically_closed_field k /\
        (!a g. a IN ring_carrier k /\
               g IN ring_carrier(fraction_ring(poly_ring k (:1)))
               ==> rs a g IN ring_carrier k) /\
        (!a f g. a IN ring_carrier k /\
                 f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
                 g IN ring_carrier(fraction_ring(poly_ring k (:1)))
                 ==> rs a (ring_add (fraction_ring(poly_ring k (:1))) f g) =
                     ring_add k (rs a f) (rs a g)) /\
        (!a c g. a IN ring_carrier k /\ c IN ring_carrier k /\
                 g IN ring_carrier(fraction_ring(poly_ring k (:1)))
                 ==> rs a (ring_mul (fraction_ring(poly_ring k (:1)))
                            ((ring_fractionate (poly_ring k (:1))
                               {y | ring_regular (poly_ring k (:1)) y} o
                              poly_const k) c) g) =
                     ring_mul k c (rs a g)) /\
        (!a g. a IN ring_carrier k /\
               g IN ratfunc_place k
                     (ring_sub (poly_ring k (:1)) (poly_var k one)
                               (poly_const k a))
               ==> rs a g = ring_0 k) /\
        (!a. a IN ring_carrier k
             ==> rs a (ring_inv (fraction_ring(poly_ring k (:1)))
                        (ring_fractionate (poly_ring k (:1))
                           {y | ring_regular (poly_ring k (:1)) y}
                           (ring_sub (poly_ring k (:1)) (poly_var k one)
                                     (poly_const k a)))) =
                 ring_1 k) /\
        (!a n. a IN ring_carrier k /\ 1 <= n
               ==> rs a (ring_inv (fraction_ring(poly_ring k (:1)))
                          (ring_pow (fraction_ring(poly_ring k (:1)))
                            (ring_fractionate (poly_ring k (:1))
                               {y | ring_regular (poly_ring k (:1)) y}
                               (ring_sub (poly_ring k (:1)) (poly_var k one)
                                         (poly_const k a)))
                            (n + 1))) =
                   ring_0 k)
        ==> !g. g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
                (g = ring_0(fraction_ring(poly_ring k (:1))) \/
                 ratfunc_degree k g <= --(&2))
                ==> ring_sum k (ring_carrier k) (\a. rs a g) = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "car")
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "sc")
   (CONJUNCTS_THEN2 (LABEL_TAC "van") (CONJUNCTS_THEN2 (LABEL_TAC "p1")
    (LABEL_TAC "pn"))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_X_INV) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!n q g c.
      poly_deg k q = n /\
      q IN ring_carrier(poly_ring k (:1)) /\
      ~(q = ring_0(poly_ring k (:1))) /\
      g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
      (?p. p IN ring_carrier(poly_ring k (:1)) /\
           ring_mul (fraction_ring(poly_ring k (:1)))
            (ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} q) g =
           ring_fractionate (poly_ring k (:1))
             {y | ring_regular (poly_ring k (:1)) y} p) /\
      c IN ring_carrier k /\
      (ring_sub (fraction_ring(poly_ring k (:1))) g
        (ring_mul (fraction_ring(poly_ring k (:1)))
          ((ring_fractionate (poly_ring k (:1))
             {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
          (ring_inv (fraction_ring(poly_ring k (:1)))
            (ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y}
               (poly_var k one)))) =
       ring_0(fraction_ring(poly_ring k (:1))) \/
       ratfunc_degree k
        (ring_sub (fraction_ring(poly_ring k (:1))) g
          (ring_mul (fraction_ring(poly_ring k (:1)))
            ((ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} o poly_const k) c)
            (ring_inv (fraction_ring(poly_ring k (:1)))
              (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y}
                 (poly_var (k:A ring) one))))) <= --(&2))
      ==> ring_sum k (ring_carrier k) (\a. rs a g) = c`
  ASSUME_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    MAP_EVERY X_GEN_TAC
     [`q:(1->num)->A`; `g:((1->num)->A)#((1->num)->A)->bool`; `c:A`] THEN
    REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 4 DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
    REPLICATE_TAC 2 DISCH_TAC THEN
    ASM_CASES_TAC `?a:A. a IN ring_carrier k /\ poly_eval k q a = ring_0 k`
    THENL
     [ALL_TAC;
      FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE
       [NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
      SUBGOAL_THEN `c:A = ring_0 k` SUBST1_TAC THENL
       [MATCH_MP_TAC RATFUNC_NOROOT_COEFF THEN
        MAP_EVERY EXISTS_TAC
         [`p:(1->num)->A`; `q:(1->num)->A`;
          `g:((1->num)->A)#((1->num)->A)->bool`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `b:A` THEN BETA_TAC THEN
      STRIP_TAC THEN
      USE_THEN "van" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RATFUNC_PLACE_POINT_MEM THEN
      MAP_EVERY EXISTS_TAC [`p:(1->num)->A`; `q:(1->num)->A`] THEN
      ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `p:(1->num)->A`; `q:(1->num)->A`;
                   `g:((1->num)->A)#((1->num)->A)->bool`]
      RATFUNC_PARTIAL_FRACTION_STEP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `d:A`
      (X_CHOOSE_THEN `p':(1->num)->A` (X_CHOOSE_THEN `q':(1->num)->A`
        STRIP_ASSUME_TAC)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `d:A`; `e:num`]
      RATFUNC_POLE_DEGREE) THEN
    MP_TAC(ISPECL [`k:A ring`; `rs:A->(((1->num)->A)#((1->num)->A)->bool)->A`;
                   `a:A`; `d:A`; `e:num`] RATFUNC_POLE_RESIDUE_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul (fraction_ring(poly_ring k (:1)))
       ((ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} o poly_const k) d)
       (ring_inv (fraction_ring(poly_ring k (:1)))
         (ring_pow (fraction_ring(poly_ring k (:1)))
           (ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y}
              (ring_sub (poly_ring k (:1)) (poly_var k one)
                        (poly_const (k:A ring) a))) (SUC e))) IN
      ring_carrier(fraction_ring(poly_ring k (:1)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `d:A`] RATFUNC_CONST_NONZERO) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_INV THEN MATCH_MP_TAC RING_POW THEN
      MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
        `ring_sub (poly_ring k (:1)) (poly_var k one)
                  (poly_const (k:A ring) a)`] RATFUNC_FRACTIONATE_POLY) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `z = ring_mul (fraction_ring(poly_ring k (:1)))
           ((ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} o poly_const k) d)
           (ring_inv (fraction_ring(poly_ring k (:1)))
             (ring_pow (fraction_ring(poly_ring k (:1)))
               (ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y}
                  (ring_sub (poly_ring k (:1)) (poly_var k one)
                            (poly_const (k:A ring) a))) (SUC e)))` THEN
    ABBREV_TAC `d1 = if e = 0 then d else ring_0 (k:A ring)` THEN
    SUBGOAL_THEN `(d1:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "d1" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `poly_deg k (q':(1->num)->A)`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`q':(1->num)->A`;
      `ring_sub (fraction_ring(poly_ring k (:1))) g
         (z:((1->num)->A)#((1->num)->A)->bool)`;
      `ring_sub k c (d1:A)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB] THEN CONJ_TAC THENL
       [EXISTS_TAC `p':(1->num)->A` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RATFUNC_COEFF_STEP THEN ASM_REWRITE_TAC[]];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `g = ring_add (fraction_ring(poly_ring k (:1)))
            (ring_sub (fraction_ring(poly_ring k (:1))) g z)
            (z:((1->num)->A)#((1->num)->A)->bool)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_SUB_ADD_RCANCEL]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (ring_carrier k)
       (\b. ring_add k
              ((rs:A->(((1->num)->A)#((1->num)->A)->bool)->A) b
                 (ring_sub (fraction_ring(poly_ring k (:1))) g z))
              (rs b z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "add" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\b. (rs:A->(((1->num)->A)#((1->num)->A)->bool)->A) b
             (ring_sub (fraction_ring(poly_ring k (:1))) g z)`;
      `\b. (rs:A->(((1->num)->A)#((1->num)->A)->bool)->A) b z`;
      `ring_carrier (k:A ring)`;
      `{b | b IN ring_carrier k /\ poly_eval k q (b:A) = ring_0 k}`]
      RING_SUM_ADD_SUPPORT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] POLY_ROOT_BOUND) THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
        SIMP_TAC[SUBSET; IN_ELIM_THM];
        X_GEN_TAC `b:A` THEN DISCH_TAC THEN CONJ_TAC THEN
        USE_THEN "car" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB];
        X_GEN_TAC `b:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        SUBGOAL_THEN `~(poly_eval k q (b:A) = ring_0 k)` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        CONJ_TAC THEN USE_THEN "van" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
        THENL
         [MATCH_MP_TAC RATFUNC_PLACE_POINT_MEM THEN
          MAP_EVERY EXISTS_TAC [`p':(1->num)->A`; `q':(1->num)->A`] THEN
          ASM_SIMP_TAC[RING_SUB];
          EXPAND_TAC "z" THEN MATCH_MP_TAC RATFUNC_POLE_IN_PLACE THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
          ASM_SMT_TAC[]]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB_ADD_RCANCEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:((1->num)->A)#((1->num)->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
                 `g:((1->num)->A)#((1->num)->A)->bool`]
    FRACTION_RING_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` (X_CHOOSE_THEN `q:(1->num)->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "geq") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_mul (fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} q) g =
    ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring (k:A ring) (:1)) y} p`
  ASSUME_TAC THENL
   [REMOVE_THEN "geq" SUBST1_TAC THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `p:(1->num)->A`;
                   `q:(1->num)->A`]
      FRACTION_RING_LOCALEQUIV_MUL_FRACTIONATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `p:(1->num)->A`;
                   `q:(1->num)->A`; `p:(1->num)->A`; `q:(1->num)->A`]
      FRACTION_RING_LOCALEQUIV_CLAUSES) THEN
    ASM_SIMP_TAC[];
    REMOVE_THEN "geq" (K ALL_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`poly_deg k (q:(1->num)->A)`; `q:(1->num)->A`;
    `g:((1->num)->A)#((1->num)->A)->bool`; `ring_0 k:A`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_0] THEN CONJ_TAC THENL
   [EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`] RATFUNC_CONST_NONZERO) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The residue theorem on k(x) at x - a; adapted elements                    *)
(* ------------------------------------------------------------------------- *)

(* The residue theorem on k(x) at the parameters x - a (k algebraically      *)
(* closed): for G of degree at most -2, the traces of the residues at the    *)
(* finite places sum to 0                                                    *)
let RATFUNC_RESIDUES_SUM_ZERO = prove
 (`!k (R:A->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)->bool) G.
        algebraically_closed_field k /\
        (!a. a IN ring_carrier k
             ==> curve_canonical_residue_data
                  (k,fraction_ring(poly_ring k (:1)))
                  (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o
                   poly_const k)
                  (ratfunc_place k
                    (ring_sub (poly_ring k (:1)) (poly_var k one)
                              (poly_const k a)))
                  (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y}
                     (ring_sub (poly_ring k (:1)) (poly_var k one)
                               (poly_const k a)))
                  (R a)) /\
        G IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        (G = ring_0(fraction_ring(poly_ring k (:1))) \/
         ratfunc_degree k G <= --(&2))
        ==> ring_sum k (ring_carrier k)
             (\a. algebra_trace
                   (k,quotient_ring
                       (subring_generated (fraction_ring(poly_ring k (:1)))
                         (ratfunc_place k
                           (ring_sub (poly_ring k (:1)) (poly_var k one)
                                     (poly_const k a))))
                       {y | y IN ratfunc_place k
                                  (ring_sub (poly_ring k (:1)) (poly_var k one)
                                            (poly_const k a)) /\
                            (y = ring_0(fraction_ring(poly_ring k (:1))) \/
                             ~(ring_inv(fraction_ring(poly_ring k (:1))) y IN
                               ratfunc_place k
                                (ring_sub (poly_ring k (:1)) (poly_var k one)
                                          (poly_const k a))))})
                   (ring_coset
                       (subring_generated (fraction_ring(poly_ring k (:1)))
                         (ratfunc_place k
                           (ring_sub (poly_ring k (:1)) (poly_var k one)
                                     (poly_const k a))))
                       {y | y IN ratfunc_place k
                                  (ring_sub (poly_ring k (:1)) (poly_var k one)
                                            (poly_const k a)) /\
                            (y = ring_0(fraction_ring(poly_ring k (:1))) \/
                             ~(ring_inv(fraction_ring(poly_ring k (:1))) y IN
                               ratfunc_place k
                                (ring_sub (poly_ring k (:1)) (poly_var k one)
                                          (poly_const k a))))} o
                    ring_fractionate (poly_ring k (:1))
                       {y | ring_regular (poly_ring k (:1)) y} o
                    poly_const k)
                   (R a G)) =
            ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> curve_place
               (k,fraction_ring(poly_ring k (:1)))
               (ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
               (ratfunc_place k
                 (ring_sub (poly_ring k (:1)) (poly_var k one)
                           (poly_const k a))) /\
              curve_place_degree
               (k,fraction_ring(poly_ring k (:1)))
               (ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
               (ratfunc_place k
                 (ring_sub (poly_ring k (:1)) (poly_var k one)
                           (poly_const k a))) = 1 /\
              ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}
                (ring_sub (poly_ring k (:1)) (poly_var k one)
                          (poly_const k a)) IN
              ring_carrier(fraction_ring(poly_ring k (:1))) /\
              ~(ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y}
                 (ring_sub (poly_ring k (:1)) (poly_var k one)
                           (poly_const k a)) =
                ring_0(fraction_ring(poly_ring k (:1))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE; RATFUNC_PLACE_POINT_DEGREE;
                 RATFUNC_FRACTIONATE_POLY] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `poly_deg k (ring_sub (poly_ring k (:1)) (poly_var k one)
                           (poly_const (k:A ring) a)) = 1` THEN
    ASM_REWRITE_TAC[RATFUNC_POLY_DEG_0_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\a g. algebra_trace
          (k,quotient_ring
              (subring_generated (fraction_ring(poly_ring k (:1)))
                (ratfunc_place k
                  (ring_sub (poly_ring k (:1)) (poly_var k one)
                            (poly_const k a))))
              {y | y IN ratfunc_place k
                         (ring_sub (poly_ring k (:1)) (poly_var k one)
                                   (poly_const k a)) /\
                   (y = ring_0(fraction_ring(poly_ring k (:1))) \/
                    ~(ring_inv(fraction_ring(poly_ring k (:1))) y IN
                      ratfunc_place k
                       (ring_sub (poly_ring k (:1)) (poly_var k one)
                                 (poly_const k a))))})
          (ring_coset
              (subring_generated (fraction_ring(poly_ring k (:1)))
                (ratfunc_place k
                  (ring_sub (poly_ring k (:1)) (poly_var k one)
                            (poly_const k a))))
              {y | y IN ratfunc_place k
                         (ring_sub (poly_ring k (:1)) (poly_var k one)
                                   (poly_const k a)) /\
                   (y = ring_0(fraction_ring(poly_ring k (:1))) \/
                    ~(ring_inv(fraction_ring(poly_ring k (:1))) y IN
                      ratfunc_place k
                       (ring_sub (poly_ring k (:1)) (poly_var k one)
                                 (poly_const k a))))} o
           ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} o
           poly_const k)
          ((R:A->(((1->num)->A)#((1->num)->A)->bool)->
              (((1->num)->A)#((1->num)->A)->bool)->bool) a g)`]
    RATFUNC_RESIDUES_SUM_GEN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    (MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)`;
      `ratfunc_place k
        (ring_sub (poly_ring k (:1)) (poly_var k one)
                  (poly_const (k:A ring) a))`;
      `ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y}
         (ring_sub (poly_ring k (:1)) (poly_var k one)
                   (poly_const (k:A ring) a))`;
      `(R:A->(((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)->bool) a`]
      CURVE_CANONICAL_RESIDUE_TRACE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[]);
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* An adapted separating element: for finitely many places w with elements   *)
(* t w of order 1 and constants c w, some x with l finite and separable over *)
(* k(x) has x = c w + t w modulo m_w^M at each w (k perfect, M >= 2)         *)
let CURVE_ADAPTED_ELEMENT_EXISTS = prove
 (`!k l (h:A->B) x0 s t c M.
        perfect_field k /\ field_extension (k,l) h /\
        x0 IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I /\
        FINITE s /\ ~(s = {}) /\ 2 <= M /\
        (!w. w IN s ==> curve_place (k,l) h w) /\
        (!w. w IN s ==> t w IN ring_carrier l /\ curve_ord l w (t w) = &1) /\
        (!w. w IN s ==> c w IN ring_carrier k)
        ==> ?x. x IN ring_carrier l /\
                transcendental_over (k,l) h x /\
                finite_extension
                 (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                 I /\
                separable_extension
                 (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                 I /\
                !w. w IN s
                    ==> ring_sub l x (ring_add l (h(c w)) (t w)) = ring_0 l \/
                        &M <= curve_ord l w
                               (ring_sub l x (ring_add l (h(c w)) (t w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERFECT_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!w. w IN s ==> (h:A->B)((c:(B->bool)->A) w) IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:(B->bool)->bool`;
    `\w:B->bool. ring_add l ((h:A->B)((c:(B->bool)->A) w))
                           ((t:(B->bool)->B) w)`;
    `\w:B->bool. --(&M:int)`] CURVE_PLACES_APPROX) THEN
  REWRITE_TAC[INT_NEG_NEG] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ap"))) THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&2 <= (&M:int)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> ~(ring_sub l x ((h:A->B)((c:(B->bool)->A) w)) = ring_0 l) /\
            curve_ord l w (ring_sub l x (h(c w))) = &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) w /\
      (t:(B->bool)->B) w IN ring_carrier l /\ curve_ord l w (t w) = &1 /\
      (h:A->B)((c:(B->bool)->A) w) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((t:(B->bool)->B) w = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w ((t:(B->bool)->B) w) = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "ap" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub l x ((h:A->B)((c:(B->bool)->A) w)) =
      ring_add l ((t:(B->bool)->B) w)
       (ring_sub l x (ring_add l (h(c w)) (t w)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:B ring) x b =
        ring_add r t (ring_sub r x (ring_add r b t))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `dd = ring_sub l x (ring_add l ((h:A->B)((c:(B->bool)->A) w))
                                    ((t:(B->bool)->B) w))` THEN
    SUBGOAL_THEN `(dd:B) IN ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "dd" THEN ASM_SIMP_TAC[RING_SUB; RING_ADD]; ALL_TAC] THEN
    ASM_CASES_TAC `dd:B = ring_0 l` THEN ASM_SIMP_TAC[RING_ADD_RZERO] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `(t:(B->bool)->B) w`; `dd:B`] CURVE_ORD_ADD_STRICT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `curve_ord l w (ring_add l ((t:(B->bool)->B) w) dd) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY] o
    check (fun th -> concl th = `~(s:(B->bool)->bool = {})`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `w0:B->bool`) THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) w0 /\
    (h:A->B)((c:(B->bool)->A) w0) IN ring_carrier l /\
    (c:(B->bool)->A) w0 IN ring_carrier k /\
    ~(ring_sub l x ((h:A->B)((c:(B->bool)->A) w0)) = ring_0 l) /\
    curve_ord l w0 (ring_sub l x (h(c w0))) = &1`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) x` ASSUME_TAC THENL
   [REWRITE_TAC[transcendental_over] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:B->bool`;
      `ring_sub l x ((h:A->B)((c:(B->bool)->A) w0))`]
      CURVE_ORD_TRANSCENDENTAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB] THEN INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[transcendental_over] THEN
    MATCH_MP_TAC(TAUT `p ==> ~(q /\ ~p)`) THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_SUB THEN ASM_SIMP_TAC[ALGEBRAIC_OVER_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ring_char (k:A ring) = 0` THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                 RING_CHAR_SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `x:B`]
    FUNCTION_FIELD_SEPARATING_NOT_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `prime(ring_char (k:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (l:B ring) = ring_char (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?d. d IN ring_carrier k /\
        ring_pow k d (ring_char k) = (c:(B->bool)->A) w0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `perfect_field (k:A ring)` THEN
    REWRITE_TAC[perfect_field] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) d IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l x ((h:A->B)((c:(B->bool)->A) w0)) =
    ring_pow l (ring_sub l y (h(d:A))) (ring_char (k:A ring))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow l (ring_sub l y ((h:A->B) d)) (ring_char (k:A ring)) =
      ring_sub l (ring_pow l y (ring_char k))
                 (ring_pow l (h d) (ring_char k))`
    SUBST1_TAC THENL
     [MP_TAC(ISPEC `l:B ring` RING_ENDOMORPHISM_FROBENIUS) THEN
      ASM_REWRITE_TAC[ring_endomorphism] THEN
      DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B)((c:(B->bool)->A) w0) =
      ring_pow l (h d) (ring_char (k:A ring))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
        (fun th -> concl th = `ring_pow k (d:A) (ring_char k) =
                               (c:(B->bool)->A) w0`)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l y ((h:A->B) d) IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:B->bool`;
    `ring_sub l y ((h:A->B) d)`; `ring_char (k:A ring)`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) &&
              lhs(concl th) =
              `ring_sub l x ((h:A->B)((c:(B->bool)->A) w0))`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[INT_MUL_EQ_1] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_ARITH `~(&n:int = --(&1))`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  UNDISCH_TAC `prime(ring_char (k:A ring))` THEN ASM_REWRITE_TAC[PRIME_1]);;
