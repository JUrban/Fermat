(* ========================================================================= *)
(* Orders at a regular prolongation. Setting as in FLT/curveprolong.ml: a    *)
(* field extension h: k -> l with k algebraically closed, a valuation        *)
(* subring v of k with residue map s: v -> fb, a regular prolongation (w,r)  *)
(* of v to l, and x IN w whose residue r x is transcendental over the        *)
(* residue field kb = subfield_generated fb (IMAGE s v), with l finite over  *)
(* k(x) of the same degree as fb over kb(r x). For f integral over k[x], the *)
(* places pl of l over k with x - h a in the maximal ideal of pl for some a  *)
(* IN v are compared with the places wb of the residue curve (kb,fb)         *)
(* containing r x: ord_wb (r f) <= the sum of ord_pl f over the places pl    *)
(* centred at the zero of r x - s a                                          *)
(* (REGULAR_PROLONGATION_ORD_RESIDUE_LE_SUM_ORD), the place over a residue   *)
(* place is unique (REGULAR_PROLONGATION_RESIDUE_PLACE_UNIQUE), and the two  *)
(* sums agree (REGULAR_PROLONGATION_SUM_ORD_EQ_SUM_ORD_RESIDUE; for every f  *)
(* of l when r is onto on the integral closures,                             *)
(* REGULAR_PROLONGATION_SUM_ORD_EQ_ORD_RESIDUE). Also                        *)
(* CURVE_INTEGRAL_UNIFORMIZER_ALGCLOSED.                                     *)
(* Residue spans of families of regular prolongations                        *)
(* (REGULAR_PROLONGATIONS_RESIDUE_SPAN_INTER_CONSTANT,                       *)
(* REGULAR_PROLONGATIONS_RESIDUE_CONSTANT_OF_LE) and the residue map on      *)
(* integral closures when the genus does not drop                            *)
(* (REGULAR_PROLONGATION_RESIDUE_INTEGRAL_SURJECTIVE_OF_GENUS_EQ).           *)
(* Idempotents modulo an ideal with a common scalar                          *)
(* (LOCAL_RING_IDEMPOTENTS_MOD_MAXIMAL_COMMON_SCALAR).                       *)
(* Local and two-sided expansions in a Gauss basis                           *)
(* (REGULAR_PROLONGATIONS_GAUSS_BASIS_LOCAL_EXPANSION,                       *)
(* REGULAR_PROLONGATIONS_GAUSS_BASIS_TWO_SIDED_EXPANSION). One-use helpers   *)
(* are local.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 39 theorems of this file are kept.  *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/dedekind_extension.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/dimension.ml";;
needs "ANT/valuation_residue.ml";;
needs "FLT/curveprolong.ml";;
needs "Library/isum_lemmas.ml";;

let TRANSCENDENTAL_OVER_SUB_IMAGE_NONZERO = prove
 (`!k l (h:A->B) x c.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        c IN ring_carrier k
        ==> ring_sub l (h c) x IN ring_carrier l /\
            ~(ring_sub l (h c) x = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ x IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER; field_extension;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB];
    ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
    ASM_MESON_TAC[TRANSCENDENTAL_OVER_NE_IMAGE]]);;

let CURVE_PLACE_NONUNIT_EQ_ORD_POS = prove
 (`!k l (h:A->B) w y.
        curve_place (k,l) h w /\ y IN ring_carrier l /\ ~(y = ring_0 l)
        ==> (y IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} <=>
             &0 < curve_ord l w y)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM; INT_LT_LE] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_PLACE_UNIT_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_PLACE_ORD_NONNEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let CURVE_PLACE_RESIDUE_CONSTANT_FINITE_ADJOIN = prove
 (`!k l (h:A->B) x w y.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\ y IN w
        ==> ?c. c IN ring_carrier k /\
                ring_sub l (h c) y IN
                {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `{z | z IN (w:B->bool) /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`;
    `y:B`] CURVE_EVAL_EXISTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `{z | z IN (w:B->bool) /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`]
    CURVE_PLACE_MAXIMAL_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`]
    CURVE_PLACE_RATIONAL_ALGCLOSED) THEN
  ASM_SIMP_TAC[]);;

let CURVE_INTEGRAL_ORD_BOUNDS_UNIT = prove
 (`!k l (h:A->B) x p (bs:(B->bool)->bool) (c:(B->bool)->A)
    (n:(B->bool)->num).
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        curve_place (k,l) h p /\ x IN p /\ FINITE bs /\
        (!q. q IN bs
             ==> curve_place (k,l) h q /\ x IN q /\ c q IN ring_carrier k /\
                 &0 < curve_ord l q (ring_sub l (h(c q)) x) /\
                 curve_ord l p (ring_sub l (h(c q)) x) = &0)
        ==> ?u. u IN ring_carrier l /\ ~(u = ring_0 l) /\
                curve_ord l p u = &0 /\
                (!q. curve_place (k,l) h q /\ x IN q ==> u IN q) /\
                (!q. q IN bs ==> &(n q) <= curve_ord l q u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
                    a /\ b /\ c /\ d ==> e ==> f ==> g`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. curve_place (k,l) (h:A->B) q ==> q subring_of l`
  ASSUME_TAC THENL
   [SMT_TAC[curve_place; valuation_subring]; ALL_TAC] THEN
  SPEC_TAC(`bs:(B->bool)->bool`,`bs:(B->bool)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `ring_1 l:B` THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[IN_SUBRING_1; CURVE_ORD_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q0:B->bool`; `s:(B->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_THEN(fun th ->
    MP_TAC(MP ih (CONJUNCT2 th)) THEN ASSUME_TAC(CONJUNCT2 th) THEN
    STRIP_ASSUME_TAC(CONJUNCT1 th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
    `(c:(B->bool)->A) q0`] TRANSCENDENTAL_OVER_SUB_IMAGE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. curve_place (k,l) (h:A->B) q /\ x IN q
        ==> ring_sub l (h((c:(B->bool)->A) q0)) x IN q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
    ASM_SMT_TAC[curve_place];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. curve_place (k,l) (h:A->B) q
        ==> curve_ord l q
             (ring_mul l u
               (ring_pow l (ring_sub l (h((c:(B->bool)->A) q0)) x)
                 ((n:(B->bool)->num) q0))) =
            curve_ord l q u +
            &(n q0) * curve_ord l q (ring_sub l (h(c q0)) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`; `u:B`;
      `ring_pow l (ring_sub l ((h:A->B)((c:(B->bool)->A) q0)) x)
        ((n:(B->bool)->num) q0)`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`;
      `ring_sub l ((h:A->B)((c:(B->bool)->A) q0)) x`;
      `(n:(B->bool)->num) q0`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul l u
     (ring_pow l (ring_sub l ((h:A->B)((c:(B->bool)->A) q0)) x)
       ((n:(B->bool)->num) q0))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW];
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; FIELD_POW_EQ_0; RING_POW];
    ASM_SIMP_TAC[INT_MUL_RZERO; INT_ADD_LID];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[IN_SUBRING_POW];
    SUBGOAL_THEN `&0 <= curve_ord l q0 (u:B)` ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= &((n:(B->bool)->num) q0) *
            (curve_ord l q0 (ring_sub l ((h:A->B)((c:(B->bool)->A) q0)) x) -
             &1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC;
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) q /\ x IN q`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= &((n:(B->bool)->num) q0) *
            curve_ord l q (ring_sub l ((h:A->B)((c:(B->bool)->A) q0)) x)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN
      MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&((n:(B->bool)->num) q) <= curve_ord l q (u:B)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC]);;

let CURVE_INTEGRAL_UNIFORMIZER_ALGCLOSED = prove
 (`!k l (h:A->B) x p.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h p /\ x IN p
        ==> ?t. integral_element
                 (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                 I t /\
                curve_ord l p t = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `field(l:B ring) /\ ring_homomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. curve_place (k,l) (h:A->B) q ==> q subring_of l`
  ASSUME_TAC THENL
   [SMT_TAC[curve_place; valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `p:B->bool`;
    `x:B`] CURVE_PLACE_RESIDUE_CONSTANT_FINITE_ADJOIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `c0:A`]
    TRANSCENDENTAL_OVER_SUB_IMAGE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < curve_ord l p (ring_sub l ((h:A->B) c0) x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
      `ring_sub l ((h:A->B) c0) x`] CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `(p:B->bool) INSERT
     {q | curve_place (k,l) (h:A->B) q /\
          ~(ring_inv l (ring_sub l (h(c0:A)) x) IN q)}`;
    `\q:B->bool. if q = p then (&1:int) else &0`] CURVE_PLACES_APPROX_ORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FORALL_IN_INSERT; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t0:B) IN p` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `bs = {q | curve_place (k,l) (h:A->B) q /\ ~((t0:B) IN q) /\ x IN q}` THEN
  SUBGOAL_THEN `FINITE (bs:(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "bs" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{q | curve_place (k,l) (h:A->B) q /\ ~((t0:B) IN q)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN bs
        ==> ?a. a IN ring_carrier k /\
                &0 < curve_ord l q (ring_sub l ((h:A->B) a) x) /\
                curve_ord l p (ring_sub l (h a) x) = &0`
  MP_TAC THENL
   [EXPAND_TAC "bs" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q:B->bool = p)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l (ring_sub l ((h:A->B) c0) x) IN q`
    ASSUME_TAC THENL
     [REFUTE_THEN ASSUME_TAC THEN
      UNDISCH_TAC `~((t0:B) IN q)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l q (ring_sub l ((h:A->B) c0) x) = &0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`;
        `ring_sub l ((h:A->B) c0) x`] CURVE_PLACE_UNIT_ORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SMT_TAC[curve_place];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `q:B->bool`;
      `x:B`] CURVE_PLACE_RESIDUE_CONSTANT_FINITE_ADJOIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`]
      TRANSCENDENTAL_OVER_SUB_IMAGE_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < curve_ord l q (ring_sub l ((h:A->B) a) x)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`;
        `ring_sub l ((h:A->B) a) x`] CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub l ((h:A->B) a) x =
      ring_add l (h(ring_sub k a c0)) (ring_sub l (h c0) x)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(h:A->B)(ring_sub k a c0) = ring_sub l (h a) (h c0)`
      SUBST1_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB]; ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub (r:B ring) y x =
        ring_add r (ring_sub r y z) (ring_sub r z x)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B)(ring_sub k a c0) = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `&0 < curve_ord l q (ring_sub l ((h:A->B) a) x)` THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; INT_LT_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
      `(h:A->B)(ring_sub k a c0)`; `ring_sub l ((h:A->B) c0) x`]
      CURVE_ORD_ADD_STRICT) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
      `ring_sub k (a:A) c0`] CURVE_ORD_CONST) THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `cq:(B->bool)->A` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `p:B->bool`;
    `bs:(B->bool)->bool`; `cq:(B->bool)->A`;
    `\q:B->bool. num_of_int(--(curve_ord l q (t0:B)))`]
        CURVE_INTEGRAL_ORD_BOUNDS_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) q /\ x IN q`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(q:B->bool) IN bs` THEN EXPAND_TAC "bs" THEN
      SIMP_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul l t0 u:B` THEN
  SUBGOAL_THEN `curve_ord l p (ring_mul l t0 u:B) = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `t0:B`;
      `u:B`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_INTEGRAL_ADJOIN_OF_PLACES THEN
  EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[RING_MUL] THEN
  X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(t0:B) IN q` THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:B->bool) IN bs` ASSUME_TAC THENL
   [EXPAND_TAC "bs" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l q (t0:B) < &0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((t0:B) IN q)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `--(curve_ord l q (t0:B)) <= curve_ord l q (u:B)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&(num_of_int(--(curve_ord l q (t0:B)))) = --(curve_ord l q t0)`
    (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`; `t0:B`;
    `u:B`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC);;

let CURVE_PLACE_IN_OF_SUB_CONSTANT_NONUNIT = prove
 (`!k l (h:A->B) v pl x a.
        field_extension (k,l) h /\ valuation_subring k v /\
        curve_place (k,l) h pl /\ x IN ring_carrier l /\ a IN v /\
        ring_sub l x (h a) IN
        {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
        ==> x IN pl`,
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(pl:B->bool) subring_of l /\ (h:A->B) a IN pl`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[curve_place; valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_add l (ring_sub l x ((h:A->B) a)) (h a) = x`
  (SUBST1_TAC o SYM) THENL
   [ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x`];
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]]);;

let VALUATION_SUBRING_RESIDUE_HOM_SURJECTIVE = prove
 (`!(k:A ring) (v:A->bool) z.
     valuation_subring k v /\
     z IN ring_carrier (residue_field (subring_generated k v)
            {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))})
     ==> ?a. a IN v /\
             residue_hom (subring_generated k v)
               {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a = z`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `M = {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN (v:A->bool)))}`
       THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(v:A->bool) subring_of k /\ ring_carrier(subring_generated k v) = v`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated k v) (M:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `M:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `M:A->bool`]
    RING_ISOMORPHISM_QUOTIENT_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[RING_ISOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(A->bool)->(A#A->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(z:(A#A->bool)->bool) IN IMAGE (f:(A->bool)->(A#A->bool)->bool)
           (ring_carrier(quotient_ring (subring_generated k v) M))`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; MAXIMAL_IMP_RING_IDEAL;
               IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let VALUATION_SUBRING_HOMOMORPHISM_CLAUSES = prove
 (`!(l:B ring) (w:B->bool) (fb:C ring) (r:B->C).
     valuation_subring l w /\ ring_homomorphism (subring_generated l w,fb) r
     ==> w subring_of l /\
         (!x. x IN w ==> x IN ring_carrier l /\ r x IN ring_carrier fb) /\
         r (ring_0 l) = ring_0 fb /\
         (!x y. x IN w /\ y IN w
                ==> r (ring_add l x y) = ring_add fb (r x) (r y) /\
                    r (ring_mul l x y) = ring_mul fb (r x) (r y)) /\
         (!x. x IN w ==> r (ring_neg l x) = ring_neg fb (r x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  UNDISCH_TAC
   `ring_homomorphism (subring_generated (l:B ring) (w:B->bool),(fb:C ring))
      (r:B->C)` THEN
  ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING;
               SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[subring_of; SUBSET]) THEN
  ASM_SIMP_TAC[]);;

let VALUATION_SUBRING_RESIDUE_COMPOSE_HOMOMORPHISM = prove
 (`!(k:A ring) (v:A->bool) (Fb:C ring) (s:A->C)
    (t:((A#A->bool)->bool)->C).
     valuation_subring k v /\ field Fb /\
     ring_homomorphism (residue_field (subring_generated (k:A ring) v)
           {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},Fb) t /\
     (!a. a IN v ==> s a = t (residue_hom (subring_generated k v) {z:A | z
         IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a))
     ==> ring_homomorphism (subring_generated k v,Fb) s /\
         (!a. a IN v
              ==> (s a = ring_0 Fb <=> a = ring_0 k \/ ~(ring_inv k a IN
                  v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime_ideal (subring_generated (k:A ring) v) {z:A | z IN v
      /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`
   ASSUME_TAC THENL
  [MATCH_MP_TAC MAXIMAL_IMP_PRIME_IDEAL THEN
   ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:A ring) v) = v`
   ASSUME_TAC THENL
  [ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `{z:A | z IN v /\ (z =
      ring_0 k \/ ~(ring_inv k z IN v))}`]
    RING_HOMOMORPHISM_RESIDUE_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
           {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`; `Fb:C
               ring`; `t:((A#A->bool)->bool)->C`]
    FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_RESIDUE_FIELD] THEN ANTS_TAC THENL
  [ASM_SMT_TAC[field; TRIVIAL_RING_10]; ALL_TAC] THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN CONJ_TAC THENL
  [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
   EXISTS_TAC `(t:((A#A->bool)->bool)->C) o
               residue_hom (subring_generated (k:A ring) v) {z:A | z IN v
                   /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}` THEN
   ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
   EXISTS_TAC `residue_field (subring_generated (k:A ring) v)
           {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}` THEN
               ASM_REWRITE_TAC[];
   X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
   MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `{z:A | z IN v /\ (z =
       ring_0 k \/ ~(ring_inv k z IN v))}`; `a:A`]
     RESIDUE_HOM_EQ_0) THEN
   ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   SUBGOAL_THEN `residue_hom (subring_generated (k:A ring) v) {z:A | z IN v
       /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a IN
                 ring_carrier(residue_field (subring_generated (k:A ring) v)
           {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))})`
               ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (subring_generated (k:A ring)
       v,residue_field (subring_generated (k:A ring) v)
           {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))})
     (residue_hom (subring_generated k v) {z:A | z IN v /\ (z = ring_0 k \/
         ~(ring_inv k z IN v))})` THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
   SUBGOAL_THEN `(t:((A#A->bool)->bool)->C) (ring_0(residue_field
       (subring_generated (k:A ring) v)
           {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))})) =
               ring_0 Fb`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
   EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0]]);;

let VALUATION_SUBRING_RESIDUE_COMPOSE_EXTENSION = prove
 (`!(k:A ring) (v:A->bool) (Fb:C ring) (s:A->C)
    (t:((A#A->bool)->bool)->C).
     valuation_subring k v /\ field Fb /\ ring_homomorphism (residue_field
         (subring_generated (k:A ring) v)
           {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},Fb) t /\
     (!a. a IN v ==> s a = t (residue_hom (subring_generated k v) {z:A | z
         IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a))
     ==> field_extension (residue_field (subring_generated (k:A ring) v)
           {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},Fb) t /\
         IMAGE t (ring_carrier (residue_field (subring_generated (k:A ring)
             v)
           {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))})) =
               IMAGE s v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime_ideal (subring_generated (k:A ring) v) {z:A | z IN v
      /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`
   ASSUME_TAC THENL
  [MATCH_MP_TAC MAXIMAL_IMP_PRIME_IDEAL THEN
   ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:A ring) v) = v`
   ASSUME_TAC THENL
  [ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
   ALL_TAC] THEN
  CONJ_TAC THENL
  [ASM_SIMP_TAC[field_extension; FIELD_RESIDUE_FIELD] THEN
   MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
   ASM_SIMP_TAC[FIELD_RESIDUE_FIELD] THEN ASM_SMT_TAC[field;
       TRIVIAL_RING_10];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `{z:A | z IN v /\ (z =
      ring_0 k \/ ~(ring_inv k z IN v))}`]
    RING_HOMOMORPHISM_RESIDUE_HOM) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  X_GEN_TAC `x:C` THEN EQ_TAC THENL
  [DISCH_THEN(X_CHOOSE_THEN `c:(A#A->bool)->bool` STRIP_ASSUME_TAC) THEN
   MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `c:(A#A->bool)->bool`]
     VALUATION_SUBRING_RESIDUE_HOM_SURJECTIVE) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
       THEN
   EXISTS_TAC `a:A` THEN ASM_SIMP_TAC[];
   DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `residue_hom (subring_generated (k:A ring) v) {z:A | z IN v
       /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a` THEN
   ASM_SIMP_TAC[]]);;

let REGULAR_PROLONGATION_INTEGRAL_MONIC_RELATION = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x f.
        field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        f IN ring_carrier l /\
        integral_element
         (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I f /\
        (!vr. valuation_subring l vr /\
             (!e. e IN
                  ring_carrier(subfield_generated l
                                (x INSERT IMAGE h (ring_carrier k)))
                  ==> (e IN vr <=> e IN w))
             ==> f IN vr)
        ==> ?p. p IN ring_carrier
                 (poly_ring (poly_ring (subring_generated k v) (:1)) (:1)) /\
                monic (poly_ring (subring_generated k v) (:1)) p /\
                poly_extend (poly_ring (subring_generated k v) (:1),l)
                 (\q. poly_extend(k,l) h (\u. x) q) (\u. f) p = ring_0 l`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs fbf sh s0 rp xw tr fl hi h3" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) x`
   (fun th -> ASSUME_TAC th THEN
              ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [transcendental_over]
                                    th))) THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
      REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring k (v:A->bool)` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  ABBREV_TAC `sx = (x:B) INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
  SUBGOAL_THEN `(sx:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "sx" THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier (subring_generated l sx) /\
    (!a. a IN ring_carrier k
         ==> (h:A->B) a IN ring_carrier (subring_generated l sx))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; GEN_TAC THEN DISCH_TAC] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "sx" THEN REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (subfield_generated l (sx:B->bool)) /\
    field_extension (subfield_generated l sx,l) (I:B->B) /\
    ring_1 (subfield_generated l sx) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    REWRITE_TAC(tl(CONJUNCTS SUBFIELD_GENERATED));
    ALL_TAC] THEN
  MP_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM
    (ASSUME `field_extension (subfield_generated l (sx:B->bool),l) (I:B->B)`)))
  THEN DISCH_TAC THEN
  SUBGOAL_THEN `integral_element (subring_generated l (sx:B->bool),l) I f`
  ASSUME_TAC THENL
   [FIRST [ASM_REWRITE_TAC[]; EXPAND_TAC "sx" THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (subfield_generated l (sx:B->bool),l) I f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (sx:B->bool)`;
                   `subfield_generated l (sx:B->bool)`; `l:B ring`;
                   `I:B->B`; `I:B->B`; `f:B`]
      INTEGRAL_ELEMENT_MINIMAL_POLYNOMIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_O_ID] THEN
      MP_TAC(ISPECL [`l:B ring`; `sx:B->bool`]
        FIELD_OF_FRACTIONS_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM);
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated l (sx:B->bool)`; `l:B ring`;
                 `f:B`] MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. coeff j (minimal_polynomial (subfield_generated l (sx:B->bool),l)
                  (I:B->B) f) IN
        ring_carrier(subring_generated l sx)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_COEFF_SUBFIELD THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_carrier k:A->bool`;
                   `x:B`] VALUATION_SUBRING_ADJOIN_INTEGRALLY_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[valuation_subring; CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. coeff j (minimal_polynomial (subfield_generated l (sx:B->bool),l)
                  (I:B->B) f) IN w`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                   `f:B`; `j:num`] REGULAR_PROLONGATION_MINPOLY_COEFF_IN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `kx = subfield_generated l (sx:B->bool)` THEN
  ABBREV_TAC `qm = minimal_polynomial (kx,l) (I:B->B) f` THEN
  ABBREV_TAC `d = poly_deg (kx:B ring) (qm:(1->num)->B)` THEN
  SUBGOAL_THEN `coeff d (qm:(1->num)->B) = ring_1 l` ASSUME_TAC THENL
   [UNDISCH_TAC `monic (kx:B ring) (qm:(1->num)->B)` THEN
    ASM_REWRITE_TAC[monic];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. !j. (c j:(1->num)->A) IN ring_carrier(poly_ring k (:1)) /\
            poly_extend(k,l) (h:A->B) (\u. x) (c j) =
            coeff j (qm:(1->num)->B)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      IMAGE_POLY_EXTEND_1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `coeff j (qm:(1->num)->B)` o MATCH_MP (SET_RULE
     `IMAGE (f:C->D) s = t ==> !y. y IN t ==> ?z. z IN s /\ f z = y`)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j i. coeff i ((c:num->(1->num)->A) j) IN v` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                   `(c:num->(1->num)->A) j`; `i:num`]
      REGULAR_PROLONGATION_COEFF_IN_OF_EVAL_IN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. (c:num->(1->num)->A) j IN
        ring_carrier(poly_ring (subring_generated k v) (:1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `(c:num->(1->num)->A) j`]
      IN_POLY_RING_SUBRING_GENERATED_COEFF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1 (poly_ring (subring_generated k (v:A->bool)) (:1)) =
      ring_0 (poly_ring (subring_generated k v) (:1)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_SUBRING_GENERATED_CLAUSES] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    DISCH_THEN(MP_TAC o AP_TERM `coeff 0:((1->num)->A)->A`) THEN
    REWRITE_TAC[COEFF_POLY_0; COEFF_POLY_1] THEN
    MP_TAC(ISPEC `k:A ring` FIELD_IMP_NONTRIVIAL_RING) THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_sum (poly_ring (poly_ring (subring_generated k v) (:1)) (:1))
     {t | t < d + 1}
     (\t. ring_mul (poly_ring (poly_ring (subring_generated k v) (:1)) (:1))
           (poly_const (poly_ring (subring_generated k v) (:1))
             (if t = d then ring_1 (poly_ring (subring_generated k v) (:1))
              else (c:num->(1->num)->A) t))
           (ring_pow (poly_ring (poly_ring (subring_generated k v) (:1)) (:1))
             (poly_var (poly_ring (subring_generated k v) (:1)) one) t))` THEN
  ABBREV_TAC
   `p = ring_sum (poly_ring (poly_ring (subring_generated k v) (:1)) (:1))
     {t | t < d + 1}
     (\t. ring_mul (poly_ring (poly_ring (subring_generated k v) (:1)) (:1))
           (poly_const (poly_ring (subring_generated k v) (:1))
             (if t = d then ring_1 (poly_ring (subring_generated k v) (:1))
              else (c:num->(1->num)->A) t))
           (ring_pow (poly_ring (poly_ring (subring_generated k v) (:1)) (:1))
             (poly_var (poly_ring (subring_generated k v) (:1)) one) t))` THEN
  SUBGOAL_THEN
   `(p:(1->num)->((1->num)->A)) IN
    ring_carrier(poly_ring (poly_ring (subring_generated k v) (:1)) (:1))`
  ASSUME_TAC THENL [EXPAND_TAC "p" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. coeff j (p:(1->num)->((1->num)->A)) =
        if j < d + 1
        then (if j = d then ring_1 (poly_ring (subring_generated k v) (:1))
              else (c:num->(1->num)->A) j)
        else ring_0 (poly_ring (subring_generated k v) (:1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "p" THEN
    MP_TAC(ISPECL
     [`poly_ring (subring_generated k v) (:1):((1->num)->A) ring`;
      `\t. if t = d then ring_1 (poly_ring (subring_generated k v) (:1))
           else (c:num->(1->num)->A) t`;
      `(d:num) + 1`; `j:num`] COEFF_RING_SUM_MONOMIALS) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `t:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_1];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg (poly_ring (subring_generated k v) (:1))
             (p:(1->num)->((1->num)->A)) = d`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN
    ASM_REWRITE_TAC[ARITH_RULE `(d:num) < d + 1`] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL];
      X_GEN_TAC `t:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[monic; ARITH_RULE `(d:num) < d + 1`] THEN
  REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (subring_generated k v) (:1),l)
                     (poly_extend(k,l) (h:A->B) (\u. x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `(:1)`;
                   `h:A->B`; `\u:1. (x:B)`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
    REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED; IN_UNIV] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (subring_generated k v) (:1):((1->num)->A) ring`;
                 `l:B ring`; `poly_extend(k,l) (h:A->B) (\u:1. x)`;
                 `\u:1. (f:B)`; `p:(1->num)->((1->num)->A)`; `d:num`]
    POLY_EXTEND_UNIVARIATE_LE) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sum l (0..d)
     (\i. ring_mul l (coeff i (qm:(1->num)->B)) (ring_pow l f i)) =
    ring_0 l`
  (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THENL
   [MP_TAC(ISPECL [`kx:B ring`; `l:B ring`; `I:B->B`; `\u:1. (f:B)`;
                   `qm:(1->num)->B`; `d:num`] POLY_EXTEND_UNIVARIATE_LE) THEN
    ASM_REWRITE_TAC[LE_REFL; I_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `(i:num) <= d ==> i < d + 1`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[POLY_SUBRING_GENERATED_CLAUSES] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN ASM_SIMP_TAC[POLY_EXTEND_1]);;

let REGULAR_PROLONGATION_RESIDUE_INTEGRAL_IN_PLACE =
  let iagb_k2 = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x f.
          field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          f IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I f
          ==> integral_element
               (subring_generated fb (r x INSERT IMAGE s v),fb) I (r f)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_prolongation])
    THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
      check (fun th -> concl th = `valuation_subring l (w:B->bool)`)) THEN
    SUBGOAL_THEN `!y:B. y IN w ==> y IN ring_carrier l` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y:B. y IN w ==> (r:B->C) y IN ring_carrier fb` ASSUME_TAC
    THENL
     [REWRITE_TAC[GSYM(ASSUME `IMAGE (r:B->C) w = ring_carrier fb`)] THEN
      SIMP_TAC[FUN_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l /\ (x:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                   `f:B`] REGULAR_PROLONGATION_INTEGRAL_MONIC_RELATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `vr:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                     `vr:B->bool`] REGULAR_PROLONGATION_EQ_OF_AGREE_ADJOIN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->((1->num)->A)` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_subring k (v:A->bool)` THEN
      SIMP_TAC[valuation_subring];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(subring_generated k v,l) (h:A->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring (subring_generated k v) (:1),l)
                       (\q. poly_extend(k,l) (h:A->B) (\u:1. x) q)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\q. poly_extend(k,l) (h:A->B) (\u:1. x) q) =
        poly_extend(subring_generated k v,l) h (\u. x)`
      SUBST1_TAC THENL
       [REWRITE_TAC[ETA_AX; POLY_EXTEND_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN ring_carrier(poly_ring (subring_generated k v) (:1))
          ==> poly_extend(k,l) (h:A->B) (\u:1. x) c IN w /\
              (r:B->C)(poly_extend(k,l) h (\u. x) c) =
              poly_extend(subring_generated k v,fb) (s:A->C) (\u. r x) c`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC REGULAR_PROLONGATION_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_element (poly_ring (subring_generated k v) (:1),l)
        (\q. poly_extend(k,l) (h:A->B) (\u:1. x) q) f`
    ASSUME_TAC THENL
     [REWRITE_TAC[integral_element] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `p:(1->num)->((1->num)->A)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_element (poly_ring (subring_generated k v) (:1),
                        subring_generated l w)
        (\q. poly_extend(k,l) (h:A->B) (\u:1. x) q) f`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`poly_ring (subring_generated k (v:A->bool)) (:1)`; `l:B ring`;
        `\q. poly_extend(k,l) (h:A->B) (\u:1. x) q`; `w:B->bool`; `f:B`]
       INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring (subring_generated k v) (:1),
                        subring_generated l w)
                       (\q. poly_extend(k,l) (h:A->B) (\u:1. x) q)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`poly_ring (subring_generated k (v:A->bool)) (:1)`;
      `subring_generated l (w:B->bool)`; `fb:C ring`;
      `\q. poly_extend(k,l) (h:A->B) (\u:1. x) q`; `r:B->C`; `f:B`]
     INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`poly_ring (subring_generated k (v:A->bool)) (:1)`; `fb:C ring`;
      `(r:B->C) o (\q. poly_extend(k,l) (h:A->B) (\u:1. x) q)`;
      `(r:B->C) x INSERT IMAGE (s:A->C) v`; `(r:B->C) f`]
     INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subring_generated l (w:B->bool)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `c:(1->num)->A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`subring_generated k (v:A->bool)`; `fb:C ring`;
      `(r:B->C) x INSERT IMAGE (s:A->C) v`; `s:A->C`; `(:1)`;
      `\u:1. (r:B->C) x`; `c:(1->num)->A`]
     POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_UNIV] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN SET_TAC[];
        TRY GEN_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
        REWRITE_TAC[IN_INSERT; INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `subring_generated k (v:A->bool)` THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[POLY_EXTEND]]) in
  prove
   (`!k l (h:A->B) v (fb:C ring) s w r x wb z.
          field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
          r x IN wb /\ z IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I z
          ==> r z IN wb`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `z:B`] iagb_k2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C
        ring`;
                         `I:C->C`; `wb:C->bool`; `(r:B->C) x`]
                 CURVE_PLACE_INTEGRAL_ADJOIN) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`subring_generated fb ((r:B->C) x INSERT IMAGE (s:A->C) v)`;
                   `fb:C ring`; `I:C->C`;
                   `(r:B->C) x INSERT
                    IMAGE (I:C->C)
                     (ring_carrier(subfield_generated fb (IMAGE (s:A->C) v)))`;
                   `(r:B->C) z`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (a:C) INSERT s SUBSET a INSERT t`)
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN DISCH_TAC
        THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated k (v:A->bool)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o CONJUNCT1 o
      CONJUNCT2 o GEN_REWRITE_RULE I [valuation_subring]) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let REGULAR_PROLONGATION_ORD_RESIDUE_LE_SUM_ORD =
  let iagb_b1_van = prove
   (`!k l (h:A->B) (tp:(B->bool)->bool) (a:(B->bool)->A) (n:(B->bool)->num)
       a0 t pl.
          field_extension (k,l) h /\ curve_place (k,l) h pl /\ FINITE tp /\
          t IN pl /\ (!q. q IN tp ==> a q IN ring_carrier k) /\
          a0 IN ring_carrier k
          ==> ring_mul l (h a0)
               (ring_product l tp
                 (\q. ring_pow l (ring_sub l t (h(a q))) (n q))) IN pl /\
              (pl IN tp /\ ~(n pl = 0) /\
               ring_sub l (h(a pl)) t IN
               {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
               ==> ring_mul l (h a0)
                    (ring_product l tp
                      (\q. ring_pow l (ring_sub l t (h(a q))) (n q))) =
                   ring_0 l \/
                   &(n pl) <=
                   curve_ord l pl
                    (ring_mul l (h a0)
                      (ring_product l tp
                        (\q. ring_pow l (ring_sub l t (h(a q))) (n q)))))`,
    REPEAT GEN_TAC THEN INTRO_TAC "fe cp fin tpl ak a0" THEN
    USE_THEN "cp" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    SUBGOAL_THEN `!y:B. y IN pl ==> y IN ring_carrier l` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. q IN tp
          ==> ring_pow l (ring_sub l t ((h:A->B)(a q))) ((n:(B->bool)->num) q)
              IN pl`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) a0)
       (ring_product l tp
         (\q. ring_pow l (ring_sub l t (h(a q))) ((n:(B->bool)->num) q))) IN pl`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_PRODUCT THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    INTRO_TAC "ptp npl nu" THEN
    ASM_CASES_TAC
     `ring_mul l ((h:A->B) a0)
       (ring_product l tp
         (\q. ring_pow l (ring_sub l t (h(a q))) ((n:(B->bool)->num) q))) =
      ring_0 l` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) a0 IN ring_carrier l /\ t IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(a:(B->bool)->A) pl IN ring_carrier k /\ (h:A->B)(a pl) IN pl`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B)((a:(B->bool)->A) pl) IN ring_carrier l`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((h:A->B) a0 = ring_0 l) /\
      ~(ring_product l tp
         (\q. ring_pow l (ring_sub l t (h(a q))) ((n:(B->bool)->num) q)) =
        ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC
       `~(ring_mul l ((h:A->B) a0)
          (ring_product l tp
            (\q. ring_pow l (ring_sub l t (h(a q))) ((n:(B->bool)->num) q))) =
         ring_0 l)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_PRODUCT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. q IN tp
          ==> ~(ring_pow l (ring_sub l t ((h:A->B)(a q)))
                 ((n:(B->bool)->num) q) = ring_0 l)`
    (LABEL_TAC "fnz") THENL
     [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC
       `~(ring_product l tp
           (\q. ring_pow l (ring_sub l t ((h:A->B)(a q)))
                 ((n:(B->bool)->num) q)) = ring_0 l)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_PRODUCT_ZERO THEN
      EXISTS_TAC `q:B->bool` THEN BETA_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
      `(h:A->B) a0`;
      `ring_product l tp
        (\q. ring_pow l (ring_sub l t ((h:A->B)(a q))) ((n:(B->bool)->num) q))`]
      CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_PRODUCT]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `a0:A`]
      CURVE_ORD_CONST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_ADD_LID] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
      `tp:(B->bool)->bool`;
      `\q. ring_pow l (ring_sub l t ((h:A->B)(a q))) ((n:(B->bool)->num) q)`]
      CURVE_ORD_RING_PRODUCT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC
     `curve_ord l pl (ring_pow l (ring_sub l t ((h:A->B)(a pl)))
                       ((n:(B->bool)->num) pl))` THEN
    CONJ_TAC THENL
     [REMOVE_THEN "fnz" (MP_TAC o SPEC `pl:B->bool`) THEN
      ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_SUB; RING_SUB_EQ_0] THEN
      DISCH_THEN(fun th -> ASSUME_TAC th THEN ASSUME_TAC(GSYM th)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `ring_sub l t ((h:A->B)((a:(B->bool)->A) pl))`;
        `(n:(B->bool)->num) pl`]
        CURVE_ORD_POW) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `curve_ord l pl (ring_sub l t ((h:A->B)(a pl))) =
        curve_ord l pl (ring_sub l (h(a pl)) t)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `ring_sub l t ((h:A->B)((a:(B->bool)->A) pl)) =
          ring_neg l (ring_sub l (h(a pl)) t)`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_NEG_SUB THEN
          ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
            `ring_sub l ((h:A->B)((a:(B->bool)->A) pl)) t`] CURVE_ORD_NEG) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN ACCEPT_TAC]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `ring_sub l ((h:A->B)((a:(B->bool)->A) pl)) t`]
            CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`&((n:(B->bool)->num) pl):int`; `&1:int`;
        `curve_ord l pl (ring_sub l ((h:A->B)(a pl)) t)`] INT_LE_LMUL) THEN
      REWRITE_TAC[INT_POS; INT_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `&0 < curve_ord l pl (ring_sub l ((h:A->B)(a pl)) t)` THEN
      INT_ARITH_TAC;
      MP_TAC(ISPECL [`{pl:B->bool}`; `tp:(B->bool)->bool`;
        `\i. curve_ord l pl (ring_pow l (ring_sub l t ((h:A->B)(a i)))
                              ((n:(B->bool)->num) i))`] ISUM_SUBSET_SIMPLE) THEN
      REWRITE_TAC[ISUM_SING] THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_DIFF; IN_SING] THEN
      X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `ring_pow l (ring_sub l t ((h:A->B)(a q))) ((n:(B->bool)->num) q)`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[]]) in
  let iagb_gh = prove
   (`!k l (h:A->B) (tp:(B->bool)->bool) (a:(B->bool)->A) (n:(B->bool)->num).
          field_extension (k,l) h /\ FINITE tp /\
          (!q. q IN tp ==> a q IN ring_carrier k)
          ==> ?G. G IN ring_carrier(poly_ring k (:1)) /\ monic k G /\
                  poly_deg k G = nsum tp n /\
                  !z. z IN ring_carrier l
                      ==> poly_extend (k,l) h (\u. z) G =
                          ring_product l tp
                           (\q. ring_pow l (ring_sub l z (h(a q))) (n q))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring) /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~trivial_ring(k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. q IN tp
          ==> ring_polynomial k
               (poly_sub k (poly_var k one)
                 (poly_const k ((a:(B->bool)->A) q))) /\
              monic k (poly_sub k (poly_var k one) (poly_const k (a q))) /\
              poly_deg k (poly_sub k (poly_var k one) (poly_const k (a q))) =
              1 /\
              ring_polynomial k
               (poly_pow k (poly_sub k (poly_var k one) (poly_const k (a q)))
                 ((n:(B->bool)->num) q)) /\
              monic k
               (poly_pow k (poly_sub k (poly_var k one) (poly_const k (a q)))
                 (n q)) /\
              poly_deg k
               (poly_pow k (poly_sub k (poly_var k one) (poly_const k (a q)))
                 (n q)) = n q`
    ASSUME_TAC THENL
     [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:(B->bool)->A) q IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_polynomial k
         (poly_sub k (poly_var k one) (poly_const k ((a:(B->bool)->A) q)))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
          RING_POLYNOMIAL_CONST];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `monic k
         (poly_sub k (poly_var k one) (poly_const k ((a:(B->bool)->A) q)))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[MONIC_X_MINUS_A]; ALL_TAC] THEN
      ASM_SIMP_TAC[POLY_DEG_X_MINUS_A; RING_POLYNOMIAL_POW; MONIC_POLY_POW;
        POLY_DEG_POW_MONIC; MULT_CLAUSES];
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_product (poly_ring k (:1)) tp
       (\q. poly_pow k
             (poly_sub k (poly_var k one) (poly_const k ((a:(B->bool)->A) q)))
             ((n:(B->bool)->num) q))` THEN
    REWRITE_TAC[RING_PRODUCT] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MONIC_POLY_PRODUCT THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`;
       `\q. poly_pow k
             (poly_sub k (poly_var k one) (poly_const k ((a:(B->bool)->A) q)))
             ((n:(B->bool)->num) q)`; `tp:(B->bool)->bool`]
       POLY_DEG_PRODUCT_MONIC) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(:1)`;
       `tp:(B->bool)->bool`;
       `\q. poly_pow k
             (poly_sub k (poly_var k one) (poly_const k ((a:(B->bool)->A) q)))
             ((n:(B->bool)->num) q)`; `\u:1. (z:B)`]
       POLY_EXTEND_RING_PRODUCT) THEN
      ASM_SIMP_TAC[IN_UNIV; GSYM RING_POLYNOMIAL] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN
      X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[POLY_EXTEND_POW; POLY_EXTEND_SUB; POLY_EXTEND_VAR;
        POLY_EXTEND_CONST; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST]]) in
  let iagb_rescale = prove
   (`!k l (h:A->B) v G.
          field_extension (k,l) h /\ valuation_subring k v /\
          G IN ring_carrier(poly_ring k (:1)) /\ monic k G
          ==> ?a q. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                    q IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
                    poly_deg k q <= poly_deg k G /\
                    (?j0. j0 <= poly_deg k G /\ coeff j0 q = ring_1 k) /\
                    !y. y IN ring_carrier l
                        ==> poly_extend(k,l) h (\u. y) q =
                            ring_mul l (h a) (poly_extend(k,l) h (\u. y) G)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring) /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_subring k (v:A->bool)` THEN
      SIMP_TAC[valuation_subring];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_polynomial k (G:(1->num)->A)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`;
      `IMAGE (\j. coeff j (G:(1->num)->A))
         {j | j <= poly_deg k G /\ ~(coeff j G = ring_0 k)}`]
      VALUATION_SUBRING_FINITE_MINIMUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMAGE_EQ_EMPTY; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `0..poly_deg k (G:(1->num)->A)` THEN
        REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
        MESON_TAC[];
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        EXISTS_TAC `poly_deg k (G:(1->num)->A)` THEN
        RULE_ASSUM_TAC(REWRITE_RULE[monic]) THEN
        ASM_SIMP_TAC[LE_REFL; FIELD_NONTRIVIAL];
        ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_IN_IMAGE; IN_ELIM_THM; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!j. ring_mul k (ring_inv k (coeff j0 G)) (coeff j (G:(1->num)->A)) IN v`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN
      ASM_CASES_TAC `coeff j (G:(1->num)->A) = ring_0 k` THENL
       [ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV; COEFF_IN_CARRIER_ALT] THEN
        MATCH_MP_TAC IN_SUBRING_0 THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `j <= poly_deg k (G:(1->num)->A)` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
        UNDISCH_TAC `~(coeff j (G:(1->num)->A) = ring_0 k)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC COEFF_ABOVE_DEG THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul k (ring_inv k (coeff j0 G)) (coeff j (G:(1->num)->A)) =
        ring_div k (coeff j G) (coeff j0 G)`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_SIMP_TAC[RING_INV; COEFF_IN_CARRIER_ALT];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:(1->num)->A`;
      `ring_inv k (coeff j0 (G:(1->num)->A))`; `ring_1 k:A`]
      POLY_RESCALE_EXISTS) THEN
    ASM_SIMP_TAC[RING_INV; RING_1; COEFF_IN_CARRIER_ALT] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev"))))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv k (coeff j0 (G:(1->num)->A))`; `q:(1->num)->A`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_INV; COEFF_IN_CARRIER_ALT];
      ASM_SIMP_TAC[FIELD_INV_EQ_0; COEFF_IN_CARRIER_ALT];
      ASM_SIMP_TAC[IN_POLY_RING_SUBRING_GENERATED_COEFF; RING_POW_ONE;
        RING_MUL_RID; COEFF_IN_CARRIER_ALT];
      ASM_REWRITE_TAC[];
      EXISTS_TAC `j0:num` THEN
      ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_RID; COEFF_IN_CARRIER_ALT;
        FIELD_MUL_LINV];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B)(ring_1 k) = ring_1 l` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "ev" (MP_TAC o SPECL [`h:A->B`; `l:B ring`; `y:B`]) THEN
      ASM_SIMP_TAC[RING_MUL_LID]]) in
  let iagb_tp_finite = prove
   (`!(d:(B->bool)frag) tp.
          (!pl. pl IN tp ==> ~(dest_frag d pl = &0)) ==> FINITE tp`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET] THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN ASM_MESON_TAC[]) in
  let iagb_b1_poly = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x wb f (d:(B->bool)frag) tp tb.
          field_extension (k,l) h /\ valuation_subring k v /\
          ring_homomorphism(subring_generated k v,fb) s /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\ algebraically_closed_field k /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I f /\
          (!pl. curve_place (k,l) h pl ==> dest_frag d pl = curve_ord l pl f) /\
          (!pl. pl IN tp <=>
                curve_place (k,l) h pl /\ ~(dest_frag d pl = &0) /\
                (?a. a IN v /\
                     ring_sub l x (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                         /\
                (!e a. e IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                       a IN v /\
                       ring_sub l e (h a) IN
                       {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                       ==> ring_sub fb (r e) (s a) IN
                           {y | y IN wb /\
                                (y = ring_0 fb \/ ~(ring_inv fb y IN wb))})) /\
          (!z. integral_element
                (subring_generated fb (r x INSERT IMAGE s v),fb) I z
               ==> ?y. y IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                       r y = z) /\
          integral_element
           (subring_generated fb (r x INSERT IMAGE s v),fb) I tb
          ==> ?g (c:num->A) N.
                g IN w /\
                integral_element
                 (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                 I g /\
                &N = isum tp (dest_frag d) /\
                (!pl. pl IN tp
                      ==> g = ring_0 l \/ dest_frag d pl <= curve_ord l pl g) /\
                (!i. c i IN v) /\ (?j0. j0 <= N /\ c j0 = ring_1 k) /\
                r g = ring_sum fb (0..N)
                       (\i. ring_mul fb (s(c i)) (ring_pow fb tb i))`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe vs sh rp xw ac finl fi dd tpd hch tbi" THEN
    USE_THEN "tbi" (ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
    USE_THEN "rp" (MP_TAC o REWRITE_RULE[regular_prolongation]) THEN
    INTRO_TAC "wv hw rh im rk rs rf" THEN
    MAP_EVERY (fun lab -> REMOVE_THEN lab (K ALL_TAC))
     ["hw"; "rh"; "im"; "rk"; "rs"; "rf"] THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l /\ field (l:B ring)`
      STRIP_ASSUME_TAC THENL
     [USE_THEN "wv" (MP_TAC o REWRITE_RULE[valuation_subring]) THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
     [USE_THEN "vs" (MP_TAC o REWRITE_RULE[valuation_subring]) THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN w ==> (y:B) IN ring_carrier l` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET
       (ASSUME `(w:B->bool) subring_of l`)) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl. pl IN tp
           ==> curve_place (k,l) (h:A->B) pl /\
               ~(dest_frag (d:(B->bool)frag) pl = &0) /\ (x:B) IN pl`
    (LABEL_TAC "tpp") THENL
     [REMOVE_THEN "tpd" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `pl:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `pl:B->bool`; `x:B`; `a:A`] CURVE_PLACE_IN_OF_SUB_CONSTANT_NONUNIT) THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "tpd" (K ALL_TAC)] THEN
    USE_THEN "tbi" (fun tbi -> REMOVE_THEN "hch" (fun th ->
      X_CHOOSE_THEN `t:B` (CONJUNCTS_THEN2 (LABEL_TAC "tw")
        (CONJUNCTS_THEN2 (LABEL_TAC "ti") (LABEL_TAC "rt")))
      (MP (SPEC `tb:C` th) tbi))) THEN
    SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (tp:(B->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC iagb_tp_finite THEN EXISTS_TAC `d:(B->bool)frag` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!pl. pl IN tp ==> (t:B) IN pl` (LABEL_TAC "tpl") THENL
     [X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
      USE_THEN "tpp" (STRIP_ASSUME_TAC o C MP (ASSUME `(pl:B->bool) IN tp`) o
        SPEC `pl:B->bool`) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `x:B`;
        `t:B`] CURVE_PLACE_INTEGRAL_ADJOIN) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl. pl IN tp
           ==> ?c. c IN ring_carrier k /\
                   ring_sub l ((h:A->B) c) t IN
                   {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}`
    (LABEL_TAC "ex") THENL
     [X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
      USE_THEN "tpp" (STRIP_ASSUME_TAC o C MP (ASSUME `(pl:B->bool) IN tp`) o
        SPEC `pl:B->bool`) THEN
      MATCH_MP_TAC CURVE_PLACE_RESIDUE_CONSTANT_FINITE_ADJOIN THEN EXISTS_TAC
          `x:B` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ex" (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
        THEN
    DISCH_THEN(X_CHOOSE_THEN `a:(B->bool)->A` (LABEL_TAC "ares")) THEN
    SUBGOAL_THEN
     `?n:(B->bool)->num.
        !pl. pl IN tp ==> &(n pl) = dest_frag (d:(B->bool)frag) pl`
    (X_CHOOSE_THEN `n:(B->bool)->num` (LABEL_TAC "nd")) THENL
     [EXISTS_TAC `\pl:B->bool. num_of_int(dest_frag (d:(B->bool)frag) pl)` THEN
      X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      USE_THEN "tpp" (STRIP_ASSUME_TAC o C MP (ASSUME `(pl:B->bool) IN tp`) o
        SPEC `pl:B->bool`) THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l /\ &0 <= curve_ord l pl x`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET; CURVE_PLACE_ORD_NONNEG];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `x:B`;
        `f:B`] CURVE_ORD_NONNEG_INTEGRAL_ADJOIN) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!pl. pl IN tp ==> ~((n:(B->bool)->num) pl = 0)`
      (LABEL_TAC "nnz") THENL
     [X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
      USE_THEN "tpp" (MP_TAC o C MP (ASSUME `(pl:B->bool) IN tp`) o
        SPEC `pl:B->bool`) THEN
      USE_THEN "nd" (MP_TAC o C MP (ASSUME `(pl:B->bool) IN tp`) o
        SPEC `pl:B->bool`) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[INT_OF_NUM_EQ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(&(nsum tp (n:(B->bool)->num)):int) =
      isum tp (dest_frag (d:(B->bool)frag))`
    (LABEL_TAC "nsum") THENL
     [TRANS_TAC EQ_TRANS `isum tp (\pl:B->bool. &((n:(B->bool)->num) pl))` THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `FINITE (tp:(B->bool)->bool)` THEN
        SPEC_TAC(`tp:(B->bool)->bool`,`u:(B->bool)->bool`) THEN
        MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
        SIMP_TAC[NSUM_CLAUSES; ISUM_CLAUSES; GSYM INT_OF_NUM_ADD];
        MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `tp:(B->bool)->bool`;
      `a:(B->bool)->A`; `n:(B->bool)->num`] iagb_gh) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `G:(1->num)->A`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "degG") (LABEL_TAC "Gz"))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `G:(1->num)->A`] iagb_rescale) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:A` (X_CHOOSE_THEN `p:(1->num)->A`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "j0") (LABEL_TAC "pz")))))))) THEN
    USE_THEN "degG" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    SUBGOAL_THEN
     `poly_extend (k,l) (h:A->B) (\u:1. t) p =
      ring_mul l (h a0)
       (ring_product l tp
         (\q. ring_pow l (ring_sub l t (h((a:(B->bool)->A) q)))
               ((n:(B->bool)->num) q)))`
    (LABEL_TAC "geq") THENL
     [REMOVE_THEN "pz" (MP_TAC o C MP (ASSUME `(t:B) IN ring_carrier l`) o
        SPEC `t:B`) THEN
      REMOVE_THEN "Gz" (MP_TAC o C MP (ASSUME `(t:B) IN ring_carrier l`) o
        SPEC `t:B`) THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC;
      REMOVE_THEN "pz" (K ALL_TAC) THEN REMOVE_THEN "Gz" (K ALL_TAC)] THEN
    SUBGOAL_THEN
     `!pl. pl IN tp
           ==> poly_extend (k,l) (h:A->B) (\u:1. t) p = ring_0 l \/
               dest_frag (d:(B->bool)frag) pl <=
               curve_ord l pl (poly_extend (k,l) h (\u:1. t) p)`
    (LABEL_TAC "van") THENL
     [USE_THEN "geq" SUBST1_TAC THEN X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
      USE_THEN "tpp" (STRIP_ASSUME_TAC o C MP (ASSUME `(pl:B->bool) IN tp`) o
        SPEC `pl:B->bool`) THEN
      USE_THEN "nd" (SUBST1_TAC o SYM o C MP (ASSUME `(pl:B->bool) IN tp`) o
        SPEC `pl:B->bool`) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `tp:(B->bool)->bool`;
        `a:(B->bool)->A`; `n:(B->bool)->num`; `a0:A`; `t:B`; `pl:B->bool`]
        iagb_b1_van) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl. curve_place (k,l) (h:A->B) pl /\ (x:B) IN pl
           ==> poly_extend (k,l) h (\u:1. t) p IN pl`
    (LABEL_TAC "gpl") THENL
     [USE_THEN "geq" SUBST1_TAC THEN X_GEN_TAC `pl:B->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(t:B) IN pl` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `x:B`;
          `t:B`] CURVE_PLACE_INTEGRAL_ADJOIN) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `tp:(B->bool)->bool`;
        `a:(B->bool)->A`; `n:(B->bool)->num`; `a0:A`; `t:B`; `pl:B->bool`]
        iagb_b1_van) THEN
      ASM_SIMP_TAC[];
      REMOVE_THEN "geq" (K ALL_TAC)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `p:(1->num)->A`; `t:B`]
      REGULAR_PROLONGATION_POLY_EXTEND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gw") (LABEL_TAC "rg")) THEN
    SUBGOAL_THEN
     `integral_element
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I
       (poly_extend (k,l) h (\u:1. t) p)`
    (LABEL_TAC "gi") THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `x:B`;
        `poly_extend (k,l) (h:A->B) (\u:1. t) p`]
        CURVE_INTEGRAL_ADJOIN_OF_PLACES) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. coeff i (p:(1->num)->A) IN v` (LABEL_TAC "cv") THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `p:(1->num)->A`]
        IN_POLY_RING_SUBRING_GENERATED_COEFF) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:B->C)(poly_extend (k,l) (h:A->B) (\u:1. t) p) =
      ring_sum fb (0..nsum tp (n:(B->bool)->num))
       (\i. ring_mul fb ((s:A->C)(coeff i p)) (ring_pow fb tb i))`
    (LABEL_TAC "rgs") THENL
     [USE_THEN "rg" SUBST1_TAC THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `fb:C ring`; `s:A->C`;
        `\u:1. (r:B->C) t`; `p:(1->num)->A`; `nsum tp (n:(B->bool)->num)`]
        POLY_EXTEND_UNIVARIATE_LE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[POLY_DEG_SUBRING_GENERATED];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      REMOVE_THEN "rg" (K ALL_TAC)] THEN
    MAP_EVERY EXISTS_TAC
     [`poly_extend (k,l) (h:A->B) (\u:1. t) p`; `\i. coeff i (p:(1->num)->A)`;
      `nsum tp (n:(B->bool)->num)`] THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[]) in
  let iagb_k1_split = prove
   (`!k l (h:A->B) w y0 a i0.
          curve_place (k,l) h w /\ y0 IN ring_carrier l /\
          a IN ring_carrier l /\ ~(a = ring_0 l) /\
          curve_ord l w a = &i0 /\
          (ring_sub l y0 a = ring_0 l \/
           &i0 < curve_ord l w (ring_sub l y0 a))
          ==> ~(y0 = ring_0 l) /\ curve_ord l w y0 = &i0`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    ASM_CASES_TAC `ring_sub l y0 a = ring_0 (l:B ring)` THENL
     [SUBGOAL_THEN `y0:B = a` SUBST1_TAC THENL
       [ASM_MESON_TAC[RING_SUB_EQ_0]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&i0 < curve_ord l w (ring_sub l y0 (a:B))` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l y0 (a:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `&i0 < curve_ord l w (ring_sub l y0 (a:B))` THEN
      ASM_SIMP_TAC[RING_SUB_LZERO] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:B`]
        CURVE_ORD_NEG) THEN
      ASM_SIMP_TAC[INT_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `y0 = ring_add l a (ring_sub l y0 (a:B))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) y (ring_sub r x y) = x`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:B`;
      `ring_sub l y0 (a:B)`] CURVE_ORD_ADD_STRICT) THEN
    ASM_SIMP_TAC[]) in
  let iagb_k1 = prove
   (`!k l (h:A->B) w t (b:num->B) n.
          field l /\ curve_place (k,l) h w /\ t IN ring_carrier l /\
          curve_ord l w t = &1 /\
          (!i. i <= n
               ==> b i IN ring_carrier l /\
                   (b i = ring_0 l \/ curve_ord l w (b i) = &0)) /\
          (ring_sum l (0..n) (\i. ring_mul l (b i) (ring_pow l t i)) =
           ring_0 l \/
           &n < curve_ord l w
                 (ring_sum l (0..n) (\i. ring_mul l (b i) (ring_pow l t i))))
          ==> !i. i <= n ==> b i = ring_0 l`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast (CONJUNCTS th)) THEN
      LABEL_TAC "hyp" (last (CONJUNCTS th))) THEN
    SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (t:B) = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j <= n /\ ~((b:num->B) j = ring_0 l)
          ==> ring_mul l (b j) (ring_pow l t j) IN ring_carrier l /\
              ~(ring_mul l (b j) (ring_pow l t j) = ring_0 l) /\
              curve_ord l w (ring_mul l (b j) (ring_pow l t j)) = &j`
    (LABEL_TAC "term") THENL
     [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(b:num->B) j IN ring_carrier l /\ curve_ord l w (b j) = &0`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_MUL_EQ_0; FIELD_POW_EQ_0] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
        `(b:num->B) j`; `ring_pow l (t:B) j`] CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
        `t:B`; `j:num`] CURVE_ORD_POW) THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REFUTE_THEN(MP_TAC o ONCE_REWRITE_RULE[num_WOP] o
      REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `i0:num`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_sum l ((0..n) DELETE i0)
       (\i. ring_mul l ((b:num->B) i) (ring_pow l t i)) = ring_0 l \/
      &i0 < curve_ord l w
       (ring_sum l ((0..n) DELETE i0)
         (\i. ring_mul l ((b:num->B) i) (ring_pow l t i)))`
    MP_TAC THENL
     [MATCH_MP_TAC CURVE_ORD_SUM_GT THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_REWRITE_TAC[FINITE_DELETE; FINITE_NUMSEG; IN_DELETE; IN_NUMSEG;
        LE_0] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_CASES_TAC `(b:num->B) j = ring_0 l` THENL
       [ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_0]; ALL_TAC] THEN
      SUBGOAL_THEN `i0 < j:num` ASSUME_TAC THENL
       [ASM_SMT_TAC[LT_CASES]; ALL_TAC] THEN
      USE_THEN "term" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`l:B ring`;
      `\i. ring_mul l ((b:num->B) i) (ring_pow l (t:B) i)`; `0..n`; `i0:num`]
      RING_SUM_DELETE)) THEN
    USE_THEN "term" (MP_TAC o SPEC `i0:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `ring_sum l (0..n) (\i. ring_mul l ((b:num->B) i) (ring_pow l (t:B) i))`;
      `ring_mul l ((b:num->B) i0) (ring_pow l (t:B) i0)`; `i0:num`]
      iagb_k1_split) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_SUM]; STRIP_TAC] THEN
    REMOVE_THEN "hyp" MP_TAC THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; GSYM NOT_LE]) in
  let iagb_k3 = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x wb pl.
          field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          algebraically_closed_field k /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
          r x IN wb /\ curve_place (k,l) h pl /\ x IN pl /\
          ~((?a. a IN v /\
                 ring_sub l x (h a) IN
                 {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
            (!e a. e IN w /\
                   integral_element
                    (subring_generated l
                      (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                   a IN v /\
                   ring_sub l e (h a) IN
                   {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                   ==> ring_sub fb (r e) (s a) IN
                       {y | y IN wb /\
                            (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}))
          ==> ?y. y IN w /\
                  integral_element
                   (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                   I y /\
                  ~(y = ring_0 l) /\ &0 < curve_ord l pl y /\
                  ~(r y = ring_0 fb) /\ curve_ord fb wb (r y) = &0`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe vs fbf sh sk rp xw tr fin deg ac fink wbp rxw plp xpl neg"
        THEN
    USE_THEN "rp" (MP_TAC o REWRITE_RULE[regular_prolongation]) THEN
    INTRO_TAC "wv hw rh im rk rs rf" THEN
    SUBGOAL_THEN `(v:A->bool) subring_of k /\ field (k:A ring)`
      STRIP_ASSUME_TAC THENL
     [USE_THEN "vs" (MP_TAC o REWRITE_RULE[valuation_subring]) THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l /\ field (l:B ring)`
      STRIP_ASSUME_TAC THENL
     [USE_THEN "wv" (MP_TAC o REWRITE_RULE[valuation_subring]) THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
     [USE_THEN "fe" (MP_TAC o REWRITE_RULE[field_extension]) THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
      ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!a. a IN v ==> (a:A) IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET
       (ASSUME `(v:A->bool) subring_of k`)) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN w ==> (y:B) IN ring_carrier l` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET
       (ASSUME `(w:B->bool) subring_of l`)) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN w ==> (r:B->C) y IN ring_carrier fb` ASSUME_TAC THENL
     [USE_THEN "im" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MESON_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l (w:B->bool)) = w`
      (LABEL_TAC "cw") THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!y z. y IN w /\ z IN w
             ==> (r:B->C)(ring_sub l y z) = ring_sub fb (r y) (r z)) /\
      (!y z. y IN w /\ z IN w
             ==> (r:B->C)(ring_mul l y z) = ring_mul fb (r y) (r z)) /\
      (r:B->C)(ring_1 l) = ring_1 fb /\ (r:B->C)(ring_0 l) = ring_0 fb`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_1) THEN
      MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_0) THEN
      USE_THEN "rh" (fun th -> USE_THEN "cw" (fun cw -> REWRITE_TAC[th; cw]))
          THEN
      REWRITE_TAC[SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
      MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:B) IN ring_carrier
               (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))
                   /\
      (!c. c IN ring_carrier k
           ==> (h:A->B) c IN ring_carrier
                (subring_generated l (x INSERT IMAGE h (ring_carrier k))))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; REPEAT STRIP_TAC] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
    ASSUME_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier
            (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))
          ==> integral_element
               (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I z`
    (LABEL_TAC "iimg") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `I:B->B`; `z:B`] INTEGRAL_ELEMENT_IMAGE) THEN
      ASM_REWRITE_TAC[I_THM]; ALL_TAC] THEN
    REMOVE_THEN "neg" (DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM]) THENL
     [POP_ASSUM(LABEL_TAC "c1") THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `pl:B->bool`;
                     `x:B`] CURVE_PLACE_RESIDUE_CONSTANT_FINITE_ADJOIN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cn"))) THEN
      SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~((c:A) IN v)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        USE_THEN "c1" (MP_TAC o SPEC `c:A` o REWRITE_RULE[NOT_EXISTS_THM]) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `ring_sub l x ((h:A->B) c) = ring_neg l (ring_sub l (h c) x)`
        SUBST1_TAC THENL [ASM_SIMP_TAC[RING_NEG_SUB]; ALL_TAC] THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBRING_GENERATED]
          (ISPEC `subring_generated l (pl:B->bool)` IN_RING_IDEAL_NEG)) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `{y:B | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}`]
          CURVE_PLACE_MAXIMAL_IDEAL) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~((c:A) = ring_0 k)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((c:A) IN v)` THEN
        ASM_SIMP_TAC[IN_SUBRING_0]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv k (c:A) IN v` ASSUME_TAC THENL
       [USE_THEN "vs" (MP_TAC o SPEC `c:A` o CONJUNCT2 o CONJUNCT2 o
                       REWRITE_RULE[valuation_subring]) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_inv k (c:A) IN ring_carrier k /\ ~(ring_inv k c = ring_0 k) /\
        ring_inv k (ring_inv k c) = c`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
        MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
      SUBGOAL_THEN `(s:A->C)(ring_inv k c) = ring_0 fb` ASSUME_TAC THENL
       [REMOVE_THEN "sk" (MP_TAC o SPEC `ring_inv k (c:A)`) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B)(ring_inv k c) IN w` ASSUME_TAC THENL
       [REMOVE_THEN "hw" (MP_TAC o SPEC `ring_inv k (c:A)`) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(h:A->B)(ring_inv k c) IN ring_carrier l /\
        ring_mul l (h(ring_inv k c)) (h c) = ring_1 l`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`ring_inv k (c:A)`; `c:A`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[FIELD_MUL_LINV] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub l ((h:A->B) c) x IN ring_carrier l /\
        ~(ring_sub l (h c) x = ring_0 l)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_TAC THEN
        UNDISCH_TAC `~((c:A) IN v)` THEN REWRITE_TAC[] THEN
        REMOVE_THEN "hw" (MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `&0 < curve_ord l pl
               (ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k c)) x))`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k c)) x) =
          ring_mul l (h(ring_inv k c)) (ring_sub l (h c) x)`
        SUBST1_TAC THENL [ASM_SIMP_TAC[RING_SUB_LDISTRIB]; ALL_TAC] THEN
        SUBGOAL_THEN `~((h:A->B)(ring_inv k c) = ring_0 l)` ASSUME_TAC THENL
         [DISCH_TAC THEN
          UNDISCH_TAC `ring_mul l ((h:A->B)(ring_inv k c)) (h c) = ring_1 l`
              THEN
          ASM_SIMP_TAC[RING_MUL_LZERO] THEN
          MP_TAC(ISPEC `l:B ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
          MESON_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
                       `(h:A->B)(ring_inv k c)`; `ring_sub l ((h:A->B) c) x`]
          CURVE_ORD_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
                       `ring_inv k (c:A)`] CURVE_ORD_CONST) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[INT_ADD_LID] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
                       `ring_sub l ((h:A->B) c) x`]
                           CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k c)) x) IN w`
      ASSUME_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_SUB THEN
        ASM_SIMP_TAC[IN_SUBRING_1; IN_SUBRING_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(r:B->C)
         (ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k c)) x)) =
        ring_1 fb`
      (LABEL_TAC "ry1") THENL
       [ASM_SIMP_TAC[IN_SUBRING_1; IN_SUBRING_MUL; RING_MUL_LZERO;
                     RING_SUB_RZERO; RING_1]; ALL_TAC] THEN
      SUBGOAL_THEN
       `~(ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k c)) x) =
          ring_0 l)`
      ASSUME_TAC THENL
       [DISCH_THEN(fun th -> USE_THEN "ry1" (MP_TAC o REWRITE_RULE[th])) THEN
        ASM_REWRITE_TAC[] THEN MP_TAC(ISPEC `fb:C ring` FIELD_NONTRIVIAL) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `integral_element
         (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I
         (ring_sub l (ring_1 l) (ring_mul l (h(ring_inv k c)) x))`
      ASSUME_TAC THENL
       [USE_THEN "iimg" MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
        REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBRING_1 THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED];
          MATCH_MP_TAC IN_SUBRING_MUL THEN
          ASM_SIMP_TAC[SUBRING_SUBRING_GENERATED]]; ALL_TAC] THEN
      SUBGOAL_THEN
       `curve_ord (fb:C ring) wb (ring_1 fb) = &0 /\ ~(ring_1 fb = ring_0 fb)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
        MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                       `I:C->C`; `wb:C->bool`] CURVE_ORD_1) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC
       `ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k c)) x)` THEN
      ASM_REWRITE_TAC[];
      POP_ASSUM(MP_TAC o
        REWRITE_RULE[NOT_FORALL_THM; NOT_IMP; GSYM CONJ_ASSOC]) THEN
      DISCH_THEN(X_CHOOSE_THEN `e:B` (X_CHOOSE_THEN `a:A` MP_TAC)) THEN
      INTRO_TAC "ew ei av em nn" THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B) a IN w` ASSUME_TAC THENL
       [REMOVE_THEN "hw" (MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub l e ((h:A->B) a) IN w` ASSUME_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub l e ((h:A->B) a) IN ring_carrier l /\
        (r:B->C)(ring_sub l e (h a)) IN ring_carrier fb`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `integral_element
         (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I
         (ring_sub l e (h a))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC INTEGRAL_ELEMENT_SUB THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "iimg" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(r:B->C)(ring_sub l e ((h:A->B) a)) IN wb` ASSUME_TAC THENL
       [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
          `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `wb:C->bool`;
          `ring_sub l e ((h:A->B) a)`]
              REGULAR_PROLONGATION_RESIDUE_INTEGRAL_IN_PLACE) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub fb ((r:B->C) e) ((s:A->C) a) = r(ring_sub l e ((h:A->B) a))`
      (fun th -> USE_THEN "nn" (MP_TAC o REWRITE_RULE[th])) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(ring_sub l e ((h:A->B) a) = ring_0 l)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~((r:B->C)(ring_sub l e ((h:A->B) a)) = ring_0 fb)` THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < curve_ord l pl (ring_sub l e ((h:A->B) a))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
                       `ring_sub l e ((h:A->B) a)`]
                           CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `curve_ord fb wb ((r:B->C)(ring_sub l e ((h:A->B) a))) = &0`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `wb:C->bool`; `(r:B->C)(ring_sub l e ((h:A->B) a))`]
          CURVE_PLACE_UNIT_ORD) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ring_sub l e ((h:A->B) a)` THEN ASM_REWRITE_TAC[]]) in
  let iagb_k4_prod = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x wb (bs:(B->bool)->bool)
      (yf:(B->bool)->B) (n:(B->bool)->num).
          field_extension (k,l) h /\ field fb /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
          x IN w /\ FINITE bs /\
          (!q. q IN bs
               ==> curve_place (k,l) h q /\ x IN q /\ yf q IN w /\
                   integral_element
                    (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                    I (yf q) /\
                   ~(yf q = ring_0 l) /\ &0 < curve_ord l q (yf q) /\
                   ~(r(yf q) = ring_0 fb) /\ curve_ord fb wb (r(yf q)) = &0)
          ==> ?u. u IN w /\
                  integral_element
                   (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                   I u /\
                  ~(u = ring_0 l) /\ ~(r u = ring_0 fb) /\
                  curve_ord fb wb (r u) = &0 /\
                  (!q. q IN bs ==> &(n q) <= curve_ord l q u)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g ==> p <=>
                      a /\ b /\ c /\ d /\ e ==> f ==> g ==> p`] THEN
    INTRO_TAC "fe fbf rp wbp xw" THEN
    USE_THEN "rp" (MP_TAC o REWRITE_RULE[regular_prolongation]) THEN
    INTRO_TAC "wv hw rh im rk rs rf" THEN
    MAP_EVERY (fun lab -> REMOVE_THEN lab (K ALL_TAC))
      ["hw"; "rk"; "rs"; "rf"] THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l /\ field (l:B ring)`
      STRIP_ASSUME_TAC THENL
     [USE_THEN "wv" (MP_TAC o REWRITE_RULE[valuation_subring]) THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN w ==> (y:B) IN ring_carrier l` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET
       (ASSUME `(w:B->bool) subring_of l`)) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN w ==> (r:B->C) y IN ring_carrier fb` ASSUME_TAC THENL
     [USE_THEN "im" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MESON_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l (w:B->bool)) = w`
      (LABEL_TAC "cw") THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!y z. y IN w /\ z IN w
             ==> (r:B->C)(ring_mul l y z) = ring_mul fb (r y) (r z)) /\
      (!y m. y IN w ==> (r:B->C)(ring_pow l y m) = ring_pow fb (r y) m) /\
      (r:B->C)(ring_1 l) = ring_1 fb`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_POW) THEN
      MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_1) THEN
      USE_THEN "rh" (fun th -> USE_THEN "cw" (fun cw -> REWRITE_TAC[th; cw]))
          THEN
      REWRITE_TAC[SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
      MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
    ASSUME_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!q y. curve_place (k,l) (h:A->B) q /\ x IN q /\
            integral_element
             (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y
            ==> &0 <= curve_ord l q y`
    (LABEL_TAC "onn") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`; `x:B`;
                     `y:B`] CURVE_PLACE_INTEGRAL_ADJOIN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`; `y:B`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SPEC_TAC(`bs:(B->bool)->bool`,`bs:(B->bool)->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `ring_1 l:B` THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; NOT_IN_EMPTY; IN_SUBRING_1] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
          `l:B ring`; `I:B->B`; `ring_1 l:B`] INTEGRAL_ELEMENT_IMAGE) THEN
        ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC IN_SUBRING_1 THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED];
        MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                       `I:C->C`; `wb:C->bool`] CURVE_ORD_1) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`q0:B->bool`; `bt:(B->bool)->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun ih -> DISCH_THEN(fun th ->
      MP_TAC(MP ih (CONJUNCT2 th)) THEN LABEL_TAC "bt" (CONJUNCT2 th) THEN
      STRIP_ASSUME_TAC(CONJUNCT1 th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(u:B) IN ring_carrier l /\ (yf:(B->bool)->B) q0 IN ring_carrier l /\
      ring_pow l (yf q0) ((n:(B->bool)->num) q0) IN ring_carrier l /\
      ~(ring_pow l (yf q0) (n q0) = ring_0 l) /\
      ring_pow l (yf q0) (n q0) IN w`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; IN_SUBRING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:B->C)(ring_mul l u (ring_pow l ((yf:(B->bool)->B) q0)
          ((n:(B->bool)->num) q0))) =
      ring_mul fb (r u) (ring_pow fb (r(yf q0)) (n q0)) /\
      r u IN ring_carrier fb /\ r(yf q0) IN ring_carrier fb /\
      ring_pow fb (r(yf q0)) (n q0) IN ring_carrier fb /\
      ~(ring_pow fb (r(yf q0)) (n q0) = ring_0 fb)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. curve_place (k,l) (h:A->B) q
          ==> curve_ord l q
               (ring_mul l u (ring_pow l ((yf:(B->bool)->B) q0)
                  ((n:(B->bool)->num) q0))) =
              curve_ord l q u + &(n q0) * curve_ord l q (yf q0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`; `u:B`;
        `ring_pow l ((yf:(B->bool)->B) q0) ((n:(B->bool)->num) q0)`]
        CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`;
        `(yf:(B->bool)->B) q0`; `(n:(B->bool)->num) q0`] CURVE_ORD_POW) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_mul l u
       (ring_pow l ((yf:(B->bool)->B) q0) ((n:(B->bool)->num) q0))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_POW THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_MUL_EQ_0];
      ASM_SIMP_TAC[FIELD_MUL_EQ_0];
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; `wb:C->bool`; `(r:B->C) u`;
        `ring_pow fb ((r:B->C)((yf:(B->bool)->B) q0)) ((n:(B->bool)->num) q0)`]
        CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; `wb:C->bool`; `(r:B->C)((yf:(B->bool)->B) q0)`;
        `(n:(B->bool)->num) q0`] CURVE_ORD_POW) THEN
      ASM_SIMP_TAC[INT_MUL_RZERO; INT_ADD_LID];
      SUBGOAL_THEN `&0 <= curve_ord l q0 (u:B)` ASSUME_TAC THENL
         [USE_THEN "onn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `&0 <= &((n:(B->bool)->num) q0) *
                (curve_ord l q0 ((yf:(B->bool)->B) q0) - &1)`
        ASSUME_TAC THENL
         [MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN
          ASM_INT_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC;
        X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
        USE_THEN "bt" (fun th -> MP_TAC(MP (SPEC `q:B->bool` th)
          (ASSUME `(q:B->bool) IN bt`))) THEN
        STRIP_TAC THEN
        SUBGOAL_THEN
         `&0 <= &((n:(B->bool)->num) q0) *
                curve_ord l q ((yf:(B->bool)->B) q0)`
        ASSUME_TAC THENL
         [MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN
          USE_THEN "onn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `&((n:(B->bool)->num) q) <= curve_ord l q (u:B)`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC]) in
  let iagb_k4 = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x wb f (d:(B->bool)frag) tp z.
          field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          algebraically_closed_field k /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
          r x IN wb /\ f IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I f /\
          ~(r f = ring_0 fb) /\
          (!pl. curve_place (k,l) h pl ==> dest_frag d pl = curve_ord l pl f) /\
          (!pl. pl IN tp <=>
                curve_place (k,l) h pl /\ ~(dest_frag d pl = &0) /\
                (?a. a IN v /\
                     ring_sub l x (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                         /\
                (!e a. e IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                       a IN v /\
                       ring_sub l e (h a) IN
                       {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                       ==> ring_sub fb (r e) (s a) IN
                           {y | y IN wb /\
                                (y = ring_0 fb \/ ~(ring_inv fb y IN wb))})) /\
          z IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I z /\
          (!pl. pl IN tp ==> z = ring_0 l \/ dest_frag d pl <= curve_ord l pl z)
          ==> r z = ring_0 fb \/
              curve_ord fb wb (r f) <= curve_ord fb wb (r z)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC ("fe vs fbf sh sk rp xw tr fin deg acf finl wbp rxw fw fi rf0 " ^
               "dd tpd zw zi van") THEN
    SUBGOAL_THEN
     `!pl. curve_place (k,l) (h:A->B) pl /\
           ~(dest_frag (d:(B->bool)frag) pl = &0) /\ x IN pl /\ ~(pl IN tp)
           ==> ?y. y IN w /\
                   integral_element
                    (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                    I y /\
                   ~(y = ring_0 l) /\ &0 < curve_ord l pl y /\
                   ~((r:B->C) y = ring_0 fb) /\ curve_ord fb wb (r y) = &0`
    (LABEL_TAC "ex") THENL
     [X_GEN_TAC `pl:B->bool` THEN STRIP_TAC THEN
      REMOVE_THEN "tpd" (MP_TAC o SPEC `pl:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                     `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `wb:C->bool`;
                     `pl:B->bool`] iagb_k3) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "tpd" (K ALL_TAC)] THEN
    REMOVE_THEN "ex"
      (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `yf:(B->bool)->B` (LABEL_TAC "yf")) THEN
    ASM_CASES_TAC `(r:B->C) z = ring_0 fb` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rp" (MP_TAC o REWRITE_RULE[regular_prolongation]) THEN
    INTRO_TAC "wv hw rh im rk rs rf" THEN
    MAP_EVERY (fun lab -> REMOVE_THEN lab (K ALL_TAC)) ["hw"; "rs"; "rf"] THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l /\ field (l:B ring)`
      STRIP_ASSUME_TAC THENL
     [USE_THEN "wv" (MP_TAC o REWRITE_RULE[valuation_subring]) THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN w ==> (y:B) IN ring_carrier l` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET
       (ASSUME `(w:B->bool) subring_of l`)) THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN w ==> (r:B->C) y IN ring_carrier fb` ASSUME_TAC THENL
     [USE_THEN "im" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MESON_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l (w:B->bool)) = w`
      (LABEL_TAC "cw") THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y1 y2. y1 IN w /\ y2 IN w
              ==> (r:B->C)(ring_mul l y1 y2) = ring_mul fb (r y1) (r y2)`
    (LABEL_TAC "rm") THENL
     [MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_MUL) THEN
      USE_THEN "rh" (fun th -> USE_THEN "cw" (fun cw -> REWRITE_TAC[th; cw]))
          THEN
      REWRITE_TAC[SUBRING_GENERATED] THEN MESON_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "rk"
      (fun th -> MP_TAC(SPEC `f:B` th) THEN MP_TAC(SPEC `z:B` th)) THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:B) IN ring_carrier l /\ (f:B) IN ring_carrier l /\
      (z:B) IN ring_carrier l /\ ring_inv l f IN ring_carrier l /\
      ~(ring_inv l f = ring_0 l)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_INV_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `wb:C->bool`;
                   `{pl | curve_place (k,l) (h:A->B) pl /\
                          ~(dest_frag (d:(B->bool)frag) pl = &0) /\
                          x IN pl /\ ~(pl IN tp)}`;
                   `yf:(B->bool)->B`;
                   `\pl:B->bool. num_of_int(dest_frag (d:(B->bool)frag) pl)`]
      iagb_k4_prod) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC iagb_tp_finite THEN EXISTS_TAC `d:(B->bool)frag` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
        X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
        REMOVE_THEN "yf" (MP_TAC o SPEC `q:B->bool`) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` MP_TAC) THEN
    INTRO_TAC "uw ui u0 ru0 oru ub" THEN
    SUBGOAL_THEN
     `(u:B) IN ring_carrier l /\ ring_mul l u z IN w /\
      ring_mul l u z IN ring_carrier l /\ ~(ring_mul l u z = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_MUL; RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_mul l (u:B) z) (ring_inv l f) IN w /\
      ring_mul l (ring_mul l (u:B) z) (ring_inv l f) IN ring_carrier l /\
      ~(ring_mul l (ring_mul l (u:B) z) (ring_inv l f) = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_MUL; RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_element
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I
       (ring_mul l (ring_mul l (u:B) z) (ring_inv l f))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `x:B`;
        `ring_mul l (ring_mul l (u:B) z) (ring_inv l f)`]
        CURVE_INTEGRAL_ADJOIN_OF_PLACES) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `pl:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `ring_mul l (ring_mul l (u:B) z) (ring_inv l f)`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `&0 <= curve_ord l pl (u:B) /\ &0 <= curve_ord l pl (z:B) /\
        &0 <= curve_ord l pl (f:B)`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `(x:B) IN ring_carrier l /\ &0 <= curve_ord l pl x`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET; CURVE_PLACE_ORD_NONNEG];
          ALL_TAC] THEN
        REPEAT CONJ_TAC THEN
        MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `x:B`] CURVE_ORD_NONNEG_INTEGRAL_ADJOIN) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `curve_ord l pl (ring_mul l (ring_mul l (u:B) z) (ring_inv l f)) =
        (curve_ord l pl u + curve_ord l pl z) - curve_ord l pl f`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `ring_mul l (u:B) z`; `ring_inv l (f:B)`] CURVE_ORD_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `u:B`; `z:B`] CURVE_ORD_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `f:B`] CURVE_ORD_INV) THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      ASM_CASES_TAC `(pl:B->bool) IN tp` THENL
       [REMOVE_THEN "van" (MP_TAC o SPEC `pl:B->bool`) THEN
        REMOVE_THEN "dd" (MP_TAC o SPEC `pl:B->bool`) THEN
        ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      ASM_CASES_TAC `dest_frag (d:(B->bool)frag) pl = &0` THENL
       [REMOVE_THEN "dd" (MP_TAC o SPEC `pl:B->bool`) THEN
        ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      REMOVE_THEN "ub" (MP_TAC o SPEC `pl:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REMOVE_THEN "dd" (MP_TAC o SPEC `pl:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `&(num_of_int(dest_frag (d:(B->bool)frag) pl)) = dest_frag d pl`
      ASSUME_TAC THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:B->C)(ring_mul l (ring_mul l u z) (ring_inv l f)) IN wb`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                     `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `wb:C->bool`;
                     `ring_mul l (ring_mul l (u:B) z) (ring_inv l f)`]
        REGULAR_PROLONGATION_RESIDUE_INTEGRAL_IN_PLACE) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul fb ((r:B->C)(ring_mul l (ring_mul l u z) (ring_inv l f))) (r f) =
      ring_mul fb (r u) (r z)`
    ASSUME_TAC THENL
     [REMOVE_THEN "rm" (fun th ->
        MP_TAC(ISPECL [`ring_mul l (ring_mul l (u:B) z) (ring_inv l f)`;
                       `f:B`] th) THEN
        MP_TAC(ISPECL [`u:B`; `z:B`] th)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `ring_mul l (u:B) z`; `ring_inv l (f:B)`;
                     `f:B`] RING_MUL_ASSOC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[FIELD_MUL_LINV; RING_MUL_RID];
      REMOVE_THEN "rm" (K ALL_TAC)] THEN
    SUBGOAL_THEN `~(ring_mul fb ((r:B->C) u) (r z) = ring_0 fb)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((r:B->C)(ring_mul l (ring_mul l u z) (ring_inv l f)) = ring_0 fb)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul fb ((r:B->C)(ring_mul l (ring_mul l u z) (ring_inv l f)))
         (r f) = ring_mul fb (r u) (r z)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN
      DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
      `I:C->C`; `wb:C->bool`;
      `(r:B->C)(ring_mul l (ring_mul l u z) (ring_inv l f))`; `(r:B->C) f`]
      CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
      `I:C->C`; `wb:C->bool`; `(r:B->C) u`; `(r:B->C) z`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
      `I:C->C`; `wb:C->bool`;
      `(r:B->C)(ring_mul l (ring_mul l u z) (ring_inv l f))`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC) in
  prove
   (`!k l (h:A->B) v (fb:C ring) s w r x f wb d tp.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          curve_over (subfield_generated fb (IMAGE s v),fb) I /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          (!z. integral_element
                (subring_generated fb (r x INSERT IMAGE s v),fb) I z
               ==> ?y. y IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                       r y = z) /\
          f IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I f /\
          ~(r f = ring_0 fb) /\
          curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
          r x IN wb /\
          (!pl. curve_place (k,l) h pl ==> dest_frag d pl = curve_ord l pl f) /\
          (!pl. pl IN tp <=>
                curve_place (k,l) h pl /\ ~(dest_frag d pl = &0) /\
                (?a. a IN v /\
                     ring_sub l x (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                         /\
                (!e a. e IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                       a IN v /\
                       ring_sub l e (h a) IN
                       {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                       ==> ring_sub fb (r e) (s a) IN
                           {y | y IN wb /\
                                (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}))
          ==> curve_ord fb wb (r f) <= isum tp (dest_frag d)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac co vs fbf sh sk cob rp xw tr fin deg hch fw fi rf0 wbp rxw
               dd tpd" THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [USE_THEN "rp" (MP_TAC o CONJUNCT1 o REWRITE_RULE[regular_prolongation])
         THEN
      REWRITE_TAC[valuation_subring] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
      VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kbc")) THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`;
        `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`] EXTENSION_DEGREE_EQ_0) THEN
      MP_TAC(ISPECL [`I:C->C`;
        `subfield_generated fb ((r:B->C) x INSERT IMAGE (s:A->C) v)`;
        `fb:C ring`] EXTENSION_DEGREE_EQ_0) THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
      `I:C->C`; `(r:B->C) x`; `wb:C->bool`]
      CURVE_INTEGRAL_UNIFORMIZER_ALGCLOSED) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
        VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `tb:C`
        (CONJUNCTS_THEN2 (LABEL_TAC "tbi") (LABEL_TAC "tb1")))] THEN
    USE_THEN "tbi" (ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `wb:C->bool`; `f:B`;
      `d:(B->bool)frag`; `tp:(B->bool)->bool`; `tb:C`] iagb_b1_poly) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B` (X_CHOOSE_THEN `c:num->A`
      (X_CHOOSE_THEN `N:num` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Nd")
        (CONJUNCTS_THEN2 (LABEL_TAC "gvan") (CONJUNCTS_THEN2 (LABEL_TAC "cv")
         (CONJUNCTS_THEN2 (LABEL_TAC "j0") (LABEL_TAC "rg")))))))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `wb:C->bool`; `f:B`;
      `d:(B->bool)frag`; `tp:(B->bool)->bool`; `g:B`] iagb_k4) THEN
    USE_THEN "tpd" (fun tpd -> USE_THEN "gvan" (fun gvan ->
      REWRITE_TAC[tpd; REWRITE_RULE[tpd] gvan])) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "k4")] THEN
    SUBGOAL_THEN
     `!i. (s:A->C)((c:num->A) i) IN IMAGE s v /\ s(c i) IN ring_carrier fb /\
          curve_ord fb wb (s(c i)) = &0`
    (LABEL_TAC "sc") THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(s:A->C)((c:num->A) i) IN IMAGE s v` ASSUME_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(MATCH_MP SUBFIELD_OF_IMP_SUBSET
          (ASSUME `IMAGE (s:A->C) v subfield_of fb`)) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `wb:C->bool`; `(s:A->C)((c:num->A) i)`] CURVE_ORD_CONST)
              THEN
        ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; I_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->C)(ring_1 k) = ring_1 fb` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `fb:C ring`; `s:A->C`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sum fb (0..N)
       (\i. ring_mul fb ((s:A->C)((c:num->A) i)) (ring_pow fb tb i)) =
      ring_0 fb \/
      &N < curve_ord fb wb
            (ring_sum fb (0..N)
              (\i. ring_mul fb ((s:A->C)((c:num->A) i)) (ring_pow fb tb i)))`
    (LABEL_TAC "sumd") THENL
     [USE_THEN "rg" (SUBST1_TAC o SYM) THEN
      USE_THEN "k4" (DISJ_CASES_THEN ASSUME_TAC) THENL
       [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN USE_THEN "Nd" SUBST1_TAC THEN
        MATCH_MP_TAC INT_LTE_TRANS THEN
        EXISTS_TAC `curve_ord fb wb ((r:B->C) f)` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      REMOVE_THEN "Nd" (K ALL_TAC)] THEN
    MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
      `I:C->C`; `wb:C->bool`; `tb:C`; `\i. (s:A->C)((c:num->A) i)`; `N:num`]
      iagb_k1) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "k1")] THEN
    USE_THEN "j0" (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "k1" (MP_TAC o SPEC `j:num`) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

let REGULAR_PROLONGATION_RESIDUE_PLACE_UNIQUE =
  let iagb_hom_ker_eq = prove
   (`!rr (fr:C ring) (gr:D ring) (r:B->C) (th:B->D) e e'.
          ring_homomorphism(rr,fr) r /\ ring_homomorphism(rr,gr) th /\
          (!e. e IN ring_carrier rr /\ r e = ring_0 fr ==> th e = ring_0 gr) /\
          e IN ring_carrier rr /\ e' IN ring_carrier rr /\ r e = r e'
          ==> th e = th e'`,
    REPEAT GEN_TAC THEN INTRO_TAC "rh th ker ec ec2 eq" THEN
    SUBGOAL_THEN
     `(r:B->C) e' IN ring_carrier fr /\ (th:B->D) e IN ring_carrier gr /\
      th e' IN ring_carrier gr`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `rr:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(th:B->D)(ring_sub rr e e') = ring_0 gr` MP_TAC THENL
     [USE_THEN "ker" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
      MP_TAC(ISPECL [`rr:B ring`; `fr:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`e:B`; `e':B`]) THEN
      ASM_SIMP_TAC[RING_SUB_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rr:B ring`; `gr:D ring`; `th:B->D`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`e:B`; `e':B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0]) in
  let iagb_gprime = prove
   (`!rr (fr:C ring) (gr:D ring) (r:B->C) (th:B->D).
          ring_homomorphism(rr,fr) r /\ ring_homomorphism(rr,gr) th /\
          integral_domain gr /\
          (!e. e IN ring_carrier rr /\ r e = ring_0 fr ==> th e = ring_0 gr)
          ==> IMAGE r (ring_carrier rr) subring_of fr /\
              prime_ideal (subring_generated fr (IMAGE r (ring_carrier rr)))
                          (IMAGE r (ring_kernel(rr,gr) th))`,
    REPEAT GEN_TAC THEN INTRO_TAC "rh th dom ker" THEN
    REWRITE_TAC[ring_kernel] THEN
    SUBGOAL_THEN `IMAGE (r:B->C) (ring_carrier rr) subring_of fr` ASSUME_TAC
    THENL
     [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `rr:B ring` THEN
      ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier rr ==> (th:B->D) x IN ring_carrier gr`
    (LABEL_TAC "tc") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `rr:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e. e IN ring_carrier rr
          ==> ((r:B->C) e IN
               IMAGE r {x | x IN ring_carrier rr /\ (th:B->D) x = ring_0 gr} <=>
               th e = ring_0 gr)`
    (LABEL_TAC "W") THENL
     [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `e':B` STRIP_ASSUME_TAC) THEN
        MP_TAC(ISPECL [`rr:B ring`; `fr:C ring`; `gr:D ring`; `r:B->C`;
          `th:B->D`; `e:B`; `e':B`] iagb_hom_ker_eq) THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN EXISTS_TAC `e:B` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN ring_carrier rr
           ==> ring_neg fr ((r:B->C) x) = r(ring_neg rr x)) /\
      (!x y. x IN ring_carrier rr /\ y IN ring_carrier rr
             ==> ring_add fr (r x) (r y) = r(ring_add rr x y)) /\
      (!x y. x IN ring_carrier rr /\ y IN ring_carrier rr
             ==> ring_mul fr (r x) (r y) = r(ring_mul rr x y))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rr:B ring`; `fr:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_NEG) THEN
      MP_TAC(ISPECL [`rr:B ring`; `fr:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_ADD) THEN
      MP_TAC(ISPECL [`rr:B ring`; `fr:C ring`; `r:B->C`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN ring_carrier rr
           ==> (th:B->D)(ring_neg rr x) = ring_neg gr (th x)) /\
      (!x y. x IN ring_carrier rr /\ y IN ring_carrier rr
             ==> th(ring_add rr x y) = ring_add gr (th x) (th y)) /\
      (!x y. x IN ring_carrier rr /\ y IN ring_carrier rr
             ==> th(ring_mul rr x y) = ring_mul gr (th x) (th y))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_NEG;
        MATCH_MP_TAC RING_HOMOMORPHISM_ADD;
        MATCH_MP_TAC RING_HOMOMORPHISM_MUL] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "rh" (fun t -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 t) THEN
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_1 t)) THEN
    USE_THEN "th" (fun t -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 t) THEN
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_1 t)) THEN
    REWRITE_TAC[prime_ideal; PROPER_IDEAL; ring_ideal;
                CONJUNCT2 SUBRING_GENERATED] THEN
    REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING
      (ASSUME `IMAGE (r:B->C) (ring_carrier rr) subring_of fr`)] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_SUBSET THEN SET_TAC[];
      SUBGOAL_THEN `ring_0 fr = (r:B->C)(ring_0 rr)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "W" (fun t -> SIMP_TAC[t; RING_0]) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `e:B` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_NEG; RING_NEG_0];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                  IN_ELIM_THM] THEN
      X_GEN_TAC `e:B` THEN REPEAT DISCH_TAC THEN
      X_GEN_TAC `e':B` THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_ADD; RING_ADD_LZERO; RING_0];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                  IN_ELIM_THM] THEN
      X_GEN_TAC `e:B` THEN REPEAT DISCH_TAC THEN
      X_GEN_TAC `e':B` THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_MUL_RZERO];
      SUBGOAL_THEN `ring_1 fr = (r:B->C)(ring_1 rr)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "W" (fun t -> SIMP_TAC[t; RING_1]) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "dom" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [integral_domain]) THEN
      REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `e:B` THEN DISCH_TAC THEN X_GEN_TAC `e':B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0]]) in
  let iagb_ev_integral = prove
   (`!k l (h:A->B) v pl x e (p:(1->num)->((1->num)->A)).
          field_extension (k,l) h /\ valuation_subring k v /\
          curve_place (k,l) h pl /\ curve_place_degree (k,l) h pl = 1 /\
          x IN pl /\ curve_eval (k,l) h pl x IN v /\ e IN pl /\
          p IN ring_carrier
                (poly_ring (poly_ring (subring_generated k v) (:1)) (:1)) /\
          monic (poly_ring (subring_generated k v) (:1)) p /\
          poly_extend (poly_ring (subring_generated k v) (:1),l)
           (\q. poly_extend(k,l) h (\u. x) q) (\u. e) p = ring_0 l
          ==> curve_eval (k,l) h pl e IN v`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe vs pl deg xpl evx epl pc pm pz" THEN
    SUBGOAL_THEN `field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "fe" (MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(v:A->bool) subring_of k /\ (pl:B->bool) subring_of l`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
      USE_THEN "pl" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [curve_place]) THEN
      REWRITE_TAC[valuation_subring] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` (LABEL_TAC "vk") THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (e:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET
        (ASSUME `(pl:B->bool) subring_of l`)) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th -> CONJ_TAC THEN
        MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN pl`
    (LABEL_TAC "hpl") THENL
     [USE_THEN "pl" (MP_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(subring_generated l pl,k) (curve_eval (k,l) (h:A->B)
         pl)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_EVAL_RING_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(subring_generated k v,l) (h:A->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(subring_generated k v,subring_generated l pl) (h:A->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring (subring_generated k v) (:1),
                        subring_generated l pl)
        (poly_extend(subring_generated k v,subring_generated l pl) (h:A->B)
          (\u:1. x))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. q IN ring_carrier(poly_ring (subring_generated k v) (:1))
          ==> poly_extend(k,l) (h:A->B) (\u:1. x) q =
              poly_extend(subring_generated k v,subring_generated l pl) h
                (\u. x) q`
    (LABEL_TAC "g2") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`;
        `pl:B->bool`; `h:A->B`; `(:1)`; `\u:1. (x:B)`; `q:(1->num)->A`]
        POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_UNIV] THEN
      DISCH_THEN SUBST1_TAC THEN
          REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring (subring_generated k v) (:1),l)
        (\q. poly_extend(k,l) (h:A->B) (\u:1. x) q)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\q. poly_extend(k,l) (h:A->B) (\u:1. x) q) =
        poly_extend(subring_generated k v,l) h (\u. x)`
      SUBST1_TAC THENL
       [REWRITE_TAC[ETA_AX; POLY_EXTEND_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_SIMP_TAC[IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\q. poly_extend(k,l) (h:A->B) (\u:1. x) q)
        (ring_carrier(poly_ring (subring_generated k v) (:1))) SUBSET pl`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `q:(1->num)->A` THEN DISCH_TAC THEN
      USE_THEN "g2" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
        `q IN ring_carrier(poly_ring (subring_generated k (v:A->bool)) (:1))`)])
      THEN
      MP_TAC(ISPECL [`poly_ring (subring_generated k (v:A->bool)) (:1)`;
        `subring_generated l (pl:B->bool)`;
        `poly_extend(subring_generated k v,subring_generated l pl) (h:A->B)
          (\u:1. x)`; `q:(1->num)->A`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring (subring_generated k v) (:1),
                        subring_generated l pl)
        (\q. poly_extend(k,l) (h:A->B) (\u:1. x) q)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_element (poly_ring (subring_generated k v) (:1),
                        subring_generated l pl)
        (\q. poly_extend(k,l) (h:A->B) (\u:1. x) q) e`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`poly_ring (subring_generated k (v:A->bool)) (:1)`;
        `l:B ring`; `\q. poly_extend(k,l) (h:A->B) (\u:1. x) q`;
        `pl:B->bool`; `e:B`] INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[integral_element] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `p:(1->num)->((1->num)->A)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring (subring_generated k v) (:1),
                        subring_generated k v)
        (poly_extend(subring_generated k v,subring_generated k v) (I:A->A)
          (\u:1. curve_eval (k,l) (h:A->B) pl x))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_I; CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(subring_generated k v,k) (I:A->A)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `k:A ring`;
        `v:A->bool`; `I:A->A`] RING_HOMOMORPHISM_INTO_SUBRING_EQ) THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_I] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. a IN ring_carrier(poly_ring (subring_generated k v) (:1))
          ==> I(poly_extend(subring_generated k v,subring_generated k v)
                 (I:A->A) (\u:1. curve_eval (k,l) (h:A->B) pl x) a) =
              curve_eval (k,l) h pl (poly_extend(k,l) h (\u:1. x) a)`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:(1->num)->A` THEN DISCH_TAC THEN REWRITE_TAC[I_THM] THEN
      USE_THEN "g2" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
        `a IN ring_carrier(poly_ring (subring_generated k (v:A->bool)) (:1))`)])
      THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
        `subring_generated l (pl:B->bool)`; `k:A ring`; `h:A->B`; `(:1)`;
        `\u:1. (x:B)`; `curve_eval (k,l) (h:A->B) pl`; `a:(1->num)->A`]
        POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV;
                   CARRIER_SUBRING_GENERATED_SUBRING] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `k:A ring`;
        `v:A->bool`; `I:A->A`; `(:1)`;
        `\u:1. curve_eval (k,l) (h:A->B) pl x`; `a:(1->num)->A`]
        POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_I; IN_UNIV;
                   CARRIER_SUBRING_GENERATED_SUBRING] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `k:A ring`; `(:1)`;
        `I:A->A`; `curve_eval (k,l) (h:A->B) pl o h`;
        `\u:1. curve_eval (k,l) (h:A->B) pl x`;
        `curve_eval (k,l) (h:A->B) pl o (\u:1. x)`; `a:(1->num)->A`]
        POLY_EXTEND_EQ) THEN
      ASM_SIMP_TAC[IN_UNIV; o_THM; I_THM; CURVE_EVAL_IN_CARRIER;
                   CARRIER_SUBRING_GENERATED_SUBRING; CURVE_EVAL_CONST];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (subring_generated k (v:A->bool)) (:1)`;
      `subring_generated l (pl:B->bool)`; `subring_generated k (v:A->bool)`;
      `k:A ring`; `\q. poly_extend(k,l) (h:A->B) (\u:1. x) q`; `I:A->A`;
      `poly_extend(subring_generated k v,subring_generated k v) (I:A->A)
        (\u:1. curve_eval (k,l) (h:A->B) pl x)`;
      `curve_eval (k,l) (h:A->B) pl`; `e:B`]
      INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `curve_eval (k,l) (h:A->B) pl e`]
      VALUATION_SUBRING_INTEGRAL_ELEMENT) THEN
    ASM_REWRITE_TAC[]) in
  let iagb_s1a = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x pl e.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (k,l) h pl /\ x IN pl /\ curve_eval (k,l) h pl x IN v /\
          e IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I e
          ==> e IN pl /\ curve_eval (k,l) h pl e IN v`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac vs fbf sh sk rp xw tr fin deg finl pl xpl evx ew ei" THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (e:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "rp" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [regular_prolongation]) THEN
      REWRITE_TAC[valuation_subring] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o CONJUNCT1 o
        CONJUNCT2) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th -> CONJ_TAC THEN
        MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:B) IN pl` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `x:B`;
        `e:B`] CURVE_PLACE_INTEGRAL_ADJOIN) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) pl = 1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `pl:B->bool`]
        CURVE_PLACE_RATIONAL_ALGCLOSED) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `e:B`]
          REGULAR_PROLONGATION_INTEGRAL_MONIC_RELATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `vr:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
        `vr:B->bool`] REGULAR_PROLONGATION_EQ_OF_AGREE_ADJOIN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->((1->num)->A)` STRIP_ASSUME_TAC)]
    THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `pl:B->bool`; `x:B`; `e:B`; `p:(1->num)->((1->num)->A)`]
      iagb_ev_integral) THEN
    ASM_REWRITE_TAC[]) in
  let iagb_s1b = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x pl e.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (k,l) h pl /\ x IN pl /\ curve_eval (k,l) h pl x IN v /\
          e IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I e /\
          r e = ring_0 fb
          ==> s(curve_eval (k,l) h pl e) = ring_0 fb`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac vs fbf sh sk rp xw tr fin deg finl pl xpl evx ew ei re0"
    THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "fe" (MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
     [USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "rp" (MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wv") (CONJUNCTS_THEN2
      (LABEL_TAC "hw") (CONJUNCTS_THEN2 (LABEL_TAC "rh") (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (LABEL_TAC "rs") (LABEL_TAC "rsc"))))))) THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
     [USE_THEN "wv" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (e:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET
        (ASSUME `(w:B->bool) subring_of l`)) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th -> CONJ_TAC THEN
        MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
    (LABEL_TAC "hcl") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) pl = 1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `pl:B->bool`]
        CURVE_PLACE_RATIONAL_ALGCLOSED) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`; `e:B`]
      iagb_s1a) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `e:B = ring_0 l` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `(h:A->B)(ring_0 k) = ring_0 l` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `ring_0 k:A`] CURVE_EVAL_CONST) THEN
      ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `fb:C ring`; `s:A->C`]
        RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    REMOVE_THEN "rsc" (MP_TAC o SPEC `e:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rce")))) THEN
    SUBGOAL_THEN `(h:A->B) c IN pl /\ h c IN ring_carrier l` STRIP_ASSUME_TAC
    THENL
     [CONJ_TAC THENL
       [USE_THEN "pl" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
          GEN_REWRITE_RULE I [curve_place]) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "hcl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((c:A) IN v)` ASSUME_TAC THENL
     [DISCH_TAC THEN REMOVE_THEN "rce" MP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:A->B) c IN w` ASSUME_TAC THENL
       [USE_THEN "hw" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(c:A) IN ring_carrier k`)]) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(r:B->C)(ring_mul l ((h:A->B) c) e) =
                    ring_mul fb (r(h c)) (r e)` SUBST1_TAC THENL
       [MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`;
          `r:B->C`] RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`(h:A->B) c`; `e:B`]) THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                     CONJUNCT2 SUBRING_GENERATED];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated l (w:B->bool)` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 k IN (v:A->bool)` ASSUME_TAC THENL
     [UNDISCH_TAC `(v:A->bool) subring_of k` THEN SIMP_TAC[subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((c:A) IN v)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (c:A) IN v` ASSUME_TAC THENL
     [USE_THEN "vs" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [valuation_subring]) THEN
      DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->C)(ring_inv k c) = ring_0 fb` ASSUME_TAC THENL
     [USE_THEN "sk" (MP_TAC o C MP (ASSUME `ring_inv k (c:A) IN v`) o
        SPEC `ring_inv k (c:A)`) THEN
      DISCH_THEN SUBST1_TAC THEN DISJ2_TAC THEN
      SUBGOAL_THEN `ring_inv k (ring_inv k c) = (c:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_element
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I
       (ring_mul l (h c) e)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_homomorphism
         (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
      ASSUME_TAC THENL
       [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `I:B->B`; `(h:A->B) c`] INTEGRAL_ELEMENT_IMAGE) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; IN_INSERT; SUBSET; FORALL_IN_IMAGE] THEN
      DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`;
      `ring_mul l ((h:A->B) c) e`] iagb_s1a) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_eval (k,l) (h:A->B) pl (ring_mul l (h c) e) =
      ring_mul k c (curve_eval (k,l) h pl e)`
    (LABEL_TAC "eve") THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `(h:A->B) c`; `e:B`] CURVE_EVAL_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `c:A`]
        CURVE_EVAL_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_eval (k,l) (h:A->B) pl e =
      ring_mul k (ring_inv k c) (curve_eval (k,l) h pl (ring_mul l (h c) e))`
    SUBST1_TAC THENL
     [USE_THEN "eve" SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_inv k (c:A)`; `c:A`;
        `curve_eval (k,l) (h:A->B) pl e`] RING_MUL_ASSOC) THEN
      ASM_SIMP_TAC[RING_INV; CURVE_EVAL_IN_CARRIER; FIELD_MUL_LINV;
                   RING_MUL_LID];
      REMOVE_THEN "eve" (K ALL_TAC)] THEN
    SUBGOAL_THEN
     `(s:A->C)(ring_mul k (ring_inv k c)
         (curve_eval (k,l) (h:A->B) pl (ring_mul l (h c) e))) =
      ring_mul fb (s(ring_inv k c))
        (s(curve_eval (k,l) h pl (ring_mul l (h c) e)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `fb:C ring`;
        `s:A->C`] RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`ring_inv k (c:A)`;
        `curve_eval (k,l) (h:A->B) pl (ring_mul l (h c) e)`]) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated k (v:A->bool)` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]) in
  let iagb_b2e = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x pl.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (k,l) h pl /\ x IN pl /\ curve_eval (k,l) h pl x IN v
          ==> ?wb. curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
                   !e. e IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I e
                       ==> ring_sub fb (r e) (s(curve_eval (k,l) h pl e)) IN
                           {y | y IN wb /\
                                (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac vs fbf sh sk rp xw tr fin deg finl pl xpl evx" THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "fe" (MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(v:A->bool) subring_of k /\ (pl:B->bool) subring_of l`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
      USE_THEN "pl" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [curve_place]) THEN
      REWRITE_TAC[valuation_subring] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` (LABEL_TAC "vk") THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET];
      ALL_TAC] THEN
    USE_THEN "rp" (MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wv") (CONJUNCTS_THEN2
      (LABEL_TAC "hw") (CONJUNCTS_THEN2 (LABEL_TAC "rh") (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (LABEL_TAC "rs") (K ALL_TAC))))))) THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
     [USE_THEN "wv" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET
        (ASSUME `(w:B->bool) subring_of l`)) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C) x IN ring_carrier fb` ASSUME_TAC THENL
     [USE_THEN "tr" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      ALL_TAC] THEN
    SUBGOAL_THEN `!a. a IN v ==> (s:A->C) a IN ring_carrier fb` (LABEL_TAC "sc")
    THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated k (v:A->bool)` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) pl = 1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `pl:B->bool`]
        CURVE_PLACE_RATIONAL_ALGCLOSED) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
      VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kbc"))] THEN
    ABBREV_TAC
     `sic = (w:B->bool) INTER
            {y | integral_element
                  (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
                      k)),
                   l) I y}` THEN
    SUBGOAL_THEN
     `!e. e IN sic <=>
          e IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
           I e`
    (LABEL_TAC "sm") THENL
     [EXPAND_TAC "sic" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
    ASSUME_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    SUBGOAL_THEN `(sic:B->bool) subring_of l` ASSUME_TAC THENL
     [EXPAND_TAC "sic" THEN MATCH_MP_TAC SUBRING_OF_INTER THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN x INSERT IMAGE (h:A->B) (ring_carrier k)
          ==> integral_element
               (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y`
    (LABEL_TAC "gi") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `I:B->B`; `y:B`] INTEGRAL_ELEMENT_IMAGE) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a. a IN v ==> (h:A->B) a IN sic` (LABEL_TAC "hS") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "sm" (fun t -> REWRITE_TAC[t]) THEN
      CONJ_TAC THENL
       [USE_THEN "hw" (fun t -> ASM_SIMP_TAC[t]);
        USE_THEN "gi" MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT] THEN
        DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN sic` ASSUME_TAC THENL
     [USE_THEN "sm" (fun t -> REWRITE_TAC[t]) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "gi" MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e. e IN sic ==> e IN pl /\ curve_eval (k,l) (h:A->B) pl e IN v`
    (LABEL_TAC "s1") THENL
     [GEN_TAC THEN USE_THEN "sm" (fun t -> REWRITE_TAC[t]) THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`;
        `e:B`] iagb_s1a) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e. e IN sic /\ (r:B->C) e = ring_0 fb
          ==> (s:A->C)(curve_eval (k,l) (h:A->B) pl e) = ring_0 fb`
    (LABEL_TAC "s1b") THENL
     [GEN_TAC THEN USE_THEN "sm" (fun t -> REWRITE_TAC[t]) THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`;
        `e:B`] iagb_s1b) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l (sic:B->bool)) = sic`
    (LABEL_TAC "cR") THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(subring_generated l sic,fb) (r:B->C)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `subring_generated l (sic:B->bool) =
        subring_generated (subring_generated l w) sic`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[SUBRING_GENERATED_SUBRING_GENERATED] THEN AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION; IN_INTER] THEN
        USE_THEN "sm" (fun t -> REWRITE_TAC[t]) THEN MESON_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(subring_generated l sic,subring_generated k v)
        (curve_eval (k,l) (h:A->B) pl)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      USE_THEN "cR" (fun t -> REWRITE_TAC[t]) THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `subring_generated l (sic:B->bool) =
          subring_generated (subring_generated l pl) sic`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[SUBRING_GENERATED_SUBRING_GENERATED] THEN AP_TERM_TAC
             THEN
          REWRITE_TAC[EXTENSION; IN_INTER] THEN
          USE_THEN "s1" (fun t -> MESON_TAC[t]);
          MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
          MATCH_MP_TAC CURVE_EVAL_RING_HOMOMORPHISM THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        USE_THEN "s1" (fun t -> MESON_TAC[t])];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(subring_generated l sic,fb)
        ((s:A->C) o curve_eval (k,l) (h:A->B) pl)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subring_generated k (v:A->bool)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (sic:B->bool)`; `fb:C ring`;
      `fb:C ring`; `r:B->C`; `(s:A->C) o curve_eval (k,l) (h:A->B) pl`]
      iagb_gprime) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; o_THM];
      USE_THEN "cR" (fun t -> REWRITE_TAC[t]) THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`fb:C ring`; `IMAGE (r:B->C) sic`;
      `IMAGE (r:B->C) (ring_kernel(subring_generated l sic,fb)
         ((s:A->C) o curve_eval (k,l) (h:A->B) pl))`]
      VALUATION_SUBRING_DOMINATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `vb:C->bool` (X_CHOOSE_THEN `mm:C->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "vbv") (CONJUNCTS_THEN2 (LABEL_TAC "Bv")
      (CONJUNCTS_THEN2 (LABEL_TAC "mmx") (LABEL_TAC "Bm")))))) THEN
    SUBGOAL_THEN
     `(mm:C->bool) =
      {y | y IN (vb:C->bool) /\ (y = ring_0 fb \/ ~(ring_inv fb y IN vb))}`
    SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`fb:C ring`; `vb:C->bool`; `mm:C->bool`]
        VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e. e IN sic
          ==> ring_sub fb ((r:B->C) e)
               ((s:A->C)(curve_eval (k,l) (h:A->B) pl e)) IN
              IMAGE r (ring_kernel(subring_generated l sic,fb)
                         (s o curve_eval (k,l) h pl))`
    (LABEL_TAC "key") THENL
     [X_GEN_TAC `e:B` THEN DISCH_TAC THEN
      USE_THEN "s1" (STRIP_ASSUME_TAC o C MP (ASSUME `(e:B) IN sic`) o
        SPEC `e:B`) THEN
      SUBGOAL_THEN `(h:A->B)(curve_eval (k,l) h pl e) IN sic` ASSUME_TAC THENL
       [USE_THEN "hS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(e:B) IN w /\ (h:A->B)(curve_eval (k,l) h pl e) IN w /\
        h(curve_eval (k,l) h pl e) IN pl`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [UNDISCH_TAC `(e:B) IN sic` THEN
          USE_THEN "sm" (fun t -> SIMP_TAC[t]);
          UNDISCH_TAC `(h:A->B)(curve_eval (k,l) h pl e) IN sic` THEN
          USE_THEN "sm" (fun t -> SIMP_TAC[t]);
          USE_THEN "pl" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
            GEN_REWRITE_RULE I [curve_place]) THEN
          DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub fb ((r:B->C) e) ((s:A->C)(curve_eval (k,l) (h:A->B) pl e)) =
        r(ring_sub l e (h(curve_eval (k,l) h pl e)))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`;
          `r:B->C`] RING_HOMOMORPHISM_SUB) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`e:B`;
          `(h:A->B)(curve_eval (k,l) h pl e)`]) THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                     RING_SUB_SUBRING_GENERATED] THEN
        DISCH_THEN(fun t -> REWRITE_TAC[t]) THEN
        USE_THEN "rs" (fun t -> ASM_SIMP_TAC[t]);
        ALL_TAC] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      REWRITE_TAC[ring_kernel; IN_ELIM_THM; o_THM] THEN
      USE_THEN "cR" (fun t -> REWRITE_TAC[t]) THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`subring_generated l (pl:B->bool)`; `k:A ring`;
          `curve_eval (k,l) (h:A->B) pl`] RING_HOMOMORPHISM_SUB) THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC CURVE_EVAL_RING_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL [`e:B`;
          `(h:A->B)(curve_eval (k,l) h pl e)`]) THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                     RING_SUB_SUBRING_GENERATED; CURVE_EVAL_CONST;
                     CURVE_EVAL_IN_CARRIER; RING_SUB_REFL] THEN
        DISCH_THEN(fun t -> REWRITE_TAC[t]) THEN
        MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `fb:C ring`;
          `s:A->C`] RING_HOMOMORPHISM_0) THEN
        ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
      ALL_TAC] THEN
    EXISTS_TAC `vb:C->bool` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; `vb:C->bool`; `(r:B->C) x`] CURVE_PLACE_FUNCTION_FIELD) THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
      DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE; I_THM] THEN X_GEN_TAC `a:A` THEN
        DISCH_TAC THEN
        USE_THEN "Bv" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        USE_THEN "rs" (fun t -> REWRITE_TAC[GSYM(MATCH_MP t
          (ASSUME `(a:A) IN v`))]) THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "hS" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(s:A->C)(curve_eval (k,l) (h:A->B) pl x) IN ring_carrier fb`
      ASSUME_TAC THENL
       [USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub fb ((r:B->C) x) ((s:A->C)(curve_eval (k,l) (h:A->B) pl x)) IN
        ring_carrier fb /\
        ~(ring_sub fb (r x) (s(curve_eval (k,l) h pl x)) = ring_0 fb)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
        MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `(r:B->C) x`; `(s:A->C)(curve_eval (k,l) (h:A->B) pl x)`]
          TRANSCENDENTAL_OVER_SUB_IMAGE_NONZERO) THEN
        ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; I_THM] THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_SUB_EQ_0] THEN MESON_TAC[];
        ALL_TAC] THEN
      DISCH_TAC THEN
      USE_THEN "key" (MP_TAC o C MP (ASSUME `(x:B) IN sic`) o SPEC `x:B`) THEN
      USE_THEN "Bm" (fun t -> REWRITE_TAC[GSYM t]) THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_INV];
      X_GEN_TAC `e:B` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(e:B) IN sic` ASSUME_TAC THENL
       [USE_THEN "sm" (fun t -> REWRITE_TAC[t]) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "key" (MP_TAC o C MP (ASSUME `(e:B) IN sic`) o SPEC `e:B`) THEN
      USE_THEN "Bm" (fun t -> REWRITE_TAC[GSYM t]) THEN SIMP_TAC[IN_INTER]]) in
  let iagb_eval_nu = prove
   (`!k l (h:A->B) w y c.
          field_extension (k,l) h /\ curve_place (k,l) h w /\
          curve_place_degree (k,l) h w = 1 /\
          y IN ring_carrier l /\ c IN ring_carrier k
          ==> (ring_sub l y (h c) IN
               {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))} <=>
               y IN w /\ curve_eval (k,l) h w y = c)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ h c IN w` STRIP_ASSUME_TAC
    THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring`
           THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
        MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `y = (h:A->B) c` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[RING_SUB_REFL; CURVE_EVAL_CONST; IN_ELIM_THM] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [curve_place]) THEN
      REWRITE_TAC[valuation_subring; subring_of] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`; `c:A`]
      CURVE_EVAL_EQ_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `ring_sub l y ((h:A->B) c)`] CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]) in
  let iagb_near1 = prove
   (`!k l (h:A->B) w z.
          field_extension (k,l) h /\ curve_place (k,l) h w /\
          z IN ring_carrier l /\
          (ring_sub l (ring_1 l) z = ring_0 l \/
           &1 <= curve_ord l w (ring_sub l (ring_1 l) z))
          ==> ~(z = ring_0 l) /\ curve_ord l w z = &0`,
    REPEAT GEN_TAC THEN INTRO_TAC "fe pl zc dis" THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_1 l IN ring_carrier (l:B ring) /\ ~(ring_1 l = ring_0 l) /\
      curve_ord l w (ring_1 l) = &0`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN ASM_MESON_TAC[CURVE_ORD_1];
      ALL_TAC] THEN
    ASM_CASES_TAC `ring_sub l (ring_1 l) z = ring_0 (l:B ring)` THENL
     [SUBGOAL_THEN `z = ring_1 (l:B ring)` SUBST1_TAC THENL
       [ASM_MESON_TAC[RING_SUB_EQ_0]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= curve_ord l w (ring_sub l (ring_1 l) (z:B))`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_1 l) (z:B) IN ring_carrier l /\
      curve_ord l w (ring_neg l (ring_sub l (ring_1 l) z)) =
      curve_ord l w (ring_sub l (ring_1 l) (z:B)) /\
      ring_add l (ring_1 l) (ring_neg l (ring_sub l (ring_1 l) z)) = z`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[CURVE_ORD_NEG; RING_SUB];
        MATCH_MP_TAC(RING_RULE
         `!r x:B. x IN ring_carrier r
                  ==> ring_add r (ring_1 r)
                       (ring_neg r (ring_sub r (ring_1 r) x)) = x`) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0 (l:B ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `&1 <= curve_ord l w (ring_sub l (ring_1 l) (ring_0 l:B))` THEN
      ASM_SIMP_TAC[RING_SUB_RZERO] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `ring_1 l:B`;
      `ring_neg l (ring_sub l (ring_1 l) (z:B))`] CURVE_ORD_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `&1 <= curve_ord l w (ring_sub l (ring_1 l) (z:B))` THEN
      INT_ARITH_TAC;
      REWRITE_TAC[]]) in
  let iagb_pl_sub = prove
   (`!k l (h:A->B) w a b.
          curve_place (k,l) h w /\ a IN w /\ b IN w
          ==> ring_sub l a b IN w /\ ring_mul l a b IN w`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [curve_place]) THEN
    REWRITE_TAC[valuation_subring; subring_of; ring_sub] THEN
    ASM_MESON_TAC[]) in
  let iagb_sep = prove
   (`!k l (h:A->B) y c q1 q2.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          transcendental_over (k,l) h y /\
          finite_extension
           (subfield_generated l (y INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (k,l) h q1 /\ curve_place (k,l) h q2 /\ ~(q1 = q2) /\
          c IN ring_carrier k /\
          ring_sub l y (h c) IN
          {z | z IN q1 /\ (z = ring_0 l \/ ~(ring_inv l z IN q1))} /\
          ring_sub l y (h c) IN
          {z | z IN q2 /\ (z = ring_0 l \/ ~(ring_inv l z IN q2))}
          ==> ?g. integral_element
                   (subring_generated l (y INSERT IMAGE h (ring_carrier k)),l)
                   I g /\
                  g IN {z | z IN q1 /\ (z = ring_0 l \/ ~(ring_inv l z IN q1))}
                      /\
                  ~(g IN
                    {z | z IN q2 /\ (z = ring_0 l \/ ~(ring_inv l z IN q2))})`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac tr fin pq1 pq2 qne cc n1 n2" THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B) /\
      y IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "fe" (MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      USE_THEN "tr" (MP_TAC o GEN_REWRITE_RULE I [transcendental_over]) THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!w. curve_place (k,l) (h:A->B) w ==> valuation_subring l w`
    (LABEL_TAC "vs") THENL [SIMP_TAC[curve_place]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l) (h:A->B) w
          ==> maximal_ideal (subring_generated l w)
               {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`
    (LABEL_TAC "max") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
        `{z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN (w:B->bool)))}`]
        CURVE_PLACE_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l) (h:A->B) w ==> curve_place_degree (k,l) h w = 1`
    (LABEL_TAC "deg") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_RATIONAL_ALGCLOSED THEN
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l y ((h:A->B) c) IN ring_carrier l /\
      ~(ring_sub l y (h c) = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `c:A`]
        TRANSCENDENTAL_OVER_SUB_IMAGE_NONZERO) THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `y IN q1 /\ curve_eval (k,l) (h:A->B) q1 y = c /\
      y IN q2 /\ curve_eval (k,l) h q2 y = c`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q1:B->bool`; `y:B`;
        `c:A`] iagb_eval_nu) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q2:B->bool`; `y:B`;
        `c:A`] iagb_eval_nu) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `zs = {w | curve_place (k,l) (h:A->B) w /\
                ring_sub l y (h c) IN
                {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}}` THEN
    SUBGOAL_THEN
     `!w. w IN zs <=>
          curve_place (k,l) (h:A->B) w /\
          ring_sub l y (h c) IN
          {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}`
    (LABEL_TAC "zsd") THENL
     [EXPAND_TAC "zs" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (zs:(B->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w /\
                       ~(ring_inv l (ring_sub l y (h c)) IN w)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
        EXISTS_TAC `y:B` THEN ASM_SIMP_TAC[RING_INV];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        USE_THEN "zsd" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `zs:(B->bool)->bool`;
                   `q2:B->bool`; `1:num`] CURVE_PLACES_SEPARATE) THEN
    ANTS_TAC THENL
     [USE_THEN "zsd" (fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `zf:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zo")))) THEN
    SUBGOAL_THEN `~(zf = ring_0 l) /\ curve_ord l q2 (zf:B) = &0`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q2:B->bool`; `zf:B`]
        iagb_near1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= curve_ord l q1 (zf:B)` ASSUME_TAC THENL
     [USE_THEN "zo" (MP_TAC o SPEC `q1:B->bool`) THEN
      USE_THEN "zsd" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!w. w IN zs ==> (zf:B) IN w` (LABEL_TAC "zin") THENL
     [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `zf:B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_CASES_TAC `w:B->bool = q2` THENL
       [ASM_REWRITE_TAC[INT_LE_REFL]; ALL_TAC] THEN
      USE_THEN "zo" (MP_TAC o C MP (CONJ (ASSUME `(w:B->bool) IN zs`)
        (ASSUME `~(w:B->bool = q2)`)) o SPEC `w:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {w | curve_place (k,l) (h:A->B) w /\ y IN w /\ ~((zf:B) IN w)}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w /\ ~((zf:B) IN w)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
        EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. curve_place (k,l) (h:A->B) q /\ y IN q /\ ~((zf:B) IN q)
          ==> curve_eval (k,l) h q y IN ring_carrier k /\
              &0 < curve_ord l q (ring_sub l (h(curve_eval (k,l) h q y)) y) /\
              curve_ord l q2 (ring_sub l (h(curve_eval (k,l) h q y)) y) = &0`
    (LABEL_TAC "tpc") THENL
     [X_GEN_TAC `q:B->bool` THEN INTRO_TAC "qp yq zq" THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
      ABBREV_TAC `a = curve_eval (k,l) (h:A->B) q y` THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [EXPAND_TAC "a" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B) a IN ring_carrier l /\ h a IN q /\ h a IN q2`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
          ASM_SMT_TAC[curve_place]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub l ((h:A->B) a) y IN ring_carrier l /\
        ~(ring_sub l (h a) y = ring_0 l)`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC TRANSCENDENTAL_OVER_SUB_IMAGE_NONZERO THEN EXISTS_TAC `k:A
           ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub l ((h:A->B) a) y IN
        {z | z IN q /\ (z = ring_0 l \/ ~(ring_inv l z IN q))}`
      ASSUME_TAC THENL
       [EXPAND_TAC "a" THEN MATCH_MP_TAC CURVE_EVAL_IN_IDEAL THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`;
          `ring_sub l ((h:A->B) a) y`] CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub l ((h:A->B) a) y IN q2` ASSUME_TAC THENL
       [ASM_MESON_TAC[iagb_pl_sub]; ALL_TAC] THEN
      SUBGOAL_THEN
       `~(ring_sub l ((h:A->B) a) y IN
          {z | z IN q2 /\ (z = ring_0 l \/ ~(ring_inv l z IN q2))})`
      ASSUME_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_sub l y ((h:A->B) a) IN
          {z | z IN q2 /\ (z = ring_0 l \/ ~(ring_inv l z IN q2))}`
        ASSUME_TAC THENL
         [MP_TAC(ISPECL [`l:B ring`; `q2:B->bool`;
            `{z | z IN q2 /\ (z = ring_0 l \/ ~(ring_inv l z IN
                (q2:B->bool)))}`;
            `y:B`; `(h:A->B) a`] VALUATION_SUBRING_IDEAL_SUB_SYM) THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `a:A = c` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q2:B->bool`;
            `y:B`; `a:A`] iagb_eval_nu) THEN
          ASM_SIMP_TAC[] THEN MESON_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(q:B->bool) IN zs` MP_TAC THENL
         [USE_THEN "zsd" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`;
            `y:B`; `c:A`] iagb_eval_nu) THEN
          ASM_SIMP_TAC[];
          ASM_SMT_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q2:B->bool`;
        `ring_sub l ((h:A->B) a) y`] CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q2:B->bool`;
        `ring_sub l ((h:A->B) a) y`] CURVE_PLACE_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[IN_ELIM_THM] (BETA_RULE (ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `q2:B->bool`;
      `{w | curve_place (k,l) (h:A->B) w /\ y IN w /\ ~((zf:B) IN w)}`;
      `\q:B->bool. curve_eval (k,l) (h:A->B) q y`;
      `\q:B->bool. num_of_int(--(curve_ord l q (zf:B)))`]
          CURVE_INTEGRAL_ORD_BOUNDS_UNIT))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "uin") (LABEL_TAC "uord")))))) THEN
    EXISTS_TAC `ring_mul l u (zf:B)` THEN
    SUBGOAL_THEN
     `ring_mul l u (zf:B) IN ring_carrier l /\ ~(ring_mul l u zf = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l) (h:A->B) w
          ==> curve_ord l w (ring_mul l u zf) =
              curve_ord l w u + curve_ord l w (zf:B)`
    (LABEL_TAC "om") THENL
     [REPEAT STRIP_TAC THEN ASM_SMT_TAC[CURVE_ORD_MUL]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_INTEGRAL_ADJOIN_OF_PLACES THEN
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `(zf:B) IN w` THENL
       [ASM_SMT_TAC[iagb_pl_sub]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
        `ring_mul l u (zf:B)`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN `~(&0 <= curve_ord l w (zf:B))` ASSUME_TAC THENL
       [ASM_SMT_TAC[CURVE_PLACE_MEM_OF_ORD_NONNEG]; ALL_TAC] THEN
      SUBGOAL_THEN
       `&(num_of_int(--(curve_ord l w (zf:B)))) = --(curve_ord l w zf)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
        UNDISCH_TAC `~(&0 <= curve_ord l w (zf:B))` THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "uord" (MP_TAC o C MP (CONJ
        (ASSUME `curve_place (k,l) (h:A->B) w`) (CONJ (ASSUME `(y:B) IN w`)
        (ASSUME `~((zf:B) IN w)`))) o SPEC `w:B->bool`) THEN
      USE_THEN "om" (MP_TAC o C MP (ASSUME `curve_place (k,l) (h:A->B) w`) o
        SPEC `w:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      SUBGOAL_THEN `&0 <= curve_ord l q1 (u:B)` ASSUME_TAC THENL
       [ASM_SMT_TAC[CURVE_PLACE_ORD_NONNEG]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q1:B->bool`;
        `ring_mul l u (zf:B)`] CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
      USE_THEN "om" (MP_TAC o C MP (ASSUME `curve_place (k,l) (h:A->B) q1`) o
        SPEC `q1:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `&1 <= curve_ord l q1 (zf:B)` THEN
      UNDISCH_TAC `&0 <= curve_ord l q1 (u:B)` THEN INT_ARITH_TAC;
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q2:B->bool`;
        `ring_mul l u (zf:B)`] CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
      USE_THEN "om" (MP_TAC o C MP (ASSUME `curve_place (k,l) (h:A->B) q2`) o
        SPEC `q2:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]) in
  let iagb_b2u = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x pl wb1 wb2.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          (!z. integral_element
                (subring_generated fb (r x INSERT IMAGE s v),fb) I z
               ==> ?y. y IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                       r y = z) /\
          curve_place (k,l) h pl /\ x IN pl /\ curve_eval (k,l) h pl x IN v /\
          curve_place (subfield_generated fb (IMAGE s v),fb) I wb1 /\
          curve_place (subfield_generated fb (IMAGE s v),fb) I wb2 /\
          (!e. e IN w /\
               integral_element
                (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I e
               ==> ring_sub fb (r e) (s(curve_eval (k,l) h pl e)) IN
                   {y | y IN wb1 /\
                        (y = ring_0 fb \/ ~(ring_inv fb y IN wb1))}) /\
          (!e. e IN w /\
               integral_element
                (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I e
               ==> ring_sub fb (r e) (s(curve_eval (k,l) h pl e)) IN
                   {y | y IN wb2 /\
                        (y = ring_0 fb \/ ~(ring_inv fb y IN wb2))})
          ==> wb1 = wb2`,
    REPEAT GEN_TAC THEN
    INTRO_TAC
     "fe ac vs fbf sh sk rp xw tr fin deg finl hc pl xpl evx pw1 pw2 p1 p2" THEN
    REFUTE_THEN(LABEL_TAC "ne") THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "fe" (MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [USE_THEN "pl" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [curve_place]) THEN
      REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C) x IN ring_carrier fb` ASSUME_TAC THENL
     [USE_THEN "tr" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
      VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kbc"))] THEN
    SUBGOAL_THEN
     `algebraically_closed_field (subfield_generated fb (IMAGE (s:A->C) v)) /\
      field_extension (subfield_generated fb (IMAGE s v),fb) I`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
        VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!wb. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb
           ==> curve_place_degree (subfield_generated fb (IMAGE s v),fb) I wb =
               1`
    (LABEL_TAC "dgb") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; `(r:B->C) x`; `wb:C->bool`]
        CURVE_PLACE_RATIONAL_ALGCLOSED) THEN
      ASM_REWRITE_TAC[IMAGE_I];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
    ASSUME_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN x INSERT IMAGE (h:A->B) (ring_carrier k)
          ==> integral_element
               (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y`
    (LABEL_TAC "gi") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `I:B->B`; `y:B`] INTEGRAL_ELEMENT_IMAGE) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_element
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I x`
    ASSUME_TAC THENL
     [USE_THEN "gi" (MP_TAC o SPEC `x:B`) THEN REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->C)(curve_eval (k,l) (h:A->B) pl x) IN IMAGE s v /\
      ring_sub fb ((r:B->C) x) (s(curve_eval (k,l) h pl x)) IN
      {y | y IN wb1 /\ (y = ring_0 fb \/ ~(ring_inv fb y IN wb1))} /\
      ring_sub fb (r x) (s(curve_eval (k,l) h pl x)) IN
      {y | y IN wb2 /\ (y = ring_0 fb \/ ~(ring_inv fb y IN wb2))}`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        USE_THEN "p1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "p2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "kbc" (fun kbc -> MP_TAC(REWRITE_RULE[IMAGE_I; I_THM; kbc]
     (ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
       `I:C->C`; `(r:B->C) x`; `(s:A->C)(curve_eval (k,l) (h:A->B) pl x)`;
       `wb2:C->bool`; `wb1:C->bool`] iagb_sep))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:C` (CONJUNCTS_THEN2 (LABEL_TAC "gint")
      (CONJUNCTS_THEN2 (LABEL_TAC "g2") (LABEL_TAC "g1")))) THEN
    USE_THEN "gint" (fun gi -> USE_THEN "hc" (fun hc ->
      MP_TAC(MATCH_MP hc gi))) THEN
    DISCH_THEN(X_CHOOSE_THEN `f0:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rf")))) THEN
    SUBGOAL_THEN `curve_eval (k,l) (h:A->B) pl f0 IN v` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`; `f0:B`]
        iagb_s1a) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub fb g ((s:A->C)(curve_eval (k,l) (h:A->B) pl f0)) IN
      {y | y IN wb1 /\ (y = ring_0 fb \/ ~(ring_inv fb y IN wb1))} /\
      ring_sub fb g (s(curve_eval (k,l) h pl f0)) IN
      {y | y IN wb2 /\ (y = ring_0 fb \/ ~(ring_inv fb y IN wb2))}`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "rf" (SUBST1_TAC o SYM) THEN CONJ_TAC THENL
       [USE_THEN "p1" MATCH_MP_TAC; USE_THEN "p2" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:C) IN ring_carrier fb` ASSUME_TAC THENL
     [USE_THEN "g2" (MP_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
      USE_THEN "pw2" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [curve_place])
          THEN
      REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 fb IN IMAGE (s:A->C) v` ASSUME_TAC THENL
     [USE_THEN "kbc" (SUBST1_TAC o SYM) THEN
      MP_TAC(ISPEC `subfield_generated fb (IMAGE (s:A->C) v)` RING_0) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb2 g =
      s(curve_eval (k,l) (h:A->B) pl f0) /\
      curve_eval (subfield_generated fb (IMAGE s v),fb) I wb2 g = ring_0 fb`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `wb2:C->bool`; `g:C`;
          `(s:A->C)(curve_eval (k,l) (h:A->B) pl f0)`] iagb_eval_nu) THEN
        ASM_SIMP_TAC[I_THM; FUN_IN_IMAGE] THEN MESON_TAC[];
        MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `wb2:C->bool`; `g:C`; `ring_0 fb:C`] iagb_eval_nu) THEN
        ASM_SIMP_TAC[I_THM; RING_SUB_RZERO] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->C)(curve_eval (k,l) (h:A->B) pl f0) = ring_0 fb`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "g1" MP_TAC THEN
    UNDISCH_TAC
     `ring_sub fb g ((s:A->C)(curve_eval (k,l) (h:A->B) pl f0)) IN
      {y | y IN wb1 /\ (y = ring_0 fb \/ ~(ring_inv fb y IN wb1))}` THEN
    ASM_SIMP_TAC[RING_SUB_RZERO]) in
  let iagb_prop_iff = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x pl wb.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (k,l) h pl /\ x IN pl /\ curve_eval (k,l) h pl x IN v
          ==> ((!e a. e IN w /\
                      integral_element
                       (subring_generated l
                         (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                      a IN v /\
                      ring_sub l e (h a) IN
                      {y | y IN pl /\
                           (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                      ==> ring_sub fb (r e) (s a) IN
                          {y | y IN wb /\
                               (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}) <=>
               (!e. e IN w /\
                    integral_element
                     (subring_generated l
                       (x INSERT IMAGE h (ring_carrier k)),l) I e
                    ==> ring_sub fb (r e) (s(curve_eval (k,l) h pl e)) IN
                        {y | y IN wb /\
                             (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}))`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac vs fbf sh sk rp xw tr fin deg finl pl xpl evx" THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "fe" (MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!e:B. e IN w ==> e IN ring_carrier l` (LABEL_TAC "wl") THENL
     [USE_THEN "rp" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [regular_prolongation]) THEN
      REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` (LABEL_TAC "vk") THENL
     [USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
      REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) pl = 1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `pl:B->bool`]
        CURVE_PLACE_RATIONAL_ALGCLOSED) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(LABEL_TAC "P") THEN X_GEN_TAC `e:B` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`; `e:B`]
        iagb_s1a) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      USE_THEN "P" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `e:B`;
        `curve_eval (k,l) (h:A->B) pl e`] iagb_eval_nu) THEN
      ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER];
      DISCH_THEN(LABEL_TAC "Q") THEN
      MAP_EVERY X_GEN_TAC [`e:B`; `a:A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `e:B`;
        `a:A`] iagb_eval_nu) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      USE_THEN "Q" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!k l (h:A->B) v (fb:C ring) s w r x pl.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          curve_over (subfield_generated fb (IMAGE s v),fb) I /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          (!z. integral_element
                (subring_generated fb (r x INSERT IMAGE s v),fb) I z
               ==> ?y. y IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                       r y = z) /\
          curve_place (k,l) h pl /\
          (?a. a IN v /\
               ring_sub l x (h a) IN
               {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
          ==> ?!wb. curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
                    !e a. e IN w /\
                          integral_element
                           (subring_generated l
                             (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                          a IN v /\
                          ring_sub l e (h a) IN
                          {y | y IN pl /\
                               (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                          ==> ring_sub fb (r e) (s a) IN
                              {y | y IN wb /\
                                   (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac co vs fbf sh sk cob rp xw tr fin deg hc pl ex" THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "fe" (MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`;
        `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`] EXTENSION_DEGREE_EQ_0) THEN
      MP_TAC(ISPECL [`I:C->C`;
        `subfield_generated fb ((r:B->C) x INSERT IMAGE (s:A->C) v)`;
        `fb:C ring`] EXTENSION_DEGREE_EQ_0) THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!e:B. e IN w ==> e IN ring_carrier l` (LABEL_TAC "wl") THENL
     [USE_THEN "rp" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [regular_prolongation]) THEN
      REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` (LABEL_TAC "vk") THENL
     [USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
      REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) pl = 1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `pl:B->bool`]
        CURVE_PLACE_RATIONAL_ALGCLOSED) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN pl /\ curve_eval (k,l) (h:A->B) pl x IN v`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "ex" (X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `x:B`;
        `a0:A`] iagb_eval_nu) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`] iagb_prop_iff) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC iagb_b2e THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`wb1:C->bool`; `wb2:C->bool`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`; `wb1:C->bool`;
        `wb2:C->bool`] iagb_b2u) THEN
      ASM_REWRITE_TAC[]]);;

let REGULAR_PROLONGATION_LINEAR_FACTOR_NORMAL =
  let iagb_phi_id = prove
   (`!l y z:B.
          field l /\ y IN ring_carrier l /\ z IN ring_carrier l /\
          ~(z = ring_0 l)
          ==> ring_sub l y z =
              ring_mul l (ring_neg l z)
               (ring_sub l (ring_1 l) (ring_mul l (ring_inv l z) y))`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  prove
   (`!k l (h:A->B) v (fb:C ring) s w r x b.
          field_extension (k,l) h /\
          valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          b IN ring_carrier k
          ==> ?ph ka.
                ph IN w /\
                ph IN ring_carrier
                 (subring_generated l (x INSERT IMAGE h (ring_carrier k))) /\
                ~(ph = ring_0 l) /\ ~(r ph = ring_0 fb) /\
                ka IN ring_carrier k /\ ~(ka = ring_0 k) /\
                ring_sub l x (h b) = ring_mul l (h ka) ph /\
                (b IN v ==> ph = ring_sub l x (h b)) /\
                (~(b IN v)
                 ==> ph = ring_sub l (ring_1 l)
                           (ring_mul l (h(ring_inv k b)) x)) /\
                (b IN v ==> r ph = ring_sub fb (r x) (s b)) /\
                (~(b IN v) ==> r ph = ring_1 fb)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!a:A. a IN v
            ==> ((s:A->C) a = ring_0 fb <=>
                 a = ring_0 k \/ ~(ring_inv k a IN v))`
     (LABEL_TAC "sk") THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vw") (CONJUNCTS_THEN2
      (LABEL_TAC "hv") (CONJUNCTS_THEN2 (LABEL_TAC "rh") (CONJUNCTS_THEN2
      (LABEL_TAC "rim") (CONJUNCTS_THEN2 (LABEL_TAC "r0") (CONJUNCTS_THEN2
      (LABEL_TAC "rs") (LABEL_TAC "rn"))))))) THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l` (LABEL_TAC "ws") THENL
     [UNDISCH_TAC `valuation_subring l (w:B->bool)` THEN
      MESON_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(v:A->bool) subring_of k /\
      !y. y IN ring_carrier k /\ ~(y = ring_0 k)
          ==> y IN v \/ ring_inv k y IN v`
     (CONJUNCTS_THEN2 (LABEL_TAC "vs") (LABEL_TAC "vd")) THENL
     [UNDISCH_TAC `valuation_subring k (v:A->bool)` THEN
      MESON_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l (w:B->bool)) = w`
     (LABEL_TAC "cw") THENL
     [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      USE_THEN "ws" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [USE_THEN "ws" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subring_of]) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!c:A. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
     (LABEL_TAC "hk") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!y:B. y IN w ==> (r:B->C) y IN ring_carrier fb`
     (LABEL_TAC "rc") THENL
     [USE_THEN "rim" (fun t -> REWRITE_TAC[GSYM t]) THEN
      SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C) x IN ring_carrier fb` ASSUME_TAC THENL
     [USE_THEN "rc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C)(ring_0 l) = ring_0 fb` (LABEL_TAC "r00") THENL
     [USE_THEN "r0" (MP_TAC o SPEC `ring_0 l:B`) THEN
      USE_THEN "ws" (fun t -> REWRITE_TAC[MATCH_MP IN_SUBRING_0 t]);
      ALL_TAC] THEN
    SUBGOAL_THEN `!y:B. ~((r:B->C) y = ring_0 fb) ==> ~(y = ring_0 l)`
     (LABEL_TAC "nz") THENL
     [GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "r00" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:B) IN ring_carrier
        (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))) /\
      !c. c IN ring_carrier k
          ==> h c IN ring_carrier
               (subring_generated l (x INSERT IMAGE h (ring_carrier k)))`
     (CONJUNCTS_THEN2 (LABEL_TAC "xg") (LABEL_TAC "hg")) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_INSERT];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
        CONJ_TAC THENL
         [USE_THEN "hk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[IN_INSERT] THEN DISJ2_TAC THEN
          MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(b:A) IN v` THENL
     [SUBGOAL_THEN `(h:A->B) b IN w` ASSUME_TAC THENL
       [USE_THEN "hv" (fun t -> ASM_SIMP_TAC[t]); ALL_TAC] THEN
      SUBGOAL_THEN `(r:B->C)((h:A->B) b) = s b` ASSUME_TAC THENL
       [USE_THEN "rs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(s:A->C) b IN ring_carrier fb` ASSUME_TAC THENL
       [SUBGOAL_THEN `(s:A->C) b = r((h:A->B) b)` SUBST1_TAC THENL
         [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "rc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~((r:B->C) x = s(b:A))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`;
          `fb:C ring`; `I:C->C`; `(r:B->C) x`; `(s:A->C) b`]
          TRANSCENDENTAL_OVER_NE_IMAGE) THEN
        MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
          VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun t -> REWRITE_TAC[CONJUNCT2 t]) THEN
        ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; I_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(r:B->C)(ring_sub l x ((h:A->B) b)) = ring_sub fb (r x) (s b)`
       ASSUME_TAC THENL
       [MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`;
                       `r:B->C`] RING_HOMOMORPHISM_SUB) THEN
        USE_THEN "rh" (fun t -> REWRITE_TAC[t]) THEN
        USE_THEN "cw" (fun t -> REWRITE_TAC[t]) THEN
        REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
        DISCH_THEN(MP_TAC o SPECL [`x:B`; `(h:A->B) b`]) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_sub fb ((r:B->C) x) (s(b:A)) = ring_0 fb)`
       ASSUME_TAC THENL
       [MP_TAC(ISPECL [`fb:C ring`; `(r:B->C) x`; `(s:A->C) b`]
          RING_SUB_EQ_0) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~((r:B->C)(ring_sub l x ((h:A->B) b)) = ring_0 fb)`
       ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub l x ((h:A->B) b) IN w` ASSUME_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub l x ((h:A->B) b) IN ring_carrier
         (subring_generated l (x INSERT IMAGE h (ring_carrier k)))`
       ASSUME_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_SUB THEN
        REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
        USE_THEN "xg" (fun t -> REWRITE_TAC[t]) THEN
        USE_THEN "hg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_sub l x ((h:A->B) b) = ring_0 l)` ASSUME_TAC THENL
       [USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B)(ring_1 k) = ring_1 l` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul l (ring_1 l) (ring_sub l x ((h:A->B) b)) =
        ring_sub l x (h b)` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MUL_LID THEN MATCH_MP_TAC RING_SUB THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "hk" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      EXISTS_TAC `ring_sub l x ((h:A->B) b)` THEN EXISTS_TAC `ring_1 k:A` THEN
      ASM_REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(b:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((b:A) IN v)` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "vs" (fun t -> REWRITE_TAC[MATCH_MP IN_SUBRING_0 t]);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (b:A) IN v` ASSUME_TAC THENL
     [REMOVE_THEN "vd" (MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (ring_inv k b) = (b:A)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->C)(ring_inv k b) = ring_0 fb` ASSUME_TAC THENL
     [USE_THEN "sk" (fun t ->
        REWRITE_TAC[MATCH_MP t (ASSUME `ring_inv k (b:A) IN v`)]) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B)(ring_inv k b) IN w` ASSUME_TAC THENL
     [USE_THEN "hv" (fun t -> ASM_SIMP_TAC[t]); ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C)((h:A->B)(ring_inv k b)) = s(ring_inv k b)`
     ASSUME_TAC THENL
     [USE_THEN "rs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 l:B IN w` ASSUME_TAC THENL
     [USE_THEN "ws" (fun t -> REWRITE_TAC[MATCH_MP IN_SUBRING_1 t]);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l ((h:A->B)(ring_inv k b)) x IN w` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k b)) x) IN w`
     ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:B->C)(ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k b)) x)) =
      ring_1 fb` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`;
                     `r:B->C`] RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`;
                     `r:B->C`] RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`;
                     `r:B->C`] RING_HOMOMORPHISM_1) THEN
      USE_THEN "rh" (fun t -> REWRITE_TAC[t]) THEN
      USE_THEN "cw" (fun t -> REWRITE_TAC[t]) THEN
      REWRITE_TAC[SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
      DISCH_TAC THEN
      DISCH_THEN(MP_TAC o SPECL [`(h:A->B)(ring_inv k b)`; `x:B`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      DISCH_THEN(MP_TAC o SPECL [`ring_1 l:B`;
        `ring_mul l ((h:A->B)(ring_inv k b)) x`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_1 fb:C = ring_0 fb)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k b)) x) IN
      ring_carrier (subring_generated l (x INSERT IMAGE h (ring_carrier k)))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN
      REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_1 THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED];
        MATCH_MP_TAC IN_SUBRING_MUL THEN
        REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
        USE_THEN "xg" (fun t -> REWRITE_TAC[t]) THEN
        USE_THEN "hg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k b)) x) =
        ring_0 l)` ASSUME_TAC THENL
     [USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l x ((h:A->B) b) =
      ring_mul l (h(ring_neg k b))
       (ring_sub l (ring_1 l) (ring_mul l (h(ring_inv k b)) x))`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_NEG) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b:A`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `b:A`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC iagb_phi_id THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "hk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b:A`]
          RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_neg k b:A IN ring_carrier k /\ ~(ring_neg k b = ring_0
        k)`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((r:B->C)
        (ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k b)) x)) =
        ring_0 fb)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k b)) x)` THEN
    EXISTS_TAC `ring_neg k b:A` THEN ASM_REWRITE_TAC[]);;

let SUBRING_GENERATED_ALGCLOSED_SPLITS =
  let iagb_split_lin = prove
   (`!k l (h:A->B) x c.
          ring_homomorphism(k,l) h /\ x IN ring_carrier l /\ c IN ring_carrier k
          ==> poly_extend (k,l) h (\v:1. x)
                (poly_sub k (poly_var k one) (poly_const k c)) =
              ring_sub l x (h c)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `\v:1. (x:B)`;
      `poly_var (k:A ring) one:(1->num)->A`;
      `poly_const (k:A ring) (c:A):(1->num)->A`] POLY_EXTEND_SUB) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `\v:1. (x:B)`; `one`]
      POLY_EXTEND_VAR) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `\v:1. (x:B)`;
      `c:A`] POLY_EXTEND_CONST) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC) in
  let iagb_split_prod = prove
   (`!k l (h:A->B) x u n (cf:num->A).
          ring_homomorphism(k,l) h /\ x IN ring_carrier l /\
          u IN ring_carrier k /\
          (!i. 1 <= i /\ i <= n ==> cf i IN ring_carrier k)
          ==> poly_extend (k,l) h (\v:1. x)
               (poly_mul k (poly_const k u)
                 (ring_product (poly_ring k (:1)) (1..n)
                   (\i. poly_sub k (poly_var k one) (poly_const k (cf i))))) =
              ring_mul l (h u)
                (ring_product l (1..n) (\i. ring_sub l x (h (cf i))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring k (:1),l)
        (poly_extend (k,l) (h:A->B) (\v:1. x))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM(ISPECL [`k:A ring`; `(:1)`]
      (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 POLY_RING))))))] THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `l:B ring`;
      `poly_extend (k,l) (h:A->B) (\v:1. x)`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`poly_const (k:A ring) (u:A):(1->num)->A`;
      `ring_product (poly_ring (k:A ring) (:1)) (1..n)
        (\i. poly_sub k (poly_var k one) (poly_const k ((cf:num->A) i)))`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_PRODUCT] THEN
      REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_CONST]
          THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THENL
     [MATCH_MP_TAC POLY_EXTEND_CONST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\i. poly_sub k (poly_var k one)
             (poly_const k ((cf:num->A) i)):(1->num)->A`; `1..n`]
     (MATCH_MP (ISPECL [`poly_ring (k:A ring) (:1)`; `l:B ring`;
        `poly_extend (k,l) (h:A->B) (\v:1. x)`] RING_HOMOMORPHISM_PRODUCT)
      (ASSUME `ring_homomorphism(poly_ring k (:1),l)
                 (poly_extend (k,l) (h:A->B) (\v:1. x))`))) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
     [REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV; IN_NUMSEG] THEN
      GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_POLYNOMIAL_SUB THEN
      REWRITE_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST] THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG; o_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC iagb_split_lin THEN ASM_MESON_TAC[]) in
  prove
   (`!k l (h:A->B) x c0.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          x IN ring_carrier l /\
          c0 IN ring_carrier
                 (subring_generated l (x INSERT IMAGE h (ring_carrier k))) /\
          ~(c0 = ring_0 l)
          ==> ?u (n:num) (a:num->A).
                  u IN ring_carrier k /\ ~(u = ring_0 k) /\
                  (!i. 1 <= i /\ i <= n ==> a i IN ring_carrier k) /\
                  c0 = ring_mul l (h u)
                         (ring_product l (1..n)
                            (\i. ring_sub l x (h (a i))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      IMAGE_POLY_EXTEND_1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `(c0:B) IN ring_carrier
        (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))` THEN
     REWRITE_TAC[GSYM th; IN_IMAGE]) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~((p:(1->num)->A) = poly_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((c0:B) = ring_0 l)` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `l:B ring`;
        `poly_extend (k,l) (h:A->B) (\v:1. x)`] RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND] THEN
      REWRITE_TAC[ISPECL [`k:A ring`; `(:1)`] (CONJUNCT1(CONJUNCT2 POLY_RING))]
      THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      ALGEBRAICALLY_CLOSED_FIELD_SPLITS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `a:num->A`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
    DISCH_THEN(fun peq ->
      MAP_EVERY EXISTS_TAC [`u:A`; `poly_deg k (p:(1->num)->A)`; `a:num->A`]
          THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [peq]) THEN
    MATCH_MP_TAC iagb_split_prod THEN ASM_REWRITE_TAC[]);;

let FINITE_EXTENSION_OF_EQ_DEGREE = prove
 (`!(l:B ring) (fb:C ring) xs ys.
        field l /\ field fb /\
        finite_extension (subfield_generated fb ys,fb) I /\
        extension_degree (subfield_generated l xs,l) I =
        extension_degree (subfield_generated fb ys,fb) I
        ==> finite_extension (subfield_generated l xs,l) I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated l (xs:B->bool)`;
    `l:B ring`] EXTENSION_DEGREE_EQ_0) THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated fb (ys:C->bool)`;
    `fb:C ring`] EXTENSION_DEGREE_EQ_0) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN MESON_TAC[]);;

let CURVE_ORD_FRAG_EXISTS =
  (* Local copy of CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL (top-level name
     kept by FLT/curvebcreduction.ml). *)
  let CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL =
    let iagb_supp_fin = prove
     (`!k l (h:A->B) x y.
            field_extension (k,l) h /\ transcendental_over (k,l) h x /\
            finite_extension
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
            y IN ring_carrier l /\ ~(y = ring_0 l)
            ==> FINITE {pl | curve_place (k,l) h pl /\
                             ~(curve_ord l pl y = &0)}`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{pl | curve_place (k,l) (h:A->B) pl /\ ~((y:B) IN pl)} UNION
        {pl | curve_place (k,l) (h:A->B) pl /\ ~(ring_inv l (y:B) IN pl)}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
        MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
        EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[RING_INV];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
        X_GEN_TAC `pl:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `y:B`]
          CURVE_PLACE_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `ring_inv l (y:B)`] CURVE_PLACE_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `y:B`]
          CURVE_ORD_INV) THEN
        UNDISCH_TAC `~(curve_ord l pl (y:B) = &0)` THEN
        ASM_CASES_TAC `(y:B) IN pl` THEN
        ASM_CASES_TAC `ring_inv l (y:B) IN pl` THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]) in
    prove
     (`!k l (h:A->B) x0 y.
            field_extension (k,l) h /\ transcendental_over (k,l) h x0 /\
            finite_extension
             (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I /\
            y IN ring_carrier l
            ==> FINITE {w | curve_place (k,l) h w /\ ~(curve_ord l w y = &0)}`,
      REPEAT GEN_TAC THEN ASM_CASES_TAC `y:B = ring_0 l` THENL
       [ASM_REWRITE_TAC[CURVE_ORD_0; EMPTY_GSPEC; FINITE_EMPTY];
        STRIP_TAC THEN MATCH_MP_TAC iagb_supp_fin THEN
        EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[]]) in
  prove
 (`!k l (h:A->B) x y.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        y IN ring_carrier l /\ ~(y = ring_0 l)
        ==> ?d. !pl. curve_place (k,l) h pl
                     ==> dest_frag d pl = curve_ord l pl y`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `mk_frag (\pl. if curve_place (k,l) (h:A->B) pl
                            then curve_ord l pl (y:B) else &0)` THEN
  SUBGOAL_THEN
   `dest_frag (mk_frag (\pl. if curve_place (k,l) (h:A->B) pl
                             then curve_ord l pl (y:B) else &0)) =
    (\pl. if curve_place (k,l) (h:A->B) pl
          then curve_ord l pl (y:B) else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{pl | curve_place (k,l) (h:A->B) pl /\
                      ~(curve_ord l pl (y:B) = &0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL THEN EXISTS_TAC
         `x:B` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `pl:B->bool` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    SIMP_TAC[]]);;

let REGULAR_PROLONGATION_RING_PRODUCT = prove
 (`!k l (h:A->B) v (fb:C ring) s w r (n:num) (ph:num->B).
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        (!i. 1 <= i /\ i <= n ==> ph i IN w)
        ==> ring_product l (1..n) ph IN w /\
            r(ring_product l (1..n) ph) =
            ring_product fb (1..n) (\i. r(ph i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring l (w:B->bool)` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product l (1..n) (ph:num->B) =
    ring_product (subring_generated l w) (1..n) ph`
   SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `1..n`; `ph:num->B`]
      RING_PRODUCT) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`;
                   `ph:num->B`; `1..n`]
      (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        RING_HOMOMORPHISM_PRODUCT)) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; CARRIER_SUBRING_GENERATED_SUBRING;
                 o_DEF]]);;

let REGULAR_PROLONGATION_RING_MUL = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y z.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ y IN w /\ z IN w
        ==> ring_mul l y z IN w /\
            r(ring_mul l y z) = ring_mul fb (r y) (r z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring l (w:B->bool)` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(w:B->bool) subring_of l` THEN REWRITE_TAC[subring_of] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    DISCH_THEN(MP_TAC o SPECL [`y:B`; `z:B`]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 el 5 (CONJUNCTS SUBRING_GENERATED)]]);;

let REGULAR_PROLONGATION_SUM_ORD_EQ_SUM_ORD_RESIDUE_INTEGRAL =
  (* Local copy of CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL (top-level name
     kept by FLT/curvebcreduction.ml). *)
  let CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL =
    let iagb_supp_fin = prove
     (`!k l (h:A->B) x y.
            field_extension (k,l) h /\ transcendental_over (k,l) h x /\
            finite_extension
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
            y IN ring_carrier l /\ ~(y = ring_0 l)
            ==> FINITE {pl | curve_place (k,l) h pl /\
                             ~(curve_ord l pl y = &0)}`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{pl | curve_place (k,l) (h:A->B) pl /\ ~((y:B) IN pl)} UNION
        {pl | curve_place (k,l) (h:A->B) pl /\ ~(ring_inv l (y:B) IN pl)}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
        MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
        EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[RING_INV];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
        X_GEN_TAC `pl:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `y:B`]
          CURVE_PLACE_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `ring_inv l (y:B)`] CURVE_PLACE_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `y:B`]
          CURVE_ORD_INV) THEN
        UNDISCH_TAC `~(curve_ord l pl (y:B) = &0)` THEN
        ASM_CASES_TAC `(y:B) IN pl` THEN
        ASM_CASES_TAC `ring_inv l (y:B) IN pl` THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]) in
    prove
     (`!k l (h:A->B) x0 y.
            field_extension (k,l) h /\ transcendental_over (k,l) h x0 /\
            finite_extension
             (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I /\
            y IN ring_carrier l
            ==> FINITE {w | curve_place (k,l) h w /\ ~(curve_ord l w y = &0)}`,
      REPEAT GEN_TAC THEN ASM_CASES_TAC `y:B = ring_0 l` THENL
       [ASM_REWRITE_TAC[CURVE_ORD_0; EMPTY_GSPEC; FINITE_EMPTY];
        STRIP_TAC THEN MATCH_MP_TAC iagb_supp_fin THEN
        EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[]]) in
  let iagb_divimg = prove
   (`!r s (h:A->B) zs y.
          integral_domain s /\ ring_homomorphism(r,s) h /\
          zs subring_of s /\ IMAGE h (ring_carrier r) SUBSET zs /\
          y IN zs /\ ~(y = ring_0 s)
          ==> !n c. (!i. c i IN ring_carrier r) /\ c n = ring_1 r /\
                    ring_sum s (0..n)
                     (\i. ring_mul s (h(c i)) (ring_pow s y i)) = ring_0 s
                    ==> ?a z. a IN ring_carrier r /\ ~(h a = ring_0 s) /\
                              z IN zs /\ h a = ring_mul s y z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    INDUCT_TAC THENL
     [X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
      UNDISCH_TAC
       `ring_sum s (0..0) (\i. ring_mul s ((h:A->B)(c i)) (ring_pow s y i)) =
        ring_0 s` THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; RING_MUL; RING_POW; ring_pow;
                   RING_MUL_RID; RING_1; MATCH_MP RING_HOMOMORPHISM_1
                    (ASSUME `ring_homomorphism(r,s) (h:A->B)`)] THEN
      ASM_MESON_TAC[integral_domain];
      ALL_TAC] THEN
    X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
    ABBREV_TAC
     `w = ring_sum s (0..n)
            (\i. ring_mul s ((h:A->B)(c(i + 1))) (ring_pow s y i))` THEN
    SUBGOAL_THEN `(w:B) IN ring_carrier s` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN `(w:B) IN zs` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_SIMP_TAC[IN_SUBRING_POW] THEN
      UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier r) SUBSET zs` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_add s ((h:A->B)(c 0)) (ring_mul s y w) = ring_0 s`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_sum s (0..SUC n)
         (\i. ring_mul s ((h:A->B)(c i)) (ring_pow s y i)) = ring_0 s` THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      GEN_REWRITE_TAC RAND_CONV
       [MATCH_MP RING_SUM_CLAUSES_LEFT (SPEC `SUC n` LE_0)] THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      REWRITE_TAC[ADD1; RING_SUM_OFFSET] THEN
      BINOP_TAC THENL
       [ASM_SIMP_TAC[ring_pow; RING_MUL_RID]; EXPAND_TAC "w"] THEN
      MP_TAC(ISPECL [`s:B ring`;
                     `\i. ring_mul s ((h:A->B)(c(i + 1))) (ring_pow s y i)`;
                     `y:B`; `0..n`] RING_SUM_LMUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM ADD1; ring_pow] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (s:B ring) a (ring_mul s y z) =
        ring_mul s y (ring_mul s a z)`) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    ASM_CASES_TAC `(h:A->B)(c 0) = ring_0 s` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `\i. (c:num->A)(i + 1)` o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[GSYM ADD1] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `ring_add s ((h:A->B)(c 0)) (ring_mul s y w) = ring_0 s` THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[ADD1];
      EXISTS_TAC `(c:num->A) 0` THEN EXISTS_TAC `ring_neg s w:B` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `ring_add s ((h:A->B)(c 0)) (ring_mul s y w) = ring_0 s` THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add (s:B ring) a (ring_mul s y w) = ring_0 s
        ==> a = ring_mul s y (ring_neg s w)`) THEN
      ASM_SIMP_TAC[]]) in
  let iagb_cofactor = prove
   (`!(l:B ring) xs y.
          field l /\ xs SUBSET ring_carrier l /\
          integral_element (subring_generated l xs,l) I y /\ ~(y = ring_0 l)
          ==> ?z c. integral_element (subring_generated l xs,l) I z /\
                    c IN ring_carrier (subring_generated l xs) /\
                    ~(c = ring_0 l) /\ ring_mul l y z = c`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(subring_generated l xs,l) (I:B->B)`
    ASSUME_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 (subring_generated l (xs:B->bool)) = ring_1 l`
    ASSUME_TAC THENL [REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (xs:B->bool)`; `l:B ring`; `I:B->B`;
                   `y:B`] INTEGRAL_ELEMENT_EXPLICIT) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `m0:num` (X_CHOOSE_THEN `c0:num->B` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LT_EXISTS]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    MP_TAC(ISPECL [`subring_generated l (xs:B->bool)`; `l:B ring`; `I:B->B`;
                   `{x:B | integral_element (subring_generated l xs,l) I x}`;
                   `y:B`] iagb_divimg) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_CLOSURE_SUBRING;
                   INTEGRAL_CLOSURE_SUPSET_IMAGE; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`SUC m`; `\i. if i < SUC m then (c0:num->B) i
                    else ring_1 (subring_generated l (xs:B->bool))`]) THEN
    REWRITE_TAC[LT_REFL; I_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0; LT_REFL; RING_MUL_LID;
                   RING_POW; RING_1; RING_MUL] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
       `ring_add l
          (ring_sum l {i | i < SUC m}
            (\i. ring_mul l ((c0:num->B) i) (ring_pow l y i)))
          (ring_pow l y (SUC m))` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
         `ring_add l (ring_pow l y (SUC m))
            (ring_sum l {i | i < SUC m}
              (\i. ring_mul l ((c0:num->B) i) (ring_pow l y i)))` THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[RING_ADD_SYM; RING_SUM; RING_POW]; ASM_REWRITE_TAC[]]]
             THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[NUMSEG_LT; NOT_SUC; SUC_SUB1] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[I_THM; IN_ELIM_THM]) THEN
    EXISTS_TAC `z:B` THEN EXISTS_TAC `a:B` THEN ASM_SMT_TAC[]) in
  let iagb_b3fac = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x f.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          f IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I f /\
          ~(r f = ring_0 fb)
          ==> ?(n:num) (a:num->A) (ph:num->B) (ka:num->A) c g.
                c IN ring_carrier k /\ ~(c = ring_0 k) /\
                integral_element
                 (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                 I g /\
                ring_mul l f g = ring_mul l (h c) (ring_product l (1..n) ph) /\
                !i. 1 <= i /\ i <= n
                    ==> a i IN ring_carrier k /\
                    (ph i) IN w /\
                    (ph i) IN ring_carrier
                     (subring_generated l (x INSERT IMAGE h (ring_carrier k)))
                         /\
                    ~((ph i) = ring_0 l) /\ ~(r (ph i) = ring_0 fb) /\
                    (ka i) IN ring_carrier k /\ ~((ka i) = ring_0 k) /\
                    ring_sub l x (h (a i)) = ring_mul l (h (ka i)) (ph i) /\
                    ((a i) IN v ==> (ph i) = ring_sub l x (h (a i))) /\
                    (~((a i) IN v)
                     ==> (ph i) = ring_sub l (ring_1 l)
                               (ring_mul l (h(ring_inv k (a i))) x)) /\
                    ((a i) IN v ==> r (ph i) = ring_sub fb (r x) (s (a i))) /\
                    (~((a i) IN v) ==> r (ph i) = ring_1 fb)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac vs fbf sh sk rp xw trb fw fi rf0" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      SIMP_TAC[regular_prolongation; valuation_subring; subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l /\ (x:B) IN ring_carrier l`
     STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(w:B->bool) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(fun t -> CONJ_TAC THEN MATCH_MP_TAC t) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((f:B) = ring_0 l)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((r:B->C) f = ring_0 fb)` THEN
      UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      REWRITE_TAC[regular_prolongation] THEN
      DISCH_THEN(MP_TAC o SPEC `f:B` o el 4 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN `x INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier
        l`
     ASSUME_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `x INSERT IMAGE (h:A->B) (ring_carrier k)`;
                   `f:B`] iagb_cofactor) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B` (X_CHOOSE_THEN `c0:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fg")))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `c0:B`]
      SUBRING_GENERATED_ALGCLOSED_SPLITS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `n:num`
     (X_CHOOSE_THEN `a:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ak")
     (LABEL_TAC "c0e"))))))) THEN
    SUBGOAL_THEN
     (let c = snd(dest_imp(snd(strip_forall(concl
         REGULAR_PROLONGATION_LINEAR_FACTOR_NORMAL)))) in
      mk_forall(`i:num`, mk_imp(`1 <= (i:num) /\ i <= (n:num)`,
                vsubst [`(a:num->A) i`,`b:A`] c)))
     MP_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC
         REGULAR_PROLONGATION_LINEAR_FACTOR_NORMAL THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "ak" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ph:num->B` (X_CHOOSE_THEN `ka:num->A`
      (LABEL_TAC "phk")) o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    SUBGOAL_THEN `~(ring_product k (1..n) (ka:num->A) = ring_0 k)`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   FINITE_NUMSEG; IN_NUMSEG; NOT_EXISTS_THM] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      USE_THEN "phk" (fun t -> MP_TAC(el 5 (CONJUNCTS(MATCH_MP t
        (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `a:num->A`; `ph:num->B`; `ka:num->A`;
      `ring_mul k (u:A) (ring_product k (1..n) ka)`; `g:B`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[RING_PRODUCT];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_PRODUCT];
      ASM_REWRITE_TAC[];
      USE_THEN "fg" (fun t -> REWRITE_TAC[t]) THEN
      USE_THEN "c0e" (fun t -> REWRITE_TAC[t]) THEN
      SUBGOAL_THEN
       `ring_product l (1..n) (\i. ring_sub l x ((h:A->B) ((a:num->A) i))) =
        ring_product l (1..n)
         (\i. ring_mul l (h ((ka:num->A) i)) ((ph:num->B) i))`
       SUBST1_TAC THENL
       [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
        USE_THEN "phk" (fun t -> REWRITE_TAC[el 6 (CONJUNCTS(MATCH_MP t
          (ASSUME `1 <= (i:num) /\ i <= (n:num)`)))]);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_product l (1..n)
         (\i. ring_mul l ((h:A->B) ((ka:num->A) i)) ((ph:num->B) i)) =
        ring_mul l (ring_product l (1..n) (\i. h (ka i)))
                   (ring_product l (1..n) ph)`
       SUBST1_TAC THENL
       [MP_TAC(BETA_RULE(ISPECL [`l:B ring`; `\i. (h:A->B) ((ka:num->A) i)`;
                                 `ph:num->B`; `1..n`] RING_PRODUCT_MUL)) THEN
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "phk" (fun t -> STRIP_ASSUME_TAC(MATCH_MP t
          (ASSUME `1 <= (i:num) /\ i <= (n:num)`))) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
          UNDISCH_TAC `(w:B->bool) SUBSET ring_carrier l` THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(h:A->B) (ring_mul k u (ring_product k (1..n) ka)) =
        ring_mul l (h u) (ring_product l (1..n) (\i. h ((ka:num->A) i)))`
       SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun t -> REWRITE_TAC[MATCH_MP t
          (CONJ (ASSUME `(u:A) IN ring_carrier k`)
                (ISPECL [`k:A ring`; `1..n`; `ka:num->A`] RING_PRODUCT))]) THEN
        AP_TERM_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ka:num->A`; `1..n`]
          (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
            RING_HOMOMORPHISM_PRODUCT)) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; o_DEF] THEN
        DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "phk" (fun t -> REWRITE_TAC[el 4 (CONJUNCTS(MATCH_MP t
          (ASSUME `1 <= (i:num) /\ i <= (n:num)`)))]);
        ALL_TAC] THEN
      MATCH_MP_TAC RING_MUL_ASSOC THEN REWRITE_TAC[RING_PRODUCT] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "ak" MATCH_MP_TAC; USE_THEN "phk" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[]]) in
  let iagb_setinst = prove
   (`!(P:A->bool) (Q:(A->bool)->bool).
          (!tp. (!x. x IN tp <=> P x) ==> Q tp) ==> Q {x | P x}`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM]) in
  let iagb_b3le = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x g sp tq.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          curve_over (subfield_generated fb (IMAGE s v),fb) I /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          (!z. integral_element
                (subring_generated fb (r x INSERT IMAGE s v),fb) I z
               ==> ?y. y IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                       r y = z) /\
          g IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I g /\
          ~(r g = ring_0 fb) /\ FINITE sp /\ FINITE tq /\
          (!pl. pl IN sp
                ==> curve_place (k,l) h pl /\
                    ?a. a IN v /\
                        ring_sub l x (h a) IN
                        {y | y IN pl /\
                             (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
          (!pl. curve_place (k,l) h pl /\
                (?a. a IN v /\
                     ring_sub l x (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                         /\
                ~(curve_ord l pl g = &0)
                ==> pl IN sp) /\
          (!wb. wb IN tq
                ==> curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
                    r x IN wb) /\
          (!wb. curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
                r x IN wb /\ ~(curve_ord fb wb (r g) = &0)
                ==> wb IN tq)
          ==> isum tq (\wb. curve_ord fb wb (r g)) <=
              isum sp (\pl. curve_ord l pl g)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac co vs fbf sh sk cob rp xw trb finb hdeg hch gw gi rg0 \
               fs ft sp1 sp2 tq1 tq2" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      SIMP_TAC[regular_prolongation; valuation_subring; subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B) IN ring_carrier l /\ (x:B) IN ring_carrier l`
     STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(w:B->bool) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(fun t -> CONJ_TAC THEN MATCH_MP_TAC t) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((g:B) = ring_0 l)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((r:B->C) g = ring_0 fb)` THEN
      UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`
          THEN
      REWRITE_TAC[regular_prolongation] THEN
      DISCH_THEN(MP_TAC o SPEC `g:B` o el 4 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) x` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
        REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
     ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_OF_EQ_DEGREE THEN EXISTS_TAC `fb:C ring`
         THEN
      EXISTS_TAC `(r:B->C) x INSERT IMAGE (s:A->C) v` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `g:B`]
      CURVE_ORD_FRAG_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `dg:(B->bool)frag` (LABEL_TAC "dg")) THEN
    SUBGOAL_THEN `!pl. pl IN sp ==> &0 <= curve_ord l pl (g:B)`
     (LABEL_TAC "nn") THENL
     [X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
      USE_THEN "sp1" (fun t ->
        STRIP_ASSUME_TAC(MATCH_MP t (ASSUME `(pl:B->bool) IN sp`))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `pl:B->bool`; `x:B`; `a:A`]
                         CURVE_PLACE_IN_OF_SUB_CONSTANT_NONUNIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l /\ &0 <= curve_ord l pl x`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET; CURVE_PLACE_ORD_NONNEG];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `x:B`;
        `g:B`] CURVE_ORD_NONNEG_INTEGRAL_ADJOIN) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC ISUM_LE_GROUPED THEN
    EXISTS_TAC
     `\(pl:B->bool) (wb:C->bool).
        !e a. e IN w /\
              integral_element
               (subring_generated l
                 (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I e /\
              a IN v /\
              ring_sub l e (h a) IN
              {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
              ==> ring_sub fb ((r:B->C) e) (s a) IN
                  {y | y IN wb /\ (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}`
                      THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`p:B->bool`; `q1:C->bool`; `q2:C->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rq1")
       (LABEL_TAC "rq2"))))) THEN
      USE_THEN "sp1" (fun t ->
        MP_TAC(MATCH_MP t (ASSUME `(p:B->bool) IN sp`))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      USE_THEN "tq1" (fun t ->
        STRIP_ASSUME_TAC(MATCH_MP t (ASSUME `(q1:C->bool) IN tq`))) THEN
      USE_THEN "tq1" (fun t ->
        STRIP_ASSUME_TAC(MATCH_MP t (ASSUME `(q2:C->bool) IN tq`))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                     `p:B->bool`] REGULAR_PROLONGATION_RESIDUE_PLACE_UNIQUE)
                         THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM])
          THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "nn" MATCH_ACCEPT_TAC;
      X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN
      USE_THEN "tq1" (fun t ->
        STRIP_ASSUME_TAC(MATCH_MP t (ASSUME `(wb:C->bool) IN tq`))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                     `g:B`; `wb:C->bool`; `dg:(B->bool)frag`]
                         REGULAR_PROLONGATION_ORD_RESIDUE_LE_SUM_ORD) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP iagb_setinst) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] INT_LE_TRANS)) THEN
      MATCH_MP_TAC ISUM_LE_SUBSET_AGREE THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `pl:B->bool` THEN
        ONCE_REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
        USE_THEN "dg" (fun t -> REWRITE_TAC[MATCH_MP t
          (ASSUME `curve_place (k,l) (h:A->B) pl`)]) THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "sp2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `pl:B->bool` THEN ONCE_REWRITE_TAC[IN_ELIM_THM] THEN
        STRIP_TAC THEN USE_THEN "dg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `pl:B->bool` THEN REWRITE_TAC[IN_DIFF] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN ONCE_REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN USE_THEN "nn" MATCH_ACCEPT_TAC]]) in
  let iagb_exset = prove
   (`!P:A->bool. ?t. !pl. pl IN t <=> P pl`,
    GEN_TAC THEN EXISTS_TAC `{pl:A | P pl}` THEN REWRITE_TAC[IN_ELIM_THM]) in
  let iagb_gg_id = prove
   (`!l f g a b p:B.
          field l /\ f IN ring_carrier l /\ g IN ring_carrier l /\
          a IN ring_carrier l /\ b IN ring_carrier l /\ p IN ring_carrier l /\
          ~(f = ring_0 l) /\ ring_mul l a b = ring_1 l /\
          ring_mul l f g = ring_mul l b p
          ==> ring_mul l f (ring_mul l (ring_inv l f) p) = p /\
              ring_mul l (ring_inv l f) p = ring_mul l a g`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let iagb_isum_poslt = INT_OF_REAL_THM SUM_POS_LT in
  let iagb_c_id = prove
   (`!k b a:A.
          field k /\ b IN ring_carrier k /\ a IN ring_carrier k /\
          ~(b = ring_0 k)
          ==> ring_mul k b
               (ring_sub k (ring_1 k) (ring_mul k (ring_inv k b) a)) =
              ring_sub k b a`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let iagb_phi_out = prove
   (`!k l (h:A->B) v x b pl a.
          field_extension (k,l) h /\ valuation_subring k v /\
          x IN ring_carrier l /\ b IN ring_carrier k /\ ~(b IN v) /\
          curve_place (k,l) h pl /\ a IN v /\
          ring_sub l x (h a) IN
          {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
          ==> curve_ord l pl
               (ring_sub l (ring_1 l) (ring_mul l (h(ring_inv k b)) x)) = &0`,
    REPEAT GEN_TAC THEN INTRO_TAC "fe vs xl bk bv pl av nu" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k /\ ring_0 k IN v`
     STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_subring k (v:A->bool)` THEN
      SIMP_TAC[valuation_subring; subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(b:A = ring_0 k) /\ ~(b:A = a)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((b:A) IN v)` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((a:A) IN v)` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_1 k) (ring_mul k (ring_inv k b) (a:A)) IN ring_carrier k`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_sub k (ring_1 k) (ring_mul k (ring_inv k b) (a:A)) = ring_0 k)`
     ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `b:A`; `a:A`] iagb_c_id) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B)(ring_inv k b) IN ring_carrier l /\ (h:A->B) a IN ring_carrier l
         /\
      (h:A->B)(ring_sub k (ring_1 k) (ring_mul k (ring_inv k b) a)) IN
      ring_carrier l`
     STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((h:A->B)(ring_inv k b) = ring_0 l) /\
      ~((h:A->B)(ring_sub k (ring_1 k) (ring_mul k (ring_inv k b) a)) =
        ring_0 l)`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_inv k (b:A)`]
          RING_MONOMORPHISM_EQ_0) THEN
        ASM_SIMP_TAC[FIELD_INV_EQ_0];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
          `ring_sub k (ring_1 k) (ring_mul k (ring_inv k b) (a:A))`]
          RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_1 l) (ring_mul l ((h:A->B)(ring_inv k b)) x) =
      ring_add l (h(ring_sub k (ring_1 k) (ring_mul k (ring_inv k b) a)))
       (ring_neg l (ring_mul l (h(ring_inv k b)) (ring_sub l x (h a))))`
     SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(h:A->B)(ring_sub k (ring_1 k) (ring_mul k (ring_inv k b) a)) =
        ring_sub l (ring_1 l) (ring_mul l (h(ring_inv k b)) (h a))`
       SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_SUB) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_1) THEN
        ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
        ASM_SIMP_TAC[RING_1; RING_MUL];
        ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub (r:B ring) (ring_1 r) (ring_mul r b x) =
        ring_add r (ring_sub r (ring_1 r) (ring_mul r b a))
         (ring_neg r (ring_mul r b (ring_sub r x a)))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `x = (h:A->B) a` THENL
     [ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_RZERO; RING_NEG_0; RING_ADD_RZERO]
         THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `ring_sub k (ring_1 k) (ring_mul k (ring_inv k b) (a:A))`]
        CURVE_ORD_CONST) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l x ((h:A->B) a) IN ring_carrier l /\
      ~(ring_sub l x ((h:A->B) a) = ring_0 l)`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < curve_ord l pl (ring_sub l x ((h:A->B) a))`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
                     `ring_sub l x ((h:A->B) a)`]
                         CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B)(ring_inv k b)) (ring_sub l x (h a)) IN
      ring_carrier l /\
      ~(ring_mul l ((h:A->B)(ring_inv k b)) (ring_sub l x (h a)) = ring_0 l)`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_neg l (ring_mul l ((h:A->B)(ring_inv k b)) (ring_sub l x (h a))) IN
      ring_carrier l /\
      ~(ring_neg l (ring_mul l ((h:A->B)(ring_inv k b)) (ring_sub l x (h a))) =
        ring_0 l)`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_ord l pl
       (ring_neg l (ring_mul l ((h:A->B)(ring_inv k b)) (ring_sub l x (h a)))) =
      curve_ord l pl (ring_sub l x (h a))`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `ring_mul l ((h:A->B)(ring_inv k b)) (ring_sub l x (h a))`]
        CURVE_ORD_NEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `(h:A->B)(ring_inv k b)`; `ring_sub l x ((h:A->B) a)`]
        CURVE_ORD_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `ring_inv k (b:A)`] CURVE_ORD_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_ADD_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
      `(h:A->B)(ring_sub k (ring_1 k) (ring_mul k (ring_inv k b) a))`;
      `ring_neg l (ring_mul l ((h:A->B)(ring_inv k b)) (ring_sub l x (h a)))`]
      CURVE_ORD_ADD_STRICT) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
      `ring_sub k (ring_1 k) (ring_mul k (ring_inv k b) (a:A))`]
      CURVE_ORD_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]) in
  let iagb_pos_mem = prove
   (`!k l (h:A->B) w y.
          curve_place (k,l) h w /\ y IN ring_carrier l /\
          &0 < curve_ord l w y
          ==> y IN w`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `y = ring_0 (l:B ring)` THENL
     [UNDISCH_TAC `&0 < curve_ord l w (y:B)` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
      CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]) in
  let iagb_zeros_sum = prove
   (`!k l (h:A->B) x a sp.
          algebraically_closed_field k /\ field_extension (k,l) h /\
          x IN ring_carrier l /\ transcendental_over (k,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          a IN ring_carrier k /\ FINITE sp /\
          (!pl. pl IN sp ==> curve_place (k,l) h pl /\ x IN pl) /\
          (!pl. curve_place (k,l) h pl /\ x IN pl /\
                &0 < curve_ord l pl (ring_sub l x (h a))
                ==> pl IN sp)
          ==> isum sp (\pl. curve_ord l pl (ring_sub l x (h a))) =
              &(extension_degree
                 (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                 I)`,
    REPEAT GEN_TAC THEN INTRO_TAC "ac fe xl tr fin ak fs sp1 sp2" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`]
      CURVE_ZEROS_SUM_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:(B->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "s1") (SUBST1_TAC o SYM)))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl. curve_place (k,l) (h:A->B) pl
           ==> pl subring_of l /\ (h:A->B) a IN pl`
     (LABEL_TAC "pls") THENL
     [GEN_TAC THEN REWRITE_TAC[curve_place; valuation_subring] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ISUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `pl:B->bool` THEN
      USE_THEN "s1" (fun t -> REWRITE_TAC[t]) THEN STRIP_TAC THEN
      USE_THEN "sp2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "pls" (fun t -> STRIP_ASSUME_TAC
        (MATCH_MP t (ASSUME `curve_place (k,l) (h:A->B) pl`))) THEN
      SUBGOAL_THEN `ring_sub l x ((h:A->B) a) IN pl` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `ring_sub l x ((h:A->B) a)`] iagb_pos_mem) THEN
        ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_add l (ring_sub l x ((h:A->B) a)) (h a) IN pl`
        MP_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x`];
      X_GEN_TAC `pl:B->bool` THEN USE_THEN "s1" (fun t -> REWRITE_TAC[t]) THEN
      STRIP_TAC THEN
      USE_THEN "sp1" (fun t -> STRIP_ASSUME_TAC
        (MATCH_MP t (ASSUME `(pl:B->bool) IN sp`))) THEN
      USE_THEN "pls" (fun t -> STRIP_ASSUME_TAC
        (MATCH_MP t (ASSUME `curve_place (k,l) (h:A->B) pl`))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
                     `ring_sub l x ((h:A->B) a)`] CURVE_PLACE_ORD_NONNEG) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]) in
  let iagb_phi_sum = prove
   (`!k l (h:A->B) v (fb:C ring) s x y b ph rph sp tq.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          x IN ring_carrier l /\ transcendental_over (k,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I y /\
          finite_extension (subfield_generated fb (y INSERT IMAGE s v),fb) I /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (y INSERT IMAGE s v),fb) I /\
          b IN ring_carrier k /\
          (b IN v ==> ph = ring_sub l x (h b)) /\
          (~(b IN v)
           ==> ph = ring_sub l (ring_1 l) (ring_mul l (h(ring_inv k b)) x)) /\
          (b IN v ==> rph = ring_sub fb y (s b)) /\
          (~(b IN v) ==> rph = ring_1 fb) /\
          FINITE sp /\ FINITE tq /\
          (!pl. pl IN sp
                ==> curve_place (k,l) h pl /\
                    ?a. a IN v /\
                        ring_sub l x (h a) IN
                      {z | z IN pl /\ (z = ring_0 l \/ ~(ring_inv l z IN pl))})
                          /\
          (!pl. curve_place (k,l) h pl /\
                (?a. a IN v /\
                     ring_sub l x (h a) IN
                     {z | z IN pl /\ (z = ring_0 l \/ ~(ring_inv l z IN pl))})
                         /\
                &0 < curve_ord l pl ph
                ==> pl IN sp) /\
          (!wb. wb IN tq
                ==> curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
                    y IN wb) /\
          (!wb. curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
                y IN wb /\ &0 < curve_ord fb wb rph
                ==> wb IN tq)
          ==> isum sp (\pl. curve_ord l pl ph) =
              isum tq (\wb. curve_ord fb wb rph)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac vs fbf sh sk xl tr fin trb finb hdeg bk ph1 ph2 r1 r2 \
               fs ft sp1 sp2 tq1 tq2" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_CASES_TAC `(b:A) IN v` THENL
     [REMOVE_THEN "ph1" (fun t -> SUBST_ALL_TAC(MP t (ASSUME `(b:A) IN v`)))
         THEN
      REMOVE_THEN "r1" (fun t -> SUBST_ALL_TAC(MP t (ASSUME `(b:A) IN v`))) THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
        VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kbc")) THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
        VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      SUBGOAL_THEN `(s:A->C) b IN IMAGE s v` ASSUME_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                     `I:C->C`; `y:C`; `(s:A->C) b`; `tq:(C->bool)->bool`]
        iagb_zeros_sum) THEN
      USE_THEN "kbc" (fun t -> REWRITE_TAC[t; IMAGE_I; I_THM]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
        UNDISCH_TAC
         `transcendental_over (subfield_generated fb (IMAGE (s:A->C) v),fb)
            I (y:C)` THEN
        SIMP_TAC[transcendental_over];
        DISCH_THEN(fun t -> REWRITE_TAC[t])] THEN
      SUBGOAL_THEN `(h:A->B) b IN ring_carrier l` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `b:A`;
                     `sp:(B->bool)->bool`] iagb_zeros_sum) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `pl:B->bool` THEN
        STRIP_TAC THENL
         [USE_THEN "sp1" (fun t ->
            MP_TAC(MATCH_MP t (ASSUME `(pl:B->bool) IN sp`))) THEN
          STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                         `pl:B->bool`; `x:B`; `a:A`]
                             CURVE_PLACE_IN_OF_SUB_CONSTANT_NONUNIT) THEN
          ASM_REWRITE_TAC[];
          USE_THEN "sp2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `~(ring_sub l x ((h:A->B) b) = ring_0 l)`
           ASSUME_TAC THENL
           [DISCH_TAC THEN
            UNDISCH_TAC `&0 < curve_ord l pl (ring_sub l x ((h:A->B) b))` THEN
            ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL]; ALL_TAC] THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
                         `ring_sub l x ((h:A->B) b)`]
                             CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
          ASM_SIMP_TAC[RING_SUB]];
        DISCH_THEN(fun t -> REWRITE_TAC[t])] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ph2" (fun t -> SUBST_ALL_TAC(MP t (ASSUME `~((b:A) IN v)`)))
        THEN
    REMOVE_THEN "r2" (fun t -> SUBST_ALL_TAC(MP t (ASSUME `~((b:A) IN v)`)))
        THEN
    MATCH_MP_TAC(INT_ARITH `!a b:int. a = &0 /\ b = &0 ==> a = b`) THEN
    CONJ_TAC THEN MATCH_MP_TAC ISUM_EQ_0 THENL
     [X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN BETA_TAC THEN
      USE_THEN "sp1" (fun t ->
        MP_TAC(MATCH_MP t (ASSUME `(pl:B->bool) IN sp`))) THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `x:B`;
                     `b:A`; `pl:B->bool`; `a:A`] iagb_phi_out) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN BETA_TAC THEN
      USE_THEN "tq1" (fun t ->
        MP_TAC(MATCH_MP t (ASSUME `(wb:C->bool) IN tq`))) THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                     `I:C->C`; `wb:C->bool`] CURVE_ORD_1) THEN
      ASM_REWRITE_TAC[]]) in
  prove
   (`!k l (h:A->B) v (fb:C ring) s w r x f.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          curve_over (subfield_generated fb (IMAGE s v),fb) I /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          (!z. integral_element
                (subring_generated fb (r x INSERT IMAGE s v),fb) I z
               ==> ?y. y IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                       r y = z) /\
          f IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I f /\
          ~(r f = ring_0 fb)
          ==> ?sp tq.
                FINITE sp /\ FINITE tq /\
                (!pl. pl IN sp
                      ==> curve_place (k,l) h pl /\
                          ?a. a IN v /\
                              ring_sub l x (h a) IN
                              {y | y IN pl /\
                                   (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
                (!pl. curve_place (k,l) h pl /\
                      (?a. a IN v /\
                           ring_sub l x (h a) IN
                           {y | y IN pl /\
                                (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
                      ~(curve_ord l pl f = &0)
                      ==> pl IN sp) /\
                (!wb. wb IN tq
                      ==> curve_place
                           (subfield_generated fb (IMAGE s v),fb) I wb /\
                          r x IN wb) /\
                (!wb. curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
                      r x IN wb /\ ~(curve_ord fb wb (r f) = &0)
                      ==> wb IN tq) /\
                isum sp (\pl. curve_ord l pl f) =
                isum tq (\wb. curve_ord fb wb (r f))`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac co vs fbf sh sk cob rp xw trb finb hdeg hch fw fi rf0" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      SIMP_TAC[regular_prolongation; valuation_subring; subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `!e:B. e IN w ==> e IN ring_carrier l` (LABEL_TAC "wl") THENL
     [UNDISCH_TAC `(w:B->bool) SUBSET ring_carrier l` THEN SIMP_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `!e:B. e IN w ==> (r:B->C) e IN ring_carrier fb`
     (LABEL_TAC "rin") THENL
     [UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      REWRITE_TAC[regular_prolongation] THEN
      DISCH_THEN(SUBST1_TAC o SYM o el 3 o CONJUNCTS) THEN
      SIMP_TAC[FUN_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e:B. e IN w
            ==> ((r:B->C) e = ring_0 fb <=>
                 e = ring_0 l \/ ~(ring_inv l e IN w))`
     (LABEL_TAC "rz") THENL
     [UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      REWRITE_TAC[regular_prolongation] THEN
      DISCH_THEN(ACCEPT_TAC o el 4 o CONJUNCTS);
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l /\ (x:B) IN ring_carrier l`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "wl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C) f IN ring_carrier fb` ASSUME_TAC THENL
     [USE_THEN "rin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((f:B) = ring_0 l) /\ ring_inv l f IN w`
     STRIP_ASSUME_TAC THENL
     [USE_THEN "rz" (fun t -> MP_TAC(MATCH_MP t (ASSUME `(f:B) IN w`))) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) x` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
        REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
     ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_OF_EQ_DEGREE THEN EXISTS_TAC `fb:C ring`
         THEN
      EXISTS_TAC `(r:B->C) x INSERT IMAGE (s:A->C) v` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e:B. e IN ring_carrier
             (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))
            ==> integral_element
                 (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
                     k)),l) I e`
     (LABEL_TAC "intR") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `I:B->B`; `e:B`] INTEGRAL_ELEMENT_IMAGE) THEN
      REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                   `f:B`] iagb_b3fac) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `a:num->A`
     (X_CHOOSE_THEN `ph:num->B` (X_CHOOSE_THEN `ka:num->A`
     (X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `g:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fgc")
      (LABEL_TAC "phi"))))))))))) THEN
    SUBGOAL_THEN
     `(h:A->B) c IN ring_carrier l /\ h (ring_inv k c) IN ring_carrier l /\
      ring_mul l (h (ring_inv k c)) (h c) = ring_1 l`
     STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[RING_INV];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`ring_inv k (c:A)`; `c:A`]) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B) IN ring_carrier l` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `I:B->B`; `g:B`] INTEGRAL_ELEMENT_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_element
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I
       ((h:A->B) (ring_inv k c))`
     ASSUME_TAC THENL
     [USE_THEN "intR" MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT] THEN DISJ2_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l f
       (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)) =
      ring_product l (1..n) (ph:num->B)`
     (LABEL_TAC "fG") THENL
     [MP_TAC(ISPECL [`l:B ring`; `f:B`; `g:B`; `(h:A->B) (ring_inv k c)`;
                     `(h:A->B) c`; `ring_product l (1..n) (ph:num->B)`]
                         iagb_gg_id) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_PRODUCT]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_element
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I
       (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph))`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `f:B`; `g:B`; `(h:A->B) (ring_inv k c)`;
                     `(h:A->B) c`; `ring_product l (1..n) (ph:num->B)`]
                         iagb_gg_id) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `n:num`;
                   `ph:num->B`] REGULAR_PROLONGATION_RING_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "phi" (fun t -> ACCEPT_TAC(el 1 (CONJUNCTS(MATCH_MP t
        (ASSUME `1 <= (i:num) /\ i <= (n:num)`)))));
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rP"))] THEN
    SUBGOAL_THEN `~((r:B->C) (ring_product l (1..n) (ph:num->B)) = ring_0 fb)`
     ASSUME_TAC THENL
     [USE_THEN "rP" SUBST1_TAC THEN
      MP_TAC(ISPECL [`fb:C ring`; `1..n`; `\i. (r:B->C) ((ph:num->B) i)`]
        INTEGRAL_DOMAIN_PRODUCT_EQ_0) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FINITE_NUMSEG]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
      REWRITE_TAC[NOT_EXISTS_THM; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      USE_THEN "phi" (fun t -> MP_TAC(el 4 (CONJUNCTS(MATCH_MP t
        (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!wb. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb
           ==> curve_ord fb wb ((r:B->C) (ring_product l (1..n) (ph:num->B))) =
               isum (1..n) (\i. curve_ord fb wb (r ((ph:num->B) i)))`
     (LABEL_TAC "oFs") THENL
     [X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN USE_THEN "rP" SUBST1_TAC THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`;
                     `wb:C->bool`; `1..n`; `\i. (r:B->C) ((ph:num->B) i)`]
        CURVE_ORD_RING_PRODUCT) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "phi" (fun t -> let cs = CONJUNCTS(MATCH_MP t
        (ASSUME `1 <= (i:num) /\ i <= (n:num)`)) in
        CONJ_TAC THENL [USE_THEN "rin" MATCH_MP_TAC THEN ACCEPT_TAC(el 1 cs);
                        ACCEPT_TAC(el 4 cs)]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl. curve_place (k,l) (h:A->B) pl
           ==> curve_ord l pl (ring_product l (1..n) (ph:num->B)) =
               isum (1..n) (\i. curve_ord l pl ((ph:num->B) i))`
     (LABEL_TAC "oDs") THENL
     [X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `1..n`;
                     `ph:num->B`] CURVE_ORD_RING_PRODUCT) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "phi" (fun t -> let cs = CONJUNCTS(MATCH_MP t
        (ASSUME `1 <= (i:num) /\ i <= (n:num)`)) in
        CONJ_TAC THENL [USE_THEN "wl" MATCH_MP_TAC THEN ACCEPT_TAC(el 1 cs);
                        ACCEPT_TAC(el 3 cs)]);
      ALL_TAC] THEN
    REMOVE_THEN "rP" (K ALL_TAC) THEN
    SUBGOAL_THEN `~(ring_product l (1..n) (ph:num->B) = ring_0 l)` ASSUME_TAC
        THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((r:B->C) (ring_product l (1..n) (ph:num->B))
         = ring_0 fb)` THEN
      USE_THEN "rz" (fun t -> REWRITE_TAC[MATCH_MP t
        (ASSUME `ring_product l (1..n) (ph:num->B) IN w`)]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph) IN w`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`;
                     `ring_inv l (f:B)`; `ring_product l (1..n) (ph:num->B)`]
                         REGULAR_PROLONGATION_RING_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:B->C) (ring_product l (1..n) (ph:num->B)) =
      ring_mul fb (r f)
       (r (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)))`
     (LABEL_TAC "rPG") THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`;
                     `ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)`]
                         REGULAR_PROLONGATION_RING_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      USE_THEN "fG" (fun t -> REWRITE_TAC[t]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((r:B->C) (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)) =
         ring_0 fb)`
     ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((r:B->C) (ring_product l (1..n) (ph:num->B))
         = ring_0 fb)` THEN
      USE_THEN "rPG" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph) = ring_0 l)`
     ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `~((r:B->C) (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)) =
           ring_0 fb)` THEN
      USE_THEN "rz" (fun t -> REWRITE_TAC[MATCH_MP t
        (ASSUME `ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph) IN
            w`)]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph) IN ring_carrier l
         /\
      (r:B->C) (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)) IN
          ring_carrier fb`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "wl" MATCH_MP_TAC; USE_THEN "rin" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl. curve_place (k,l) (h:A->B) pl
           ==> curve_ord l pl (ring_product l (1..n) (ph:num->B)) =
               curve_ord l pl f +
               curve_ord l pl (ring_mul l (ring_inv l (f:B)) (ring_product l
                   (1..n) ph))`
     (LABEL_TAC "oD") THENL
     [X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `f:B`;
                     `ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)`]
                         CURVE_ORD_MUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!wb. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb
           ==> curve_ord fb wb ((r:B->C) (ring_product l (1..n) (ph:num->B))) =
               curve_ord fb wb (r f) +
               curve_ord fb wb (r (ring_mul l (ring_inv l (f:B)) (ring_product l
                   (1..n) ph)))`
     (LABEL_TAC "oF") THENL
     [X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`;
                     `wb:C->bool`; `(r:B->C) f`;
                     `(r:B->C) (ring_mul l (ring_inv l (f:B)) (ring_product l
                         (1..n) ph))`] CURVE_ORD_MUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "fG" (K ALL_TAC) THEN REMOVE_THEN "rPG" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `!pl e. curve_place (k,l) (h:A->B) pl /\
             (?a. a IN v /\ ring_sub l x (h a) IN
                  {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
             integral_element
              (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
                  I e
             ==> &0 <= curve_ord l pl e`
     (LABEL_TAC "nnD") THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `pl:B->bool`; `x:B`; `b:A`]
                         CURVE_PLACE_IN_OF_SUB_CONSTANT_NONUNIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l /\ &0 <= curve_ord l pl x`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET; CURVE_PLACE_ORD_NONNEG];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `x:B`;
        `e:B`] CURVE_ORD_NONNEG_INTEGRAL_ADJOIN) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!wb e. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb /\
             (r:B->C) x IN wb /\ e IN w /\
             integral_element
              (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
                  I e
             ==> &0 <= curve_ord fb wb (r e)`
     (LABEL_TAC "nnF") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C
          ring`; `I:C->C`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                     `wb:C->bool`; `e:B`]
                         REGULAR_PROLONGATION_RESIDUE_INTEGRAL_IN_PLACE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_CHOOSE_THEN `sp:(B->bool)->bool` (LABEL_TAC "spd")
     (BETA_RULE(ISPEC
       `\pl:B->bool. curve_place (k,l) (h:A->B) pl /\
                     (?a. a IN v /\ ring_sub l x (h a) IN
                          {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN
                              pl))}) /\
                     ~(curve_ord l pl (ring_product l (1..n) (ph:num->B)) = &0)`
       iagb_exset)) THEN
    X_CHOOSE_THEN `tq:(C->bool)->bool` (LABEL_TAC "tqd")
     (BETA_RULE(ISPEC
       `\wb:C->bool. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
           wb /\
                     (r:B->C) x IN wb /\
                     ~(curve_ord fb wb (r (ring_product l (1..n) (ph:num->B))) =
                         &0)`
       iagb_exset)) THEN
    SUBGOAL_THEN `FINITE (sp:(B->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{pl | curve_place (k,l) (h:A->B) pl /\
              ~(curve_ord l pl (ring_product l (1..n) (ph:num->B)) = &0)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL THEN EXISTS_TAC
           `x:B` THEN
        ASM_REWRITE_TAC[RING_PRODUCT];
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `pl:B->bool` THEN
        USE_THEN "spd" (fun t -> REWRITE_TAC[t]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (tq:(C->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{wb | curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb /\
              ~(curve_ord fb wb ((r:B->C) (ring_product l (1..n) (ph:num->B))) =
                  &0)}` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
          VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kbc")) THEN
        MATCH_MP_TAC CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL THEN EXISTS_TAC
            `(r:B->C) x` THEN
        USE_THEN "kbc" (fun t -> REWRITE_TAC[t; IMAGE_I; I_THM]) THEN
        ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
        USE_THEN "rin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `wb:C->bool` THEN
        USE_THEN "tqd" (fun t -> REWRITE_TAC[t]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl. pl IN sp
           ==> curve_place (k,l) (h:A->B) pl /\
               ?a. a IN v /\ ring_sub l x (h a) IN
                   {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}`
     (LABEL_TAC "sp1") THENL
     [GEN_TAC THEN USE_THEN "spd" (fun t -> REWRITE_TAC[t]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (K ALL_TAC))) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl. curve_place (k,l) (h:A->B) pl /\
           (?a. a IN v /\ ring_sub l x (h a) IN
                {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
           ~(curve_ord l pl (ring_product l (1..n) (ph:num->B)) = &0)
           ==> pl IN sp`
     (LABEL_TAC "sp2") THENL
     [GEN_TAC THEN USE_THEN "spd" (fun t -> REWRITE_TAC[t]); ALL_TAC] THEN
    SUBGOAL_THEN
     `!wb. wb IN tq
           ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb /\
               (r:B->C) x IN wb`
     (LABEL_TAC "tq1") THENL
     [GEN_TAC THEN USE_THEN "tqd" (fun t -> REWRITE_TAC[t]) THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!wb. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb /\
         (r:B->C) x IN wb /\
           ~(curve_ord fb wb (r (ring_product l (1..n) (ph:num->B))) = &0)
           ==> wb IN tq`
     (LABEL_TAC "tq2") THENL
     [GEN_TAC THEN USE_THEN "tqd" (fun t -> REWRITE_TAC[t]); ALL_TAC] THEN
    REMOVE_THEN "spd" (K ALL_TAC) THEN REMOVE_THEN "tqd" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `!pl. curve_place (k,l) (h:A->B) pl /\
           (?a. a IN v /\ ring_sub l x (h a) IN
                {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
           ~(curve_ord l pl
             (f:B) =
             &0)
           ==> pl IN sp`
     (LABEL_TAC "spf") THENL
     [X_GEN_TAC `pl:B->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)) THEN
      USE_THEN "sp2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "oD" (fun t -> REWRITE_TAC[MATCH_MP t
        (ASSUME `curve_place (k,l) (h:A->B) pl`)]) THEN
      SUBGOAL_THEN
       `&0 <= curve_ord l pl (f:B) /\
        &0 <= curve_ord l pl
          (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph))`
       MP_TAC THENL
       [CONJ_TAC THEN USE_THEN "nnD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `~(curve_ord l pl
          (f:B) =
          &0)` THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!wb. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb /\
         (r:B->C) x IN wb /\
           ~(curve_ord fb wb
             (r (f:B)) =
             &0)
           ==> wb IN tq`
     (LABEL_TAC "tqf") THENL
     [X_GEN_TAC `wb:C->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)) THEN
      USE_THEN "tq2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "oF" (fun t -> REWRITE_TAC[MATCH_MP t
        (ASSUME `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            (wb:C->bool)`)]) THEN
      SUBGOAL_THEN
       `&0 <= curve_ord fb wb ((r:B->C) f) /\
        &0 <= curve_ord fb wb
          ((r:B->C) (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)))`
       MP_TAC THENL
       [CONJ_TAC THEN USE_THEN "nnF" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `~(curve_ord fb wb
          ((r:B->C) (f:B)) =
          &0)` THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl. curve_place (k,l) (h:A->B) pl /\
           (?a. a IN v /\ ring_sub l x (h a) IN
                {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
           ~(curve_ord l pl
             (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)) =
             &0)
           ==> pl IN sp`
     (LABEL_TAC "spG") THENL
     [X_GEN_TAC `pl:B->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)) THEN
      USE_THEN "sp2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "oD" (fun t -> REWRITE_TAC[MATCH_MP t
        (ASSUME `curve_place (k,l) (h:A->B) pl`)]) THEN
      SUBGOAL_THEN
       `&0 <= curve_ord l pl (f:B) /\
        &0 <= curve_ord l pl
          (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph))`
       MP_TAC THENL
       [CONJ_TAC THEN USE_THEN "nnD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `~(curve_ord l pl
          (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)) =
          &0)` THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!wb. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I wb /\
         (r:B->C) x IN wb /\
           ~(curve_ord fb wb
             (r (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph))) =
             &0)
           ==> wb IN tq`
     (LABEL_TAC "tqG") THENL
     [X_GEN_TAC `wb:C->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)) THEN
      USE_THEN "tq2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "oF" (fun t -> REWRITE_TAC[MATCH_MP t
        (ASSUME `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            (wb:C->bool)`)]) THEN
      SUBGOAL_THEN
       `&0 <= curve_ord fb wb ((r:B->C) f) /\
        &0 <= curve_ord fb wb
          ((r:B->C) (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)))`
       MP_TAC THENL
       [CONJ_TAC THEN USE_THEN "nnF" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `~(curve_ord fb wb
          ((r:B->C) (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)))
              =
          &0)` THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i pl. i IN 1..n /\ curve_place (k,l) (h:A->B) pl /\
             (?a. a IN v /\ ring_sub l x (h a) IN
                  {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
             &0 < curve_ord l pl ((ph:num->B) i)
             ==> pl IN sp`
     (LABEL_TAC "spi") THENL
     [X_GEN_TAC `i:num` THEN X_GEN_TAC `pl:B->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      USE_THEN "sp2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "oDs" (fun t -> REWRITE_TAC[MATCH_MP t
        (ASSUME `curve_place (k,l) (h:A->B) pl`)]) THEN
      MATCH_MP_TAC(INT_ARITH `!z:int. &0 < z ==> ~(z = &0)`) THEN
      MATCH_MP_TAC iagb_isum_poslt THEN BETA_TAC THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "nnD" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "intR" MATCH_MP_TAC THEN
        USE_THEN "phi" (fun t -> ACCEPT_TAC(el 2 (CONJUNCTS(MATCH_MP t
          (REWRITE_RULE[IN_NUMSEG] (ASSUME `(j:num) IN 1..n`))))));
        EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i wb. i IN 1..n /\ curve_place (subfield_generated fb (IMAGE (s:A->C)
         v),fb) I wb /\
             (r:B->C) x IN wb /\
             &0 < curve_ord fb wb (r ((ph:num->B) i))
             ==> wb IN tq`
     (LABEL_TAC "tqi") THENL
     [X_GEN_TAC `i:num` THEN X_GEN_TAC `wb:C->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      USE_THEN "tq2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "oFs" (fun t -> REWRITE_TAC[MATCH_MP t
        (ASSUME `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            (wb:C->bool)`)]) THEN
      MATCH_MP_TAC(INT_ARITH `!z:int. &0 < z ==> ~(z = &0)`) THEN
      MATCH_MP_TAC iagb_isum_poslt THEN BETA_TAC THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "nnF" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "phi" (fun t -> let cs = CONJUNCTS(MATCH_MP t
          (REWRITE_RULE[IN_NUMSEG] (ASSUME `(j:num) IN 1..n`))) in
          CONJ_TAC THENL [ACCEPT_TAC(el 1 cs);
                          USE_THEN "intR" MATCH_MP_TAC THEN
                          ACCEPT_TAC(el 2 cs)]);
        EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i IN 1..n
          ==> isum sp (\pl. curve_ord l pl ((ph:num->B) i)) =
              isum tq (\wb. curve_ord fb wb ((r:B->C) (ph i)))`
     (LABEL_TAC "z5") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "phi" (fun t -> let cs = CONJUNCTS(MATCH_MP t
        (REWRITE_RULE[IN_NUMSEG] (ASSUME `(i:num) IN 1..n`))) in
        MAP_EVERY ASSUME_TAC [el 0 cs; el 8 cs; el 9 cs; el 10 cs; el 11 cs])
            THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `x:B`; `(r:B->C) x`;
                     `(a:num->A) i`; `(ph:num->B) i`;
                     `(r:B->C) ((ph:num->B) i)`;
                     `sp:(B->bool)->bool`; `tq:(C->bool)->bool`]
        iagb_phi_sum) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THENL
       [USE_THEN "spi" MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
        ASM_REWRITE_TAC[];
        USE_THEN "tqi" MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `isum sp (\pl. curve_ord l pl (ring_product l (1..n) (ph:num->B))) =
      isum sp (\pl. curve_ord l pl f) +
      isum sp (\pl. curve_ord l pl
       (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)))`
     (LABEL_TAC "s1") THENL
     [TRANS_TAC EQ_TRANS
       `isum sp (\pl. curve_ord l pl f + curve_ord l pl
         (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
        BETA_TAC THEN USE_THEN "oD" MATCH_MP_TAC THEN
        USE_THEN "sp1" (fun t -> REWRITE_TAC[MATCH_MP t
          (ASSUME `(pl:B->bool) IN sp`)]);
        MATCH_MP_TAC(BETA_RULE(ISPECL
         [`\pl:B->bool. curve_ord l pl f`;
          `\pl:B->bool. curve_ord l pl
           (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph))`;
          `sp:(B->bool)->bool`] ISUM_ADD)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `isum tq (\wb. curve_ord fb wb ((r:B->C) (ring_product l (1..n)
         (ph:num->B)))) =
      isum tq (\wb. curve_ord fb wb (r f)) +
      isum tq (\wb. curve_ord fb wb
       (r (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph))))`
     (LABEL_TAC "s2") THENL
     [TRANS_TAC EQ_TRANS
       `isum tq (\wb. curve_ord fb wb ((r:B->C) f) + curve_ord fb wb
         (r (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN
        BETA_TAC THEN USE_THEN "oF" MATCH_MP_TAC THEN
        USE_THEN "tq1" (fun t -> REWRITE_TAC[MATCH_MP t
          (ASSUME `(wb:C->bool) IN tq`)]);
        MATCH_MP_TAC(BETA_RULE(ISPECL
         [`\wb:C->bool. curve_ord fb wb ((r:B->C) f)`;
          `\wb:C->bool. curve_ord fb wb
           ((r:B->C) (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n)
               ph)))`;
          `tq:(C->bool)->bool`] ISUM_ADD)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `isum sp (\pl. curve_ord l pl (ring_product l (1..n) (ph:num->B))) =
      isum tq (\wb. curve_ord fb wb ((r:B->C) (ring_product l (1..n)
          (ph:num->B))))`
     (LABEL_TAC "s3") THENL
     [TRANS_TAC EQ_TRANS
       `isum sp (\pl. isum (1..n) (\i. curve_ord l pl ((ph:num->B) i)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
        BETA_TAC THEN USE_THEN "oDs" MATCH_MP_TAC THEN
        USE_THEN "sp1" (fun t -> REWRITE_TAC[MATCH_MP t
          (ASSUME `(pl:B->bool) IN sp`)]);
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `isum tq (\wb. isum (1..n)
                       (\i. curve_ord fb wb ((r:B->C) ((ph:num->B) i))))` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN
        BETA_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "oFs" MATCH_MP_TAC THEN
        USE_THEN "tq1" (fun t -> REWRITE_TAC[MATCH_MP t
          (ASSUME `(wb:C->bool) IN tq`)])] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`\(pl:B->bool) (i:num). curve_ord l pl ((ph:num->B) i)`;
        `sp:(B->bool)->bool`; `1..n`] ISUM_SWAP)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_NUMSEG]; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      MP_TAC(BETA_RULE(ISPECL
       [`\(wb:C->bool) (i:num). curve_ord fb wb ((r:B->C) ((ph:num->B) i))`;
        `tq:(C->bool)->bool`; `1..n`] ISUM_SWAP)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_NUMSEG]; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
      MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      BETA_TAC THEN USE_THEN "z5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `isum sp (\pl. curve_ord l pl f) =
      isum tq (\wb. curve_ord fb wb ((r:B->C) f))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC(INT_ARITH
       `!a b c d:int. a + b = c + d /\ c <= a /\ d <= b ==> a = c`) THEN
      EXISTS_TAC
       `isum sp (\pl. curve_ord l pl
         (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph)))` THEN
      EXISTS_TAC
       `isum tq (\wb. curve_ord fb wb
         ((r:B->C)
          (ring_mul l (ring_inv l (f:B)) (ring_product l (1..n) ph))))` THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "s1" (SUBST1_TAC o SYM) THEN
        USE_THEN "s2" (SUBST1_TAC o SYM) THEN USE_THEN "s3" ACCEPT_TAC;
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                       `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                       `f:B`; `sp:(B->bool)->bool`; `tq:(C->bool)->bool`]
          iagb_b3le) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                       `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                       `ring_mul l (ring_inv l (f:B)) (ring_product l (1..n)
                           ph)`;
                       `sp:(B->bool)->bool`; `tq:(C->bool)->bool`]
          iagb_b3le) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `sp:(B->bool)->bool` THEN EXISTS_TAC `tq:(C->bool)->bool` THEN
    ASM_REWRITE_TAC[]);;

let REGULAR_PROLONGATION_SUM_ORD_EQ_ORD_RESIDUE =
  (* Local copy of CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL (top-level name
     kept by FLT/curvebcreduction.ml). *)
  let CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL =
    let iagb_supp_fin = prove
     (`!k l (h:A->B) x y.
            field_extension (k,l) h /\ transcendental_over (k,l) h x /\
            finite_extension
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
            y IN ring_carrier l /\ ~(y = ring_0 l)
            ==> FINITE {pl | curve_place (k,l) h pl /\
                             ~(curve_ord l pl y = &0)}`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{pl | curve_place (k,l) (h:A->B) pl /\ ~((y:B) IN pl)} UNION
        {pl | curve_place (k,l) (h:A->B) pl /\ ~(ring_inv l (y:B) IN pl)}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
        MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
        EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[RING_INV];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
        X_GEN_TAC `pl:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `y:B`]
          CURVE_PLACE_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
          `ring_inv l (y:B)`] CURVE_PLACE_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `y:B`]
          CURVE_ORD_INV) THEN
        UNDISCH_TAC `~(curve_ord l pl (y:B) = &0)` THEN
        ASM_CASES_TAC `(y:B) IN pl` THEN
        ASM_CASES_TAC `ring_inv l (y:B) IN pl` THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]) in
    prove
     (`!k l (h:A->B) x0 y.
            field_extension (k,l) h /\ transcendental_over (k,l) h x0 /\
            finite_extension
             (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I /\
            y IN ring_carrier l
            ==> FINITE {w | curve_place (k,l) h w /\ ~(curve_ord l w y = &0)}`,
      REPEAT GEN_TAC THEN ASM_CASES_TAC `y:B = ring_0 l` THENL
       [ASM_REWRITE_TAC[CURVE_ORD_0; EMPTY_GSPEC; FINITE_EMPTY];
        STRIP_TAC THEN MATCH_MP_TAC iagb_supp_fin THEN
        EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[]]) in
  let iagb_setinst = prove
   (`!(P:A->bool) (Q:(A->bool)->bool).
          (!tp. (!x. x IN tp <=> P x) ==> Q tp) ==> Q {x | P x}`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM]) in
  let iagb_exset = prove
   (`!P:A->bool. ?t. !pl. pl IN t <=> P pl`,
    GEN_TAC THEN EXISTS_TAC `{pl:A | P pl}` THEN REWRITE_TAC[IN_ELIM_THM]) in
  let iagb_b3le2 = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x g sp tq.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          curve_over (subfield_generated fb (IMAGE s v),fb) I /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          (!z. integral_element
                (subring_generated fb (r x INSERT IMAGE s v),fb) I z
               ==> ?y. y IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                       r y = z) /\
          g IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I g /\
          ~(r g = ring_0 fb) /\ FINITE sp /\ FINITE tq /\
          (!pl. pl IN sp
                ==> curve_place (k,l) h pl /\
                    ?a. a IN v /\
                        ring_sub l x (h a) IN
                        {y | y IN pl /\
                             (y = ring_0 l \/ ~(ring_inv l y IN pl))}) /\
          (!pl wb. wb IN tq /\ curve_place (k,l) h pl /\
                   (?a. a IN v /\
                        ring_sub l x (h a) IN
                        {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN
                            pl))})
                            /\
                   ~(curve_ord l pl g = &0) /\
                   (!e a. e IN w /\
                          integral_element
                           (subring_generated l
                             (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                          a IN v /\
                          ring_sub l e (h a) IN
                          {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN
                              pl))}
                          ==> ring_sub fb (r e) (s a) IN
                              {y | y IN wb /\
                                   (y = ring_0 fb \/ ~(ring_inv fb y IN wb))})
                   ==> pl IN sp) /\
          (!wb. wb IN tq
                ==> curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
                    r x IN wb)
          ==> isum tq (\wb. curve_ord fb wb (r g)) <=
              isum sp (\pl. curve_ord l pl g)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac co vs fbf sh sk cob rp xw trb finb hdeg hch gw gi rg0 \
               fs ft sp1 sp2 tq1" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      SIMP_TAC[regular_prolongation; valuation_subring; subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B) IN ring_carrier l /\ (x:B) IN ring_carrier l`
     STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(w:B->bool) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(fun t -> CONJ_TAC THEN MATCH_MP_TAC t) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((g:B) = ring_0 l)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((r:B->C) g = ring_0 fb)` THEN
      UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`
          THEN
      REWRITE_TAC[regular_prolongation] THEN
      DISCH_THEN(MP_TAC o SPEC `g:B` o el 4 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) x` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
        REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
     ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_OF_EQ_DEGREE THEN EXISTS_TAC `fb:C ring`
         THEN
      EXISTS_TAC `(r:B->C) x INSERT IMAGE (s:A->C) v` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `g:B`]
      CURVE_ORD_FRAG_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `dg:(B->bool)frag` (LABEL_TAC "dg")) THEN
    SUBGOAL_THEN `!pl. pl IN sp ==> &0 <= curve_ord l pl (g:B)`
     (LABEL_TAC "nn") THENL
     [X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
      USE_THEN "sp1" (fun t ->
        STRIP_ASSUME_TAC(MATCH_MP t (ASSUME `(pl:B->bool) IN sp`))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `pl:B->bool`; `x:B`; `a:A`]
                         CURVE_PLACE_IN_OF_SUB_CONSTANT_NONUNIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l /\ &0 <= curve_ord l pl x`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET; CURVE_PLACE_ORD_NONNEG];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `x:B`;
        `g:B`] CURVE_ORD_NONNEG_INTEGRAL_ADJOIN) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC ISUM_LE_GROUPED THEN
    EXISTS_TAC
     `\(pl:B->bool) (wb:C->bool).
        !e a. e IN w /\
              integral_element
               (subring_generated l
                 (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I e /\
              a IN v /\
              ring_sub l e (h a) IN
              {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
              ==> ring_sub fb ((r:B->C) e) (s a) IN
                  {y | y IN wb /\ (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}`
                      THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`p:B->bool`; `q1:C->bool`; `q2:C->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rq1")
       (LABEL_TAC "rq2"))))) THEN
      USE_THEN "sp1" (fun t ->
        MP_TAC(MATCH_MP t (ASSUME `(p:B->bool) IN sp`))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      USE_THEN "tq1" (fun t ->
        STRIP_ASSUME_TAC(MATCH_MP t (ASSUME `(q1:C->bool) IN tq`))) THEN
      USE_THEN "tq1" (fun t ->
        STRIP_ASSUME_TAC(MATCH_MP t (ASSUME `(q2:C->bool) IN tq`))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                     `p:B->bool`] REGULAR_PROLONGATION_RESIDUE_PLACE_UNIQUE)
                         THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM])
          THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "nn" MATCH_ACCEPT_TAC;
      X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN
      USE_THEN "tq1" (fun t ->
        STRIP_ASSUME_TAC(MATCH_MP t (ASSUME `(wb:C->bool) IN tq`))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                     `g:B`; `wb:C->bool`; `dg:(B->bool)frag`]
                         REGULAR_PROLONGATION_ORD_RESIDUE_LE_SUM_ORD) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP iagb_setinst) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] INT_LE_TRANS)) THEN
      MATCH_MP_TAC ISUM_LE_SUBSET_AGREE THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `pl:B->bool` THEN
        ONCE_REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
        USE_THEN "dg" (fun t -> REWRITE_TAC[MATCH_MP t
          (ASSUME `curve_place (k,l) (h:A->B) pl`)]) THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "sp2" MATCH_MP_TAC THEN EXISTS_TAC `wb:C->bool` THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `pl:B->bool` THEN ONCE_REWRITE_TAC[IN_ELIM_THM] THEN
        STRIP_TAC THEN USE_THEN "dg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `pl:B->bool` THEN REWRITE_TAC[IN_DIFF] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN ONCE_REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN USE_THEN "nn" MATCH_ACCEPT_TAC]]) in
  let iagb_b4ar = prove
   (`!a1 a2 b c g t u:int.
          g <= a2 /\ c <= b /\ a1 + b = t /\ t = u /\ u = c + g /\ a1 = a2
          ==> a2 = g`,
    INT_ARITH_TAC) in
  let iagb_b4i = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x f wb d tp.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          curve_over (subfield_generated fb (IMAGE s v),fb) I /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          (!z. integral_element
                (subring_generated fb (r x INSERT IMAGE s v),fb) I z
               ==> ?y. y IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                       r y = z) /\
          f IN w /\
          integral_element
           (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I f /\
          ~(r f = ring_0 fb) /\
          curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
          r x IN wb /\
          (!pl. curve_place (k,l) h pl ==> dest_frag d pl = curve_ord l pl f) /\
          (!pl. pl IN tp <=>
                curve_place (k,l) h pl /\ ~(dest_frag d pl = &0) /\
                (?a. a IN v /\
                     ring_sub l x (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                         /\
                (!e a. e IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                       a IN v /\
                       ring_sub l e (h a) IN
                       {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                       ==> ring_sub fb (r e) (s a) IN
                           {y | y IN wb /\
                                (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}))
          ==> isum tp (dest_frag d) = curve_ord fb wb (r f)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC
    "fe ac co vs fbf sh sk cob rp xw trb finb hdeg hch fw fi rf0 wbp rxw dD tpD"
    THEN
    MP_TAC(SPEC_ALL REGULAR_PROLONGATION_ORD_RESIDUE_LE_SUM_ORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "le1")] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `f:B`]
            REGULAR_PROLONGATION_SUM_ORD_EQ_SUM_ORD_RESIDUE_INTEGRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sp0:(B->bool)->bool`
     (X_CHOOSE_THEN `tq0:(C->bool)->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "fsp") (CONJUNCTS_THEN2 (LABEL_TAC "ftq")
       (CONJUNCTS_THEN2 (LABEL_TAC "sp1") (CONJUNCTS_THEN2 (LABEL_TAC "sp2")
        (CONJUNCTS_THEN2 (LABEL_TAC "tq1") (CONJUNCTS_THEN2 (LABEL_TAC "tq2")
         (LABEL_TAC "eq0"))))))))) THEN
    X_CHOOSE_THEN `spR:(B->bool)->bool` (LABEL_TAC "spRd")
     (BETA_RULE(ISPEC `\pl:B->bool. pl IN sp0 /\ (!e a. e IN w /\
         integral_element (subring_generated l (x INSERT IMAGE (h:A->B)
             (ring_carrier k)),l) I e /\ a IN v /\ ring_sub l e (h a) IN {y | y
                 IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))} ==> ring_sub
                     (fb:C ring) ((r:B->C) e) (s a) IN {y | y IN wb /\ (y =
                         ring_0 fb \/ ~(ring_inv fb y IN wb))})` iagb_exset))
                             THEN
    X_CHOOSE_THEN `spN:(B->bool)->bool` (LABEL_TAC "spNd")
     (BETA_RULE(ISPEC `\pl:B->bool. pl IN sp0 /\ ~(!e a. e IN w /\
         integral_element (subring_generated l (x INSERT IMAGE (h:A->B)
             (ring_carrier k)),l) I e /\ a IN v /\ ring_sub l e (h a) IN {y | y
                 IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))} ==> ring_sub
                     (fb:C ring) ((r:B->C) e) (s a) IN {y | y IN wb /\ (y =
                         ring_0 fb \/ ~(ring_inv fb y IN wb))})` iagb_exset))
                             THEN
    SUBGOAL_THEN
     `!pl:B->bool. pl IN tp <=>
                   pl IN spR /\ ~(curve_ord (l:B ring) pl (f:B) = &0)`
     (LABEL_TAC "tpE") THENL
     [X_GEN_TAC `pl:B->bool` THEN USE_THEN "tpD" (fun th -> REWRITE_TAC[th])
         THEN
      USE_THEN "spRd" (fun th -> REWRITE_TAC[th]) THEN
      ASM_CASES_TAC `curve_place (k,l) (h:A->B) pl` THENL
       [USE_THEN "dD" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `curve_place
           (k,l) (h:A->B) pl`)]) THEN
        USE_THEN "sp1" (MP_TAC o SPEC `pl:B->bool`) THEN
        USE_THEN "sp2" (MP_TAC o SPEC `pl:B->bool`) THEN
        REWRITE_TAC[ASSUME `curve_place (k,l) (h:A->B) pl`] THEN CONV_TAC TAUT;
        USE_THEN "sp1" (MP_TAC o SPEC `pl:B->bool`) THEN
        REWRITE_TAC[ASSUME `~(curve_place (k,l) (h:A->B) pl)`] THEN CONV_TAC
            TAUT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `isum (spR:(B->bool)->bool) (\pl. curve_ord (l:B ring) pl (f:B)) =
      isum (tp:(B->bool)->bool) (dest_frag (d:(B->bool)frag))`
     (LABEL_TAC "eqA") THENL
     [TRANS_TAC EQ_TRANS
       `isum (tp:(B->bool)->bool) (\pl. curve_ord (l:B ring) pl (f:B))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_SUPERSET THEN
        USE_THEN "tpE" (fun th -> REWRITE_TAC[SUBSET; th]) THEN MESON_TAC[];
        MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `pl:B->bool` THEN
        USE_THEN "tpD" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
        BETA_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "dD" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (spN:(B->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `sp0:(B->bool)->bool` THEN
      USE_THEN "fsp" (fun th -> REWRITE_TAC[th; SUBSET]) THEN
      USE_THEN "spNd" (fun th -> REWRITE_TAC[th]) THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE ((tq0:(C->bool)->bool) DELETE wb)` ASSUME_TAC THENL
     [USE_THEN "ftq" (fun th -> REWRITE_TAC[th; FINITE_DELETE]); ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl:B->bool. pl IN spN ==> curve_place (k,l) (h:A->B) pl /\ (?a. a IN v /\
         ring_sub l x (h a) IN {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y
             IN
             pl))})`
     ASSUME_TAC THENL
     [X_GEN_TAC `pl:B->bool` THEN USE_THEN "spNd" (fun th -> REWRITE_TAC[th])
         THEN
      STRIP_TAC THEN USE_THEN "sp1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl wc. wc IN (tq0:(C->bool)->bool) DELETE wb /\ curve_place (k,l)
         (h:A->B)
         pl /\ (?a. a IN v /\ ring_sub l x (h a) IN {y | y IN pl /\ (y = ring_0
             l
             \/ ~(ring_inv l y IN pl))}) /\
              ~(curve_ord l pl (f:B) = &0) /\ (!e a. e IN w /\ integral_element
                  (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
                      k)),l) I e /\ a IN v /\ ring_sub l e (h a) IN {y | y IN pl
                          /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))} ==>
                              ring_sub (fb:C ring) ((r:B->C) e) (s a) IN {y | y
                                  IN wc /\ (y = ring_0 fb \/ ~(ring_inv fb y IN
                                      wc))}) ==> pl IN spN`
     ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`pl:B->bool`; `wc:C->bool`] THEN
      USE_THEN "spNd" (fun th -> REWRITE_TAC[th; IN_DELETE; GSYM CONJ_ASSOC])
          THEN
      INTRO_TAC "wc0 wcn cpl dom ordn rwc" THEN
      USE_THEN "tq1" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(wc:C->bool) IN tq0`))) THEN
      CONJ_TAC THENL
       [USE_THEN "sp2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN UNDISCH_TAC `~((wc:C->bool) = wb)` THEN REWRITE_TAC[]
            THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
            ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`]
                REGULAR_PROLONGATION_RESIDUE_PLACE_UNIQUE)
                THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM])
            THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!wc. wc IN (tq0:(C->bool)->bool) DELETE wb
           ==> curve_place (subfield_generated (fb:C ring) (IMAGE (s:A->C)
               v),fb)
                I wc /\ (r:B->C) x IN wc`
     ASSUME_TAC THENL
     [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
      USE_THEN "tq1" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(wc:C->bool) IN tq0`))) THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `f:B`;
                   `spN:(B->bool)->bool`; `(tq0:(C->bool)->bool) DELETE wb`]
           iagb_b3le2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "le2")] THEN
    SUBGOAL_THEN
     `isum (spR:(B->bool)->bool) (\pl. curve_ord (l:B ring) pl (f:B)) +
      isum (spN:(B->bool)->bool) (\pl. curve_ord l pl f) =
      isum (sp0:(B->bool)->bool) (\pl. curve_ord l pl f)`
     (LABEL_TAC "spl1") THENL
     [MATCH_MP_TAC ISUM_UNION_EQ THEN USE_THEN "fsp" (fun th -> REWRITE_TAC[th])
         THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_UNION; NOT_IN_EMPTY] THEN
      USE_THEN "spRd" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "spNd" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THEN GEN_TAC THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `isum (tq0:(C->bool)->bool) (\wb. curve_ord (fb:C ring) wb ((r:B->C) f)) =
      isum (tq0 DELETE wb) (\wb. curve_ord fb wb (r f)) + curve_ord fb wb (r f)`
     (LABEL_TAC "spl2") THENL
     [MP_TAC(ISPECL [`\wb. curve_ord (fb:C ring) wb ((r:B->C) f)`;
                     `tq0:(C->bool)->bool`; `wb:C->bool`] ISUM_DELETE_CASES)
                         THEN
      USE_THEN "ftq" (fun th -> REWRITE_TAC[th]) THEN
      COND_CASES_TAC THENL
       [BETA_TAC THEN INT_ARITH_TAC;
        USE_THEN "tq2" (MP_TAC o SPEC `wb:C->bool`) THEN
        USE_THEN "wbp" (fun t1 -> USE_THEN "rxw" (fun t2 ->
          REWRITE_TAC[t1; t2])) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC iagb_b4ar THEN
    MAP_EVERY EXISTS_TAC
     [`isum (spR:(B->bool)->bool) (\pl. curve_ord (l:B ring) pl (f:B))`;
      `isum (spN:(B->bool)->bool) (\pl. curve_ord (l:B ring) pl (f:B))`;
      `isum ((tq0:(C->bool)->bool) DELETE wb)
        (\wb. curve_ord (fb:C ring) wb ((r:B->C) f))`;
      `isum (sp0:(B->bool)->bool) (\pl. curve_ord (l:B ring) pl (f:B))`;
      `isum (tq0:(C->bool)->bool) (\wb. curve_ord (fb:C ring) wb ((r:B->C) f))`]
    THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]) in
  let iagb_b4sum = prove
   (`!(Q:D->bool) (a:D->int) b c tp tpg tpp.
          FINITE tpg /\ FINITE tpp /\
          (!pl. pl IN tp <=> Q pl /\ ~(a pl = &0)) /\
          (!pl. pl IN tpg <=> Q pl /\ ~(b pl = &0)) /\
          (!pl. pl IN tpp <=> Q pl /\ ~(c pl = &0)) /\
          (!pl. Q pl ==> b pl = c pl + a pl)
          ==> isum tpg b = isum tpp c + isum tp a`,
    REPEAT GEN_TAC THEN INTRO_TAC "fg fp tpd tgd tqd add" THEN
    SUBGOAL_THEN `!pl:D. pl IN tpg UNION tpp ==> Q pl` (LABEL_TAC "uq") THENL
     [ASM_REWRITE_TAC[IN_UNION] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(tp:D->bool) SUBSET tpg UNION tpp` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNION] THEN X_GEN_TAC `pl:D` THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "add" (fun t ->
        MP_TAC(MATCH_MP t (ASSUME `(Q:D->bool) pl`))) THEN
      UNDISCH_TAC `~((a:D->int) pl = &0)` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE((tpg:D->bool) UNION tpp)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FINITE_UNION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `isum (tpg UNION tpp) (b:D->int) = isum tpg b /\
      isum (tpg UNION tpp) (c:D->int) = isum tpp c /\
      isum (tpg UNION tpp) (a:D->int) = isum tp a`
     STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC ISUM_SUPERSET THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[SUBSET_UNION];
        X_GEN_TAC `pl:D` THEN REWRITE_TAC[IN_UNION] THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC TAUT;
        ASM_REWRITE_TAC[SUBSET_UNION];
        X_GEN_TAC `pl:D` THEN REWRITE_TAC[IN_UNION] THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC TAUT;
        ASM_REWRITE_TAC[];
        X_GEN_TAC `pl:D` THEN REWRITE_TAC[IN_UNION] THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC TAUT];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `isum (tpg UNION tpp) (b:D->int)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `isum (tpg UNION tpp) (\pl. (c:D->int) pl + a pl)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `pl:D` THEN DISCH_TAC THEN
      BETA_TAC THEN USE_THEN "add" MATCH_MP_TAC THEN
      USE_THEN "uq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:D->int`; `a:D->int`; `tpg UNION tpp:D->bool`]
        ISUM_ADD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]) in
  let iagb_c0fac = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x c0.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          c0 IN ring_carrier
           (subring_generated l (x INSERT IMAGE h (ring_carrier k))) /\
          ~(c0 = ring_0 l)
          ==> ?(n:num) (a:num->A) (ph:num->B) (ka:num->A) c.
                c IN ring_carrier k /\ ~(c = ring_0 k) /\
                c0 = ring_mul l (h c) (ring_product l (1..n) ph) /\
                !i. 1 <= i /\ i <= n
                    ==> a i IN ring_carrier k /\
                    (ph i) IN w /\
                    (ph i) IN ring_carrier
                     (subring_generated l (x INSERT IMAGE h (ring_carrier k)))
                         /\
                    ~((ph i) = ring_0 l) /\ ~(r (ph i) = ring_0 fb) /\
                    (ka i) IN ring_carrier k /\ ~((ka i) = ring_0 k) /\
                    ring_sub l x (h (a i)) = ring_mul l (h (ka i)) (ph i) /\
                    ((a i) IN v ==> (ph i) = ring_sub l x (h (a i))) /\
                    (~((a i) IN v)
                     ==> (ph i) = ring_sub l (ring_1 l)
                               (ring_mul l (h(ring_inv k (a i))) x)) /\
                    ((a i) IN v ==> r (ph i) = ring_sub fb (r x) (s (a i))) /\
                    (~((a i) IN v) ==> r (ph i) = ring_1 fb)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe ac vs fbf sh sk rp xw trb c0r c0z" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      SIMP_TAC[regular_prolongation; valuation_subring; subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `(w:B->bool) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `x INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier
        l`
     ASSUME_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `c0:B`]
      SUBRING_GENERATED_ALGCLOSED_SPLITS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `n:num`
     (X_CHOOSE_THEN `a:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ak")
     (LABEL_TAC "c0e"))))))) THEN
    SUBGOAL_THEN
     (let c = snd(dest_imp(snd(strip_forall(concl
         REGULAR_PROLONGATION_LINEAR_FACTOR_NORMAL)))) in
      mk_forall(`i:num`, mk_imp(`1 <= (i:num) /\ i <= (n:num)`,
                vsubst [`(a:num->A) i`,`b:A`] c)))
     MP_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC
         REGULAR_PROLONGATION_LINEAR_FACTOR_NORMAL THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "ak" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ph:num->B` (X_CHOOSE_THEN `ka:num->A`
      (LABEL_TAC "phk")) o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    SUBGOAL_THEN `~(ring_product k (1..n) (ka:num->A) = ring_0 k)`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   FINITE_NUMSEG; IN_NUMSEG; NOT_EXISTS_THM] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      USE_THEN "phk" (fun t -> MP_TAC(el 5 (CONJUNCTS(MATCH_MP t
        (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `a:num->A`; `ph:num->B`; `ka:num->A`;
      `ring_mul k (u:A) (ring_product k (1..n) ka)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[RING_PRODUCT];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_PRODUCT];
      USE_THEN "c0e" (fun t -> REWRITE_TAC[t]) THEN
      SUBGOAL_THEN
       `ring_product l (1..n) (\i. ring_sub l x ((h:A->B) ((a:num->A) i))) =
        ring_product l (1..n)
         (\i. ring_mul l (h ((ka:num->A) i)) ((ph:num->B) i))`
       SUBST1_TAC THENL
       [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
        USE_THEN "phk" (fun t -> REWRITE_TAC[el 6 (CONJUNCTS(MATCH_MP t
          (ASSUME `1 <= (i:num) /\ i <= (n:num)`)))]);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_product l (1..n)
         (\i. ring_mul l ((h:A->B) ((ka:num->A) i)) ((ph:num->B) i)) =
        ring_mul l (ring_product l (1..n) (\i. h (ka i)))
                   (ring_product l (1..n) ph)`
       SUBST1_TAC THENL
       [MP_TAC(BETA_RULE(ISPECL [`l:B ring`; `\i. (h:A->B) ((ka:num->A) i)`;
                                 `ph:num->B`; `1..n`] RING_PRODUCT_MUL)) THEN
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "phk" (fun t -> STRIP_ASSUME_TAC(MATCH_MP t
          (ASSUME `1 <= (i:num) /\ i <= (n:num)`))) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
          UNDISCH_TAC `(w:B->bool) SUBSET ring_carrier l` THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(h:A->B) (ring_mul k u (ring_product k (1..n) ka)) =
        ring_mul l (h u) (ring_product l (1..n) (\i. h ((ka:num->A) i)))`
       SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun t -> REWRITE_TAC[MATCH_MP t
          (CONJ (ASSUME `(u:A) IN ring_carrier k`)
                (ISPECL [`k:A ring`; `1..n`; `ka:num->A`] RING_PRODUCT))]) THEN
        AP_TERM_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ka:num->A`; `1..n`]
          (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
            RING_HOMOMORPHISM_PRODUCT)) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; o_DEF] THEN
        DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "phk" (fun t -> REWRITE_TAC[el 4 (CONJUNCTS(MATCH_MP t
          (ASSUME `1 <= (i:num) /\ i <= (n:num)`)))]);
        ALL_TAC] THEN
      MATCH_MP_TAC RING_MUL_ASSOC THEN REWRITE_TAC[RING_PRODUCT] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "ak" MATCH_MP_TAC; USE_THEN "phk" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[]]) in
  let iagb_den = prove
   (`!(l:B ring) xs f.
          field l /\ finite_extension (subfield_generated l xs,l) I /\
          f IN ring_carrier l
          ==> ?c0. c0 IN ring_carrier (subring_generated l xs) /\
                   ~(c0 = ring_0 l) /\
                   integral_element (subring_generated l xs,l) I
                    (ring_mul l c0 f)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `integral_element (subfield_generated l xs,l) (I:B->B) f`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated l (xs:B->bool)`; `l:B ring`;
                     `I:B->B`; `f:B`] INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC) THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
      REWRITE_TAC[algebraic_extension] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (xs:B->bool)`;
                   `subfield_generated l (xs:B->bool)`; `l:B ring`;
                   `I:B->B`; `I:B->B`; `f:B`] INTEGRAL_ELEMENT_DENOMINATOR) THEN
    ASM_SIMP_TAC[FIELD_OF_FRACTIONS_SUBFIELD_GENERATED] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `xs:B->bool`]
        FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[field_extension] THEN
      MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    REWRITE_TAC[I_O_ID; I_THM] THEN
    SUBGOAL_THEN `ring_0 (subring_generated l (xs:B->bool)) = ring_0 l`
     SUBST1_TAC THENL [REWRITE_TAC[SUBRING_GENERATED]; MESON_TAC[]]) in
  let iagb_hinv = prove
   (`!k l (h:A->B) c y.
          field_extension (k,l) h /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
          y IN ring_carrier l
          ==> ring_mul l (h (ring_inv k c)) (ring_mul l (h c) y) = y`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `ring_inv k (c:A) IN ring_carrier k /\
                  ring_mul k (ring_inv k c) c = ring_1 k` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) (ring_inv k c) IN ring_carrier l /\ h c IN ring_carrier l`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_inv k (c:A)`; `c:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_MUL_LID]) in
  prove
   (`!k l (h:A->B) v (fb:C ring) s w r x f wb d tp.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
          ring_homomorphism(subring_generated k v,fb) s /\
          (!a. a IN v
               ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
                   /\
          curve_over (subfield_generated fb (IMAGE s v),fb) I /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\
          x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
          finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
              /\
          (!z. integral_element
                (subring_generated fb (r x INSERT IMAGE s v),fb) I z
               ==> ?y. y IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                       r y = z) /\
          f IN w /\ ~(r f = ring_0 fb) /\
          curve_place (subfield_generated fb (IMAGE s v),fb) I wb /\
          r x IN wb /\
          (!pl. curve_place (k,l) h pl ==> dest_frag d pl = curve_ord l pl f) /\
          (!pl. pl IN tp <=>
                curve_place (k,l) h pl /\ ~(dest_frag d pl = &0) /\
                (?a. a IN v /\
                     ring_sub l x (h a) IN
                     {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                         /\
                (!e a. e IN w /\
                       integral_element
                        (subring_generated l
                          (x INSERT IMAGE h (ring_carrier k)),l) I e /\
                       a IN v /\
                       ring_sub l e (h a) IN
                       {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
                       ==> ring_sub fb (r e) (s a) IN
                           {y | y IN wb /\
                                (y = ring_0 fb \/ ~(ring_inv fb y IN wb))}))
          ==> isum tp (dest_frag d) = curve_ord fb wb (r f)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC
       "fe ac co vs fbf sh sk cob rp xw trb finb hdeg hch fw rf0 wbp rxw dd tpd"
            THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      SIMP_TAC[regular_prolongation; valuation_subring; subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `!e:B. e IN w ==> e IN ring_carrier l` (LABEL_TAC "wl") THENL
     [UNDISCH_TAC `(w:B->bool) SUBSET ring_carrier l` THEN SIMP_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `!e:B. e IN w ==> (r:B->C) e IN ring_carrier fb`
     (LABEL_TAC "rin") THENL
     [UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      REWRITE_TAC[regular_prolongation] THEN
      DISCH_THEN(SUBST1_TAC o SYM o el 3 o CONJUNCTS) THEN
      SIMP_TAC[FUN_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e:B. e IN w
            ==> ((r:B->C) e = ring_0 fb <=>
                 e = ring_0 l \/ ~(ring_inv l e IN w))`
     (LABEL_TAC "rz") THENL
     [UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      REWRITE_TAC[regular_prolongation] THEN
      DISCH_THEN(ACCEPT_TAC o el 4 o CONJUNCTS);
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l /\ (x:B) IN ring_carrier l`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "wl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C) f IN ring_carrier fb` ASSUME_TAC THENL
     [USE_THEN "rin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((f:B) = ring_0 l) /\ ring_inv l f IN w`
     STRIP_ASSUME_TAC THENL
     [USE_THEN "rz" (fun t -> MP_TAC(MATCH_MP t (ASSUME `(f:B) IN w`))) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) x` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`]
        REGULAR_PROLONGATION_TRANSCENDENTAL_OF_RESIDUE) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
     ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_OF_EQ_DEGREE THEN EXISTS_TAC `fb:C ring`
         THEN
      EXISTS_TAC `(r:B->C) x INSERT IMAGE (s:A->C) v` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e:B. e IN ring_carrier
             (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))
            ==> integral_element
                 (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
                     k)),l) I e`
     (LABEL_TAC "intR") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `I:B->B`; `e:B`] INTEGRAL_ELEMENT_IMAGE) THEN
      REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
      ALL_TAC] THEN
    SUBGOAL_THEN `x INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier
        l`
     ASSUME_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `x INSERT IMAGE (h:A->B) (ring_carrier k)`;
                   `f:B`] iagb_den) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                   `c0:B`] iagb_c0fac) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `a:num->A`
     (X_CHOOSE_THEN `ph:num->B` (X_CHOOSE_THEN `ka:num->A`
     (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c0e")
     (LABEL_TAC "phk"))))))))) THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= (n:num)
          ==> (ph:num->B) i IN w /\ ~((r:B->C) (ph i) = ring_0 fb)`
     (LABEL_TAC "phw") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "phk" (fun t -> STRIP_ASSUME_TAC(MATCH_MP t
        (ASSUME `1 <= (i:num) /\ i <= (n:num)`))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `n:num`;
                   `ph:num->B`] REGULAR_PROLONGATION_RING_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "phw" (fun t -> REWRITE_TAC[MATCH_MP t
        (ASSUME `1 <= (i:num) /\ i <= (n:num)`)]);
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rP")) THEN
    SUBGOAL_THEN `~((r:B->C) (ring_product l (1..n) (ph:num->B)) = ring_0 fb)`
        ASSUME_TAC THENL
     [USE_THEN "rP" SUBST1_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   FINITE_NUMSEG; IN_NUMSEG; NOT_EXISTS_THM] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      USE_THEN "phw" (fun t -> MP_TAC(MATCH_MP t
        (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "rP" (K ALL_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`;
                   `ring_product l (1..n) (ph:num->B)`; `f:B`]
                       REGULAR_PROLONGATION_RING_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rg")) THEN
    SUBGOAL_THEN
     `(r:B->C) (ring_product l (1..n) (ph:num->B)) IN ring_carrier fb /\
         (ring_product l (1..n) (ph:num->B)) IN ring_carrier l /\
      (ring_mul l (ring_product l (1..n) (ph:num->B)) f) IN ring_carrier l /\
          (h:A->B) c IN ring_carrier l`
     STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "rin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "wl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "wl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((r:B->C) (ring_mul l (ring_product l (1..n) (ph:num->B)) f)
        =
        ring_0 fb)` ASSUME_TAC THENL
     [USE_THEN "rg" SUBST1_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_ord fb wb ((r:B->C) (ring_mul l (ring_product l (1..n) (ph:num->B))
         f)) =
      curve_ord fb wb (r (ring_product l (1..n) (ph:num->B))) + curve_ord fb wb
          (r f)`
     (LABEL_TAC "O2") THENL
     [USE_THEN "rg" SUBST1_TAC THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                     `I:C->C`; `wb:C->bool`; `(r:B->C) (ring_product l (1..n)
                         (ph:num->B))`; `(r:B->C) f`]
        CURVE_ORD_MUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "rg" (K ALL_TAC) THEN
    SUBGOAL_THEN `~((ring_product l (1..n) (ph:num->B)) = ring_0 l) /\
        ~((ring_mul l (ring_product l (1..n) (ph:num->B)) f) = ring_0 l)`
            STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "rz" (fun t -> MP_TAC(MATCH_MP t (ASSUME `(ring_product l
           (1..n)
           (ph:num->B)) IN w`))) THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
        USE_THEN "rz" (fun t -> MP_TAC(MATCH_MP t (ASSUME `(ring_mul l
            (ring_product l (1..n) (ph:num->B)) f) IN w`))) THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC TAUT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!pl. curve_place (k,l) (h:A->B) pl
           ==> curve_ord l pl (ring_mul l (ring_product l (1..n) (ph:num->B)) f)
               = curve_ord l pl (ring_product l (1..n) (ph:num->B)) + curve_ord
                   l
                   pl f`
     (LABEL_TAC "O1") THENL
     [X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC CURVE_ORD_MUL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) (ring_inv k c) IN ring_carrier
       (subring_generated l (x INSERT IMAGE h (ring_carrier k)))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[RING_INV];
        REWRITE_TAC[IN_INSERT] THEN DISJ2_TAC THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[RING_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_element
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I
           (ring_product l (1..n) (ph:num->B)) /\
      integral_element
       (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I
           (ring_mul l (ring_product l (1..n) (ph:num->B)) f)`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `(ring_product l (1..n) (ph:num->B)) = ring_mul l ((h:A->B)
           (ring_inv k c)) c0`
         SUBST1_TAC THENL
         [USE_THEN "c0e" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC iagb_hinv THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN REPEAT CONJ_TAC THENL
         [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
          USE_THEN "intR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "intR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        SUBGOAL_THEN
         `(ring_mul l (ring_product l (1..n) (ph:num->B)) f) = ring_mul l
             ((h:A->B) (ring_inv k c)) (ring_mul l c0 f)`
         SUBST1_TAC THENL
         [USE_THEN "c0e" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
          ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN
          MATCH_MP_TAC iagb_hinv THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN REPEAT CONJ_TAC THENL
         [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
          USE_THEN "intR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `ring_mul l
        (ring_product l (1..n) (ph:num->B)) f`] CURVE_ORD_FRAG_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `dg:(B->bool)frag` (LABEL_TAC "dgd")) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `ring_product l
        (1..n) (ph:num->B)`] CURVE_ORD_FRAG_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `dq:(B->bool)frag` (LABEL_TAC "dqd")) THEN
    USE_THEN "tpd" (fun th ->
      let pl, bod = dest_forall(concl th) in
      let rhs = rand bod in
      let mk dv = mk_abs(pl, vsubst [dv, `d:(B->bool)frag`] rhs) in
      X_CHOOSE_TAC `tpg:(B->bool)->bool`
       (BETA_RULE(ISPEC (mk `dg:(B->bool)frag`) iagb_exset)) THEN
      X_CHOOSE_TAC `tpq:(B->bool)->bool`
       (BETA_RULE(ISPEC (mk `dq:(B->bool)frag`) iagb_exset))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                       `ring_mul
                       l (ring_product l (1..n) (ph:num->B)) f`;
                   `wb:C->bool`; `dg:(B->bool)frag`; `tpg:(B->bool)->bool`]
                  iagb_b4i) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
                       `ring_product l (1..n) (ph:num->B)`;
                   `wb:C->bool`; `dq:(B->bool)frag`; `tpq:(B->bool)->bool`]
                  iagb_b4i) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "tpd" (fun th ->
      let pl, bod = dest_forall(concl th) in
      let cp, r1 = dest_conj(rand bod) in
      let _, r2 = dest_conj r1 in
      let q = mk_abs(pl, mk_conj(cp, r2)) in
      MP_TAC(BETA_RULE(ISPECL [q; `dest_frag (d:(B->bool)frag)`;
         `dest_frag (dg:(B->bool)frag)`; `dest_frag (dq:(B->bool)frag)`;
         `tp:(B->bool)->bool`; `tpg:(B->bool)->bool`; `tpq:(B->bool)->bool`]
         iagb_b4sum))) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{pl | curve_place (k,l) (h:A->B) pl /\
                          ~(curve_ord l pl (ring_mul l (ring_product l (1..n)
                              (ph:num->B)) f) = &0)}` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL THEN EXISTS_TAC
             `x:B` THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `pl:B->bool` THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `~(dest_frag (dg:(B->bool)frag) pl = &0)` THEN
          USE_THEN "dgd" (fun t -> REWRITE_TAC[MATCH_MP t
            (ASSUME `curve_place (k,l) (h:A->B) pl`)])];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{pl | curve_place (k,l) (h:A->B) pl /\
                          ~(curve_ord l pl (ring_product l (1..n) (ph:num->B)) =
                              &0)}` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL THEN EXISTS_TAC
             `x:B` THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `pl:B->bool` THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `~(dest_frag (dq:(B->bool)frag) pl = &0)` THEN
          USE_THEN "dqd" (fun t -> REWRITE_TAC[MATCH_MP t
            (ASSUME `curve_place (k,l) (h:A->B) pl`)])];
        X_GEN_TAC `pl:B->bool` THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
        X_GEN_TAC `pl:B->bool` THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
        X_GEN_TAC `pl:B->bool` THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
        X_GEN_TAC `pl:B->bool` THEN STRIP_TAC THEN
        MAP_EVERY (fun lab -> USE_THEN lab (fun t -> REWRITE_TAC[MATCH_MP t
            (ASSUME `curve_place (k,l) (h:A->B) pl`)]))
         ["dgd"; "dqd"; "dd"; "O1"]];
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The residue place map pushes the divisor of f forward to the divisor of  *)
(* r f.                                                                     *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_PLACE_MAP_PUSHFORWARD_ORD =
  (* Local copy of DEST_FRAG_EXTEND_FRAG_OF_O (Library/frag.ml). *)
  let LL375_DEST_FRAG = prove
   (`!(r:A->B) d y.
          dest_frag (frag_extend (frag_of o r) d) y =
          isum {x | x IN frag_support d /\ r x = y} (dest_frag d)`,
    (* Library/frag.ml *)
    ACCEPT_TAC DEST_FRAG_EXTEND_FRAG_OF_O) in
  let LL375_INV = prove
   (`!k l (h:A->B) v (fb:C ring) s w r x.
          field_extension (k,l) h /\ field fb /\
          field_extension (subfield_generated fb (IMAGE s v),fb) I /\
          regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\
          transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
          extension_degree
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
          extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I
          ==> ring_inv l x IN w /\ r(ring_inv l x) = ring_inv fb (r x) /\
              transcendental_over (subfield_generated fb (IMAGE s v),fb) I
               (r(ring_inv l x)) /\
              finite_extension
             (subfield_generated fb (r(ring_inv l x) INSERT IMAGE s v),fb) I /\
              extension_degree
               (subfield_generated l
                 (ring_inv l x INSERT IMAGE h (ring_carrier k)),l) I =
              extension_degree
               (subfield_generated fb (r(ring_inv l x) INSERT IMAGE s v),fb) I`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_0(subfield_generated fb (IMAGE (s:A->C) v)) = ring_0 fb`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`] RING_HOMOMORPHISM_0) THEN REWRITE_TAC[I_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [MP_TAC(ASSUME `(w:B->bool) subring_of l`) THEN
      REWRITE_TAC[subring_of; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN w ==> (r:B->C) y IN ring_carrier fb` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN SUBGOAL_THEN `(r:B->C) y IN IMAGE r w` MP_TAC THENL
       [ASM_SIMP_TAC[FUN_IN_IMAGE]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C) x IN ring_carrier fb` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((r:B->C) x = ring_0 fb)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; `(r:B->C) x`;
        `ring_0(subfield_generated fb (IMAGE (s:A->C) v))`]
        TRANSCENDENTAL_OVER_NE_IMAGE) THEN
      ASM_REWRITE_TAC[RING_0; I_THM];
      ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (x:B) IN w /\ ~(x = ring_0 l)` STRIP_ASSUME_TAC THENL
     [MP_TAC(MATCH_MP (ASSUME `!x. x IN w
               ==> ((r:B->C) x = ring_0 fb <=>
                    x = ring_0 l \/ ~(ring_inv l x IN w))`)
        (ASSUME `(x:B) IN w`)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C)(ring_inv l x) = ring_inv fb (r x)` ASSUME_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ASSUME `ring_homomorphism(subring_generated l w,fb) (r:B->C)`) THEN
      SIMP_TAC[RING_HOMOMORPHISM; CARRIER_SUBRING_GENERATED_SUBRING;
               ASSUME `(w:B->bool) subring_of l`] THEN
      REWRITE_TAC[SUBRING_GENERATED] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `ring_inv l (x:B)`]) THEN
      ASM_SIMP_TAC[FIELD_MUL_RINV] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `IMAGE (h:A->B) (ring_carrier k)`; `x:B`]
      SUBFIELD_GENERATED_INSERT_INV) THEN
    MP_TAC(ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`; `(r:B->C) x`]
      SUBFIELD_GENERATED_INSERT_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; `(r:B->C) x`;
        `ring_0(subfield_generated fb (IMAGE (s:A->C) v))`]
        TRANSCENDENTAL_OVER_INV_SUB_IMAGE) THEN
    ASM_REWRITE_TAC[RING_0; I_THM] THEN ASM_SIMP_TAC[RING_SUB_RZERO]) in
  let LL375_CHARTS = prove
   (`!k l (h:A->B) v (fb:C ring) s x pl.
          field_extension (k,l) h /\ algebraically_closed_field k /\
          valuation_subring k v /\
          (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
          x IN ring_carrier l /\ ~(x = ring_0 l) /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (k,l) h pl /\
          ~(?a. a IN v /\
                ring_sub l x (h a) IN
                {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
          ==> ?a. a IN v /\ s a = ring_0 fb /\
                  ring_sub l (ring_inv l x) (h a) IN
                  {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\
                  ring_homomorphism(k,l) (h:A->B)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(pl:B->bool) subring_of l /\ (v:A->bool) subring_of k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[curve_place; valuation_subring]; ALL_TAC] THEN
    ABBREV_TAC `m = {y | y IN (pl:B->bool) /\
                         (y = ring_0 l \/ ~(ring_inv l y IN pl))}` THEN
    SUBGOAL_THEN `ring_ideal (subring_generated l pl) (m:B->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `m:B->bool`] CURVE_PLACE_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[maximal_ideal; proper_ideal];
      ALL_TAC] THEN
    ASM_CASES_TAC `(x:B) IN pl` THENL
     [ALL_TAC;
      EXISTS_TAC `ring_0 k:A` THEN
      SUBGOAL_THEN `(ring_0 k:A) IN v` ASSUME_TAC THENL
       [MP_TAC(ASSUME `(v:A->bool) subring_of k`) THEN SIMP_TAC[subring_of];
        ALL_TAC] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism(k,l) (h:A->B)`)) THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_SUB_RZERO; RING_INV] THEN
      EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT] THEN
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [curve_place]
        (ASSUME `curve_place (k,l) (h:A->B) pl`))) THEN
      REWRITE_TAC[valuation_subring] THEN
      DISCH_THEN(MP_TAC o SPEC `x:B` o last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `pl:B->bool`;
      `x:B`] CURVE_PLACE_RESIDUE_CONSTANT_FINITE_ADJOIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_CASES_TAC `(c:A) IN v` THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl) o
        check (fun th -> is_exists(rand(concl th)))) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subring_generated l (pl:B->bool)`; `m:B->bool`;
        `ring_sub l ((h:A->B) c) x`] IN_RING_IDEAL_NEG) THEN
      ASM_REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SIMP_TAC[RING_NEG_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(c = ring_0 k:A) /\ ring_inv k c IN v /\
                  ring_inv k c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; valuation_subring; RING_INV]; ALL_TAC] THEN
    EXISTS_TAC `ring_inv k c:A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_inv k c:A`) THEN
      ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l x IN (pl:B->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN `~((x:B) IN m)` MP_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`; `c:A`]
          CURVE_PLACE_CONST_IN_MAXIMAL_IDEAL) THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "m" THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `(h:A->B) c = ring_add l (ring_sub l (h c) x) x`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
           `!r (a:Z) b. a IN ring_carrier r /\ b IN ring_carrier r
                        ==> ring_add r (ring_sub r a b) b = a`) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`subring_generated l (pl:B->bool)`; `m:B->bool`;
          `ring_sub l ((h:A->B) c) x`; `x:B`] IN_RING_IDEAL_ADD) THEN
        ASM_REWRITE_TAC[SUBRING_GENERATED];
        EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_inv l x) ((h:A->B)(ring_inv k c)) =
      ring_mul l (ring_mul l (ring_inv l x) (h(ring_inv k c)))
                 (ring_sub l (h c) x)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `ring_mul l ((h:A->B)(ring_inv k c)) (h c) = ring_1 l /\
                    ring_mul l (ring_inv l x) x = ring_1 l /\
                    (h:A->B)(ring_inv k c) IN ring_carrier l /\
                    ring_inv l x IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_MUL_LINV; RING_INV] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
            RING_HOMOMORPHISM_MUL) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MP_TAC o SPECL [`ring_inv k c:A`; `c:A`]) THEN
          ASM_SIMP_TAC[FIELD_MUL_LINV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `ring_inv l x:B`; `(h:A->B)(ring_inv k c)`;
        `(h:A->B) c`; `x:B`] (RING_RULE
       `!r y u z (x:Z). y IN ring_carrier r /\ u IN ring_carrier r /\
                        z IN ring_carrier r /\ x IN ring_carrier r
          ==> ring_mul r (ring_mul r y u) (ring_sub r z x) =
              ring_sub r (ring_mul r y (ring_mul r u z))
                         (ring_mul r u (ring_mul r y x))`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (pl:B->bool)`; `m:B->bool`;
      `ring_mul l (ring_inv l x) ((h:A->B)(ring_inv k c))`;
      `ring_sub l ((h:A->B) c) x`] IN_RING_IDEAL_LMUL) THEN
    ASM_SIMP_TAC[SUBRING_GENERATED; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 SUBRING_GENERATED)] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [curve_place]
      (ASSUME `curve_place (k,l) (h:A->B) pl`)))) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let LL375_TWO = prove
   (`!k l (h:A->B) v (fb:C ring) s x pl a b.
          field_extension (k,l) h /\ valuation_subring k v /\
          (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
          x IN ring_carrier l /\ ~(x = ring_0 l) /\
          curve_place (k,l) h pl /\ a IN v /\ b IN v /\
          ring_sub l x (h b) IN
          {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))} /\
          ring_sub l (ring_inv l x) (h a) IN
          {y | y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))}
          ==> ~(s a = ring_0 fb)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\
                  ring_homomorphism(k,l) (h:A->B)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(pl:B->bool) subring_of l /\ (v:A->bool) subring_of k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[curve_place; valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `(v:A->bool) subring_of k`) THEN
      REWRITE_TAC[subring_of; SUBSET] THEN
      DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC(CONJUNCT1 th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier l /\ (h:A->B) b IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) a IN pl /\ (h:A->B) b IN pl` STRIP_ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [curve_place]
        (ASSUME `curve_place (k,l) (h:A->B) pl`)))) THEN
      DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `m = {y | y IN (pl:B->bool) /\
                         (y = ring_0 l \/ ~(ring_inv l y IN pl))}` THEN
    SUBGOAL_THEN `ring_ideal (subring_generated l pl) (m:B->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
        `m:B->bool`] CURVE_PLACE_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[maximal_ideal; proper_ideal];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l pl) = (pl:B->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN `!y:B. y IN m ==> y IN pl` ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN pl` ASSUME_TAC THENL
     [SUBGOAL_THEN `x = ring_add l (ring_sub l x ((h:A->B) b)) (h b)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
         `!r (a:Z) b. a IN ring_carrier r /\ b IN ring_carrier r
                      ==> ring_add r (ring_sub r a b) b = a`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l (ring_1 l) ((h:A->B)(ring_mul k b a)) IN m`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub l (ring_1 l) ((h:A->B)(ring_mul k b a)) =
        ring_add l (ring_mul l x (ring_sub l (ring_inv l x) (h a)))
                   (ring_mul l (h a) (ring_sub l x (h b)))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
        MP_TAC(ISPECL [`l:B ring`; `x:B`; `ring_inv l x:B`; `(h:A->B) a`;
          `(h:A->B) b`] (RING_RULE
         `!r x y u (z:Z). x IN ring_carrier r /\ y IN ring_carrier r /\
                          u IN ring_carrier r /\ z IN ring_carrier r
            ==> ring_add r (ring_mul r x (ring_sub r y u))
                           (ring_mul r u (ring_sub r x z)) =
                ring_sub r (ring_mul r x y) (ring_mul r z u)`)) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subring_generated l (pl:B->bool)`; `m:B->bool`;
        `ring_mul l x (ring_sub l (ring_inv l x) ((h:A->B) a))`;
        `ring_mul l ((h:A->B) a) (ring_sub l x (h b))`] IN_RING_IDEAL_ADD) THEN
      REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`subring_generated l (pl:B->bool)`; `m:B->bool`;
          `x:B`; `ring_sub l (ring_inv l x) ((h:A->B) a)`] IN_RING_IDEAL_LMUL);
        MP_TAC(ISPECL [`subring_generated l (pl:B->bool)`; `m:B->bool`;
          `(h:A->B) a`; `ring_sub l x ((h:A->B) b)`] IN_RING_IDEAL_LMUL)] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBRING_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `pl:B->bool`;
      `ring_sub k (ring_1 k) (ring_mul k b a):A`]
      CURVE_PLACE_CONST_IN_MAXIMAL_IDEAL) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL; RING_SUB_EQ_0;
      MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
      MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `~(a = ring_0 k:A) /\ ring_inv k a = b` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `ring_mul k b a = ring_1 k:A` THEN
        ASM_SIMP_TAC[RING_MUL_RZERO] THEN
        MP_TAC(MATCH_MP FIELD_NONTRIVIAL (ASSUME `field(k:A ring)`)) THEN
        MESON_TAC[];
        MATCH_MP_TAC RING_LINV_UNIQUE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ASSUME `!a:A. a IN v ==> (s a = ring_0 (fb:C ring) <=>
                                   a = ring_0 k \/ ~(ring_inv k a IN v))`) THEN
    DISCH_THEN(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[]) in
  let LL375_INVMAX = prove
   (`!f (y:C) wb.
          valuation_subring f wb /\ y IN ring_carrier f /\ ~(y = ring_0 f)
          ==> (ring_inv f y IN
               {z | z IN wb /\ (z = ring_0 f \/ ~(ring_inv f z IN wb))} <=>
               ~(y IN wb))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_INV_INV; FIELD_UNIT; FIELD_INV_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC TAUT) in
  let LL375_SUBMAX = prove
   (`!k0 (f:C ring) wb y z.
          field_extension (k0,f) I /\ curve_place (k0,f) I wb /\
          z IN ring_carrier k0 /\
          y IN {u | u IN wb /\ (u = ring_0 f \/ ~(ring_inv f u IN wb))} /\
          ring_sub f y z IN
          {u | u IN wb /\ (u = ring_0 f \/ ~(ring_inv f u IN wb))}
          ==> z = ring_0 k0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:C ring`; `f:C ring`; `I:C->C`; `wb:C->bool`; `z:C`]
      CURVE_PLACE_CONST_IN_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `(wb:C->bool) subring_of f` ASSUME_TAC THENL
     [ASM_SMT_TAC[curve_place; valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier f /\ (z:C) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `(wb:C->bool) subring_of f`) THEN
      REWRITE_TAC[subring_of; SUBSET] THEN
      DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC(CONJUNCT1 th)) THENL
       [UNDISCH_TAC
       `(y:C) IN {u | u IN wb /\ (u = ring_0 f \/ ~(ring_inv f u IN wb))}` THEN
        SIMP_TAC[IN_ELIM_THM];
        MP_TAC(CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [curve_place]
          (ASSUME `curve_place (k0,f) I (wb:C->bool)`)))) THEN
        REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC `m = {u | u IN (wb:C->bool) /\
                         (u = ring_0 f \/ ~(ring_inv f u IN wb))}` THEN
    SUBGOAL_THEN `ring_ideal (subring_generated f wb) (m:C->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k0:C ring`; `f:C ring`; `I:C->C`; `wb:C->bool`;
        `m:C->bool`] CURVE_PLACE_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[maximal_ideal; proper_ideal];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:C) = ring_add f y (ring_neg f (ring_sub f y z))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r (y:Z) z. y IN ring_carrier r /\ z IN ring_carrier r
                    ==> z = ring_add r y (ring_neg r (ring_sub r y z))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated f (wb:C->bool)`; `m:C->bool`; `y:C`;
      `ring_neg f (ring_sub f y (z:C))`] IN_RING_IDEAL_ADD) THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated f (wb:C->bool)`; `m:C->bool`;
      `ring_sub f y (z:C)`] IN_RING_IDEAL_NEG) THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]) in
  prove
 (`!k l (h:A->B) v (fb:C ring) s w r x.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        finite_extension (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        (!z. integral_element
              (subring_generated fb (r x INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (x INSERT IMAGE h (ring_carrier k)),l) I y /\
                     r y = z) /\
        (!z. integral_element
              (subring_generated fb
                (ring_inv fb (r x) INSERT IMAGE s v),fb) I z
             ==> ?y. y IN w /\
                     integral_element
                      (subring_generated l
                        (ring_inv l x INSERT IMAGE h (ring_carrier k)),l)
                      I y /\
                     r y = z)
        ==> ?rr. (!pl. curve_place (k,l) h pl
                       ==> curve_place (subfield_generated fb (IMAGE s v),fb)
                                       I (rr pl)) /\
                 (!f d. f IN w /\ ~(r f = ring_0 fb) /\
                        (!pl. curve_place (k,l) h pl
                              ==> dest_frag d pl = curve_ord l pl f)
                        ==> !wb. curve_place
                                  (subfield_generated fb (IMAGE s v),fb) I wb
                                 ==> dest_frag (frag_extend (frag_of o rr) d)
                                               wb =
                                     curve_ord fb wb (r f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\
                ring_homomorphism(k,l) (h:A->B)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `field_extension (k,l) (h:A->B)`) THEN
    REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`]
    VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `field_extension (subfield_generated fb (IMAGE (s:A->C) v),fb)
      I` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `valuation_subring l (w:B->bool) /\
    ring_homomorphism(subring_generated l w,fb) (r:B->C) /\
    IMAGE r w = ring_carrier fb /\
    (!y. y IN w
         ==> (r y = ring_0 fb <=> y = ring_0 l \/ ~(ring_inv l y IN w)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(GEN_REWRITE_RULE I [regular_prolongation] (ASSUME
     `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s:A->C)
                           (w:B->bool,r:B->C)`)) THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring l (w:B->bool)` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN w ==> y IN ring_carrier l` ASSUME_TAC THENL
   [MP_TAC(ASSUME `(w:B->bool) subring_of l`) THEN
    SIMP_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN w ==> (r:B->C) y IN ring_carrier fb` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN SUBGOAL_THEN `(r:B->C) y IN IMAGE r w` MP_TAC THENL
     [ASM_SIMP_TAC[FUN_IN_IMAGE]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (r:B->C) x IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(subfield_generated fb (IMAGE (s:A->C) v)) = ring_0 fb`
      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
      `I:C->C`] RING_HOMOMORPHISM_0) THEN REWRITE_TAC[I_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ASSUME `field_extension (subfield_generated fb (IMAGE (s:A->C)
        v),fb) I`) THEN
    REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((r:B->C) x = ring_0 fb)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
      `I:C->C`; `(r:B->C) x`; `ring_0(subfield_generated fb (IMAGE (s:A->C)
          v))`]
      TRANSCENDENTAL_OVER_NE_IMAGE) THEN
    ASM_REWRITE_TAC[RING_0; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x = ring_0 l:B)` ASSUME_TAC THENL
   [MP_TAC(SPEC `x:B` (ASSUME `!y:B. y IN w
         ==> ((r:B->C) y = ring_0 fb <=>
              y = ring_0 l \/ ~(ring_inv l y IN w))`)) THEN
    REWRITE_TAC[ASSUME `(x:B) IN w`; ASSUME `~((r:B->C) x = ring_0 fb)`] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`] LL375_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
      THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv l x IN ring_carrier l /\
                ring_inv fb ((r:B->C) x) IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`] EXTENSION_DEGREE_EQ_0) THEN
    MP_TAC(ISPECL [`I:C->C`;
      `subfield_generated fb ((r:B->C) x INSERT IMAGE (s:A->C) v)`;
      `fb:C ring`] EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_element (subring_generated l (x INSERT IMAGE (h:A->B)
       (ring_carrier k)),l) I x /\
    integral_element (subring_generated l (ring_inv l x INSERT IMAGE (h:A->B)
        (ring_carrier k)),l) I (ring_inv l x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated l (x INSERT IMAGE (h:A->B)
         (ring_carrier k))`; `l:B ring`; `I:B->B`; `x:B`]
        INTEGRAL_ELEMENT_IMAGE);
      MP_TAC(ISPECL [`subring_generated l (ring_inv l x INSERT IMAGE (h:A->B)
          (ring_carrier k))`; `l:B ring`; `I:B->B`; `ring_inv l x:B`]
        INTEGRAL_ELEMENT_IMAGE)] THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; IN_INSERT; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!pl. ?wb. (curve_place (k,l) (h:A->B) pl
               ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                   wb /\
                   (if (?a. a IN v /\ ring_sub l x ((h:A->B) a) IN {y | y IN
                       pl /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})
                    then (!e a. e IN w /\ integral_element (subring_generated
                        l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I e /\
                        a IN v /\
        ring_sub l e ((h:A->B) a) IN {y | y IN pl /\ (y = ring_0 l \/
            ~(ring_inv l y IN pl))}
        ==> ring_sub fb ((r:B->C) e) (s a) IN {y | y IN wb /\ (y = ring_0 fb
            \/ ~(ring_inv fb y IN wb))})
                    else (!e a. e IN w /\ integral_element (subring_generated
                        l (ring_inv l x INSERT IMAGE (h:A->B) (ring_carrier
                        k)),l) I e /\ a IN v /\
        ring_sub l e ((h:A->B) a) IN {y | y IN pl /\ (y = ring_0 l \/
            ~(ring_inv l y IN pl))}
        ==> ring_sub fb ((r:B->C) e) (s a) IN {y | y IN wb /\ (y = ring_0 fb
            \/ ~(ring_inv fb y IN wb))})) /\
                   (!wb'. curve_place (subfield_generated fb (IMAGE (s:A->C)
                       v),fb) I wb' /\
                          (if (?a. a IN v /\ ring_sub l x ((h:A->B) a) IN {y |
                              y IN pl /\ (y = ring_0 l \/ ~(ring_inv l y IN
                              pl))})
                           then (!e a. e IN w /\ integral_element
                               (subring_generated l (x INSERT IMAGE (h:A->B)
                               (ring_carrier k)),l) I e /\ a IN v /\
        ring_sub l e ((h:A->B) a) IN {y | y IN pl /\ (y = ring_0 l \/
            ~(ring_inv l y IN pl))}
        ==> ring_sub fb ((r:B->C) e) (s a) IN {y | y IN wb' /\ (y = ring_0 fb
            \/ ~(ring_inv fb y IN wb'))})
                           else (!e a. e IN w /\ integral_element
                               (subring_generated l (ring_inv l x INSERT IMAGE
                               (h:A->B) (ring_carrier k)),l) I e /\ a IN v /\
        ring_sub l e ((h:A->B) a) IN {y | y IN pl /\ (y = ring_0 l \/
            ~(ring_inv l y IN pl))}
        ==> ring_sub fb ((r:B->C) e) (s a) IN {y | y IN wb' /\ (y = ring_0 fb
            \/ ~(ring_inv fb y IN wb'))}))
                          ==> wb' = wb)) /\
              (~curve_place (k,l) h pl ==> wb = {})`
  MP_TAC THENL
   [X_GEN_TAC `pl:B->bool` THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) pl` THEN
    ASM_REWRITE_TAC[] THENL
     [ALL_TAC; EXISTS_TAC `{}:C->bool` THEN REWRITE_TAC[]] THEN
    ASM_CASES_TAC `(?a. a IN v /\ ring_sub l x ((h:A->B) a) IN {y | y IN pl /\
        (y = ring_0 l \/ ~(ring_inv l y IN pl))})` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
         ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `pl:B->bool`]
        REGULAR_PROLONGATION_RESIDUE_PLACE_UNIQUE) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `wb:C->bool`) ASSUME_TAC) THEN
      EXISTS_TAC `wb:C->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `wb':C->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `x:B`; `pl:B->bool`] LL375_CHARTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
          THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
          ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `ring_inv l x:B`;
          `pl:B->bool`]
        REGULAR_PROLONGATION_RESIDUE_PLACE_UNIQUE) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `wb:C->bool`) ASSUME_TAC) THEN
      EXISTS_TAC `wb:C->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `wb':C->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:(B->bool)->(C->bool)` (LABEL_TAC "rr")) THEN
  EXISTS_TAC `rr:(B->bool)->(C->bool)` THEN CONJ_TAC THENL
   [X_GEN_TAC `pl:B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "rr" (MP_TAC o SPEC `pl:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:B`; `d:(B->bool)frag`] THEN STRIP_TAC THEN
  X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[LL375_DEST_FRAG] THEN
  SUBGOAL_THEN
   `!pl. pl IN {p | p IN frag_support d /\
                    (rr:(B->bool)->(C->bool)) p = wb} <=>
         ~(dest_frag d pl = &0) /\ rr pl = wb`
  (LABEL_TAC "tp") THENL
   [REWRITE_TAC[IN_ELIM_THM; frag_support]; ALL_TAC] THEN
  SUBGOAL_THEN
   `valuation_subring fb (wb:C->bool) /\ wb subring_of fb /\ ~(wb = {}) /\
    (!y. y IN wb ==> y IN ring_carrier fb) /\
    (!a. a IN v ==> (s:A->C) a IN wb)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(GEN_REWRITE_RULE I [curve_place] (ASSUME
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
         (wb:C->bool)`)) THEN
    ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(wb:C->bool) subring_of fb` ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_subring fb (wb:C->bool)` THEN
      SIMP_TAC[valuation_subring];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN MP_TAC(ISPECL [`fb:C ring`; `wb:C->bool`] IN_SUBRING_1)
         THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY];
      MP_TAC(ASSUME `(wb:C->bool) subring_of fb`) THEN
      SIMP_TAC[subring_of; SUBSET];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      UNDISCH_TAC `!c:C. c IN IMAGE (s:A->C) v ==> c IN wb` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(r:B->C) x IN wb` THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
       `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `f:B`; `wb:C->bool`;
       `d:(B->bool)frag`;
      `{p | p IN frag_support d /\ (rr:(B->bool)->(C->bool)) p = wb}`]
      REGULAR_PROLONGATION_SUM_ORD_EQ_ORD_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `pl:B->bool` THEN
    USE_THEN "tp" (fun th -> REWRITE_TAC[th]) THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      ASM_CASES_TAC `curve_place (k,l) (h:A->B) pl` THEN
      REMOVE_THEN "rr" (MP_TAC o SPEC `pl:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(?a. a IN v /\ ring_sub l x ((h:A->B) a) IN {y | y IN pl
          /\ (y = ring_0 l \/ ~(ring_inv l y IN pl))})` THEN ASM_REWRITE_TAC[]
          THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `x:B`; `pl:B->bool`] LL375_CHARTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
          THEN
      DISCH_THEN(MP_TAC o SPECL [`ring_inv l x:B`; `a:A`] o CONJUNCT1) THEN
      ASM_SIMP_TAC[RING_SUB_RZERO; LL375_INVMAX];
      INTRO_TAC "pl nz xc px" THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "rr" (MP_TAC o SPEC `pl:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(last(CONJUNCTS th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv fb ((r:B->C) x) IN {y | y IN wb /\ (y = ring_0 fb \/
      ~(ring_inv fb y IN wb))}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LL375_INVMAX]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv fb ((r:B->C) x) IN wb` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_inv fb ((r:B->C) x) IN {y | y IN wb /\ (y = ring_0 fb \/
       ~(ring_inv fb y IN wb))}` THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `ring_inv l x:B`; `f:B`; `wb:C->bool`;
    `d:(B->bool)frag`;
    `{p | p IN frag_support d /\ (rr:(B->bool)->(C->bool)) p = wb}`]
    REGULAR_PROLONGATION_SUM_ORD_EQ_ORD_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `pl:B->bool` THEN
    USE_THEN "tp" (fun th -> REWRITE_TAC[th]) THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) pl` THEN
    REMOVE_THEN "rr" (MP_TAC o SPEC `pl:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(?a. a IN v /\ ring_sub l x ((h:A->B) a) IN {y | y IN pl /\
        (y = ring_0 l \/ ~(ring_inv l y IN pl))})` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o
        check (is_exists o concl)) THEN
      DISCH_THEN(MP_TAC o SPECL [`x:B`; `a:A`] o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(TAUT `F ==> p`) THEN
      UNDISCH_TAC `~((r:B->C) x IN wb)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(r:B->C) x = ring_add fb (ring_sub fb (r x) ((s:A->C) a)) (s a)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
         `!r (a:Z) b. a IN ring_carrier r /\ b IN ring_carrier r
                      ==> ring_add r (ring_sub r a b) b = a`) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[]];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `x:B`; `pl:B->bool`] LL375_CHARTS) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    INTRO_TAC "pl nz yc pi" THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "rr" (MP_TAC o SPEC `pl:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(?a. a IN v /\ ring_sub l x ((h:A->B) a) IN {y | y IN pl /\
        (y = ring_0 l \/ ~(ring_inv l y IN pl))})` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o
        check (is_exists o concl)) THEN
      USE_THEN "yc" (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `x:B`; `pl:B->bool`; `a:A`; `b:A`]
        LL375_TWO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REMOVE_THEN "pi" (MP_TAC o SPECL [`ring_inv l x:B`; `a:A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `wb:C->bool`;
        `ring_inv fb ((r:B->C) x)`; `(s:A->C) a`] LL375_SUBMAX) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(last(CONJUNCTS th))) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Residue spans and integral closures under the residue map.                *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_TRANSCENDENTAL_RESIDUE_INV =
  let ll276_rinv = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (fb:C ring) (s:A->C)
      (w:B->bool) (r:B->C) (f:B).
       field fb /\ regular_prolongation (k,l) h v (fb,s) (w,r) /\ f IN w /\
       ~(r f = ring_0 fb)
       ==> ring_inv l f IN w /\ r (ring_inv l f) = ring_inv fb (r f)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(f = ring_0 (l:B ring)) /\ ring_inv l f IN w`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `fb:C ring`; `r:B->C`]
      VALUATION_SUBRING_HOMOMORPHISM_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r:B->C) (ring_1 l) = ring_1 fb` ASSUME_TAC THENL
    [UNDISCH_TAC
      `ring_homomorphism (subring_generated (l:B ring) w,fb) (r:B->C)` THEN
     SIMP_TAC[ring_homomorphism; SUBRING_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `field (l:B ring) /\ f IN ring_carrier l` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul (fb:C ring) ((r:B->C) f) (r (ring_inv (l:B ring) (f:B))) =
      r (ring_mul l f (ring_inv l f))` SUBST1_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (l:B ring) (f:B) (ring_inv l f) = ring_1 l`
     SUBST1_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ASM_REWRITE_TAC[]]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (fb:C ring) (s:A->C)
      (t:((A#A->bool)->bool)->C) (w:B->bool) (r:B->C) (f:B).
       field_extension (k,l) h /\ valuation_subring k v /\
       field fb /\ ring_homomorphism (residue_field (subring_generated (k:A
           ring) v)
             {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t /\
       (!a. a IN v ==> s a = t (residue_hom (subring_generated k v) {z:A | z
           IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a)) /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\ f IN w /\
       transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r f)
       ==> ring_homomorphism (subring_generated k v,fb) s /\
           (!a. a IN v
                ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN
                    v))) /\
           field_extension (residue_field (subring_generated (k:A ring) v)
             {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t /\
           IMAGE t (ring_carrier (residue_field (subring_generated (k:A ring)
               v)
             {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))})) =
                 IMAGE s v /\
           ring_inv l f IN w /\ r (ring_inv l f) = ring_inv fb (r f) /\
           transcendental_over (subfield_generated fb (IMAGE s v),fb) I
             (r (ring_inv l f)) /\
           subfield_generated fb (r (ring_inv l f) INSERT IMAGE s v) =
           subfield_generated fb (r f INSERT IMAGE s v)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`;
                   `t:((A#A->bool)->bool)->C`]
                       VALUATION_SUBRING_RESIDUE_COMPOSE_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`;
                   `t:((A#A->bool)->bool)->C`]
                       VALUATION_SUBRING_RESIDUE_COMPOSE_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~((r:B->C) f = ring_0 fb)` ASSUME_TAC THENL
    [DISCH_TAC THEN UNDISCH_TAC
      `transcendental_over (subfield_generated (fb:C ring) (IMAGE (s:A->C) v),
                            fb) I ((r:B->C) f)` THEN
     ASM_REWRITE_TAC[transcendental_over] THEN
     ASM_SMT_TAC[ALGEBRAIC_OVER_0; FIELD_EXTENSION_SUBFIELD_GENERATED];
     ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C) f IN ring_carrier fb` ASSUME_TAC THENL
    [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`] ll276_rinv) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
    [REWRITE_TAC[transcendental_over] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_INV]; DISCH_TAC] THEN
     UNDISCH_TAC
      `transcendental_over (subfield_generated (fb:C ring) (IMAGE (s:A->C) v),
                            fb) I ((r:B->C) f)` THEN
     REWRITE_TAC[transcendental_over] THEN
     MP_TAC(ISPECL [`I:C->C`; `subfield_generated (fb:C ring) (IMAGE (s:A->C)
         v)`;
       `fb:C ring`; `ring_inv (fb:C ring) ((r:B->C) f)`] ALGEBRAIC_OVER_INV)
           THEN
     ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
     SUBGOAL_THEN `ring_inv (fb:C ring) (ring_inv fb ((r:B->C) f)) = r f`
      SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_INV_INV; FIELD_UNIT];
      MESON_TAC[]];
     ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INSERT_INV THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_homomorphism (subring_generated (k:A ring) v,fb) (s:A->C)` THEN
    SUBGOAL_THEN `ring_carrier (subring_generated (k:A ring) v) = v`
     (fun th -> SIMP_TAC[ring_homomorphism; th]) THEN
    ASM_MESON_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING]);;

(* ------------------------------------------------------------------------- *)
(* If moreover k is algebraically closed, both are curves, l is finite over  *)
(* k(x) of the degree of fb over kb(r x) and the two curves have the same    *)
(* speciality index at frag_0 (the genus hypothesis: curve_genus of          *)
(* FLT/curveweil.ml unfolded by its definition), then every g of fb          *)
(* integral over kb[r x] is r f for an f in w integral over k[x], and the    *)
(* same for 1/x.                                                             *)
(* ------------------------------------------------------------------------- *)
let REGULAR_PROLONGATION_RESIDUE_INTEGRAL_SURJECTIVE_OF_GENUS_EQ =
  let ll545_lval = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (D:(B->bool)frag) (m:num) (f:B)
      (V:B->bool).
       field_extension (k,l) h /\ x IN ring_carrier l /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
       (!w. curve_place (k,l) h w
            ==> dest_frag D w = max (&0) (--(curve_ord l w x))) /\
       f IN curve_lspace (k,l) h (frag_cmul (&m) D) /\
       valuation_subring l V /\ (!c. c IN ring_carrier k ==> h c IN V) /\
       x IN V
       ==> f IN V`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `(f:B) IN curve_lspace (k:A ring,l:B ring) h
                   (frag_cmul (&m) (D:(B->bool)frag))` THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_CASES_TAC `V = ring_carrier (l:B ring)` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (k:A ring,l:B ring) h V` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[curve_place] THEN
      MATCH_MP_TAC VALUATION_SUBRING_FUNCTION_FIELD_DVR THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `x:B`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `dest_frag (D:(B->bool)frag) V = &0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `V:B->bool`; `x:B`]
        CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (MP_TAC o SPEC `V:B->bool`)) THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `V:B->bool`;
        `ring_0 l:B`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[RING_0; CURVE_ORD_0; INT_LE_REFL];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `V:B->bool`; `f:B`]
        CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[DEST_FRAG_CMUL] THEN BETA_TAC THEN
      ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID] THEN MESON_TAC[]]) in
  let ll545_lint = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (D:(B->bool)frag) (m:num) (f:B).
       field_extension (k,l) h /\ x IN ring_carrier l /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
       (!w. curve_place (k,l) h w
            ==> dest_frag D w = max (&0) (--(curve_ord l w x))) /\
       f IN curve_lspace (k,l) h (frag_cmul (&m) D)
       ==> integral_element
            (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC
        INTEGRAL_ELEMENT_IN_ALL_VALUATION_SUBRINGS THEN
    SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [field_extension] o
        check (fun th -> concl th = `field_extension (k:A ring,l:B ring) h`))
      THEN MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[field_extension];
      ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE];
      X_GEN_TAC `V:B->bool` THEN
      REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
      MATCH_MP_TAC ll545_lval THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                            `D:(B->bool)frag`;
                            `m:num`] THEN
      ASM_SIMP_TAC[]]) in
  let ll545_rsub = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (fb:C ring) (s:A->C)
      (t:((A#A->bool)->bool)->C) (w:B->bool) (r:B->C) (vs:B->bool).
       field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
       ring_homomorphism
        (residue_field (subring_generated k v)
          {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t /\
       (!a. a IN v
            ==> s a = t (residue_hom (subring_generated k v)
            {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a)) /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\
       submodule k (algebra_module (k,l) h) vs
       ==> submodule
            (residue_field (subring_generated k v)
              {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))})
            (algebra_module
              (residue_field (subring_generated k v)
                {z:A | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t)
            {r u | u IN vs /\ u IN w}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `regular_prolongation (k:A ring,l:B ring) h v
                   (fb:C ring,s:A->C) (w:B->bool,r:B->C)` THEN
    REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `fb:C ring`; `r:B->C`]
        VALUATION_SUBRING_HOMOMORPHISM_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!b:A. b IN v ==> b IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
    UNDISCH_TAC `submodule (k:A ring) (algebra_module (k,l) (h:A->B)) vs` THEN
    REWRITE_TAC[submodule; algebra_module; subgroup_of; RING_ADDITIVE_GROUP;
                SUBSET; IN_ELIM_THM] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      EXISTS_TAC `ring_0 l:B` THEN ASM_SMT_TAC[IN_SUBRING_0];
      ASM_MESON_TAC[IN_SUBRING_NEG];
      ASM_MESON_TAC[IN_SUBRING_ADD];
      MAP_EVERY X_GEN_TAC [`c:(A#A->bool)->bool`; `y:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `c:(A#A->bool)->bool`]
        VALUATION_SUBRING_RESIDUE_HOM_SURJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)
          THEN
      EXISTS_TAC `ring_mul l ((h:A->B) b) u` THEN
      ASM_SMT_TAC[IN_SUBRING_MUL]]) in
  let ll545_rr = prove
   (`!(k:A ring) (l:B ring) (h:A->B).
       perfect_field k /\ finitely_generated_extension (k,l) h /\
       curve_over (k,l) h /\
       module_dimension k
        (submodule_generated k (algebra_module (k,l) h)
          (curve_lspace (k,l) h frag_0)) = 1
       ==> !d. d IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w})
               ==> &(module_dimension k
                      (submodule_generated k (algebra_module (k,l) h)
                        (curve_lspace (k,l) h d))):int =
                   curve_divisor_degree (k,l) h d + &1 -
                   &(curve_speciality_index (k,l) h frag_0) +
                   &(curve_speciality_index (k,l) h d)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_SPECIALITY_INDEX_CURVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g:int`) THEN
    FIRST_ASSUM(MP_TAC o
      REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                   EMPTY_SUBSET; CURVE_DIVISOR_DEGREE_0] o
      SPEC `frag_0:(B->bool)frag`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    DISCH_THEN(fun th0 ->
      X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `d:(B->bool)frag`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
      MP_TAC th0) THEN
    INT_ARITH_TAC) in
  let ll545_big = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (D:(B->bool)frag) (q:B->bool).
       perfect_field k /\ finitely_generated_extension (k,l) h /\
       field_extension (k,l) h /\ curve_over (k,l) h /\
       D IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
       (!w. curve_place (k,l) h w ==> &0 <= dest_frag D w) /\
       curve_place (k,l) h q /\ &1 <= dest_frag D q
       ==> ?m1. !m. m1 <= m
                    ==> curve_speciality_index (k,l) h (frag_cmul (&m) D) = 0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `d0:(B->bool)frag`
        STRIP_ASSUME_TAC)))) THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
      `d0:(B->bool)frag`; `q:B->bool`] CURVE_GENUS_REACHED_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `n:num` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `frag_cmul (&m) (D:(B->bool)frag) IN
      group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(D:(B->bool)frag) IN
        group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
      THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
      `frag_cmul (&n) (frag_of (q:B->bool))`;
      `frag_cmul (&m) (D:(B->bool)frag)`] CURVE_GENUS_REACHED_GE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_MUL_RZERO; INT_MUL_RID] THENL
       [MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `&m * &1:int` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_LE];
          MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_POS]];
        MATCH_MP_TAC INT_LE_MUL THEN ASM_SIMP_TAC[INT_POS]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
      `d0:(B->bool)frag`; `frag_cmul (&m) (D:(B->bool)frag)`]
      CURVE_SPECIALITY_INDEX_REACHED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    UNDISCH_TAC `curve_divisor_degree (k,l) (h:A->B)
        (frag_cmul (&m) (D:(B->bool)frag)) -
      &(module_dimension k (submodule_generated k (algebra_module (k,l) h)
        (curve_lspace (k,l) h (frag_cmul (&m) D)))) = g - &1` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC) in
  let ll545_dimb = prove
   (`!(KK:D ring) (FF:C ring) (t:D->C) (X:C->bool).
       field KK /\ field FF /\ ring_homomorphism (KK,FF) t
       ==> module_dimension KK
            (submodule_generated KK (algebra_module (KK,FF) t) X) =
           module_dimension (subfield_generated FF (IMAGE t (ring_carrier KK)))
            (submodule_generated
              (subfield_generated FF (IMAGE t (ring_carrier KK)))
              (algebra_module
                (subfield_generated FF (IMAGE t (ring_carrier KK)),FF) I) X)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `KS = subfield_generated FF (IMAGE (t:D->C) (ring_carrier KK))` THEN
    MP_TAC(ISPECL [`t:D->C`; `KK:D ring`; `FF:C ring`]
      RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_carrier KS = IMAGE (t:D->C) (ring_carrier KK)`
    ASSUME_TAC THENL
     [EXPAND_TAC "KS" THEN ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 KS = ring_0 (FF:C ring) /\
      !a b. a IN ring_carrier KK /\ b IN ring_carrier KK /\ (t:D->C) a = t b
            ==> a = b` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`KK:D ring`; `KS:C ring`; `t:D->C`]
          RING_HOMOMORPHISM_0) THEN
        MP_TAC(ISPECL [`KK:D ring`; `FF:C ring`; `t:D->C`]
          RING_HOMOMORPHISM_0) THEN
        ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN MESON_TAC[];
        ASM_SMT_TAC[RING_MONOMORPHISM_INJECTIVE_EQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(G:C group) V.
        submodule KK (G,(\a x. ring_mul FF ((t:D->C) a) x)) V <=>
        submodule KS (G,(\a x. ring_mul FF (I a) x)) V`
    ASSUME_TAC THENL
     [REWRITE_TAC[submodule; I_THM] THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(G:C group).
        module_span KK (G,(\a x. ring_mul FF ((t:D->C) a) x)) =
        module_span KS (G,(\a x. ring_mul FF (I a) x))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM; module_span]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!(G:C group) s.
        module_independent KK (G,(\a x. ring_mul FF ((t:D->C) a) x)) s <=>
        module_independent KS (G,(\a x. ring_mul FF (I a) x)) s`
    ASSUME_TAC THENL
     [REWRITE_TAC[module_independent; I_THM] THEN ASM_REWRITE_TAC[] THEN
      REPEAT GEN_TAC THEN AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THENL
       [MAP_EVERY X_GEN_TAC [`T0:C->bool`; `c0:C->C`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `?d. !x:C. x IN T0 ==> d x IN ring_carrier KK /\
                           (t:D->C)(d x) = c0 x`
        STRIP_ASSUME_TAC THENL
         [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`T0:C->bool`; `d:C->D`]) THEN
        ASM_SIMP_TAC[] THEN ANTS_TAC THENL
         [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
          MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
          ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
        MAP_EVERY X_GEN_TAC [`T0:C->bool`; `c0:C->D`] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`T0:C->bool`;
          `\x:C. (t:D->C)(c0 x)`]) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0]];
      ALL_TAC] THEN
    REWRITE_TAC[algebra_module; submodule_generated; module_dimension] THEN
    ASM_REWRITE_TAC[module_basis]) in
  let ll545_tr = prove
   (`!(KK:D ring) (FF:C ring) (t:D->C) (z:C).
       field_extension (KK,FF) t
       ==> (transcendental_over (KK,FF) t z <=>
            transcendental_over
             (subfield_generated FF (IMAGE t (ring_carrier KK)),FF) I z)`,
    (* Library/fieldtheory.ml *)
    MATCH_ACCEPT_TAC TRANSCENDENTAL_OVER_RANGE) in
  let ll545_agree = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (fb:C ring) (s:A->C)
      (w:B->bool) (r:B->C) (x:B) (vr:B->bool).
       field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
       ring_homomorphism(subring_generated k v,fb) s /\
       (!a. a IN v
            ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\
       x IN w /\
       transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
       extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I =
       extension_degree
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
       valuation_subring l vr /\
       (!e. e IN ring_carrier
                  (subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
            ==> (e IN vr <=> e IN w))
       ==> vr = w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `\i:1. (fb:C ring)`; `\i:1. (s:A->C)`; `\i:1. (w:B->bool)`;
      `\i:1. (r:B->C)`; `x:B`; `{one}`; `one`; `vr:B->bool`]
      REGULAR_PROLONGATIONS_EXISTS_EQ_OF_AGREE_ADJOIN) THEN
    ASM_SIMP_TAC[FINITE_SING; IN_SING; NSUM_SING; FORALL_UNWIND_THM2] THEN
    MESON_TAC[]) in
  let ll545_linv = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (D:(B->bool)frag) (m:num) (f:B)
      (V:B->bool).
       field_extension (k,l) h /\ x IN ring_carrier l /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
       (!w. curve_place (k,l) h w
            ==> dest_frag D w = max (&0) (--(curve_ord l w x))) /\
       f IN curve_lspace (k,l) h (frag_cmul (&m) D) /\
       valuation_subring l V /\ (!c. c IN ring_carrier k ==> h c IN V) /\
       ~(x IN V)
       ==> ring_mul l f (ring_inv l (ring_pow l x m)) IN V`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `(f:B) IN curve_lspace (k:A ring,l:B ring) h
                   (frag_cmul (&m) (D:(B->bool)frag))` THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `~(V = ring_carrier (l:B ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (k:A ring,l:B ring) h V` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[curve_place] THEN
      MATCH_MP_TAC VALUATION_SUBRING_FUNCTION_FIELD_DVR THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `x:B`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 (l:B ring) IN V` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `V:B->bool`;
        `ring_0 l:B`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[RING_0; CURVE_ORD_0; INT_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord (l:B ring) V x < &0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `V:B->bool`; `x:B`]
        CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(x = ring_0 (l:B ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_inv l (ring_pow l x m) = ring_0 (l:B ring)) /\
                  ring_inv l (ring_pow l x m) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_INV_EQ_0; RING_POW; RING_INV; FIELD_POW_EQ_0];
      ALL_TAC] THEN
    ASM_CASES_TAC `f = ring_0 (l:B ring)` THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `V:B->bool`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `V:B->bool`;
      `ring_mul l f (ring_inv l (ring_pow l x m)):B`]
      CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `V:B->bool`; `f:B`;
      `ring_inv l (ring_pow l x m):B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `V:B->bool`;
      `ring_pow l x m:B`] CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `V:B->bool`; `x:B`;
      `m:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DEST_FRAG_CMUL] THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `max (&0) (--curve_ord (l:B ring) V x) = --curve_ord l V x`
    SUBST1_TAC THENL
     [UNDISCH_TAC `curve_ord (l:B ring) V x < &0` THEN INT_ARITH_TAC;
      INT_ARITH_TAC]) in
  let ll545_resl = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (fb:C ring) (s:A->C)
      (t:((A#A->bool)->bool)->C) (w:B->bool) (r:B->C) (x:B)
      (D:(B->bool)frag) (Db:(C->bool)frag) (m:num) (f:B).
       field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
       ring_homomorphism
        (residue_field (subring_generated k v)
            {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t /\
       (!a. a IN v
            ==> s a = t (residue_hom (subring_generated k v)
            {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a)) /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\
       x IN w /\
       transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
       extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I =
       extension_degree
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
       (!q. curve_place (k,l) h q
            ==> dest_frag D q = max (&0) (--(curve_ord l q x))) /\
       (!q. curve_place
             (residue_field (subring_generated k v)
               {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t q
            ==> dest_frag Db q = max (&0) (--(curve_ord fb q (r x)))) /\
       f IN w /\ f IN curve_lspace (k,l) h (frag_cmul (&m) D)
       ==> r f IN
           curve_lspace
            (residue_field (subring_generated k v)
               {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t
            (frag_cmul (&m) Db)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `t:((A#A->bool)->bool)->C`]
          VALUATION_SUBRING_RESIDUE_COMPOSE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `t:((A#A->bool)->bool)->C`] VALUATION_SUBRING_RESIDUE_COMPOSE_EXTENSION)
          THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y:B. y IN w ==> y IN ring_carrier l` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
      SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C) f IN ring_carrier fb` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (f:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `f:B`; `m:num`]
      REGULAR_PROLONGATION_EXISTS_MONIC_DEG_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `vr:B->bool` THEN
      STRIP_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
          `D:(B->bool)frag`; `m:num`; `f:B`; `vr:B->bool`] ll545_lval) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
          `D:(B->bool)frag`; `m:num`; `f:B`; `vr:B->bool`] ll545_linv) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
          `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `vr:B->bool`]
          ll545_agree) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->(1->num)->A` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `ring_carrier (subfield_generated fb (IMAGE (s:A->C) v)) = IMAGE s v`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `IMAGE (s:A->C) v`)) THEN
      MATCH_MP_TAC(MESON[RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE]
       `!(j:B->C) l m. field l /\ field m /\ ring_homomorphism(l,m) j
                      ==> IMAGE j (ring_carrier l) subfield_of m`) THEN
      ASM_SMT_TAC[field_extension];
      ALL_TAC] THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_CMUL] THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN X_GEN_TAC `q:C->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`; `f:B`; `m:num`;
      `p:(1->num)->(1->num)->A`; `q:C->bool`]
      REGULAR_PROLONGATION_ORD_RESIDUE_MONIC_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `curve_place
         (residue_field (subring_generated (k:A ring) v)
            {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb)
         (t:((A#A->bool)->bool)->C) q` THEN
      REWRITE_TAC[curve_place; I_THM] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:C->bool` o check (fun th ->
      can (find_term ((=) `Db:(C->bool)frag`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `max (&0) (--(curve_ord fb q ((r:B->C) x))) =
      --(min (&0) (curve_ord fb q (r x)))`
    SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_MUL_RNEG] THEN
    SPEC_TAC(`&m * min (&0) (curve_ord fb q ((r:B->C) x))`,`u:int`) THEN
    INT_ARITH_TAC) in
  let ll545_span = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (fb:C ring) (s:A->C)
      (t:((A#A->bool)->bool)->C) (w:B->bool) (r:B->C) (x:B)
      (d:(B->bool)frag).
       field_extension (k,l) h /\ curve_over (k,l) h /\
       valuation_subring k v /\ field fb /\
       ring_homomorphism (residue_field (subring_generated k v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t /\
       (!a. a IN v ==> s a = t (residue_hom (subring_generated k v) {z | z IN
           v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a)) /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\
       x IN w /\
       transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
       ~(extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I =
         0) /\
       extension_degree
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
       extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
       d IN group_carrier (free_abelian_group {q | curve_place (k,l) h q})
       ==> module_dimension (residue_field (subring_generated k v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))})
            (submodule_generated (residue_field (subring_generated k v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))})
            (algebra_module (residue_field (subring_generated k v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t)
              {r f |f| f IN w /\ f IN curve_lspace (k,l) h d}) =
           module_dimension k
            (submodule_generated k (algebra_module (k,l) h)
              (curve_lspace (k,l) h d))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `t:((A#A->bool)->bool)->C`]
          VALUATION_SUBRING_RESIDUE_COMPOSE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `t:((A#A->bool)->bool)->C`] VALUATION_SUBRING_RESIDUE_COMPOSE_EXTENSION)
          THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated fb ((r:B->C) x INSERT IMAGE (s:A->C) v),fb) I`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0; FIELD_EXTENSION_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k)),l)
       I`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0; FIELD_EXTENSION_SUBFIELD_GENERATED;
                    field_extension];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
      ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
       {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`; `fb:C ring`;
           `t:((A#A->bool)->bool)->C`;
      `{(r:B->C) f |f| f IN w /\ f IN curve_lspace (k:A ring,l:B ring) h d}`]
      ll545_dimb) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[field_extension]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:B`;
      `curve_lspace (k:A ring,l:B ring) h d`]
      REGULAR_PROLONGATION_RESIDUE_SPAN_DIMENSION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE] THEN
      MATCH_MP_TAC CURVE_OVER_LSPACE_FINITE THEN EXISTS_TAC `x:B` THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]]) in
  let ll545_sgen = prove
   (`!(fb:C ring) (P:(C->bool)->bool) (U:(C->bool)->C) (X:C->bool).
       (!wb. P wb ==> valuation_subring fb wb /\ U wb IN wb) /\
       (!a. a IN X
            ==> a IN ring_carrier fb /\
                ?e. !wb. P wb ==> ring_mul fb a (ring_pow fb (U wb) e) IN wb)
       ==> !a. a IN ring_carrier (subring_generated fb X)
               ==> ?e. !wb. P wb
                            ==> ring_mul fb a (ring_pow fb (U wb) e) IN wb`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!wb. P wb ==> (wb:C->bool) subring_of fb` ASSUME_TAC THENL
     [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `!wb. P wb ==> (U:(C->bool)->C) wb IN ring_carrier fb`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier fb /\
           ?e. !wb. P wb
                    ==> ring_mul fb a (ring_pow fb ((U:(C->bool)->C) wb) e)
                        IN wb}
      subring_of fb`
    MP_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o SPEC `X:C->bool` o
        MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] SUBRING_GENERATED_MINIMAL)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM; RING_0; RING_1] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN REPEAT CONJ_TAC THENL
     [    EXISTS_TAC `0` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; IN_SUBRING_0];
      EXISTS_TAC `0` THEN
      ASM_SIMP_TAC[RING_POW_0; RING_MUL_LID; RING_1; IN_SUBRING_1];
      X_GEN_TAC `a:C` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `e:num`)) THEN
      ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `e:num` THEN
      ASM_SIMP_TAC[RING_MUL_LNEG; RING_POW; IN_SUBRING_NEG];
      MAP_EVERY X_GEN_TAC [`a:C`; `b:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `e1:num`))
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `e2:num`))) THEN
      ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `e1 + e2:num` THEN
      X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul fb (ring_add fb a b)
          (ring_pow fb ((U:(C->bool)->C) wb) (e1 + e2)) =
        ring_add fb
         (ring_mul fb (ring_mul fb a (ring_pow fb (U wb) e1))
                      (ring_pow fb (U wb) e2))
         (ring_mul fb (ring_mul fb b (ring_pow fb (U wb) e2))
                      (ring_pow fb (U wb) e1))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_POW_ADD] THEN
        MATCH_MP_TAC(RING_RULE
         `!r a b p q:C.
            a IN ring_carrier r /\ b IN ring_carrier r /\
            p IN ring_carrier r /\ q IN ring_carrier r
            ==> ring_mul r (ring_add r a b) (ring_mul r p q) =
                ring_add r (ring_mul r (ring_mul r a p) q)
                           (ring_mul r (ring_mul r b q) p)`) THEN
        ASM_SIMP_TAC[RING_POW];
        ASM_MESON_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_POW]];
      MAP_EVERY X_GEN_TAC [`a:C`; `b:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `e1:num`))
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `e2:num`))) THEN
      ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `e1 + e2:num` THEN
      X_GEN_TAC `wb:C->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul fb (ring_mul fb a b)
          (ring_pow fb ((U:(C->bool)->C) wb) (e1 + e2)) =
        ring_mul fb (ring_mul fb a (ring_pow fb (U wb) e1))
                    (ring_mul fb b (ring_pow fb (U wb) e2))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_POW_ADD] THEN
        MATCH_MP_TAC(RING_RULE
         `!r a b p q:C.
            a IN ring_carrier r /\ b IN ring_carrier r /\
            p IN ring_carrier r /\ q IN ring_carrier r
            ==> ring_mul r (ring_mul r a b) (ring_mul r p q) =
                ring_mul r (ring_mul r a p) (ring_mul r b q)`) THEN
        ASM_SIMP_TAC[RING_POW];
        ASM_MESON_TAC[IN_SUBRING_MUL]]]) in
  let ll545_pint = prove
   (`!(fb:C ring) (P:(C->bool)->bool) (U:(C->bool)->C) (X:C->bool) (g:C).
       (!wb. P wb ==> valuation_subring fb wb /\ U wb IN wb) /\
       (!a. a IN X
            ==> a IN ring_carrier fb /\
                ?e. !wb. P wb ==> ring_mul fb a (ring_pow fb (U wb) e) IN wb) /\
       integral_element (subring_generated fb X,fb) I g
       ==> ?E. !m wb. E <= m /\ P wb
                      ==> ring_mul fb (ring_pow fb (U wb) m) g IN wb`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`fb:C ring`; `P:(C->bool)->bool`; `U:(C->bool)->C`;
      `X:C->bool`] ll545_sgen) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!wb. P wb ==> (wb:C->bool) subring_of fb` ASSUME_TAC THENL
     [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `!wb. P wb ==> (U:(C->bool)->C) wb IN ring_carrier fb`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!wb a e d. P wb /\ a IN ring_carrier fb /\
                 ring_mul fb a (ring_pow fb ((U:(C->bool)->C) wb) e) IN wb /\
                 e <= d
                 ==> ring_mul fb a (ring_pow fb (U wb) d) IN wb`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o GEN_REWRITE_RULE I [LE_EXISTS])
          THEN
      ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_ASSOC; RING_POW] THEN
      ASM_MESON_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_element]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `p:(1->num)->C` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `p IN ring_carrier(poly_ring fb (:1)) /\
      !j. coeff j p IN ring_carrier(subring_generated fb (X:C->bool))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`fb:C ring`; `ring_carrier(subring_generated fb
         (X:C->bool))`;
        `p:(1->num)->C`] IN_POLY_RING_SUBRING_GENERATED_COEFF) THEN
      REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED;
                  SUBRING_SUBRING_GENERATED] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?e. !j wb. P wb
                 ==> ring_mul fb (coeff j p)
                      (ring_pow fb ((U:(C->bool)->C) wb) (e j)) IN wb`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC `IMAGE (e:num->num) (0..poly_deg fb (p:(1->num)->C))`
      num_FINITE) THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE; IN_NUMSEG; LE_0] THEN
    DISCH_THEN(X_CHOOSE_TAC `E:num`) THEN EXISTS_TAC `E:num` THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `wb:C->bool`] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MONIC_SUBRING_GENERATED;
      POLY_EXTEND_FROM_SUBRING_GENERATED]) THEN
    MP_TAC(ISPECL [`fb:C ring`; `wb:C->bool`; `p:(1->num)->C`;
      `ring_pow fb ((U:(C->bool)->C) wb) m`; `g:C`]
      VALUATION_SUBRING_SCALED_MONIC_ROOT) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[RING_POW] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `coeff j p IN ring_carrier (fb:C ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET]; ALL_TAC]
         THEN
    ASM_CASES_TAC `j = poly_deg fb (p:(1->num)->C)` THENL
     [UNDISCH_TAC `monic (fb:C ring) p` THEN REWRITE_TAC[monic] THEN
      ASM_REWRITE_TAC[SUB_REFL; RING_POW_0] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[RING_MUL_LID; RING_1] THEN ASM_SMT_TAC[IN_SUBRING_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN
    SUBGOAL_THEN `(e:num->num) j <= E` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `m * 1 <= m * (poly_deg fb (p:(1->num)->C) - j)` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `d:num`)) (concl th))) THEN
    EXISTS_TAC `(e:num->num) j` THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC) in
  let ll545_pole = prove
   (`!(k:A ring) (v:A->bool) (fb:C ring) (s:A->C) (t:((A#A->bool)->bool)->C)
      (y:C) (Db:(C->bool)frag) (g:C).
       valuation_subring k v /\ field fb /\
       ring_homomorphism (residue_field (subring_generated k v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t /\
       (!a. a IN v ==> s a = t (residue_hom (subring_generated k v) {z | z IN
           v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a)) /\
       y IN ring_carrier fb /\
       (!q. curve_place (residue_field (subring_generated k v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t q
            ==> dest_frag Db q = max (&0) (--(curve_ord fb q y))) /\
       integral_element (subring_generated fb (y INSERT IMAGE s v),fb) I g
       ==> ?m0. !m. m0 <= m
                    ==> g IN curve_lspace (residue_field (subring_generated k v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t
            (frag_cmul (&m) Db)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `t:((A#A->bool)->bool)->C`] VALUATION_SUBRING_RESIDUE_COMPOSE_EXTENSION)
          THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [integral_element]) THEN
    MP_TAC(ISPECL [`fb:C ring`;
      `curve_place (residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb)
            (t:((A#A->bool)->bool)->C)`;
      `\q:C->bool. if (y:C) IN q then ring_1 fb else ring_inv fb y`;
      `(y:C) INSERT IMAGE (s:A->C) v`; `g:C`] ll545_pint) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `q:C->bool` THEN REWRITE_TAC[curve_place] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
         [ASM_SMT_TAC[valuation_subring; IN_SUBRING_1];
          FIRST_ASSUM(MP_TAC o SPEC `y:C` o last o CONJUNCTS o
            GEN_REWRITE_RULE I [valuation_subring]) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_SMT_TAC[valuation_subring; IN_SUBRING_0]];
        REWRITE_TAC[FORALL_IN_INSERT] THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[] THEN EXISTS_TAC `1` THEN X_GEN_TAC `q:C->bool` THEN
          REWRITE_TAC[curve_place] THEN STRIP_TAC THEN COND_CASES_TAC THENL
           [ASM_SIMP_TAC[RING_POW_1; RING_1; RING_MUL_RID];
            SUBGOAL_THEN `~(y = ring_0 (fb:C ring))` ASSUME_TAC THENL
             [ASM_SMT_TAC[valuation_subring; IN_SUBRING_0]; ALL_TAC] THEN
            ASM_SIMP_TAC[RING_POW_1; RING_INV; FIELD_MUL_RINV] THEN
            ASM_SMT_TAC[valuation_subring; IN_SUBRING_1]];
          FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) && rhs(concl th) = `IMAGE (s:A->C) v`)) THEN
          REWRITE_TAC[FORALL_IN_IMAGE] THEN GEN_TAC THEN DISCH_TAC THEN
          CONJ_TAC THENL
           [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE];
            ALL_TAC] THEN
          EXISTS_TAC `0` THEN X_GEN_TAC `q:C->bool` THEN
          REWRITE_TAC[curve_place; RING_POW_0] THEN STRIP_TAC THEN
          ASM_SMT_TAC[RING_MUL_RID; ring_homomorphism; SUBSET;
                        FUN_IN_IMAGE]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `E:num`) THEN EXISTS_TAC `E:num` THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_CMUL] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `g = ring_0 (fb:C ring)` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `dest_frag (Db:(C->bool)frag) q = max (&0) (--(curve_ord fb q y))`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `q:C->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `valuation_subring fb (q:C->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[curve_place]; ALL_TAC] THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_LID] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`; `fb:C ring`;
            `t:((A#A->bool)->bool)->C`;
        `q:C->bool`; `g:C`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC INT_LE_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y = ring_0 (fb:C ring))` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; IN_SUBRING_0]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 <= curve_ord fb q
             (ring_mul fb (ring_pow fb (ring_inv fb y) m) (g:C))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`; `fb:C ring`;
            `t:((A#A->bool)->bool)->C`;
        `q:C->bool`;
        `ring_mul (fb:C ring) (ring_pow fb (ring_inv fb (y:C)) m) (g:C)`]
        CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`; `fb:C ring`;
            `t:((A#A->bool)->bool)->C`;
      `q:C->bool`; `ring_pow (fb:C ring) (ring_inv fb (y:C)) m`; `g:C`]
          CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_POW_EQ_0; FIELD_INV_EQ_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`; `fb:C ring`;
            `t:((A#A->bool)->bool)->C`;
      `q:C->bool`; `ring_inv (fb:C ring) (y:C)`; `m:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`; `fb:C ring`;
            `t:((A#A->bool)->bool)->C`;
      `q:C->bool`; `y:C`] CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`; `fb:C ring`;
            `t:((A#A->bool)->bool)->C`;
      `q:C->bool`; `y:C`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `max (&0) (--(curve_ord fb q (y:C))) = --(curve_ord fb q y)`
    SUBST1_TAC THENL [ASM_INT_ARITH_TAC; INT_ARITH_TAC]) in
  let ll545_fg = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B).
       field_extension (k,l) h /\ x IN ring_carrier l /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
       ==> finitely_generated_extension (k,l) h`,
    (* FLT/curvecurve.ml *)
    ACCEPT_TAC FUNCTION_FIELD_FINITELY_GENERATED) in
  let ll545_xtr = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (fb:C ring) (s:A->C)
      (w:B->bool) (r:B->C) (x:B).
       field_extension (k,l) h /\ algebraically_closed_field k /\ field fb /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\
       transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x)
       ==> transcendental_over (k,l) h x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_prolongation])
        THEN
    REWRITE_TAC[transcendental_over] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      ALGEBRAIC_OVER_ALGEBRAICALLY_CLOSED) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
    THEN SUBGOAL_THEN `(c:A) IN v` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->C) c IN ring_carrier fb` ASSUME_TAC THENL
     [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->C) c IN ring_carrier(subfield_generated fb (IMAGE s v))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:C->C`; `subfield_generated fb (IMAGE (s:A->C) v)`;
      `fb:C ring`; `(s:A->C) c`] ALGEBRAIC_OVER_IMAGE) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; I_THM] THEN
    UNDISCH_TAC
     `transcendental_over (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       ((r:B->C)((h:A->B) c))` THEN
    ASM_SIMP_TAC[transcendental_over]) in
  let ll545_subeq = prove
   (`!r (M:B group#(A->B->B)) u v.
          field r /\ module r M /\ submodule r M u /\ submodule r M v /\
          u SUBSET v /\
          finitely_generated_module r (submodule_generated r M v) /\
          module_dimension r (submodule_generated r M v) <=
          module_dimension r (submodule_generated r M u)
          ==> u = v`,
    (* Library/vectorspaces.ml *)
    ACCEPT_TAC SUBMODULE_EQ_BY_DIMENSION_GEN) in
  let ll545_one = prove
   (`!(KK:D ring) (FF:C ring) (j:D->C) (y:C) (Eb:(C->bool)frag).
       algebraically_closed_field KK /\ field_extension (KK,FF) j /\
       curve_over (KK,FF) j /\ transcendental_over (KK,FF) j y /\
       finite_extension
        (subfield_generated FF (y INSERT IMAGE j (ring_carrier KK)),FF) I /\
       Eb IN group_carrier (free_abelian_group {q | curve_place (KK,FF) j q}) /\
       (!q. curve_place (KK,FF) j q
            ==> dest_frag Eb q = max (&0) (--(curve_ord FF q y)))
       ==> (!m. &m * &(extension_degree
                        (subfield_generated FF
                          (y INSERT IMAGE j (ring_carrier KK)),FF) I) +
                &1 - &(curve_speciality_index (KK,FF) j frag_0) <=
                &(module_dimension KK
                   (submodule_generated KK (algebra_module (KK,FF) j)
                     (curve_lspace (KK,FF) j (frag_cmul (&m) Eb)))):int) /\
           (?m1. !m. m1 <= m
                     ==> &(module_dimension KK
                            (submodule_generated KK (algebra_module (KK,FF) j)
                              (curve_lspace (KK,FF) j (frag_cmul (&m)
                                  Eb)))):int =
                         &m * &(extension_degree
                                 (subfield_generated FF
                                   (y INSERT IMAGE j (ring_carrier KK)),FF) I) +
                         &1 - &(curve_speciality_index (KK,FF) j frag_0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier FF` ASSUME_TAC THENL
     [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
    MP_TAC(ISPECL [`KK:D ring`; `FF:C ring`; `j:D->C`; `y:C`]
      CURVE_LSPACE_ZERO_DIMENSION_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `perfect_field (KK:D ring) /\ finitely_generated_extension (KK,FF)
         (j:D->C)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
      MATCH_MP_TAC ll545_fg THEN EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`KK:D ring`; `FF:C ring`; `j:D->C`] ll545_rr) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!m. frag_cmul (&m) (Eb:(C->bool)frag) IN
          group_carrier (free_abelian_group {q | curve_place (KK,FF) (j:D->C)
              q})`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(Eb:(C->bool)frag) IN
        group_carrier (free_abelian_group {q | curve_place (KK,FF) (j:D->C) q})`
      THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`KK:D ring`; `FF:C ring`; `j:D->C`; `y:C`;
      `Eb:(C->bool)frag`] CURVE_POLE_DIVISOR_DEGREE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `m:num` THEN ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_CMUL] THEN
      MP_TAC(ISPEC `curve_speciality_index (KK,FF) (j:D->C)
                      (frag_cmul (&m) Eb)` INT_POS) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`KK:D ring`; `FF:C ring`; `j:D->C`; `y:C`]
      CURVE_PLACE_POLE_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:C->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`KK:D ring`; `FF:C ring`; `j:D->C`; `Eb:(C->bool)frag`;
      `q0:C->bool`] ll545_big) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INT_ARITH `!x:int. &0 <= max (&0) x`] THEN ASM_INT_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_TAC `m1:num`)] THEN
    EXISTS_TAC `m1:num` THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_CMUL] THEN INT_ARITH_TAC) in
  let ll545_chart = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (fb:C ring) (s:A->C) t
      (w:B->bool) (r:B->C) (x:B).
       field_extension (k,l) h /\ algebraically_closed_field k /\
       curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
       ring_homomorphism
        (residue_field (subring_generated k v)
            {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t /\
       curve_over
        (residue_field (subring_generated k v)
            {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t /\
       (!a. a IN v
            ==> s a = t (residue_hom (subring_generated k v)
            {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a)) /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\
       x IN w /\
       transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
       ~(extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I =
         0) /\
       extension_degree
        (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
       extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
       curve_speciality_index
        (residue_field (subring_generated k v)
            {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t
                frag_0 =
       curve_speciality_index (k,l) h frag_0
       ==> !g. integral_element
                 (subring_generated fb (r x INSERT IMAGE s v),fb) I g
                ==> ?f. f IN w /\
                        integral_element
                         (subring_generated l
                           (x INSERT IMAGE h (ring_carrier k)),l) I f /\
                        r f = g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `t:((A#A->bool)->bool)->C`]
          VALUATION_SUBRING_RESIDUE_COMPOSE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `t:((A#A->bool)->bool)->C`] VALUATION_SUBRING_RESIDUE_COMPOSE_EXTENSION)
          THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
        VALUATION_SUBRING_RESIDUE_FIELD_ALGEBRAICALLY_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!y:B. y IN w ==> y IN ring_carrier l` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
      SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (r:B->C) x IN ring_carrier fb`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated fb ((r:B->C) x INSERT IMAGE (s:A->C) v),fb) I`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0; FIELD_EXTENSION_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k)),l)
       I`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[EXTENSION_DEGREE_EQ_0; FIELD_EXTENSION_SUBFIELD_GENERATED;
                    field_extension];
      ALL_TAC] THEN
    SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) x` ASSUME_TAC THENL
     [MATCH_MP_TAC ll545_xtr THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `fb:C ring`; `s:A->C`; `w:B->bool`;
        `r:B->C`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `transcendental_over (residue_field (subring_generated (k:A
        ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t ((r:B->C)
            x)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`; `fb:C ring`;
            `t:((A#A->bool)->bool)->C`;
        `(r:B->C) x`] ll545_tr) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated fb ((r:B->C) x INSERT
          IMAGE (t:((A#A->bool)->bool)->C) (ring_carrier (residue_field
              (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}))),fb) I`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      CURVE_POLE_DIVISOR_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`; `fb:C ring`;
            `t:((A#A->bool)->bool)->C`;
      `(r:B->C) x`] CURVE_POLE_DIVISOR_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Db:(C->bool)frag` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
      `D:(B->bool)frag`] ll545_one) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lo" o CONJUNCT1) THEN
    MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`; `fb:C ring`;
            `t:((A#A->bool)->bool)->C`;
      `(r:B->C) x`; `Db:(C->bool)frag`] ll545_one) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:num` (LABEL_TAC "hi") o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `t:((A#A->bool)->bool)->C`; `(r:B->C) x`; `Db:(C->bool)frag`]
      ll545_pole) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `g:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `m0:num`) THEN
    SUBGOAL_THEN
     `(g:C) IN curve_lspace (residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t
            (frag_cmul (&(m0 + m1)) Db)`
    ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_cmul (&(m0 + m1)) (D:(B->bool)frag) IN
        group_carrier (free_abelian_group {q | curve_place (k,l) (h:A->B) q}) /\
      frag_cmul (&(m0 + m1)) (Db:(C->bool)frag) IN
        group_carrier (free_abelian_group {q | curve_place (residue_field
            (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t q})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(D:(B->bool)frag) IN
          group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B)
              w})`;
        UNDISCH_TAC `(Db:(C->bool)frag) IN
          group_carrier (free_abelian_group {w | curve_place (residue_field
              (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t w})`]
      THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      SMT_TAC[FRAG_SUPPORT_CMUL; SUBSET_TRANS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{(r:B->C) f |f| f IN w /\
             f IN curve_lspace (k,l) (h:A->B) (frag_cmul (&(m0 + m1)) D)} =
      curve_lspace (residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t
            (frag_cmul (&(m0 + m1)) Db)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))}`;
        `algebra_module (residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb)
            (t:((A#A->bool)->bool)->C)`] ll545_subeq) THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[field_extension];
        MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
          `fb:C ring`; `s:A->C`; `t:((A#A->bool)->bool)->C`; `w:B->bool`;
          `r:B->C`;
          `curve_lspace (k,l) (h:A->B) (frag_cmul (&(m0 + m1)) D)`]
          ll545_rsub) THEN
        ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
        MATCH_MP_TAC CURVE_LSPACE_SUBMODULE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `f:B` THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
          `fb:C ring`; `s:A->C`; `t:((A#A->bool)->bool)->C`; `w:B->bool`;
          `r:B->C`; `x:B`; `D:(B->bool)frag`; `Db:(C->bool)frag`;
          `m0 + m1:num`; `f:B`] ll545_resl) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC CURVE_OVER_LSPACE_FINITE THEN EXISTS_TAC `(r:B->C) x` THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
          `fb:C ring`; `s:A->C`; `t:((A#A->bool)->bool)->C`; `w:B->bool`;
          `r:B->C`; `x:B`; `frag_cmul (&(m0 + m1)) (D:(B->bool)frag)`]
          ll545_span) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
        REMOVE_THEN "hi" (MP_TAC o SPEC `m0 + m1:num`) THEN
        REMOVE_THEN "lo" (MP_TAC o SPEC `m0 + m1:num`) THEN
        REWRITE_TAC[ARITH_RULE `m1 <= m0 + m1:num`] THEN
        DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(g:C) IN curve_lspace (residue_field (subring_generated (k:A ring) v)
        {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t
            (frag_cmul (&(m0 + m1)) Db)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f:B` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ll545_lint THEN
    MAP_EVERY EXISTS_TAC [`D:(B->bool)frag`; `m0 + m1:num`] THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (fb:C ring) (s:A->C) t
       (w:B->bool) (r:B->C) (x:B).
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ valuation_subring k v /\ field fb /\
        ring_homomorphism
         (residue_field (subring_generated k v)
             {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t /\
        curve_over
         (residue_field (subring_generated k v)
             {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t /\
        (!a. a IN v
             ==> s a = t (residue_hom (subring_generated k v)
             {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))} a)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN w /\
        transcendental_over (subfield_generated fb (IMAGE s v),fb) I (r x) /\
        ~(extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I =
          0) /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I =
        extension_degree (subfield_generated fb (r x INSERT IMAGE s v),fb) I /\
        curve_speciality_index
         (residue_field (subring_generated k v)
             {z | z IN v /\ (z = ring_0 k \/ ~(ring_inv k z IN v))},fb) t
                 frag_0 =
        curve_speciality_index (k,l) h frag_0
        ==> (!g. integral_element
                  (subring_generated fb (r x INSERT IMAGE s v),fb) I g
                 ==> ?f. f IN w /\
                         integral_element
                          (subring_generated l
                            (x INSERT IMAGE h (ring_carrier k)),l) I f /\
                         r f = g) /\
            (!g. integral_element
                  (subring_generated fb (ring_inv fb (r x) INSERT IMAGE s v),fb)
                  I g
                 ==> ?f. f IN w /\
                         integral_element
                          (subring_generated l
                            (ring_inv l x INSERT IMAGE h (ring_carrier k)),l)
                          I f /\
                         r f = g)`,
    MP_TAC ll545_chart THEN
    DISCH_THEN(fun chart -> REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
        `t:((A#A->bool)->bool)->C`; `w:B->bool`; `r:B->C`; `x:B`] chart) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `t:((A#A->bool)->bool)->C`; `w:B->bool`; `r:B->C`; `ring_inv l x:B`]
     chart)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `t:((A#A->bool)->bool)->C`; `w:B->bool`; `r:B->C`; `x:B`]
      REGULAR_PROLONGATION_TRANSCENDENTAL_RESIDUE_INV) THEN ASM_REWRITE_TAC[]
          THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\
                  IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l /\
                  field (l:B ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `regular_prolongation (k:A ring,l:B ring) h v
                      (fb:C ring,s:A->C) (w:B->bool,r:B->C)` THEN
        UNDISCH_TAC `(x:B) IN w` THEN
        SIMP_TAC[regular_prolongation; valuation_subring] THEN
        SMT_TAC[SUBSET; subring_of];
        CONJ_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
            CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [field_extension] o
            check (fun th -> concl th = `field_extension (k:A ring,l:B ring)
                h`))
          THEN SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
          MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
          ASM_SMT_TAC[field_extension]]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_INSERT_INV] THEN ASM_REWRITE_TAC[]);;
