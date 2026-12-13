(* ========================================================================= *)
(* The annulus pair of a node: two attached annuli from node coordinates.    *)
(*                                                                           *)
(* On top of FLT/curvenodeengine.ml (the node engine: evaluation,            *)
(* injectivity and order lemmas for node coordinates x, y, u with x * y =    *)
(* h(pw)^e0 * u over two regular prolongations (w1,r1) and (w2,r2) of the    *)
(* valuation subring v) and FLT/curveattached.ml (curve_annulus_attached     *)
(* and its slope lemmas, over the annuli curve_annulus of                    *)
(* FLT/curveannulus.ml).                                                     *)
(*                                                                           *)
(* Main statement: CURVE_NODE_EXISTS_ANNULUS_PAIR_ATTACHED (the annulus      *)
(* (S,y,pw^e0), the twisted annulus (S,t,pw^e0) with t = x * inv u, t * y =  *)
(* h(pw^e0), and the attached clauses of both branches).                     *)
(*                                                                           *)
(* General lemmas: the end hypotheses REGULAR_PROLONGATION_SMUL_CONST_INV,   *)
(* CURVE_EXISTS_EVAL_EQ_0_OF_ISUM_POS, CURVE_NODE_END_NO_UNIT_VALUE,         *)
(* CURVE_NODE_END_BRANCH_CROSS, CURVE_NODE_END_VALUES_UNIT,                  *)
(* CURVE_NODE_END_SLOPE_LAW and CURVE_NODE_END_UNIT_PRINCIPLE, and the       *)
(* annulus lemmas CURVE_NODE_ANNULUS_PARAM_Y, CURVE_NODE_ANNULUS_TWIST_DATA  *)
(* and CURVE_NODE_ANNULUS_PARAM_TWIST.                                       *)
(* ========================================================================= *)

needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/matroids.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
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
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "FLT/curvenodeengine.ml";;
needs "FLT/curveattached.ml";;

let curvenodeannulus_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The end hypotheses of a node                                              *)
(* ------------------------------------------------------------------------- *)

(* If g in w has residue 0 and h c * g lies in w with a nonzero residue,     *)
(* then c is nonzero, c is not in v and ring_inv k c is in v.                *)
let REGULAR_PROLONGATION_SMUL_CONST_INV = prove
 (`!(k:A ring) (l:B ring) h v (fb:C ring) s w r g c.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        g IN w /\ r g = ring_0 fb /\ c IN ring_carrier k /\
        ring_mul l (h c) g IN w /\ ~(r(ring_mul l (h c) g) = ring_0 fb)
        ==> ~(c = ring_0 k) /\ ~(c IN v) /\ ring_inv k c IN v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[field_extension; regular_prolongation] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `w subring_of (l:B ring)` ASSUME_TAC THENL
  [UNDISCH_TAC `valuation_subring (l:B ring) w` THEN
   SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
  [UNDISCH_TAC `ring_monomorphism(k:A ring,l:B ring) h` THEN
   SIMP_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier l` ASSUME_TAC THENL
  [UNDISCH_TAC `w subring_of (l:B ring)` THEN
   REWRITE_TAC[subring_of; SUBSET] THEN
   DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN w /\ y IN w
          ==> (r:B->C)(ring_mul l x y) = ring_mul fb (r x) (r y)`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subring_generated (l:B ring) w`; `fb:C ring`; `r:B->C`]
     RING_HOMOMORPHISM_MUL) THEN
   ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
   REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C)(ring_0 l) = ring_0 fb` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subring_generated (l:B ring) w`; `fb:C ring`; `r:B->C`]
     RING_HOMOMORPHISM_0) THEN
   ASM_REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c = ring_0(k:A ring))` ASSUME_TAC THENL
  [DISCH_THEN SUBST_ALL_TAC THEN
   UNDISCH_TAC
    `~((r:B->C)(ring_mul l ((h:A->B)(ring_0 k)) g) = ring_0 fb)` THEN
   ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism(k:A ring,l:B ring) h`); RING_MUL_LZERO];
   ALL_TAC] THEN
  SUBGOAL_THEN `~(c IN (v:A->bool))` ASSUME_TAC THENL
  [DISCH_TAC THEN
   UNDISCH_TAC `~((r:B->C)(ring_mul l ((h:A->B) c) g) = ring_0 fb)` THEN
   REWRITE_TAC[] THEN
   SUBGOAL_THEN `(h:A->B) c IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `(r:B->C)((h:A->B) c) IN ring_carrier fb` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (r:B->C) w = ring_carrier fb` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
   MP_TAC(SPECL [`(h:A->B) c`; `g:B`] (ASSUME
    `!x y. x IN w /\ y IN w
           ==> (r:B->C)(ring_mul l x y) = ring_mul fb (r x) (r y)`)) THEN
   ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   DISCH_THEN SUBST1_TAC THEN
   FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> concl th =
     `(r:B->C) g = ring_0 fb`)) THEN
   MATCH_MP_TAC RING_MUL_RZERO THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `valuation_subring (k:A ring) v` THEN
  REWRITE_TAC[valuation_subring] THEN
  DISCH_THEN(MP_TAC o SPEC `c:A` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

(* If f is nonzero, lies in every place of a set S of degree-1 places and    *)
(* the sum of its orders over S is at least 1, then f evaluates to 0 at some *)
(* place of S.                                                               *)
let CURVE_EXISTS_EVAL_EQ_0_OF_ISUM_POS = prove
 (`!k l (h:A->B) (S:(B->bool)->bool) f.
        field_extension (k,l) h /\ f IN ring_carrier l /\ ~(f = ring_0 l) /\
        (!P. P IN S ==> curve_place (k,l) h P /\
                        curve_place_degree (k,l) h P = 1 /\ f IN P) /\
        &1 <= isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f)
        ==> ?P. P IN S /\ curve_eval (k,l) h P f = ring_0 k`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM; DE_MORGAN_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `{P | P IN S /\ ~(curve_ord l P (f:B) = &0)} = {}`
  ASSUME_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
   X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[TAUT `~(a /\ ~b) <=> a ==> b`] THEN
   DISCH_TAC THEN
   SUBGOAL_THEN
    `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1 /\
     (f:B) IN P`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `~(curve_eval (k,l) (h:A->B) P f = ring_0 k)` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
   ASM_SIMP_TAC[CURVE_EVAL_EQ_0] THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
     CURVE_PLACE_MEM_ORD) THEN
   ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
   ALL_TAC] THEN
  UNDISCH_TAC
   `&1 <= isum {P | P IN S /\ ~(curve_ord l P (f:B) = &0)}
              (\P. curve_ord l P f)` THEN
  ASM_REWRITE_TAC[ISUM_CLAUSES] THEN INT_ARITH_TAC);;

(* Let z in nn have residue 0 on the second branch, a nonzero residue on the *)
(* first and nonzero non-unit values on S. Then every G in nn with the same  *)
(* residue pattern has value 0 or a non-unit value at each place of S.       *)
let CURVE_NODE_END_NO_UNIT_VALUE = prove
 (`!(k:A ring) (l:B ring) h v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2
    (S:(B->bool)->bool) nn z G P0.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     (!P. P IN S
          ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
            b IN v /\ ~(b = ring_0 k)
            ==> ?n c. c IN v /\ ring_pow k a n = ring_mul k b c) /\
     z IN nn /\ r2 z = ring_0 fb2 /\ ~(r1 z = ring_0 fb1) /\
     (!P. P IN S
          ==> ~(curve_eval (k,l) h P z = ring_0 k) /\
              ~(ring_inv k (curve_eval (k,l) h P z) IN v)) /\
     G IN nn /\ r2 G = ring_0 fb2 /\ ~(r1 G = ring_0 fb1) /\ P0 IN S
     ==> curve_eval (k,l) h P0 G = ring_0 k \/
         ~(ring_inv k (curve_eval (k,l) h P0 G) IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\
                ring_homomorphism(k,l) (h:A->B)` STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
   ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w1:B->bool) subring_of l /\
                (w2:B->bool) subring_of l` STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `valuation_subring (k:A ring) v`;
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
                   (w1,r1)`;
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)`] THEN
   SIMP_TAC[regular_prolongation; valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(G:B) IN w1 /\ G IN w2 /\ (!P. P IN S ==> G IN P) /\
                (z:B) IN w1 /\ z IN w2 /\ (!P. P IN S ==> z IN P)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`; `G:B`]
    REGULAR_PROLONGATION_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`; `z:B`]
    REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  (* MK1 *)
  MP_TAC(ASSUME `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)`) THEN
  REWRITE_TAC[regular_prolongation] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `G:B` th) THEN MP_TAC(SPEC `z:B` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`; `G:B`; `e:A`]
    REGULAR_PROLONGATION_SMUL_CONST_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`; `z:B`; `e':A`]
    REGULAR_PROLONGATION_SMUL_CONST_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. ring_mul k (ring_pow k (e:A) n)
                              (ring_pow k (ring_inv k e) n) = ring_1 k`
  ASSUME_TAC THENL
  [GEN_TAC THEN ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV;
                             RING_POW_ONE]; ALL_TAC] THEN
  (* MK2 *)
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_inv k (e:A)`; `ring_inv k (e':A)`] o
    check (fun th -> is_forall(concl th) &&
           type_of(fst(dest_forall(concl th))) = `:A`)) THEN
  ANTS_TAC THENL
  [ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT; FIELD_INV_EQ_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
  [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k (ring_pow k (e:A) t) c = e'` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`k:A ring`; `ring_pow k (e:A) t`;
     `ring_pow k (ring_inv k (e:A)) t`; `c:A`; `e':A`]
     (prove
       (`!(k:A ring) a1 a2 c e'.
          field k /\ a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
          c IN ring_carrier k /\ e' IN ring_carrier k /\
          ~(e' = ring_0 k) /\
          ring_mul k a1 a2 = ring_1 k /\ a2 = ring_mul k (ring_inv k e') c
          ==> ring_mul k a1 c = e'`,
        REPEAT STRIP_TAC THEN FIELD_TAC))) THEN
   DISCH_THEN MATCH_MP_TAC THEN
   REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
   ASM_SIMP_TAC[RING_POW; RING_INV];
   ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) e IN ring_carrier l /\ h e' IN ring_carrier l /\
                h c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) e' = ring_0 l)` ASSUME_TAC THENL
  [UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
   REWRITE_TAC[field_extension; ring_monomorphism] THEN STRIP_TAC THEN
   DISCH_TAC THEN UNDISCH_TAC `~(e':A = ring_0 k)` THEN REWRITE_TAC[] THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN
   ASM_REWRITE_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism(k:A ring,l:B ring) h`)];
   ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (ring_pow l ((h:A->B) e) t) (h c) = h e'`
  ASSUME_TAC THENL
  [UNDISCH_TAC `ring_mul k (ring_pow k (e:A) t) c = e'` THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN
   ASM_SIMP_TAC[RING_POW;
     MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism(k:A ring,l:B ring) h`);
     MATCH_MP RING_HOMOMORPHISM_POW
       (ASSUME `ring_homomorphism(k:A ring,l:B ring) h`)];
   ALL_TAC] THEN
  (* MK3 *)
  SUBGOAL_THEN `ring_mul l (ring_pow l (G:B) t) (ring_inv l z) IN w2`
  ASSUME_TAC THENL
  [SUBGOAL_THEN
    `ring_mul l (ring_pow l (G:B) t) (ring_inv l z) =
     ring_mul l (ring_mul l (ring_pow l (ring_mul l ((h:A->B) e) G) t)
                            (ring_inv l (ring_mul l (h e') z))) (h c)`
   SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW] THEN
    MATCH_MP_TAC
     (prove
       (`!(l:B ring) X Y b z u.
          field l /\ X IN ring_carrier l /\ Y IN ring_carrier l /\
          b IN ring_carrier l /\ z IN ring_carrier l /\
          u IN ring_carrier l /\
          ~(b = ring_0 l) /\ ~(z = ring_0 l) /\ ring_mul l X u = b
          ==> ring_mul l Y (ring_inv l z) =
              ring_mul l (ring_mul l (ring_mul l X Y)
                                     (ring_inv l (ring_mul l b z))) u`,
        REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
   MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)` THEN
    REWRITE_TAC[regular_prolongation] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_mul l ((h:A->B) e') z` o el 4 o
               CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)` THEN
    REWRITE_TAC[regular_prolongation] THEN
    DISCH_THEN(MP_TAC o SPEC `c:A` o el 1 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[]];
   ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (z:B) IN w1` ASSUME_TAC THENL
  [UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
                   (w1,r1)` THEN
   REWRITE_TAC[regular_prolongation] THEN
   DISCH_THEN(MP_TAC o SPEC `z:B` o el 4 o CONJUNCTS) THEN
   ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN S ==> (P:B->bool) subring_of l /\ ring_inv l (z:B) IN P`
  ASSUME_TAC THENL
  [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
   SUBGOAL_THEN `curve_place (k,l) (h:A->B) P /\
                 curve_place_degree (k,l) h P = 1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
   CONJ_TAC THENL
   [UNDISCH_TAC `curve_place (k:A ring,l:B ring) h P` THEN
    SIMP_TAC[curve_place; valuation_subring];
    SUBGOAL_THEN `curve_ord l P (z:B) = &0` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `z:B`]
       CURVE_EVAL_EQ_0) THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `z:B`]
       CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
     ASM_SIMP_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `z:B`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[]];
   ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (ring_pow l (G:B) t) (ring_inv l z) IN nn`
  ASSUME_TAC THENL
  [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
   MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
   ALL_TAC] THEN
  (* MK5 *)
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) P0 /\
                curve_place_degree (k,l) h P0 = 1` STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (ring_pow l (G:B) t) (ring_inv l z) IN P0`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` ASSUME_TAC THENL
  [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) P0 G IN v /\ curve_eval (k,l) h P0 z IN v /\
    curve_eval (k,l) h P0 (ring_mul l (ring_pow l G t) (ring_inv l z)) IN v`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k
     (curve_eval (k,l) (h:A->B) P0 (ring_mul l (ring_pow l G t)
                                              (ring_inv l z)))
     (curve_eval (k,l) h P0 z) =
    ring_pow k (curve_eval (k,l) h P0 G) t`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P0:B->bool`; `G:B`;
     `t:num`] CURVE_EVAL_POW) THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P0:B->bool`;
     `ring_mul l (ring_pow l (G:B) t) (ring_inv l z)`; `z:B`]
     CURVE_EVAL_MUL) THEN
   ASM_SIMP_TAC[] THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   AP_TERM_TAC THEN
   MATCH_MP_TAC
    (prove
      (`!(l:B ring) Y z.
         field l /\ Y IN ring_carrier l /\ z IN ring_carrier l /\
         ~(z = ring_0 l)
         ==> ring_mul l (ring_mul l Y (ring_inv l z)) z = Y`,
       REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
   ASM_SIMP_TAC[RING_POW];
   ALL_TAC] THEN
  (* MK6 *)
  ASM_CASES_TAC `curve_eval (k,l) (h:A->B) P0 G = ring_0 k` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k (curve_eval (k,l) (h:A->B) P0 z) IN v` MP_TAC THENL
  [ALL_TAC; ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k (curve_eval (k,l) (h:A->B) P0 G) t)
      (ring_pow k (ring_inv k (curve_eval (k,l) h P0 G)) t) = ring_1 k`
  ASSUME_TAC THENL
  [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV; RING_POW_ONE];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (curve_eval (k,l) (h:A->B) P0 z) =
    ring_mul k
     (curve_eval (k,l) h P0 (ring_mul l (ring_pow l G t) (ring_inv l z)))
     (ring_pow k (ring_inv k (curve_eval (k,l) h P0 G)) t)`
  SUBST1_TAC THENL
  [MATCH_MP_TAC
    (prove
      (`!(k:A ring) a1 a2 y x.
         field k /\ a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
         y IN ring_carrier k /\ x IN ring_carrier k /\
         ring_mul k a1 a2 = ring_1 k /\ ring_mul k y x = a1
         ==> ring_inv k x = ring_mul k y a2`,
       REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
   EXISTS_TAC `ring_pow k (curve_eval (k,l) (h:A->B) P0 G) t` THEN
   REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
   ASM_SIMP_TAC[RING_POW; RING_INV];
   ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW]);;

(* If moreover z has order 1 on the first branch, no such G has order 0      *)
(* there.                                                                    *)
let CURVE_NODE_END_BRANCH_CROSS = prove
 (`!(k:A ring) (l:B ring) h v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2
    (x1:C->bool) (x2:D->bool) (S:(B->bool)->bool) nn z G.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place_degree (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 = 1 /\
     (!P. P IN S
          ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN nn
          ==> (~(r1 f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~(r2 f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f))) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
            b IN v /\ ~(b = ring_0 k)
            ==> ?n c. c IN v /\ ring_pow k a n = ring_mul k b c) /\
     z IN nn /\ r2 z = ring_0 fb2 /\ ~(r1 z = ring_0 fb1) /\
     curve_ord fb1 x1 (r1 z) = &1 /\
     (!P. P IN S
          ==> ~(curve_eval (k,l) h P z = ring_0 k) /\
              ~(ring_inv k (curve_eval (k,l) h P z) IN v)) /\
     G IN nn /\ r2 G = ring_0 fb2 /\ ~(r1 G = ring_0 fb1) /\
     curve_ord fb1 x1 (r1 G) = &0
     ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\
                ring_homomorphism(k,l) (h:A->B)` STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
   ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w1:B->bool) subring_of l /\
                (w2:B->bool) subring_of l` STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `valuation_subring (k:A ring) v`;
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
                   (w1,r1)`;
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)`] THEN
   SIMP_TAC[regular_prolongation; valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated l w1,fb1) (r1:B->C) /\
                ring_homomorphism(subring_generated l w2,fb2) (r2:B->D)`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[regular_prolongation]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
    `fb1:C ring`; `I:C->C`; `x1:C->bool`] CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (subfield_generated fb1 (IMAGE (s1:A->C) v),
                                 fb1) I` ASSUME_TAC THENL
  [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FIELD_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x y. x IN w1 /\ y IN w1
                ==> (r1:B->C)(ring_add l x y) = ring_add fb1 (r1 x) (r1 y)`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subring_generated (l:B ring) w1`; `fb1:C ring`;
     `r1:B->C`] RING_HOMOMORPHISM_ADD) THEN
   ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
   REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN w2 /\ y IN w2
                ==> (r2:B->D)(ring_add l x y) = ring_add fb2 (r2 x) (r2 y)`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subring_generated (l:B ring) w2`; `fb2:D ring`;
     `r2:B->D`] RING_HOMOMORPHISM_ADD) THEN
   ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
   REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(G:B) IN w1 /\ G IN w2 /\ (!P. P IN S ==> G IN P) /\
                (z:B) IN w1 /\ z IN w2 /\ (!P. P IN S ==> z IN P)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`; `G:B`]
    REGULAR_PROLONGATION_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`; `z:B`]
    REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(r1:B->C) G IN ring_carrier fb1 /\ r1 G IN x1` STRIP_ASSUME_TAC
  THENL
  [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
     `fb1:C ring`; `I:C->C`; `x1:C->bool`; `(r1:B->C) G`]
     CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
   ASM_SIMP_TAC[INT_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(curve_eval (subfield_generated fb1 (IMAGE (s1:A->C) v),fb1) I x1
       ((r1:B->C) G) = ring_0 fb1)` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
     `fb1:C ring`; `I:C->C`; `x1:C->bool`; `(r1:B->C) G`]
     CURVE_EVAL_EQ_0) THEN
   ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
   REWRITE_TAC[INT_ARITH `~(&1:int <= &0)`] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (subfield_generated fb1 (IMAGE (s1:A->C) v),fb1) I x1
       ((r1:B->C) G) IN IMAGE s1 v` ASSUME_TAC THENL
  [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
     check (fun th -> is_eq(concl th) &&
                      rand(concl th) = `IMAGE (s1:A->C) v`)) THEN
   REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
SUBGOAL_THEN
    `ring_neg fb1 (curve_eval (subfield_generated fb1 (IMAGE (s1:A->C) v),
                               fb1) I x1 ((r1:B->C) G)) IN IMAGE s1 v`
  MP_TAC THENL
  [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
     check (fun th -> is_eq(concl th) &&
                      rand(concl th) = `IMAGE (s1:A->C) v`)) THEN
   SUBST1_TAC(SYM(ISPECL [`fb1:C ring`; `IMAGE (s1:A->C) v`]
     (el 3 (CONJUNCTS SUBFIELD_GENERATED)))) THEN
   MATCH_MP_TAC RING_NEG THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
   ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
    ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `curve_eval (subfield_generated fb1 (IMAGE (s1:A->C) v),fb1) I x1
       ((r1:B->C) G) IN ring_carrier fb1` ASSUME_TAC THENL
  [UNDISCH_TAC
    `curve_eval (subfield_generated fb1 (IMAGE (s1:A->C) v),fb1) I x1
       ((r1:B->C) G) IN IMAGE s1 v` THEN
   REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((s1:A->C) a = ring_0 fb1)` ASSUME_TAC THENL
  [UNDISCH_TAC
    `(s1:A->C) a =
     ring_neg fb1 (curve_eval (subfield_generated fb1 (IMAGE s1 v),fb1)
                     I x1 ((r1:B->C) G))` THEN
   DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_NEG_EQ_0]; ALL_TAC] THEN
SUBGOAL_THEN `~(a:A = ring_0 k) /\ ring_inv k a IN v /\
                ~((s2:A->D) a = ring_0 fb2)` STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
     `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
     REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
     `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
     REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
   REWRITE_TAC[ASSUME `field_extension (k:A ring,l:B ring) h`;
     ASSUME `valuation_subring (k:A ring) v`;
     ASSUME `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1) (w1,r1)`;
     ASSUME `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
               (w2,r2)`] THEN
   DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 ->
     MP_TAC(SPEC `a:A` (last(CONJUNCTS th1))) THEN
     MP_TAC(SPEC `a:A` (last(CONJUNCTS th2))))) THEN
   REWRITE_TAC[ASSUME `(a:A) IN v`;
               ASSUME `~((s1:A->C) a = ring_0 fb1)`] THEN
   MESON_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN `!P. P IN S
                    ==> (s1:A->C)(curve_eval (k,l) (h:A->B) P G) = ring_0 fb1`
  ASSUME_TAC THENL
  [X_GEN_TAC `P0:B->bool` THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
     `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
     `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
     `S:(B->bool)->bool`; `nn:B->bool`; `z:B`; `G:B`; `P0:B->bool`]
     CURVE_NODE_END_NO_UNIT_VALUE) THEN
   ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P0 G IN v` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
   ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
  [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!P. P IN S ==> (P:B->bool) subring_of l /\ (h:A->B) a IN P`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
     CURVE_PLACE_IMP) THEN
   ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l G ((h:A->B) a) IN nn /\
    (r1:B->C)(ring_add l G (h a)) = ring_add fb1 (r1 G) (s1 a) /\
    (r2:B->D)(ring_add l G (h a)) = s2 a`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[RING_ADD_LZERO; IN_SUBRING_ADD] THEN
   REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_ADD THEN
   ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN S
        ==> curve_eval (k,l) (h:A->B) P (ring_add l G (h a)) =
            ring_add k (curve_eval (k,l) h P G) a`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `curve_place (k,l) (h:A->B) P /\
                 curve_place_degree (k,l) h P = 1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
   ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_CONST]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `(s1:A->C) a`)) THEN
  SUBGOAL_THEN
   `(s1:A->C) a IN ring_carrier (subfield_generated fb1 (IMAGE s1 v)) /\
    s1 a IN ring_carrier fb1 /\ s1 a IN x1`
  STRIP_ASSUME_TAC THENL
  [SUBGOAL_THEN
    `(s1:A->C) a IN ring_carrier (subfield_generated fb1 (IMAGE s1 v))`
   ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o
      check (fun th -> is_eq(concl th) &&
                       rand(concl th) = `IMAGE (s1:A->C) v`)) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   ASM_SIMP_TAC[] THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `(s1:A->C) a` o check (fun th ->
     is_forall(concl th) &&
     type_of(fst(dest_forall(concl th))) = `:C` &&
     can (find_term ((=) `x1:C->bool`)) (concl th))) THEN
   ASM_REWRITE_TAC[I_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_add fb1 ((r1:B->C) G) ((s1:A->C) a) = ring_0 fb1)
    ==> &1 <= curve_ord fb1 x1 (ring_add fb1 (r1 G) (s1 a))`
  ASSUME_TAC THENL
  [DISCH_TAC THEN
   MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
     `fb1:C ring`; `I:C->C`; `x1:C->bool`;
     `ring_add fb1 ((r1:B->C) G) ((s1:A->C) a)`] CURVE_EVAL_EQ_0) THEN
   ASM_SIMP_TAC[IN_SUBRING_ADD; SUBFIELD_GENERATED] THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN
   MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
     `fb1:C ring`; `I:C->C`; `x1:C->bool`; `(r1:B->C) G`; `(s1:A->C) a`]
     CURVE_EVAL_ADD) THEN
   MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
     `fb1:C ring`; `I:C->C`; `x1:C->bool`; `(s1:A->C) a`]
     CURVE_EVAL_CONST) THEN
   ASM_REWRITE_TAC[I_THM; SUBFIELD_GENERATED] THEN
   DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
   FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
     is_eq(concl th) && rand(concl th) = `(s1:A->C) a`)) THEN
   ASM_SIMP_TAC[RING_ADD_RNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `(s1:A->C)(ring_0 k) = ring_0 fb1` ASSUME_TAC THENL
  [ASM_SMT_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN nn /\ ~((r1:B->C) f = ring_0 fb1) /\
        ~((r2:B->D) f = ring_0 fb2) /\ &1 <= curve_ord fb1 x1 (r1 f)
        ==> ?P. P IN S /\ curve_eval (k,l) (h:A->B) P f = ring_0 k`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN
   MATCH_MP_TAC CURVE_EXISTS_EVAL_EQ_0_OF_ISUM_POS THEN
   SUBGOAL_THEN `(f:B) IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P)`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
     `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`; `f:B`]
     REGULAR_PROLONGATION_NONZERO) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   SUBGOAL_THEN
    `isum {P | P IN S /\ ~(curve_ord l P (f:B) = &0)}
          (\P. curve_ord l P f) =
     curve_ord fb1 x1 ((r1:B->C) f) + curve_ord fb2 x2 ((r2:B->D) f)`
   SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `&0 <= curve_ord fb2 x2 ((r2:B->D) f)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
   FIRST [ASM_INT_ARITH_TAC; ASM_SMT_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_add l G ((h:A->B) a) IN w1 /\ ring_add l G (h a) IN w2 /\
                (!P. P IN S ==> ring_add l G (h a) IN P)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `ring_add fb1 ((r1:B->C) G) ((s1:A->C) a) = ring_0 fb1`
  THENL
  [SUBGOAL_THEN `ring_mul l ((h:A->B) a) z IN w1 /\ ring_mul l (h a) z IN w2 /\
                 (!P. P IN S ==> ring_mul l (h a) z IN P)`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY GEN_TAC THEN TRY DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN
    `ring_add l (ring_add l G ((h:A->B) a)) (ring_mul l (h a) z) IN nn /\
     (r1:B->C)(ring_add l (ring_add l G (h a)) (ring_mul l (h a) z)) =
     ring_mul fb1 (s1 a) (r1 z) /\
     (r2:B->D)(ring_add l (ring_add l G (h a)) (ring_mul l (h a) z)) =
     s2 a`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
     MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[];
     ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL];
     ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO]];
    ALL_TAC] THEN
   SUBGOAL_THEN `~(ring_mul fb1 ((s1:A->C) a) ((r1:B->C) z) = ring_0 fb1)`
   ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
   SUBGOAL_THEN
    `curve_ord fb1 x1 (ring_mul fb1 ((s1:A->C) a) ((r1:B->C) z)) = &1`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
      `fb1:C ring`; `I:C->C`; `x1:C->bool`; `(s1:A->C) a`; `(r1:B->C) z`]
      CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
      `fb1:C ring`; `I:C->C`; `x1:C->bool`; `(s1:A->C) a`]
      CURVE_ORD_CONST) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
   FIRST_ASSUM(MP_TAC o
     SPEC `ring_add l (ring_add l G ((h:A->B) a)) (ring_mul l (h a) z)` o
     check (fun th -> is_forall(concl th) &&
                      is_exists(rand(snd(dest_forall(concl th)))))) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[INT_LE_REFL]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `P0:B->bool` STRIP_ASSUME_TAC) THEN
   SUBGOAL_THEN `curve_place (k,l) (h:A->B) P0 /\
                 curve_place_degree (k,l) h P0 = 1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P0 G IN v /\
                 curve_eval (k,l) h P0 z IN v /\
                 (s1:A->C)(curve_eval (k,l) h P0 z) = ring_0 fb1`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   UNDISCH_TAC
    `curve_eval (k,l) (h:A->B) P0
      (ring_add l (ring_add l G (h a)) (ring_mul l (h a) z)) = ring_0 k` THEN
   ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_MUL; CURVE_EVAL_CONST] THEN
   DISCH_THEN(MP_TAC o AP_TERM `s1:A->C`) THEN
   ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; RING_ADD_LZERO;
                RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL];
   FIRST_ASSUM(MP_TAC o SPEC `ring_add l G ((h:A->B) a)` o
     check (fun th -> is_forall(concl th) &&
                      is_exists(rand(snd(dest_forall(concl th)))))) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `P0:B->bool` STRIP_ASSUME_TAC) THEN
   SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P0 G IN v` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `ring_add k (curve_eval (k,l) (h:A->B) P0 G) a = ring_0 k`
   MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o AP_TERM `s1:A->C`) THEN
   ASM_SIMP_TAC[RING_ADD_LZERO]]);;

(* For g in w1 with a nonzero residue of order 0 and order 0 at every place  *)
(* of S, every value of g on S is a unit of v.                               *)
let CURVE_NODE_END_VALUES_UNIT = prove
 (`!(k:A ring) (l:B ring) h v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2
    (x1:C->bool) (x2:D->bool) (S:(B->bool)->bool) nn z g P.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place_degree (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 = 1 /\
     (!P. P IN S
          ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN nn
          ==> (~(r1 f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~(r2 f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f))) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
            b IN v /\ ~(b = ring_0 k)
            ==> ?n c. c IN v /\ ring_pow k a n = ring_mul k b c) /\
     z IN nn /\ r2 z = ring_0 fb2 /\ ~(r1 z = ring_0 fb1) /\
     curve_ord fb1 x1 (r1 z) = &1 /\
     (!P. P IN S
          ==> ~(curve_eval (k,l) h P z = ring_0 k) /\
              ~(ring_inv k (curve_eval (k,l) h P z) IN v)) /\
     g IN w1 /\ ~(r1 g = ring_0 fb1) /\ curve_ord fb1 x1 (r1 g) = &0 /\
     (!P. P IN S ==> curve_ord l P g = &0) /\ P IN S
     ==> curve_eval (k,l) h P g IN v /\
         ~(curve_eval (k,l) h P g = ring_0 k) /\
         ring_inv k (curve_eval (k,l) h P g) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\
                ring_homomorphism(k,l) (h:A->B)` STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
   ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w1:B->bool) subring_of l /\
                (w2:B->bool) subring_of l` STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `valuation_subring (k:A ring) v`;
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
                   (w1,r1)`;
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)`] THEN
   SIMP_TAC[regular_prolongation; valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated l w1,fb1) (r1:B->C) /\
                ring_homomorphism(subring_generated l w2,fb2) (r2:B->D)`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[regular_prolongation]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
    `fb1:C ring`; `I:C->C`; `x1:C->bool`] CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (subfield_generated fb1 (IMAGE (s1:A->C) v),
                                 fb1) I` ASSUME_TAC THENL
  [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FIELD_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x y. x IN w1 /\ y IN w1
                ==> (r1:B->C)(ring_add l x y) = ring_add fb1 (r1 x) (r1 y)`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subring_generated (l:B ring) w1`; `fb1:C ring`;
     `r1:B->C`] RING_HOMOMORPHISM_ADD) THEN
   ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
   REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN w2 /\ y IN w2
                ==> (r2:B->D)(ring_add l x y) = ring_add fb2 (r2 x) (r2 y)`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subring_generated (l:B ring) w2`; `fb2:D ring`;
     `r2:B->D`] RING_HOMOMORPHISM_ADD) THEN
   ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
   REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`; `g:B`]
    REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`; `g:B`]
    REGULAR_PROLONGATION_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(r1:B->C) g IN ring_carrier fb1` ASSUME_TAC THENL
  [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!Q. Q IN S ==> (g:B) IN Q /\ ring_inv l g IN Q`
  ASSUME_TAC THENL
  [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `g:B`]
     CURVE_PLACE_UNIT_ORD) THEN
   ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((r1:B->C)(ring_inv l g) = ring_0 fb1) /\
                curve_ord fb1 x1 (r1 (ring_inv l (g:B))) = &0`
  STRIP_ASSUME_TAC THENL
  [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_INV_EQ_0] THEN
   MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
     `fb1:C ring`; `I:C->C`; `x1:C->bool`; `(r1:B->C) g`]
     CURVE_ORD_INV) THEN
   ASM_SIMP_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  (* VK1 *)
  MP_TAC(ASSUME `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)`) THEN
  REWRITE_TAC[regular_prolongation] THEN
  DISCH_THEN(MP_TAC o SPEC `g:B` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
    `ring_mul l ((h:A->B) d) g`] REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) d IN ring_carrier l` ASSUME_TAC THENL
  [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) d = ring_0 l)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `~(ring_mul l ((h:A->B) d) g = ring_0 l)` THEN
   ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `~((h:A->B) d = ring_0 l)` THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (ring_mul l ((h:A->B) d) g) IN w2` ASSUME_TAC THENL
  [UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)` THEN
   REWRITE_TAC[regular_prolongation] THEN
   DISCH_THEN(MP_TAC o SPEC `ring_mul l ((h:A->B) d) g` o el 4 o
              CONJUNCTS) THEN
   ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l (g:B) =
    ring_mul l ((h:A->B) d) (ring_inv l (ring_mul l (h d) g))`
  ASSUME_TAC THENL
  [MATCH_MP_TAC
    (prove
      (`!(l:B ring) a g.
         field l /\ a IN ring_carrier l /\ g IN ring_carrier l /\
         ~(a = ring_0 l) /\ ~(g = ring_0 l)
         ==> ring_inv l g = ring_mul l a (ring_inv l (ring_mul l a g))`,
       REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (d:A) IN v
    ==> (g:B) = ring_mul l ((h:A->B) (ring_inv k d)) (ring_mul l (h d) g)`
  ASSUME_TAC THENL
  [DISCH_TAC THEN
   MATCH_MP_TAC
    (prove
      (`!(l:B ring) a b g.
         field l /\ a IN ring_carrier l /\ b IN ring_carrier l /\
         g IN ring_carrier l /\ ring_mul l b a = ring_1 l
         ==> g = ring_mul l b (ring_mul l a g)`,
       REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
   ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV] THEN
   CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV];
                   ALL_TAC] THEN
   ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism(k:A ring,l:B ring) h`)); RING_INV] THEN
   ASM_SIMP_TAC[FIELD_MUL_LINV] THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (fun th -> is_imp(concl th) &&
    is_eq(rand(concl th)) && lhs(rand(concl th)) = `g:B`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `ring_inv l (g:B)`)) THEN
  ASM_CASES_TAC `(d:A) IN v` THENL
  [ASM_CASES_TAC `ring_inv k (d:A) IN v` THENL
   [SUBGOAL_THEN `(g:B) IN w2 /\ ring_inv l g IN w2` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        is_eq(rand(concl th)) && rand(rand(concl th)) = `g:B`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `ring_inv l (g:B)`)) THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[]];
     ALL_TAC] THEN
    SUBGOAL_THEN `(g:B) IN nn /\ ring_inv l g IN nn` STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P /\
                  curve_place_degree (k,l) h P = 1 /\ (g:B) IN P`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P (ring_inv l g) =
                  ring_inv k (curve_eval (k,l) h P g)` ASSUME_TAC THENL
    [MATCH_MP_TAC CURVE_EVAL_INV THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
    [ASM_SMT_TAC[];
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `g:B`]
       CURVE_EVAL_EQ_0) THEN
     ASM_SIMP_TAC[] THEN REWRITE_TAC[INT_ARITH `~(&1:int <= &0)`] THEN
     MESON_TAC[];
     FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
       is_comb(lhs(concl th)) && rand(lhs(concl th)) = `ring_inv l (g:B)`)) THEN
     ASM_SMT_TAC[]];
    SUBGOAL_THEN `(s2:A->D) d = ring_0 fb2` ASSUME_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (g:B) IN w2 /\ (r2:B->D)(ring_inv l g) = ring_0 fb2`
    STRIP_ASSUME_TAC THENL
    [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
       rand(concl th) = `ring_inv l (g:B)`)) THEN
     ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l (g:B) IN nn` ASSUME_TAC THENL
    [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
      `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
      `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
      `z:B`; `ring_inv l (g:B)`] CURVE_NODE_END_BRANCH_CROSS) THEN
    ASM_REWRITE_TAC[]];
   SUBGOAL_THEN `ring_inv k (d:A) IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k:A ring) v` THEN
    REWRITE_TAC[valuation_subring] THEN
    DISCH_THEN(MP_TAC o SPEC `d:A` o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `(s2:A->D)(ring_inv k d) = ring_0 fb2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT; RING_INV]; ALL_TAC] THEN
   SUBGOAL_THEN `(g:B) IN w2 /\ (r2:B->D) g = ring_0 fb2` STRIP_ASSUME_TAC
   THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      is_eq(rand(concl th)) && rand(rand(concl th)) = `g:B`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
   SUBGOAL_THEN `(g:B) IN nn` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
     `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
     `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
     `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
     `z:B`; `g:B`] CURVE_NODE_END_BRANCH_CROSS) THEN
   ASM_REWRITE_TAC[]]);;

(* The slope law: for f in w1 with a nonzero residue and order 0 on S, the   *)
(* value of f times the value of z to the power minus the residue order of f *)
(* is a unit of v at each place of S.                                        *)
let CURVE_NODE_END_SLOPE_LAW = prove
 (`!(k:A ring) (l:B ring) h v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2
    (x1:C->bool) (x2:D->bool) (S:(B->bool)->bool) nn z f P.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place_degree (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 = 1 /\
     (!P. P IN S
          ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN nn
          ==> (~(r1 f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~(r2 f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f))) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
            b IN v /\ ~(b = ring_0 k)
            ==> ?n c. c IN v /\ ring_pow k a n = ring_mul k b c) /\
     z IN nn /\ r2 z = ring_0 fb2 /\ ~(r1 z = ring_0 fb1) /\
     curve_ord fb1 x1 (r1 z) = &1 /\
     (!P. P IN S
          ==> ~(curve_eval (k,l) h P z = ring_0 k) /\
              ~(ring_inv k (curve_eval (k,l) h P z) IN v)) /\
     f IN w1 /\ ~(r1 f = ring_0 fb1) /\
     (!P. P IN S ==> curve_ord l P f = &0) /\ P IN S
     ==> let c = ring_mul k (curve_eval (k,l) h P f)
                   (group_zpow (unit_group k) (curve_eval (k,l) h P z)
                     (--(curve_ord fb1 x1 (r1 f)))) in
         c IN v /\ ~(c = ring_0 k) /\ ring_inv k c IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\
                ring_homomorphism(k,l) (h:A->B)` STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
   ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w1:B->bool) subring_of l /\
                (w2:B->bool) subring_of l` STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `valuation_subring (k:A ring) v`;
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
                   (w1,r1)`;
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)`] THEN
   SIMP_TAC[regular_prolongation; valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated l w1,fb1) (r1:B->C) /\
                ring_homomorphism(subring_generated l w2,fb2) (r2:B->D)`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[regular_prolongation]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
    `fb1:C ring`; `I:C->C`; `x1:C->bool`] CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (subfield_generated fb1 (IMAGE (s1:A->C) v),
                                 fb1) I` ASSUME_TAC THENL
  [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FIELD_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x y. x IN w1 /\ y IN w1
                ==> (r1:B->C)(ring_add l x y) = ring_add fb1 (r1 x) (r1 y)`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subring_generated (l:B ring) w1`; `fb1:C ring`;
     `r1:B->C`] RING_HOMOMORPHISM_ADD) THEN
   ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
   REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN w2 /\ y IN w2
                ==> (r2:B->D)(ring_add l x y) = ring_add fb2 (r2 x) (r2 y)`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subring_generated (l:B ring) w2`; `fb2:D ring`;
     `r2:B->D`] RING_HOMOMORPHISM_ADD) THEN
   ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
   REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `(z:B) IN w1 /\ z IN w2 /\ (!Q. Q IN S ==> z IN Q)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`; `f:B`]
    REGULAR_PROLONGATION_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`; `z:B`]
    REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!Q. Q IN S ==> curve_ord l Q (z:B) = &0` ASSUME_TAC THENL
  [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
   SUBGOAL_THEN `curve_place (k,l) (h:A->B) Q /\
                 curve_place_degree (k,l) h Q = 1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `z:B`]
     CURVE_EVAL_EQ_0) THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `z:B`]
     CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
   ASM_SIMP_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`; `z:B`;
    `--(curve_ord fb1 x1 ((r1:B->C) f))`] REGULAR_PROLONGATION_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `z:B`; `--(curve_ord fb1 x1 ((r1:B->C) f))`]
    UNIT_GROUP_ZPOW_FIELD) THEN
  MP_TAC(ISPECL [`fb1:C ring`; `(r1:B->C) z`;
    `--(curve_ord fb1 x1 ((r1:B->C) f))`] UNIT_GROUP_ZPOW_FIELD) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(r1:B->C) f IN ring_carrier fb1 /\ r1 z IN ring_carrier fb1`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* SL1 *)
  SUBGOAL_THEN
   `ring_mul l (f:B) (group_zpow (unit_group l) z
      (--(curve_ord fb1 x1 ((r1:B->C) f)))) IN w1 /\
    ~(r1 (ring_mul l f (group_zpow (unit_group l) z
      (--(curve_ord fb1 x1 (r1 f))))) = ring_0 fb1) /\
    curve_ord fb1 x1 (r1 (ring_mul l f (group_zpow (unit_group l) z
      (--(curve_ord fb1 x1 (r1 f)))))) = &0`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
   MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
     `fb1:C ring`; `I:C->C`; `x1:C->bool`; `(r1:B->C) f`;
     `group_zpow (unit_group fb1) ((r1:B->C) z)
        (--(curve_ord fb1 x1 (r1 f)))`] CURVE_ORD_MUL) THEN
   MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
     `fb1:C ring`; `I:C->C`; `x1:C->bool`; `(r1:B->C) z`;
     `--(curve_ord fb1 x1 ((r1:B->C) f))`] CURVE_ORD_ZPOW) THEN
   ASM_SIMP_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN S
        ==> curve_ord l Q (ring_mul l (f:B) (group_zpow (unit_group l) z
              (--(curve_ord fb1 x1 ((r1:B->C) f))))) = &0`
  ASSUME_TAC THENL
  [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
   SUBGOAL_THEN `curve_place (k,l) (h:A->B) Q` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `f:B`;
     `group_zpow (unit_group l) (z:B) (--(curve_ord fb1 x1 ((r1:B->C) f)))`]
     CURVE_ORD_MUL) THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `z:B`;
     `--(curve_ord fb1 x1 ((r1:B->C) f))`] CURVE_ORD_ZPOW) THEN
   ASM_SIMP_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  (* SL2 *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
      `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
      `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
      `z:B`;
      `ring_mul l (f:B) (group_zpow (unit_group l) z
         (--(curve_ord fb1 x1 ((r1:B->C) f))))`; `P:B->bool`]
     CURVE_NODE_END_VALUES_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) P /\
                curve_place_degree (k,l) h P = 1` STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B) IN P /\
                group_zpow (unit_group l) z
                  (--(curve_ord fb1 x1 ((r1:B->C) f))) IN P`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
      CURVE_PLACE_IN_IFF_ORD_NONNEG);
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
      `group_zpow (unit_group l) (z:B) (--(curve_ord fb1 x1 ((r1:B->C) f)))`]
      CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `z:B`;
      `--(curve_ord fb1 x1 ((r1:B->C) f))`] CURVE_ORD_ZPOW)] THEN
   ASM_SIMP_TAC[INT_MUL_RZERO; INT_LE_REFL]; ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_ZPOW]);;

(* The unit principle of curve_annulus for the parameter z on the domain S.  *)
let CURVE_NODE_END_UNIT_PRINCIPLE = prove
 (`!(k:A ring) (l:B ring) h v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2
    (x1:C->bool) (x2:D->bool) (S:(B->bool)->bool) nn z.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place_degree (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 = 1 /\
     (!P. P IN S
          ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN nn
          ==> (~(r1 f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~(r2 f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f))) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
            b IN v /\ ~(b = ring_0 k)
            ==> ?n c. c IN v /\ ring_pow k a n = ring_mul k b c) /\
     z IN nn /\ r2 z = ring_0 fb2 /\ ~(r1 z = ring_0 fb1) /\
     curve_ord fb1 x1 (r1 z) = &1 /\
     (!P. P IN S
          ==> ~(curve_eval (k,l) h P z = ring_0 k) /\
              ~(ring_inv k (curve_eval (k,l) h P z) IN v))
     ==> (!f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
              (!P. P IN S ==> curve_ord l P f = &0)
              ==> ?m c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                        !P. P IN S
                            ==> let u = ring_mul k
                                         (ring_mul k (curve_eval (k,l) h P f)
                                                     (ring_inv k c))
                                         (group_zpow (unit_group k)
                                           (curve_eval (k,l) h P z) (--m)) in
                                u IN v /\ ~(u = ring_0 k) /\
                                ring_inv k u IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\
                ring_homomorphism(k,l) (h:A->B)` STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
   ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w1:B->bool) subring_of l /\
                (w2:B->bool) subring_of l` STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `valuation_subring (k:A ring) v`;
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
                   (w1,r1)`;
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)`] THEN
   SIMP_TAC[regular_prolongation; valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated l w1,fb1) (r1:B->C) /\
                ring_homomorphism(subring_generated l w2,fb2) (r2:B->D)`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[regular_prolongation]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
    `fb1:C ring`; `I:C->C`; `x1:C->bool`] CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (subfield_generated fb1 (IMAGE (s1:A->C) v),
                                 fb1) I` ASSUME_TAC THENL
  [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FIELD_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x y. x IN w1 /\ y IN w1
                ==> (r1:B->C)(ring_add l x y) = ring_add fb1 (r1 x) (r1 y)`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subring_generated (l:B ring) w1`; `fb1:C ring`;
     `r1:B->C`] RING_HOMOMORPHISM_ADD) THEN
   ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
   REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN w2 /\ y IN w2
                ==> (r2:B->D)(ring_add l x y) = ring_add fb2 (r2 x) (r2 y)`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subring_generated (l:B ring) w2`; `fb2:D ring`;
     `r2:B->D`] RING_HOMOMORPHISM_ADD) THEN
   ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
   REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  MP_TAC(ASSUME `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
                   (w1,r1)`) THEN
  REWRITE_TAC[regular_prolongation] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
    `ring_mul l ((h:A->B) d) f`] REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) d IN ring_carrier l` ASSUME_TAC THENL
  [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) d = ring_0 l)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `~(ring_mul l ((h:A->B) d) f = ring_0 l)` THEN
   ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `~((h:A->B) d = ring_0 l)` THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!Q. Q IN S ==> curve_ord l Q (ring_mul l ((h:A->B) d) f) = &0`
  ASSUME_TAC THENL
  [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
   SUBGOAL_THEN `curve_place (k,l) (h:A->B) Q` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
     `(h:A->B) d`; `f:B`] CURVE_ORD_MUL) THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `d:A`]
     CURVE_ORD_CONST) THEN
   ASM_SIMP_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `curve_ord fb1 x1 ((r1:B->C)(ring_mul l ((h:A->B) d) f))` THEN
  EXISTS_TAC `ring_inv k (d:A)` THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
      `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
      `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
      `z:B`; `ring_mul l ((h:A->B) d) f`; `P:B->bool`]
     CURVE_NODE_END_SLOPE_LAW) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) P /\
                curve_place_degree (k,l) h P = 1` STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B) IN P /\ (h:A->B) d IN P` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
      CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (curve_eval (k,l) (h:A->B) P f) (ring_inv k (ring_inv k d)) =
    curve_eval (k,l) h P (ring_mul l (h d) f)`
  SUBST1_TAC THENL
  [ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_CONST; RING_INV_INV;
                FIELD_UNIT] THEN
   MATCH_MP_TAC RING_MUL_SYM THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two annuli of a node                                                  *)
(* ------------------------------------------------------------------------- *)

(* The first annulus: (S,y,pw^e0) is an annulus.                             *)
let CURVE_NODE_ANNULUS_PARAM_Y = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (c0:A->bool) (pw:A)
    (x:B) (y:B) (u:B) (e0:num).
     algebraically_closed_field k /\
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN nn
          ==> (~(r1 f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~(r2 f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f))) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\ local_ring(subring_generated l n0) /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     c0 subring_of k /\ c0 SUBSET v /\ (!c. c IN c0 ==> h c IN n0) /\
     pw IN c0 /\ ~(pw = ring_0 k) /\ DVR(subring_generated k c0) /\
     (!d. d IN c0
          ==> ((d = ring_0 k \/ ~(ring_inv k d IN v)) <=>
               ?d'. d' IN c0 /\ d = ring_mul k pw d')) /\
     (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
            b IN v /\ ~(b = ring_0 k)
            ==> ?n c. c IN v /\ ring_pow k a n = ring_mul k b c) /\
     curve_place_degree (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 = 1 /\
     curve_place_degree (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 = 1 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> curve_annulus (k,l) h v (S,y,ring_pow k pw e0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(pw:A) IN ring_carrier k /\ (h:A->B) pw IN n0 /\ pw IN v`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET; subring_of]; ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
      `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
      `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
      `n0:B->bool`; `pw:A`; `x:B`; `y:B`; `u:B`; `e0:num`] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC])
   [CURVE_NODE_ENGINE_EVAL_Y_ADMISSIBLE; CURVE_NODE_ENGINE_EXISTS_EVAL_EQ;
    CURVE_NODE_ENGINE_EVAL_INJECTIVE; CURVE_NODE_ENGINE_ORD_SUB_EVAL_EQ_1] THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\
                (v:A->bool) subring_of k /\ (w1:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
    SIMP_TAC[field_extension];
    UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
    SIMP_TAC[field_extension];
    UNDISCH_TAC `valuation_subring (k:A ring) v` THEN
    SIMP_TAC[valuation_subring];
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
                   (w1,r1)` THEN
    SIMP_TAC[regular_prolongation; valuation_subring]];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  REWRITE_TAC[ASSUME `field_extension (k:A ring,l:B ring) h`;
     ASSUME `valuation_subring (k:A ring) v`;
     ASSUME `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
               (w1,r1)`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ring_inv k (pw:A) IN v)` ASSUME_TAC THENL
  [SUBGOAL_THEN `pw = ring_0 k \/ ~(ring_inv k (pw:A) IN v)` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pw:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `c0:A->bool`)) (concl th) &&
      can (find_term ((=) `pw:A`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `ring_1 k:A` THEN ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID];
    ASM_REWRITE_TAC[]];
   ALL_TAC] THEN
  SUBGOAL_THEN `!f:B. f IN n0 ==> f IN w1 /\ f IN ring_carrier l`
  ASSUME_TAC THENL
  [X_GEN_TAC `f:B` THEN DISCH_TAC THEN
   SUBGOAL_THEN `(f:B) IN w1` ASSUME_TAC THENL
   [MP_TAC(SPEC `f:B` (REWRITE_RULE[SUBSET]
      (ASSUME `(n0:B->bool) SUBSET nn`))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   SMT_TAC[ASSUME `(w1:B->bool) subring_of l`; subring_of; SUBSET;
             ASSUME `(f:B) IN w1`]; ALL_TAC] THEN
  SUBGOAL_THEN `~(e0 = 0)` ASSUME_TAC THENL
  [DISCH_THEN SUBST_ALL_TAC THEN
   SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l /\
                 (u:B) IN ring_carrier l /\ (x:B) IN w1`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
    [ACCEPT_TAC(CONJUNCT2(MP (SPEC `x:B` (ASSUME
       `!f:B. f IN n0 ==> f IN w1 /\ f IN ring_carrier l`))
       (ASSUME `(x:B) IN n0`)));
     ACCEPT_TAC(CONJUNCT2(MP (SPEC `y:B` (ASSUME
        `!f:B. f IN n0 ==> f IN w1 /\ f IN ring_carrier l`))
        (ASSUME `(y:B) IN n0`)));
     ACCEPT_TAC(CONJUNCT2(MP (SPEC `u:B` (ASSUME
        `!f:B. f IN n0 ==> f IN w1 /\ f IN ring_carrier l`))
        (ASSUME `(u:B) IN n0`)));
     ACCEPT_TAC(CONJUNCT1(MP (SPEC `x:B` (ASSUME
        `!f:B. f IN n0 ==> f IN w1 /\ f IN ring_carrier l`))
        (ASSUME `(x:B) IN n0`)))];
    ALL_TAC] THEN
   SUBGOAL_THEN `ring_mul l (x:B) y = u` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ring_mul l (x:B) y`)) THEN
    REWRITE_TAC[ring_pow] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_LID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `~(x:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(u:B = ring_0 l)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_mul l (x:B) y = u`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      concl th = `x:B = ring_0 l`)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `ring_mul l (y:B) (ring_inv l u) IN n0` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `ring_inv l (x:B) = ring_mul l y (ring_inv l u)` ASSUME_TAC
   THENL
   [MATCH_MP_TAC
     (prove
       (`!(l:B ring) x y u.
          field l /\ x IN ring_carrier l /\ y IN ring_carrier l /\
          u IN ring_carrier l /\ ~(u = ring_0 l) /\ ring_mul l x y = u
          ==> ring_inv l x = ring_mul l y (ring_inv l u)`,
        REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `ring_inv l (x:B) IN w1` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      concl th = `ring_inv l (x:B) = ring_mul l y (ring_inv l u)`)) THEN
    ACCEPT_TAC(CONJUNCT1(MP (SPEC `ring_mul l (y:B) (ring_inv l u)` (ASSUME
       `!f:B. f IN n0 ==> f IN w1 /\ f IN ring_carrier l`))
       (ASSUME `ring_mul l (y:B) (ring_inv l u) IN n0`)));
    ALL_TAC] THEN
   UNDISCH_TAC `(r1:B->C) x = ring_0 fb1` THEN
   UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
                  (w1,r1)` THEN
   REWRITE_TAC[regular_prolongation] THEN
   DISCH_THEN(MP_TAC o SPEC `x:B` o el 4 o CONJUNCTS) THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==> curve_place (k,l) (h:A->B) P /\
                  curve_place_degree (k,l) h P = 1`
  ASSUME_TAC THENL
  [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
   FIRST_ASSUM(fun siff -> MP_TAC(EQ_MP (SPEC `P:B->bool` siff)
     (ASSUME `(P:B->bool) IN S`))) THEN
   REPEAT(FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(P:B->bool) IN S`))) THEN
   SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==> (y:B) IN P` ASSUME_TAC THENL
  [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
   FIRST_ASSUM(fun siff -> MP_TAC(EQ_MP (SPEC `P:B->bool` siff)
     (ASSUME `(P:B->bool) IN S`))) THEN
   MESON_TAC[ASSUME `(y:B) IN n0`]; ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==>
       ~(curve_eval (k,l) (h:A->B) P y = ring_0 k) /\
       ~(ring_inv k (curve_eval (k,l) h P y) IN v)` ASSUME_TAC THENL
  [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
   REPEAT(FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(P:B->bool) IN S`))) THEN
   SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN nn` ASSUME_TAC THENL
  [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(n0:B->bool) SUBSET nn`)) THEN
   FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~((r1:B->C) y = ring_0 fb1)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) y) = &1` THEN
   FIRST_ASSUM(SUBST1_TAC o check (fun th ->
     concl th = `(r1:B->C) y = ring_0 fb1`)) THEN
   REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[curve_annulus] THEN
  CONJ_TAC THENL
  [MESON_TAC[ASSUME `!P:B->bool. P IN S ==> curve_place (k,l) (h:A->B) P /\
                  curve_place_degree (k,l) h P = 1`]; ALL_TAC] THEN
  CONJ_TAC THENL
  [ACCEPT_TAC(CONJUNCT2(MP (SPEC `y:B` (ASSUME
     `!f:B. f IN n0 ==> f IN w1 /\ f IN ring_carrier l`))
     (ASSUME `(y:B) IN n0`))); ALL_TAC] THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC IN_SUBRING_POW THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   ALL_TAC] THEN
  CONJ_TAC THENL
  [DISJ2_TAC THEN DISCH_TAC THEN
   UNDISCH_TAC `~(ring_inv k (pw:A) IN v)` THEN REWRITE_TAC[] THEN
   SUBGOAL_THEN `ring_inv k (pw:A) =
      ring_mul k (ring_inv k (ring_pow k pw e0)) (ring_pow k pw (e0 - 1))`
   SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_pow k (pw:A) e0 = ring_mul k pw (ring_pow k pw (e0 - 1))`
    SUBST1_TAC THENL
    [REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN AP_TERM_TAC THEN
     UNDISCH_TAC `~(e0 = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC (prove
     (`!(k:A ring) a b.
         field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
         ~(a = ring_0 k) /\ ~(b = ring_0 k)
         ==> ring_inv k a = ring_mul k (ring_inv k (ring_mul k a b)) b`,
      REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
    REPEAT CONJ_TAC THENL
    [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
     MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
     FIRST_ASSUM ACCEPT_TAC;
     MP_TAC(ISPECL [`k:A ring`; `pw:A`; `e0 - 1`] FIELD_POW_EQ_0) THEN
     REWRITE_TAC[ASSUME `field (k:A ring)`; ASSUME `(pw:A) IN ring_carrier k`;
                 ASSUME `~(pw:A = ring_0 k)`]];
    MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THENL
    [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
     MATCH_MP_TAC IN_SUBRING_POW THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
   ALL_TAC] THEN
  CONJ_TAC THENL
  [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
   REPEAT(FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(P:B->bool) IN S`))) THEN
   SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
  [X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
   CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MP_TAC THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`P:B->bool`; `Q:B->bool`] THEN STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
    [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
     MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `c:A` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC]]];
   ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
      `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
      `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`; `nn:B->bool`; `y:B`]
    CURVE_NODE_END_UNIT_PRINCIPLE) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

(* The twisted parameter t = x * inv u lies in n0, has residue 0 on the      *)
(* first branch and order 1 on the second, and y * t = h(pw)^e0 * 1.         *)
let CURVE_NODE_ANNULUS_TWIST_DATA = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (c0:A->bool) (pw:A)
    (x:B) (y:B) (u:B) (e0:num).
     algebraically_closed_field k /\
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN nn
          ==> (~(r1 f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~(r2 f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f))) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\ local_ring(subring_generated l n0) /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     c0 subring_of k /\ c0 SUBSET v /\ (!c. c IN c0 ==> h c IN n0) /\
     pw IN c0 /\ ~(pw = ring_0 k) /\ DVR(subring_generated k c0) /\
     (!d. d IN c0
          ==> ((d = ring_0 k \/ ~(ring_inv k d IN v)) <=>
               ?d'. d' IN c0 /\ d = ring_mul k pw d')) /\
     (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
            b IN v /\ ~(b = ring_0 k)
            ==> ?n c. c IN v /\ ring_pow k a n = ring_mul k b c) /\
     curve_place_degree (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 = 1 /\
     curve_place_degree (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 = 1 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> ring_mul l x (ring_inv l u) IN n0 /\
         r1 (ring_mul l x (ring_inv l u)) = ring_0 fb1 /\
         curve_ord fb2 x2 (r2 (ring_mul l x (ring_inv l u))) = &1 /\
         ring_mul l y (ring_mul l x (ring_inv l u)) =
         ring_mul l (ring_pow l (h pw) e0) (ring_1 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\
                (w1:B->bool) subring_of l /\ (w2:B->bool) subring_of l /\
                (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
    SIMP_TAC[field_extension];
    UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
    SIMP_TAC[field_extension];
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
                   (w1,r1)` THEN
    SIMP_TAC[regular_prolongation; valuation_subring];
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)` THEN
    SIMP_TAC[regular_prolongation; valuation_subring];
    UNDISCH_TAC `valuation_subring (k:A ring) v` THEN
    SIMP_TAC[valuation_subring]];
   ALL_TAC] THEN
  SUBGOAL_THEN `!f:B. f IN n0 ==> f IN nn /\ f IN w1 /\ f IN w2 /\ f IN
      ring_carrier l` ASSUME_TAC THENL
  [X_GEN_TAC `f:B` THEN DISCH_TAC THEN
   SUBGOAL_THEN `(f:B) IN nn /\ f IN w1 /\ f IN w2` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `f:B` (REWRITE_RULE[SUBSET]
      (ASSUME `(n0:B->bool) SUBSET nn`))) THEN
    REWRITE_TAC[ASSUME `(f:B) IN n0`] THEN
    MESON_TAC[ASSUME `!f:B. f IN nn <=> f IN w1 /\ f IN w2 /\ !P:B->bool. P IN
        S ==> f IN P`]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   SMT_TAC[ASSUME `(w1:B->bool) subring_of l`; subring_of; SUBSET;
             ASSUME `(f:B) IN w1`]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) pw IN n0` ASSUME_TAC THENL
  [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
     can (term_match [] `!c:A. c IN c0 ==> (h:A->B) c IN n0`) (concl th))) THEN
   FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `x:B` (ASSUME `!f:B. f IN n0 ==> f IN nn /\ f IN w1 /\ f IN w2
      /\ f IN ring_carrier l`)) THEN
  MP_TAC(SPEC `u:B` (ASSUME `!f:B. f IN n0 ==> f IN nn /\ f IN w1 /\ f IN w2
      /\ f IN ring_carrier l`)) THEN
  MP_TAC(SPEC `ring_inv l (u:B)` (ASSUME `!f:B. f IN n0 ==> f IN nn /\ f IN w1
      /\ f IN w2 /\ f IN ring_carrier l`)) THEN
  MP_TAC(SPEC `y:B` (ASSUME `!f:B. f IN n0 ==> f IN nn /\ f IN w1 /\ f IN w2
      /\ f IN ring_carrier l`)) THEN
  MP_TAC(SPEC `(h:A->B) pw` (ASSUME `!f:B. f IN n0 ==> f IN nn /\ f IN w1 /\ f
      IN w2 /\ f IN ring_carrier l`)) THEN
  REWRITE_TAC[ASSUME `(x:B) IN n0`; ASSUME `(u:B) IN n0`;
              ASSUME `ring_inv l (u:B) IN n0`; ASSUME `(y:B) IN n0`;
              ASSUME `(h:A->B) pw IN n0`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  REWRITE_TAC[ASSUME `field_extension (k:A ring,l:B ring) h`;
     ASSUME `valuation_subring (k:A ring) v`;
     ASSUME `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
               (w1,r1)`;
     ASSUME `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
               (w2,r2)`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ring_inv l (u:B) = ring_0 l) /\
                ring_inv l (ring_inv l u) = u` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `u:B`] FIELD_INV_EQ_0) THEN
    REWRITE_TAC[ASSUME `field (l:B ring)`; ASSUME `(u:B) IN ring_carrier l`;
                ASSUME `~(u:B = ring_0 l)`];
    MATCH_MP_TAC(prove
     (`!(l:B ring) u. field l /\ u IN ring_carrier l /\ ~(u = ring_0 l)
                      ==> ring_inv l (ring_inv l u) = u`,
      REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
   ALL_TAC] THEN
  SUBGOAL_THEN `~((r2:B->D) u = ring_0 fb2) /\
                ~((r2:B->D) (ring_inv l u) = ring_0 fb2)`
  STRIP_ASSUME_TAC THENL
  [UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                  (w2,r2)` THEN
   REWRITE_TAC[regular_prolongation] THEN
   DISCH_THEN(fun th -> let z = el 4 (CONJUNCTS th) in
     MP_TAC(SPEC `u:B` z) THEN MP_TAC(SPEC `ring_inv l (u:B)` z)) THEN
   REWRITE_TAC[ASSUME `(u:B) IN w2`; ASSUME `ring_inv l (u:B) IN w2`;
     ASSUME `~(u:B = ring_0 l)`; ASSUME `~(ring_inv l (u:B) = ring_0 l)`;
     ASSUME `ring_inv l (ring_inv l (u:B)) = u`] THEN
   MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(r2:B->D) (ring_1 l) = ring_1 fb2` ASSUME_TAC THENL
  [SUBGOAL_THEN `ring_1 l = (h:A->B) (ring_1 k)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `ring_1 k IN (v:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_1 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   MP_TAC(SPEC `ring_1 k:A` (ASSUME `!a. a IN v ==> (h:A->B) a IN w2 /\
       (r2:B->D) (h a) = s2 a`)) THEN
   REWRITE_TAC[ASSUME `ring_1 k IN (v:A->bool)`] THEN
   DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord fb2 x2 ((r2:B->D) (ring_inv l u)) = &0`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`subfield_generated (fb2:D ring) (IMAGE (s2:A->D) v)`;
      `fb2:D ring`; `I:D->D`; `x2:D->bool`;
     `(r2:B->D) u`; `(r2:B->D) (ring_inv l u)`] CURVE_ORD_MUL) THEN
   ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
    [FIRST_ASSUM ACCEPT_TAC;
     ACCEPT_TAC(MP (SPEC `u:B` (ASSUME `!x. x IN w2 ==> (r2:B->D) x IN
         ring_carrier fb2`)) (ASSUME `(u:B) IN w2`));
     FIRST_ASSUM ACCEPT_TAC;
     ACCEPT_TAC(MP (SPEC `ring_inv l (u:B)` (ASSUME `!x. x IN w2 ==> (r2:B->D)
         x IN ring_carrier fb2`))
       (ASSUME `ring_inv l (u:B) IN w2`));
     FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
   MP_TAC(SPECL [`u:B`; `ring_inv l (u:B)`] (ASSUME `!x y. x IN w2 /\ y IN w2
            ==> ring_mul l x y IN w2 /\
                (r2:B->D) (ring_mul l x y) = ring_mul fb2 (r2 x) (r2 y)`)) THEN
   REWRITE_TAC[ASSUME `(u:B) IN w2`; ASSUME `ring_inv l (u:B) IN w2`] THEN
   DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
   SUBGOAL_THEN `ring_mul l (u:B) (ring_inv l u) = ring_1 l` SUBST1_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   REWRITE_TAC[ASSUME `(r2:B->D) (ring_1 l) = ring_1 fb2`] THEN
   MP_TAC(ISPECL [`subfield_generated (fb2:D ring) (IMAGE (s2:A->D) v)`;
       `fb2:D ring`; `I:D->D`; `x2:D->bool`]
     CURVE_ORD_1) THEN
   ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
   MP_TAC(CONJUNCT2(MP (SPEC `u:B` (ASSUME `!f:B. f IN nn
          ==> (~((r1:B->C) f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~((r2:B->D) f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2
                  f))`)) (ASSUME `(u:B) IN nn`))) THEN
   MP_TAC(CONJUNCT2(MP (SPEC `ring_inv l (u:B)` (ASSUME `!f:B. f IN nn
          ==> (~((r1:B->C) f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~((r2:B->D) f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f))`))
     (ASSUME `ring_inv l (u:B) IN nn`))) THEN
   REWRITE_TAC[ASSUME `~((r2:B->D) u = ring_0 fb2)`;
               ASSUME `~((r2:B->D) (ring_inv l u) = ring_0 fb2)`] THEN
   INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(r1:B->C) (ring_mul l x (ring_inv l u)) = ring_0 fb1`
  ASSUME_TAC THENL
  [MP_TAC(SPECL [`x:B`; `ring_inv l (u:B)`] (ASSUME `!x y. x IN w1 /\ y IN w1
            ==> ring_mul l x y IN w1 /\
                (r1:B->C) (ring_mul l x y) = ring_mul fb1 (r1 x) (r1 y)`)) THEN
   REWRITE_TAC[ASSUME `(x:B) IN w1`; ASSUME `ring_inv l (u:B) IN w1`;
               ASSUME `(r1:B->C) x = ring_0 fb1`] THEN
   DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
   MATCH_MP_TAC RING_MUL_LZERO THEN
   ACCEPT_TAC(MP (SPEC `ring_inv l (u:B)` (ASSUME `!x. x IN w1 ==> (r1:B->C) x
       IN ring_carrier fb1`))
     (ASSUME `ring_inv l (u:B) IN w1`));
   ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord fb2 x2 ((r2:B->D) (ring_mul l x (ring_inv l u))) = &1`
  ASSUME_TAC THENL
  [MP_TAC(SPECL [`x:B`; `ring_inv l (u:B)`] (ASSUME `!x y. x IN w2 /\ y IN w2
            ==> ring_mul l x y IN w2 /\
                (r2:B->D) (ring_mul l x y) = ring_mul fb2 (r2 x) (r2 y)`)) THEN
   REWRITE_TAC[ASSUME `(x:B) IN w2`; ASSUME `ring_inv l (u:B) IN w2`] THEN
   DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
   MP_TAC(ISPECL [`subfield_generated (fb2:D ring) (IMAGE (s2:A->D) v)`;
       `fb2:D ring`; `I:D->D`; `x2:D->bool`;
     `(r2:B->D) x`; `(r2:B->D) (ring_inv l u)`] CURVE_ORD_MUL) THEN
   ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
    [FIRST_ASSUM ACCEPT_TAC;
     ACCEPT_TAC(MP (SPEC `x:B` (ASSUME `!x. x IN w2 ==> (r2:B->D) x IN
         ring_carrier fb2`)) (ASSUME `(x:B) IN w2`));
     DISCH_TAC THEN UNDISCH_TAC `curve_ord fb2 x2 ((r2:B->D) x) = &1` THEN
     FIRST_ASSUM(SUBST1_TAC o check (fun th ->
       concl th = `(r2:B->D) x = ring_0 fb2`)) THEN
     REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
     ACCEPT_TAC(MP (SPEC `ring_inv l (u:B)` (ASSUME `!x. x IN w2 ==> (r2:B->D)
         x IN ring_carrier fb2`))
       (ASSUME `ring_inv l (u:B) IN w2`));
     FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
   REWRITE_TAC[ASSUME `curve_ord fb2 x2 ((r2:B->D) x) = &1`;
     ASSUME `curve_ord fb2 x2 ((r2:B->D) (ring_inv l u)) = &0`] THEN
   INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (x:B) (ring_inv l u) IN n0 /\ ring_1 l IN n0 /\
                ring_inv l (ring_1 l) IN n0 /\ ~(ring_1 l = ring_0 l)`
  STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[RING_INV_1] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC IN_SUBRING_1 THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC IN_SUBRING_1 THEN FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `field (l:B ring)` THEN SIMP_TAC[field]];
   ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (y:B) (ring_mul l x (ring_inv l u)) =
                ring_mul l (ring_pow l ((h:A->B) pw) e0) (ring_1 l)`
                    ASSUME_TAC THENL
  [MATCH_MP_TAC (prove
    (`!(l:B ring) x y u a.
        field l /\ x IN ring_carrier l /\ y IN ring_carrier l /\
        u IN ring_carrier l /\ a IN ring_carrier l /\ ~(u = ring_0 l) /\
        ring_mul l x y = ring_mul l a u
        ==> ring_mul l y (ring_mul l x (ring_inv l u)) = ring_mul l a (ring_1
            l)`,
     REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
   REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
   ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The second annulus: (S,x * inv u,pw^e0) is an annulus                     *)
(* (CURVE_NODE_ANNULUS_PARAM_Y with the two branches swapped).               *)
let CURVE_NODE_ANNULUS_PARAM_TWIST = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (c0:A->bool) (pw:A)
    (x:B) (y:B) (u:B) (e0:num).
     algebraically_closed_field k /\
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN nn
          ==> (~(r1 f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~(r2 f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f))) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\ local_ring(subring_generated l n0) /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     c0 subring_of k /\ c0 SUBSET v /\ (!c. c IN c0 ==> h c IN n0) /\
     pw IN c0 /\ ~(pw = ring_0 k) /\ DVR(subring_generated k c0) /\
     (!d. d IN c0
          ==> ((d = ring_0 k \/ ~(ring_inv k d IN v)) <=>
               ?d'. d' IN c0 /\ d = ring_mul k pw d')) /\
     (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
            b IN v /\ ~(b = ring_0 k)
            ==> ?n c. c IN v /\ ring_pow k a n = ring_mul k b c) /\
     curve_place_degree (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 = 1 /\
     curve_place_degree (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 = 1 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> curve_annulus (k,l) h v
           (S,ring_mul l x (ring_inv l u),ring_pow k pw e0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
      `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
      `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
      `n0:B->bool`; `c0:A->bool`; `pw:A`; `x:B`; `y:B`; `u:B`; `e0:num`]
    CURVE_NODE_ANNULUS_TWIST_DATA) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
  [UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
   SIMP_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `!f:B. f IN nn <=> f IN w2 /\ f IN w1 /\
                  !P:B->bool. P IN S ==> f IN P` ASSUME_TAC THENL
  [MESON_TAC[ASSUME `!f:B. f IN nn <=> f IN w1 /\ f IN w2 /\ !P:B->bool. P IN
      S ==> f IN P`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B. f IN nn
          ==> (~((r2:B->D) f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f)) /\
              (~((r1:B->C) f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f))`
  ASSUME_TAC THENL
  [MESON_TAC[ASSUME `!f:B. f IN nn
          ==> (~((r1:B->C) f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~((r2:B->D) f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2
                  f))`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B. f IN w2 /\ f IN w1 /\ ~((r2:B->D) f = ring_0 fb2) /\
            ~((r1:B->C) f = ring_0 fb1)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb2 x2 (r2 f) + curve_ord fb1 x1 (r1 f)`
  ASSUME_TAC THENL
  [X_GEN_TAC `f:B` THEN STRIP_TAC THEN
   MP_TAC(SPEC `f:B` (ASSUME `!f:B. f IN w1 /\ f IN w2 /\ ~((r1:B->C) f =
       ring_0 fb1) /\
            ~((r2:B->D) f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)`)) THEN
   ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   SMT_TAC[INT_ADD_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (x:B) (ring_inv l u) IN n0 /\ ring_1 l IN n0 /\
                ring_inv l (ring_1 l) IN n0 /\ ~(ring_1 l = ring_0 l)`
  STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[RING_INV_1] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC IN_SUBRING_1 THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC IN_SUBRING_1 THEN FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `field (l:B ring)` THEN SIMP_TAC[field]];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
      `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
      `x2:D->bool`; `x1:C->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
      `n0:B->bool`; `c0:A->bool`; `pw:A`; `y:B`;
      `ring_mul l (x:B) (ring_inv l u)`; `ring_1 l:B`; `e0:num`]
    CURVE_NODE_ANNULUS_PARAM_Y) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The annulus pair with its attached clauses                                *)
(* ------------------------------------------------------------------------- *)

(* For node coordinates x, y, u (x * y = h(pw)^e0 * u, u a unit of the local *)
(* subring n0, r1 x = 0, r2 y = 0, residue orders 1) there is t (= x * inv   *)
(* u) such that (S,y,pw^e0) and (S,t,pw^e0) are annuli, pw^e0 is nonzero, t  *)
(* * y = h(pw^e0), and the attached clauses hold for (w1,r1,x1) with         *)
(* parameter y and for (w2,r2,x2) with parameter t.                          *)
let CURVE_NODE_EXISTS_ANNULUS_PAIR_ATTACHED = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (c0:A->bool) (pw:A)
    (x:B) (y:B) (u:B) (e0:num).
     algebraically_closed_field k /\
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN nn
          ==> (~(r1 f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~(r2 f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f))) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\ local_ring(subring_generated l n0) /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     c0 subring_of k /\ c0 SUBSET v /\ (!c. c IN c0 ==> h c IN n0) /\
     pw IN c0 /\ ~(pw = ring_0 k) /\ DVR(subring_generated k c0) /\
     (!d. d IN c0
          ==> ((d = ring_0 k \/ ~(ring_inv k d IN v)) <=>
               ?d'. d' IN c0 /\ d = ring_mul k pw d')) /\
     (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
            b IN v /\ ~(b = ring_0 k)
            ==> ?n c. c IN v /\ ring_pow k a n = ring_mul k b c) /\
     curve_place_degree (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 = 1 /\
     curve_place_degree (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 = 1 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> ?t. curve_annulus (k,l) h v (S,y,ring_pow k pw e0) /\
             curve_annulus (k,l) h v (S,t,ring_pow k pw e0) /\
             ~(ring_pow k pw e0 = ring_0 k) /\
             ring_mul l t y = h(ring_pow k pw e0) /\
             y IN w1 /\ curve_ord fb1 x1 (r1 y) = &1 /\
             (!f. f IN w1 /\ ~(r1 f = ring_0 fb1) /\
                  (!P. P IN S ==> curve_ord l P f = &0)
                  ==> !P. P IN S
                          ==> let z = ring_mul k (curve_eval (k,l) h P f)
                                        (group_zpow (unit_group k)
                                          (curve_eval (k,l) h P y)
                                          (--(curve_ord fb1 x1 (r1 f)))) in
                              z IN v /\ ~(z = ring_0 k) /\ ring_inv k z IN v) /\
             t IN w2 /\ curve_ord fb2 x2 (r2 t) = &1 /\
             (!f. f IN w2 /\ ~(r2 f = ring_0 fb2) /\
                  (!P. P IN S ==> curve_ord l P f = &0)
                  ==> !P. P IN S
                          ==> let z = ring_mul k (curve_eval (k,l) h P f)
                                        (group_zpow (unit_group k)
                                          (curve_eval (k,l) h P t)
                                          (--(curve_ord fb2 x2 (r2 f)))) in
                              z IN v /\ ~(z = ring_0 k) /\ ring_inv k z IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
      `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
      `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
      `n0:B->bool`; `c0:A->bool`; `pw:A`; `x:B`; `y:B`; `u:B`; `e0:num`]
    CURVE_NODE_ANNULUS_TWIST_DATA) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
      `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
      `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
      `n0:B->bool`; `c0:A->bool`; `pw:A`; `x:B`; `y:B`; `u:B`; `e0:num`]
    CURVE_NODE_ANNULUS_PARAM_Y) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
      `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
      `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
      `n0:B->bool`; `c0:A->bool`; `pw:A`; `x:B`; `y:B`; `u:B`; `e0:num`]
    CURVE_NODE_ANNULUS_PARAM_TWIST) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  EXISTS_TAC `ring_mul l (x:B) (ring_inv l u)` THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\
                (w1:B->bool) subring_of l /\ (w2:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
    SIMP_TAC[field_extension];
    UNDISCH_TAC `field_extension (k:A ring,l:B ring) h` THEN
    SIMP_TAC[field_extension];
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1)
                   (w1,r1)` THEN
    SIMP_TAC[regular_prolongation; valuation_subring];
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2)
                   (w2,r2)` THEN
    SIMP_TAC[regular_prolongation; valuation_subring]];
   ALL_TAC] THEN
  SUBGOAL_THEN `!f:B. f IN n0 ==> f IN nn /\ f IN w1 /\ f IN w2 /\ f IN
      ring_carrier l` ASSUME_TAC THENL
  [X_GEN_TAC `f:B` THEN DISCH_TAC THEN
   SUBGOAL_THEN `(f:B) IN nn /\ f IN w1 /\ f IN w2` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `f:B` (REWRITE_RULE[SUBSET]
      (ASSUME `(n0:B->bool) SUBSET nn`))) THEN
    REWRITE_TAC[ASSUME `(f:B) IN n0`] THEN
    MESON_TAC[ASSUME `!f:B. f IN nn <=> f IN w1 /\ f IN w2 /\ !P:B->bool. P IN
        S ==> f IN P`]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   SMT_TAC[ASSUME `(w1:B->bool) subring_of l`; subring_of; SUBSET;
             ASSUME `(f:B) IN w1`]; ALL_TAC] THEN
  SUBGOAL_THEN `(pw:A) IN ring_carrier k /\ (h:A->B) pw IN n0`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MP_TAC(ASSUME `(c0:A->bool) subring_of k`) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!c:A. c IN c0 ==> (h:A->B) c IN n0`) (concl th))) THEN
    FIRST_ASSUM ACCEPT_TAC];
   ALL_TAC] THEN
  MP_TAC(SPEC `ring_mul l (x:B) (ring_inv l u)` (ASSUME `!f:B. f IN n0 ==> f
      IN nn /\ f IN w1 /\ f IN w2 /\ f IN ring_carrier l`)) THEN
  MP_TAC(SPEC `y:B` (ASSUME `!f:B. f IN n0 ==> f IN nn /\ f IN w1 /\ f IN w2
      /\ f IN ring_carrier l`)) THEN
  MP_TAC(SPEC `(h:A->B) pw` (ASSUME `!f:B. f IN n0 ==> f IN nn /\ f IN w1 /\ f
      IN w2 /\ f IN ring_carrier l`)) THEN
  REWRITE_TAC[ASSUME `ring_mul l (x:B) (ring_inv l u) IN n0`;
              ASSUME `(y:B) IN n0`; ASSUME `(h:A->B) pw IN n0`] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==> curve_place (k,l) (h:A->B) P /\
                  curve_place_degree (k,l) h P = 1`
  ASSUME_TAC THENL
  [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
   FIRST_ASSUM(fun siff -> MP_TAC(EQ_MP (SPEC `P:B->bool` siff)
     (ASSUME `(P:B->bool) IN S`))) THEN
   REPEAT(FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(P:B->bool) IN S`))) THEN
   MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==>
       ~(curve_eval (k,l) (h:A->B) P y = ring_0 k) /\
       ~(ring_inv k (curve_eval (k,l) h P y) IN v)` ASSUME_TAC THENL
  [UNDISCH_TAC `curve_annulus (k,l) (h:A->B) v (S,y,ring_pow k pw e0)` THEN
   DISCH_THEN(MP_TAC o el 4 o CONJUNCTS o REWRITE_RULE[curve_annulus]) THEN
   MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==>
       ~(curve_eval (k,l) (h:A->B) P (ring_mul l x (ring_inv l u)) =
         ring_0 k) /\
       ~(ring_inv k (curve_eval (k,l) h P (ring_mul l x (ring_inv l u))) IN
         v)` ASSUME_TAC THENL
  [UNDISCH_TAC `curve_annulus (k,l) (h:A->B) v
     (S,ring_mul l x (ring_inv l u),ring_pow k pw e0)` THEN
   DISCH_THEN(MP_TAC o el 4 o CONJUNCTS o REWRITE_RULE[curve_annulus]) THEN
   MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((r1:B->C) y = ring_0 fb1) /\
                ~((r2:B->D) (ring_mul l x (ring_inv l u)) = ring_0 fb2)`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN DISCH_TAC THENL
   [UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) y) = &1` THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      concl th = `(r1:B->C) y = ring_0 fb1`));
    UNDISCH_TAC `curve_ord fb2 x2
      ((r2:B->D) (ring_mul l x (ring_inv l u))) = &1` THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      concl th = `(r2:B->D) (ring_mul l x (ring_inv l u)) = ring_0 fb2`))] THEN
   REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!f:B. f IN nn <=> f IN w2 /\ f IN w1 /\
                  !P:B->bool. P IN S ==> f IN P` ASSUME_TAC THENL
  [MESON_TAC[ASSUME `!f:B. f IN nn <=> f IN w1 /\ f IN w2 /\ !P:B->bool. P IN
      S ==> f IN P`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B. f IN nn
          ==> (~((r2:B->D) f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f)) /\
              (~((r1:B->C) f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f))`
  ASSUME_TAC THENL
  [MESON_TAC[ASSUME `!f:B. f IN nn
          ==> (~((r1:B->C) f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
              (~((r2:B->D) f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2
                  f))`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B. f IN w2 /\ f IN w1 /\ ~((r2:B->D) f = ring_0 fb2) /\
            ~((r1:B->C) f = ring_0 fb1)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb2 x2 (r2 f) + curve_ord fb1 x1 (r1 f)`
  ASSUME_TAC THENL
  [X_GEN_TAC `f:B` THEN STRIP_TAC THEN
   MP_TAC(SPEC `f:B` (ASSUME `!f:B. f IN w1 /\ f IN w2 /\ ~((r1:B->C) f =
       ring_0 fb1) /\
            ~((r2:B->D) f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)`)) THEN
   ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   SMT_TAC[INT_ADD_SYM]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
  [MP_TAC(ISPECL [`k:A ring`; `pw:A`; `e0:num`] FIELD_POW_EQ_0) THEN
   REWRITE_TAC[ASSUME `field (k:A ring)`; ASSUME `(pw:A) IN ring_carrier k`;
               ASSUME `~(pw:A = ring_0 k)`]; ALL_TAC] THEN
  CONJ_TAC THENL
  [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_POW) THEN
   ANTS_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[MP (SPECL [`pw:A`; `e0:num`] th)
     (ASSUME `(pw:A) IN ring_carrier k`)]) THEN
   MP_TAC(ASSUME `ring_mul l (y:B) (ring_mul l x (ring_inv l u)) =
     ring_mul l (ring_pow l ((h:A->B) pw) e0) (ring_1 l)`) THEN
   MATCH_MP_TAC(prove
    (`!(l:B ring) a b c.
        a IN ring_carrier l /\ b IN ring_carrier l /\ c IN ring_carrier l
        ==> ring_mul l b a = ring_mul l c (ring_1 l) ==> ring_mul l a b = c`,
     REPEAT STRIP_TAC THEN
     UNDISCH_TAC `ring_mul (l:B ring) b a = ring_mul l c (ring_1 l)` THEN
     ASM_SIMP_TAC[RING_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
     MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[])) THEN
   REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC];
   ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
  [X_GEN_TAC `f:B` THEN STRIP_TAC THEN X_GEN_TAC `P:B->bool` THEN
   DISCH_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
      `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
      `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
      `y:B`; `f:B`; `P:B->bool`] CURVE_NODE_END_SLOPE_LAW) THEN
   ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
   ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN X_GEN_TAC `P:B->bool` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
     `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
     `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
     `x2:D->bool`; `x1:C->bool`; `S:(B->bool)->bool`; `nn:B->bool`;
     `ring_mul l (x:B) (ring_inv l u)`; `f:B`; `P:B->bool`]
    CURVE_NODE_END_SLOPE_LAW) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

the_interface := curvenodeannulus_saved_interface;;
