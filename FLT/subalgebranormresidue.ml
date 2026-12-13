(* ========================================================================= *)
(* Norms of a finite subalgebra over a valuation ring and their residues.    *)
(* Let r be a valuation ring with fraction field k, l a field over k and S a *)
(* subring of l that is finite over r and spans l over k. Then S is free     *)
(* over r and the norm of s in S over r maps to the norm of s in l over k;   *)
(* if S maps onto k1 x k2 for finite extensions k1, k2 of the residue field  *)
(* r/m with [k1:r/m] + [k2:r/m] = [l:k], the residue of the norm of s is     *)
(* the product of the norms of the two images of s.                          *)
(* General lemmas: VALUATION_RING_TORSION_FREE_FINITE_FREE (a finitely       *)
(* generated torsion-free module over a valuation ring is finite free),      *)
(* FREE_BASIS_FIELD_OF_FRACTIONS_SPANNING (a free r-basis of a spanning      *)
(* subring of l is a free k-basis of l) and EXTENSION_DEGREE_PROD_RING.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/algebras.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/trace_form.ml";;
needs "Library/pidmodules.ml";;
needs "FLT/finitefreemodule.ml";;
type_invention_error := true;;

let subalgebranormresidue_saved_interface = !the_interface;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Finitely generated torsion-free modules over a valuation ring.            *)
(* ------------------------------------------------------------------------- *)

(* The local let snr_divall is a copy of VALUATION_RING_EXISTS_DIVIDES_ALL   *)
(* (FLT/modcurve_charpredval.ml), outside this closure.                      *)
let VALUATION_RING_TORSION_FREE_FINITE_FREE = prove
 (`!r G (e:A->B->B).
        valuation_ring r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\
        module_torsion r (G,e) = {group_id G}
        ==> finite_free_module r (G,e)`,
  let snr_divall = prove
   (`!(r:A ring) (c:K->A) s.
        valuation_ring r /\ FINITE s /\ ~(s = {}) /\
        (!i. i IN s ==> c i IN ring_carrier r)
        ==> ?i. i IN s /\ !j. j IN s ==> ring_divides r (c i) (c j)`,
    GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[valuation_ring] THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; EXISTS_IN_INSERT] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `t:K->bool = {}` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[RING_DIVIDES_REFL; NOT_IN_EMPTY];
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(c:K->A) a`; `(c:K->A) i`] o
      check (is_forall o concl)) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[RING_DIVIDES_REFL] THEN
      ASM_MESON_TAC[RING_DIVIDES_TRANS];
      DISJ2_TAC THEN EXISTS_TAC `i:K` THEN ASM_REWRITE_TAC[]]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VALUATION_RING_IMP_INTEGRAL_DOMAIN) THEN
  REWRITE_TAC[finite_free_module; module_basis] THEN
  SUBGOAL_THEN
   `?n (s:B->bool). FINITE s /\ s SUBSET group_carrier G /\
                    module_span r (G,e:A->B->B) s = group_carrier G /\
                      CARD s = n`
  MP_TAC THENL [ASM_MESON_TAC[finitely_generated_module]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) (LABEL_TAC "min"))) THEN
  EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[module_independent] THEN
  MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~ p`] THEN
  PURE_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `c:B->A`;
                 `{x:B | x IN t /\ ~((c:B->A) x = ring_0 r)}`] snr_divall) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x:B. x IN t ==> ring_divides r (c j) ((c:B->A) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(c:B->A) x = ring_0 r` THEN
    ASM_SIMP_TAC[RING_DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `?d:B->A. !x. x IN t ==> d x IN ring_carrier r /\
                          ring_mul r (c j) (d x) = (c:B->A) x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[ring_divides];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(G:B group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:B) IN s /\ (c:B->A) j IN ring_carrier r` STRIP_ASSUME_TAC
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) (c(j:B)) (group_sum G t (\x. e (d x) x)) =
    group_sum G t (\x. e ((c:B->A) x) x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) (c(j:B))`;
                   `t:B->bool`; `\x:B. (e:A->B->B) (d x) x`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `(c:B->A) j`]
          MODULE_HOMOMORPHISM_SCALAR) THEN
        ASM_SIMP_TAC[module_homomorphism];
        ASM_SMT_TAC[MODULE_SMUL; SUBSET]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[o_DEF] THEN
    ASM_SMT_TAC[MODULE_MUL_SMUL; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_sum G t (\x. (e:A->B->B) (d x) x) = group_id G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(c:B->A) j`;
       `group_sum G t (\x. (e:A->B->B) (d x) x)`; `group_id G:B`]
      MODULE_TORSION_FREE_SMUL_CANCEL) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[FST; SND] THEN
    ASM_REWRITE_TAC[GROUP_ID; GROUP_SUM] THEN
    ASM_SMT_TAC[MODULE_SMUL_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r ((d:B->A) j)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(d:B->A) j = ring_1 r`
     (fun th -> REWRITE_TAC[th; RING_UNIT_1])
    THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `(c:B->A) j`] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`;
                 `d:B->A`; `j:B`] MODULE_SPAN_DELETE_UNIT_RELATION) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `CARD(s DELETE (j:B)) < n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC CARD_PSUBSET THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `CARD(s DELETE (j:B))`) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `s DELETE (j:B)` THEN
  ASM_SIMP_TAC[FINITE_DELETE] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  TRANS_TAC SUBSET_TRANS `module_span r (G,e:A->B->B) s` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:B = j` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `module_span r (G,e) (t DELETE (j:B)) SUBSET
                  module_span r (G,e:A->B->B) (s DELETE j)`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MONO THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(x:B) IN a ==> a SUBSET b ==> x IN b`) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
      MODULE_SPAN_SUPERSET) THEN ASM SET_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s DELETE (j:B)`]
      MODULE_SPAN_SUPERSET) THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Free bases over the fraction field; products of extensions.               *)
(* ------------------------------------------------------------------------- *)

let FREE_BASIS_FIELD_OF_FRACTIONS_SPANNING = prove
 (`!(r:A ring) (k:B ring) (l:C ring) h g S n w.
        field_of_fractions (r,k) h /\ ring_homomorphism(k,l) g /\
        S subring_of l /\ IMAGE (g o h) (ring_carrier r) SUBSET S /\
        ring_spanning (k,l) g S /\
        free_basis (r,subring_generated l S) (g o h) n w
        ==> free_basis (k,l) g n w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,k) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:C->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(!b. b IN ring_carrier k ==> (g:B->C) b IN ring_carrier l) /\
                (!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `g:B->C`] th) THEN
                       ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [free_basis]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "span") (LABEL_TAC "ind"))) THEN
  SUBGOAL_THEN
   `!c. (!i. i < n ==> c i IN ring_carrier r)
        ==> ring_sum (subring_generated l S) {i | i < n}
              (\i. ring_mul l ((g:B->C)((h:A->B)(c i))) ((w:num->C) i)) =
            ring_sum l {i | i < n} (\i. ring_mul l (g(h(c i))) (w i))`
  (LABEL_TAC "sum") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_IMAGE; o_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->C) i IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[free_basis] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_span (k,l) (g:B->C) S SUBSET
      {x | ?c. (!i. i < n ==> c i IN ring_carrier k) /\
               x = ring_sum l {i | i < n}
                     (\i. ring_mul l (g(c i)) ((w:num->C) i))}`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SPAN_MINIMAL THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THENL
       [EXISTS_TAC `\i:num. ring_0(k:B ring)` THEN REWRITE_TAC[RING_0] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
        ASM_SIMP_TAC[IN_ELIM_THM; RING_MUL_LZERO];
        MAP_EVERY X_GEN_TAC [`x1:C`; `x2:C`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `c1:num->B` STRIP_ASSUME_TAC)
         (X_CHOOSE_THEN `c2:num->B` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `\i. ring_add k ((c1:num->B) i) (c2 i)` THEN
        ASM_SIMP_TAC[RING_ADD] THEN
        W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
          ASM_SIMP_TAC[];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC(GSYM RING_ADD_RDISTRIB) THEN
        ASM_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`a:B`; `x1:C`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `c1:num->B` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `\i. ring_mul k (a:B) ((c1:num->B) i)` THEN
        ASM_SIMP_TAC[RING_MUL] THEN
        W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
          ASM_SIMP_TAC[];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC RING_MUL_ASSOC THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `y:C` THEN STRIP_TAC THEN
        REMOVE_THEN "span" (MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `\i. (h:A->B)((c:num->A) i)` THEN
        ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[ring_spanning]];
    ALL_TAC] THEN
  X_GEN_TAC `c:num->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `c:num->B`;
                 `{i:num | i < n}`] FRACTION_FIELD_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `a:num->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i < n ==> (a:num->A) i = ring_0 r` ASSUME_TAC THENL
   [REMOVE_THEN "ind" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul l ((g:B->C)((h:A->B) d))
        (ring_sum l {i | i < n} (\i. ring_mul l (g((c:num->B) i))
                                       ((w:num->C) i)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
      ASM_SIMP_TAC[]] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring) /\ ring_monomorphism(r,k) (h:A->B)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k ((h:A->B) d) ((c:num->B) i) = ring_0 k` MP_TAC
  THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]);;

let EXTENSION_DEGREE_PROD_RING = prove
 (`!(k:A ring) (l1:B ring) (l2:C ring) h1 h2.
        finite_extension (k,l1) h1 /\ finite_extension (k,l2) h2
        ==> extension_degree (k,prod_ring l1 l2) (\a. h1 a,h2 a) =
            extension_degree (k,l1) h1 + extension_degree (k,l2) h2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h1:A->B`; `k:A ring`; `l1:B ring`]
    FINITE_EXTENSION_FREE_BASIS) THEN
  MP_TAC(ISPECL [`h2:A->C`; `k:A ring`; `l2:C ring`]
    FINITE_EXTENSION_FREE_BASIS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `g2:num->C` THEN DISCH_TAC THEN
  X_GEN_TAC `g1:num->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ ring_homomorphism(k,l1) (h1:A->B) /\
                ring_homomorphism(k,l2) (h2:A->C)` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[finite_extension; field_extension]) THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
  EXISTS_TAC
   `\i. if i < extension_degree (k,l1) (h1:A->B)
        then ((g1:num->B) i,ring_0 l2)
        else (ring_0 l1,(g2:num->C)(i - extension_degree (k,l1) h1))` THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_PAIRED] THEN
  MATCH_MP_TAC FREE_BASIS_PROD_RING THEN ASM_REWRITE_TAC[]);;

let SUBALGEBRA_ALGEBRAMAP_NORM_EQ_AND_RESIDUE_NORM_EQ_MUL = prove
 (`!(r:A ring) (k:B ring) (l:C ring) (k1:D ring) (k2:E ring)
    h g S m f1 f2 rho1 rho2 s.
        valuation_ring r /\ field_of_fractions (r,k) h /\ field l /\
        ring_homomorphism(k,l) g /\ S subring_of l /\
        finite_algebra (r,subring_generated l S) (g o h) /\
        ring_spanning (k,l) g S /\ maximal_ideal r m /\
        finite_extension (quotient_ring r m,k1) f1 /\
        finite_extension (quotient_ring r m,k2) f2 /\
        ring_homomorphism(subring_generated l S,k1) rho1 /\
        ring_homomorphism(subring_generated l S,k2) rho2 /\
        (!a. a IN ring_carrier r ==> rho1(g(h a)) = f1(ring_coset r m a)) /\
        (!a. a IN ring_carrier r ==> rho2(g(h a)) = f2(ring_coset r m a)) /\
        (!x y. x IN ring_carrier k1 /\ y IN ring_carrier k2
               ==> ?z. z IN S /\ rho1 z = x /\ rho2 z = y) /\
        extension_degree (quotient_ring r m,k1) f1 +
        extension_degree (quotient_ring r m,k2) f2 =
        extension_degree (k,l) g /\
        s IN S
        ==> h(algebra_norm (r,subring_generated l S) (g o h) s) =
            algebra_norm (k,l) g s /\
            ring_coset r m (algebra_norm (r,subring_generated l S) (g o h) s) =
            ring_mul (quotient_ring r m)
              (algebra_norm (quotient_ring r m,k1) f1 (rho1 s))
              (algebra_norm (quotient_ring r m,k2) f2 (rho2 s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring) /\ ring_monomorphism(r,k) (h:A->B)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,k) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(k,l) (g:B->C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `g:B->C`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 MP_TAC ACCEPT_TAC) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:B`) THEN REWRITE_TAC[RING_1] THEN
    MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `g:B->C`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[field];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l S) = (S:C->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `(S:C->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,subring_generated l S) ((g:B->C) o (h:A->B))`
  ASSUME_TAC THENL [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (g:B->C)((h:A->B) a) IN S`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subring_generated l (S:C->bool)`;
                   `(g:B->C) o (h:A->B)`; `a:A`]
                     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n w. free_basis (r,subring_generated l S) ((g:B->C) o (h:A->B)) n w`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
      `FST(algebra_module (r,subring_generated l (S:C->bool))
                          ((g:B->C) o (h:A->B)))`;
      `SND(algebra_module (r,subring_generated l (S:C->bool))
                          ((g:B->C) o (h:A->B)))`]
      VALUATION_RING_TORSION_FREE_FINITE_FREE) THEN
    REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
      REWRITE_TAC[algebra_module] THEN
      REWRITE_TAC[module_torsion; RING_ADDITIVE_GROUP] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBRING_GENERATED; o_THM] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `x:C` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
        MP_TAC(ISPECL [`l:C ring`; `(g:B->C)((h:A->B) a)`; `x:C`]
          INTEGRAL_DOMAIN_MUL_EQ_0) THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
        SUBGOAL_THEN `~((g:B->C)((h:A->B) a) = ring_0 l)` ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
          ASM SET_TAC[]];
        DISCH_THEN SUBST1_TAC THEN
        CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
        EXISTS_TAC `ring_1 r:A` THEN REWRITE_TAC[RING_1] THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[VALUATION_RING_IMP_INTEGRAL_DOMAIN; integral_domain];
          MATCH_MP_TAC RING_MUL_RZERO THEN ASM SET_TAC[RING_1]]];
      REWRITE_TAC[finite_free_module] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`r:A ring`; `subring_generated l (S:C->bool)`;
                     `(g:B->C) o (h:A->B)`; `b:C->bool`]
        FREE_BASIS_MODULE_BASIS) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "fbr" o GEN_REWRITE_RULE I [free_basis]) THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->C) i IN S` ASSUME_TAC THENL
   [USE_THEN "fbr" (MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `ring_carrier(subring_generated l S) = (S:C->bool)` THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `free_basis (k,l) (g:B->C) n w` ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_FIELD_OF_FRACTIONS_SPANNING THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`; `S:C->bool`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `extension_degree (k,l) (g:B->C) = n` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
    EXISTS_TAC `w:num->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`(g:B->C) o (h:A->B)`; `g:B->C`; `h:A->B`; `\x:C. x`;
                   `r:A ring`; `subring_generated l (S:C->bool)`; `k:B ring`;
                   `l:C ring`; `n:num`; `w:num->C`; `s:C`]
      ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
    SUBGOAL_THEN `(\x:C. x) o (w:num->C) = w` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION; o_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring r (m:A->bool))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(quotient_ring r m,k1) (f1:(A->bool)->D) /\
    ring_homomorphism(quotient_ring r m,k2) (f2:(A->bool)->E)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[finite_extension; field_extension]) THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated l S,prod_ring k1 k2)
      (\x:C. (rho1:C->D) x,(rho2:C->E) x) /\
    ring_homomorphism(quotient_ring r m,prod_ring k1 k2)
      (\a. (f1:(A->bool)->D) a,(f2:(A->bool)->E) a)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_PAIRED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `free_basis (quotient_ring r m,prod_ring k1 k2)
      (\a. (f1:(A->bool)->D) a,(f2:(A->bool)->E) a) n
      ((\x:C. (rho1:C->D) x,(rho2:C->E) x) o (w:num->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_SPANNING_DEGREE THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`quotient_ring r (m:A->bool)`; `k1:D ring`; `k2:E ring`;
                     `f1:(A->bool)->D`; `f2:(A->bool)->E`]
        EXTENSION_DEGREE_PROD_RING) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM; PROD_RING; IN_CROSS] THEN
      CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated l (S:C->bool)` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[CONJUNCT1 PROD_RING; FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`x1:D`; `x2:E`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x1:D`; `x2:E`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:C` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)))) THEN
      USE_THEN "fbr" (MP_TAC o SPEC `z:C` o CONJUNCT1 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num->A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      EXISTS_TAC `\i. ring_coset r (m:A->bool) ((c:num->A) i)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subring_generated l (S:C->bool)`;
                     `prod_ring (k1:D ring) (k2:E ring)`;
                     `\x:C. (rho1:C->D) x,(rho2:C->E) x`]
        (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`\i. ring_mul (subring_generated l S)
               (((g:B->C) o (h:A->B)) ((c:num->A) i)) ((w:num->C) i)`;
        `{i:num | i < n}`]) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; SUBRING_GENERATED;
                    o_THM] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
        REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`subring_generated l (S:C->bool)`;
                     `prod_ring (k1:D ring) (k2:E ring)`;
                     `\x:C. (rho1:C->D) x,(rho2:C->E) x`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`(g:B->C)((h:A->B)((c:num->A) i))`; `(w:num->C) i`]) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(g:B->C) o (h:A->B)`;
                 `\a. (f1:(A->bool)->D) a,(f2:(A->bool)->E) a`;
                 `ring_coset r (m:A->bool)`;
                 `\x:C. (rho1:C->D) x,(rho2:C->E) x`;
                 `r:A ring`; `subring_generated l (S:C->bool)`;
                 `quotient_ring r (m:A->bool)`;
                 `prod_ring (k1:D ring) (k2:E ring)`;
                 `n:num`; `w:num->C`; `s:C`]
    ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; o_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f1:(A->bool)->D`; `f2:(A->bool)->E`;
                 `quotient_ring r (m:A->bool)`; `k1:D ring`; `k2:E ring`;
                 `(rho1:C->D) s`; `(rho2:C->E) s`]
    ALGEBRA_TRACE_NORM_PROD_RING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_EXTENSION_FREE_BASIS; FREE_BASIS_PROJECTIVE];
      ASM_SMT_TAC[FINITE_EXTENSION_FREE_BASIS; FREE_BASIS_PROJECTIVE];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated l (S:C->bool)` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated l (S:C->bool)` THEN ASM_SIMP_TAC[]];
    SIMP_TAC[]]);;

the_interface := subalgebranormresidue_saved_interface;;
