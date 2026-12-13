(* ========================================================================= *)
(* The inertia field of a place of an algebraic closure of Q. Let k be an    *)
(* algebraic closure of Q, (v,m) a place of k over the prime p as in         *)
(* qbar.ml, I the inertia group of the valuation ring v and K^I =            *)
(* fixed_field k I its fixed field. Then v INTER K^I is a discrete valuation *)
(* ring with p irreducible that contains every I-fixed element of v; it      *)
(* determines I, an element of the Galois group lying in I exactly when it   *)
(* fixes v INTER K^I pointwise; and its residue field, also for the inertia  *)
(* group over any subfield of k, is the residue field of v, so it is         *)
(* algebraically closed.                                                     *)
(*                                                                           *)
(* Uses: FLT/qbar.ml only. Its closure is upstream HOL Light and ANT.        *)
(* ========================================================================= *)

needs "FLT/qbar.ml";;

(* ------------------------------------------------------------------------- *)
(* A criterion for discrete valuation rings, and inertia groups over a       *)
(* larger base. If w is a subring of a field whose subring structure is a    *)
(* valuation ring, and every nonzero element of w is p^s times a unit of w   *)
(* for a fixed nonzero nonunit p of w, then w is a discrete valuation ring   *)
(* and a principal ideal domain with p irreducible                           *)
(* (SUBRING_PRIME_POWER_UNITS_DVR, the argument of qbar.ml's                 *)
(* QBAR_DECOMPOSITION_FIELD_DVR for any w).                                  *)
(* The inertia group over a subfield f lies in the inertia group over the    *)
(* prime field (INERTIA_GROUP_SUBFIELD_SUBSET).                              *)
(* ------------------------------------------------------------------------- *)

let SUBRING_PRIME_POWER_UNITS_DVR = prove
 (`!(k:A ring) w p.
        field k /\ w subring_of k /\ valuation_ring(subring_generated k w) /\
        p IN w /\ ~(p = ring_0 k) /\ ~(ring_unit (subring_generated k w) p) /\
        (!c. c IN w /\ ~(c = ring_0 k)
             ==> ?s u. ring_unit (subring_generated k w) u /\
                       c = ring_mul k (ring_pow k p s) u)
        ==> DVR(subring_generated k w) /\ PID(subring_generated k w) /\
            ring_irreducible (subring_generated k w) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A->bool) SUBSET ring_carrier k /\ (p:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `PID(subring_generated k (w:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID; VALUATION_RING_IMP_INTEGRAL_DOMAIN] THEN
    X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[principal_ideal] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_0 k IN (j:A->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (w:A->bool)`; `j:A->bool`]
        IN_RING_IDEAL_0) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    ASM_CASES_TAC `j = {ring_0(k:A ring)}` THENL
     [EXISTS_TAC `ring_0 k:A` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
      MP_TAC(ISPEC `subring_generated k (w:A->bool)` IDEAL_GENERATED_0) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `?c:A. c IN j /\ ~(c = ring_0 k)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?s c u. c IN j /\ ~(c = ring_0 k) /\
              ring_unit (subring_generated k w) u /\
              c = ring_mul k (ring_pow k ((p:A)) s) (u:A)`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `c:A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_pow:A ring->A->num->A`)) (concl th))) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `c0:A` (X_CHOOSE_THEN `u0:A` STRIP_ASSUME_TAC))
      ASSUME_TAC)) THEN
    EXISTS_TAC `ring_pow k ((p:A)) s:A` THEN
    SUBGOAL_THEN `ring_pow k ((p:A)) s IN (w:A->bool)` ASSUME_TAC
    THENL [ASM_MESON_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_unit (subring_generated k w) (u0:A)` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET] THEN
      SUBGOAL_THEN
       `ring_pow k ((p:A)) s =
        ring_mul (subring_generated k w) c0 (ring_inv k (u0:A))`
      SUBST1_TAC THENL
       [REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
          lhs(concl th) = `c0:A`)) THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                     ~(b = ring_0 f)
                     ==> a = ring_mul f (ring_mul f a b) (ring_inv f b)`,
          FIELD_TAC))) THEN
        ASM_SIMP_TAC[RING_POW] THEN
        ASM_SMT_TAC[RING_UNIT_IN_CARRIER; FIELD_UNIT];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `d:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `d = ring_0(k:A ring)` THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subring_generated k (w:A->bool)`;
                     `ideal_generated (subring_generated k w)
                        {ring_pow k ((p:A)) s:A}`]
        IN_RING_IDEAL_0) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_pow:A ring->A->num->A`)) (concl th) &&
      not(can (find_term ((=) `j:A->bool`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num`
     (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `s <= t:num` MP_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        is_neg(rand(snd(dest_forall(concl th)))))) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`d:A`; `u:A`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[LE_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC)] THEN
    UNDISCH_TAC `ring_unit (subring_generated k w) (u:A)` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
    REWRITE_TAC[ring_divides; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul k (ring_pow k ((p:A)) r) (u:A)` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_ASSOC; RING_POW;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k w) = (w:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  ASM_REWRITE_TAC[DVR] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[VALUATION_RING_IMP_LOCAL] THEN DISCH_TAC THEN
    UNDISCH_TAC `~ring_unit (subring_generated k w) (p:A)` THEN
    ASM_SIMP_TAC[FIELD_UNIT; CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[ring_irreducible] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = ring_0 k) /\ ~(b:A = ring_0 k)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(p:A = ring_0 k)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `p:A`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_pow:A ring->A->num->A`)) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `s:num`
      (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC))] THEN
  FIRST_ASSUM(MP_TAC o SPEC `b:A` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_pow:A ring->A->num->A`)) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:num`
      (X_CHOOSE_THEN `u':A` STRIP_ASSUME_TAC))] THEN
  ASM_CASES_TAC `s = 0` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_LID]) THEN
    ASM_MESON_TAC[RING_UNIT_SUBRING_GENERATED; SUBSET];
    ALL_TAC] THEN
  ASM_CASES_TAC `t = 0` THENL
   [DISJ2_TAC THEN ASM_REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN `(u':A) IN ring_carrier k`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_LID]) THEN
    ASM_MESON_TAC[RING_UNIT_SUBRING_GENERATED; SUBSET];
    ALL_TAC] THEN
  UNDISCH_TAC `~ring_unit (subring_generated k w) (p:A)` THEN
  ALL_TAC THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  MP_TAC(SPEC `t:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:num` SUBST_ALL_TAC) THEN
  MP_TAC(SPEC `s:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(u:A) IN w /\ (u':A) IN w` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (u':A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  EXISTS_TAC
   `ring_mul k (ring_mul k (ring_pow k p s1) (ring_pow k p t1))
               (ring_mul k u (u':A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k p s1 IN ring_carrier k /\ ring_pow k (p:A) t1 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `p:A`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_1] THEN
  UNDISCH_TAC `ring_mul k a b = (p:A)` THEN ASM_REWRITE_TAC[ring_pow] THEN
  MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier k`))
   [`p:A`; `u:A`; `u':A`; `ring_pow k (p:A) s1`; `ring_pow k (p:A) t1`] THEN
  SPEC_TAC(`ring_pow k (p:A) s1`,`x:A`) THEN
  SPEC_TAC(`ring_pow k (p:A) t1`,`y:A`) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE);;

let INERTIA_GROUP_SUBFIELD_SUBSET = prove
 (`!(k:A ring) f b m.
        f subfield_of k
        ==> group_carrier(inertia_group(subfield_generated k f,k) I b m) SUBSET
            group_carrier
             (inertia_group(subfield_generated k {},k) I b m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated k f,k) (I:A->A)) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP; SUBSET; IN_ELIM_THM; I_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `{}:A->bool`; `f:A->bool`]
      SUBFIELD_GENERATED_MONO) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
      ASM_MESON_TAC[IN_SUBRING_0; SUBFIELD_IMP_SUBRING_OF];
      SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[inertia_group] THEN
  ABBREV_TAC
   `GQ = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC `GF = galois_group(subfield_generated k f,k) (I:A->A)` THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `group_carrier
     (subgroup_generated GQ
       {g:A->A | g IN group_carrier GQ /\ IMAGE g m = m /\
                 !x. x IN ring_carrier b ==> ring_sub k (g x) x IN m}) INTER
    group_carrier GF` THEN
  REWRITE_TAC[INTER_SUBSET] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET_INTER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `group_carrier GQ INTER
        {g:A->A | g IN group_carrier GQ /\ IMAGE g m = m /\
                  !x. x IN ring_carrier b ==> ring_sub k (g x) x IN m}` THEN
      REWRITE_TAC[SUBGROUP_GENERATED_SUBSET_CARRIER] THEN ASM SET_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; INTER_SUBSET] THEN
  MAP_EVERY EXPAND_TAC ["GQ"; "GF"] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; CONJUNCT2 GALOIS_GROUP;
              IN_INTER] THEN
  MAP_EVERY (fun gr -> MP_TAC(ISPEC gr GROUP_ID) THEN
                       MP_TAC(ISPEC gr GROUP_INV) THEN
                       MP_TAC(ISPEC gr GROUP_MUL))
   [`subgroup_generated (galois_group(subfield_generated k {},k) I)
      {g:A->A | g IN
           group_carrier (galois_group (subfield_generated k {},k) I) /\
           IMAGE g m = m /\
           (!x. x IN ring_carrier b ==> ring_sub k (g x) x IN m)}`;
    `galois_group(subfield_generated k f,k) (I:A->A)`] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; CONJUNCT2 GALOIS_GROUP] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inertia field. v INTER K^I is a discrete valuation ring with p        *)
(* irreducible, of characteristic 0, that contains every I-fixed element of  *)
(* v (QBAR_INERTIA_FIELD_DVR): by QBAR_INERTIA_GROUP_FIXED_UNIT each nonzero *)
(* element is p^s times an I-fixed unit, the two forms of I agreeing by      *)
(* ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA. The same ring contains *)
(* the elements of Q in v, its elements in m are nonunits, and an element of *)
(* the Galois group lies in I exactly when it fixes the ring pointwise       *)
(* (QBAR_INERTIA_FIELD_DVR_FIXING_GROUP): such an element fixes the          *)
(* valuation ring of the decomposition field, so it lies in the              *)
(* decomposition group by QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP, and it acts *)
(* trivially modulo m on v by QBAR_INERTIA_GROUP_FIXED_RESIDUE, so it lies   *)
(* in I by QBAR_INERTIA_GROUP_VALUATION. For k algebraically closed and any  *)
(* subfield f of k, the residue field of v INTER K^(I_f), with I_f the       *)
(* inertia group over f, is algebraically closed                             *)
(* (QBAR_INERTIA_FIELD_RESIDUE_ALGEBRAICALLY_CLOSED): K^I lies in K^(I_f),   *)
(* so by FIXED_RESIDUE the residue map of v restricted to v INTER K^(I_f) is *)
(* an epimorphism onto v/m with kernel m INTER K^(I_f), and v/m is           *)
(* algebraically closed (VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED).    *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_FIELD_DVR = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> DVR(subring_generated k
                 (v INTER
                  fixed_field k
                   (group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m)))) /\
            ring_irreducible
             (subring_generated k
               (v INTER
                fixed_field k
                 (group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m))))
             (ring_of_num k p) /\
            ring_char
             (subring_generated k
               (v INTER
                fixed_field k
                 (group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)))) = 0 /\
            !y. y IN v /\
                (!f. f IN group_carrier
                           (inertia_group(subfield_generated k {},k) I
                              (subring_generated k v) m)
                     ==> f y = y)
                ==> y IN v INTER
                         fixed_field k
                          (group_carrier
                            (inertia_group(subfield_generated k {},k) I
                               (subring_generated k v) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  ABBREV_TAC
   `II = inertia_group(subfield_generated k {},k) (I:A->A)
          (ring_of_integers k) (m INTER ring_carrier(ring_of_integers k))` THEN
  SUBGOAL_THEN
   `group_carrier(II:(A->A)group) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [EXPAND_TAC "II" THEN REWRITE_TAC[inertia_group] THEN
    REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `KI = fixed_field k (group_carrier(II:(A->A)group))` THEN
  SUBGOAL_THEN
   `(KI:A->bool) subfield_of k /\
    (!x. x IN KI <=>
         x IN ring_carrier k /\ !g. g IN group_carrier II ==> g x = x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "KI" THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`; `group_carrier(II:(A->A)group)`]
      FIXED_FIELD_GALOIS_SUBSET) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v INTER KI:A->bool) subring_of k` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  REWRITE_TAC[RING_CHAR_SUBRING_GENERATED] THEN ASM_REWRITE_TAC[IN_INTER] THEN
  SUBGOAL_THEN
   `!y:A. y IN v /\ (!f. f IN group_carrier II ==> f y = y)
          ==> y IN v /\ y IN ring_carrier k /\
              (!g. g IN group_carrier II ==> g y = y)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(y:A) IN v` THEN
    UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (subfield_generated k KI) (v INTER KI:A->bool) =
    subring_generated k (v INTER KI)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBRING_GENERATED;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN `(v INTER KI:A->bool) subring_of subfield_generated k KI`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SUBRING_OF_SUBFIELD_GENERATED_EQ] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN SET_TAC[];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `valuation_ring(subring_generated k (v INTER KI:A->bool))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `subring_generated k (v INTER KI:A->bool)`)) THEN
    MATCH_MP_TAC VALUATION_SUBRING_IMP_VALUATION_RING THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `KI:A->bool`]
      VALUATION_SUBRING_SUBFIELD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN m /\ ~(ring_of_num k p = ring_0 k) /\
    ~(ring_inv k (ring_of_num k p) IN v) /\
    ring_of_num k p IN (v INTER KI:A->bool)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_of_num k p IN (m:A->bool)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&p:int` o check (fun th ->
        can (find_term ((=) `ring_of_int:A ring->int->A`)) (concl th))) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; INTEGER_RULE `!a:int. a divides a`];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num k p = ring_0(k:A ring))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_SMT_TAC[PRIME_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_of_num k p IN (m:A->bool)` THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
        VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ASM_SMT_TAC[IN_SUBRING_NUM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v INTER KI:A->bool`; `ring_of_num k p:A`]
    SUBRING_PRIME_POWER_UNITS_DVR) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:A) IN v /\ c IN KI` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_INTER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `c:A`]
    QBAR_INERTIA_GROUP_FIXED_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    UNDISCH_TAC `(c:A) IN KI` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_unit (subring_generated k v) (u:A)` THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; IN_INTER] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN KI` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(u:A) IN ring_carrier k /\
      ring_pow k (ring_of_num k p) s IN ring_carrier k /\
      ~(ring_pow k (ring_of_num k p) s = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_OF_NUM; FIELD_POW_EQ_0] THEN
      ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `u = ring_mul k (ring_inv k (ring_pow k (ring_of_num k p) s)) (c:A)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `c:A`)) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                   ~(a = ring_0 f)
                   ==> b = ring_mul f (ring_inv f a) (ring_mul f a b)`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(KI:A->bool) subring_of k` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC IN_SUBFIELD_INV THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ASM_SMT_TAC[IN_INTER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `KI:A->bool`; `u:A`] IN_SUBFIELD_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(u:A) IN KI` THEN ASM_REWRITE_TAC[]);;

let QBAR_INERTIA_FIELD_DVR_FIXING_GROUP = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> ?d. d SUBSET v /\
                v INTER ring_carrier(subfield_generated k {})
                SUBSET d /\
                DVR(subring_generated k d) /\
                ring_irreducible (subring_generated k d) (ring_of_num k p) /\
                (!x. x IN d /\ x IN m
                     ==> ~ring_unit (subring_generated k d) x) /\
                (!f. f IN group_carrier
                           (galois_group(subfield_generated k {},k) I)
                     ==> (f IN group_carrier
                                (inertia_group
                                  (subfield_generated k {},k)
                                   I (subring_generated k v) m) <=>
                          !x. x IN d ==> f x = x)) /\
                (!y. y IN v /\
                     (!f. f IN group_carrier
                                (inertia_group
                                  (subfield_generated k {},k)
                                   I (subring_generated k v) m)
                          ==> f y = y)
                     ==> y IN d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_FIELD_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `KI = fixed_field k
          (group_carrier
            (inertia_group(subfield_generated k {},k) I
               (subring_generated k v) (m:A->bool)))` THEN
  EXISTS_TAC `v INTER KI:A->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(subfield_generated k {},k) I
                   (subring_generated k v) (m:A->bool)) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(KI:A->bool) subfield_of k /\
    (!x. x IN KI <=>
         x IN ring_carrier k /\
         !g. g IN group_carrier
                    (inertia_group(subfield_generated k {},k) I
                       (subring_generated k v) m)
             ==> g x = x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "KI" THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`;
                   `group_carrier
                     (inertia_group(subfield_generated k {},k)
                      I (subring_generated k v) (m:A->bool))`]
      FIXED_FIELD_GALOIS_SUBSET) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v INTER KI:A->bool) subring_of k` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated k {}) SUBSET
      ring_carrier(k:A ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:A->A) IN group_carrier
                   (galois_group(subfield_generated k {},k) I)`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; IN_INTER] THEN
    UNDISCH_TAC `(x:A) IN m` THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_UNIT_0] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL; TRIVIAL_RING_10];
    ALL_TAC] THEN
  X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[IN_INTER] THEN X_GEN_TAC `x:A` THEN
    STRIP_TAC THEN
    UNDISCH_TAC `(x:A) IN KI` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "decomposition_group"
                             with Failure _ -> false)) (concl th))) THEN
  ABBREV_TAC
   `Dg = decomposition_group(subfield_generated k {},k) (I:A->A)
          (m INTER ring_carrier(ring_of_integers k))` THEN
  SUBGOAL_THEN
   `group_carrier(Dg:(A->A)group) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I) /\
    group_carrier
     (inertia_group(subfield_generated k {},k) I (subring_generated k v)
       m) SUBSET group_carrier(Dg:(A->A)group)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Dg" THEN CONJ_TAC THENL
     [REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        can (find_term ((=) `ring_of_integers:A ring->A ring`))
          (lhs(concl th)) &&
        can (find_term (fun t -> try fst(dest_const t) = "inertia_group"
          with Failure _ -> false)) (lhs(concl th)))) THEN
      REWRITE_TAC[decomposition_group; inertia_group] THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `Fd = fixed_field k (group_carrier(Dg:(A->A)group))` THEN
  SUBGOAL_THEN
   `(Fd:A->bool) subfield_of k /\
    (!x. x IN Fd <=>
         x IN ring_carrier k /\ !g. g IN group_carrier Dg ==> g x = x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fd" THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`; `group_carrier(Dg:(A->A)group)`]
      FIXED_FIELD_GALOIS_SUBSET) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v INTER Fd:A->bool) subring_of k` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) IN group_carrier Dg` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
      QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    UNDISCH_TAC
     `(f:A->A) IN group_carrier
                   (galois_group(subfield_generated k {},k) I)` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    STRIP_TAC THEN X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_INTER] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `KI:A->bool`)) (concl th) &&
      not(can (find_term ((=) `ring_carrier(k:A ring)`)) (concl th)))) THEN
    ASM_REWRITE_TAC[IN_INTER] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:A) IN v` THEN
      UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN SET_TAC[];
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    UNDISCH_TAC `(x:A) IN Fd` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o
      (fun th -> try CONJUNCT2 th with Failure _ -> th)) THEN
    UNDISCH_TAC
     `(g:A->A) IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)` THEN
    UNDISCH_TAC
     `group_carrier
       (inertia_group(subfield_generated k {},k) I
         (subring_generated k v) m) SUBSET group_carrier(Dg:(A->A)group)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `ring_of_integers:A ring->A ring`)) (lhs(concl th)) &&
    can (find_term (fun t -> try fst(dest_const t) = "inertia_group"
      with Failure _ -> false)) (lhs(concl th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier
                 (decomposition_group (subfield_generated k {},k) I m)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "decomposition_group"
                               with Failure _ -> false)) (rhs(concl th)) &&
      not (can (find_term ((=) `ring_of_integers:A ring->A ring`))
             (rhs(concl th))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->A) v = v /\ IMAGE f m = m` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                     `k:A ring`; `v:A->bool`; `m:A->bool`]
        VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\s. (f:A->A) IN s`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      UNDISCH_TAC
       `(f:A->A) IN group_carrier
          (decomposition_group (subfield_generated k {},k) I m)` THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `a:A`]
    QBAR_INERTIA_GROUP_FIXED_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(f:A->A) y = y` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `KI:A->bool`)) (concl th) &&
      not(can (find_term ((=) `ring_carrier(k:A ring)`)) (concl th)))) THEN
    ASM_REWRITE_TAC[IN_INTER] THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:A) IN v` THEN
      UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN SET_TAC[];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `inertia_group(subfield_generated k {},k) I (ring_of_integers k)
        (m INTER ring_carrier(ring_of_integers k)) =
      inertia_group(subfield_generated k {},k) I
        (subring_generated k v) (m:A->bool)`
    (fun th -> REWRITE_TAC[GSYM th]) THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
        ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated k v) (m:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) (ring_sub k a y) IN m` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (f:A->A) m = m` THEN
    UNDISCH_TAC `ring_sub k a y IN (m:A->bool)` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(a:A) IN v` THEN UNDISCH_TAC `(y:A) IN v` THEN
    UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (f:A->A)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:A->A) IN group_carrier
                   (galois_group(subfield_generated k {},k) I)` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((f:A->A) a) a =
    ring_sub k (f (ring_sub k a y)) (ring_sub k a y)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a:A`; `y:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(f:A->A) a IN ring_carrier k` MP_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k,k) (f:A->A)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(a:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(y:A) IN ring_carrier k` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                 `(f:A->A) (ring_sub k a y)`; `ring_sub k a y:A`]
    IN_RING_IDEAL_SUB) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  REWRITE_TAC[ring_sub; CONJUNCT2 SUBRING_GENERATED]);;

let QBAR_INERTIA_FIELD_RESIDUE_ALGEBRAICALLY_CLOSED = prove
 (`!(k:A ring) p v m f.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        f subfield_of k
        ==> algebraically_closed_field
             (quotient_ring
               (subring_generated k
                 (v INTER
                  fixed_field k
                   (group_carrier
                     (inertia_group(subfield_generated k f,k) I
                        (subring_generated k v) m))))
               (m INTER
                fixed_field k
                 (group_carrier
                   (inertia_group(subfield_generated k f,k) I
                      (subring_generated k v) m))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated (k:A ring) {},k) I`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `IF = inertia_group(subfield_generated k f,k) (I:A->A)
           (subring_generated k v) m` THEN
  ABBREV_TAC `KF = fixed_field k (group_carrier(IF:(A->A)group))` THEN
  SUBGOAL_THEN
   `group_carrier(IF:(A->A)group) SUBSET
    group_carrier(galois_group(subfield_generated k f,k) I)`
  ASSUME_TAC THENL
   [EXPAND_TAC "IF" THEN
    REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(KF:A->bool) subfield_of k /\
    (!x. x IN KF <=>
         x IN ring_carrier k /\ !g. g IN group_carrier IF ==> g x = x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "KF" THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
    REWRITE_TAC[fixed_field] THEN
    MATCH_MP_TAC SUBFIELD_OF_COMMON_FIXPOINTS THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:A->A) IN group_carrier(galois_group(subfield_generated k f,k) I)`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v INTER KF:A->bool) subring_of k` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated k v) (m:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN
  MATCH_MP_TAC ISOMORPHIC_RING_ALGEBRAICALLY_CLOSED_FIELD THEN
  SUBGOAL_THEN
   `m INTER KF =
    ring_kernel(subring_generated k (v INTER KF),
                quotient_ring (subring_generated k v) m)
               (ring_coset (subring_generated k v) (m:A->bool))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_kernel] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; QUOTIENT_RING_0] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN v` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `x:A`]
        RING_COSET_EQ_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT;
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC FIRST_RING_EPIMORPHISM_THEOREM THEN
  REWRITE_TAC[ring_epimorphism] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `subring_generated k (v INTER KF) =
      subring_generated (subring_generated k v) (v INTER KF:A->bool)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[SUBRING_GENERATED_SUBRING_GENERATED] THEN
      AP_TERM_TAC THEN SET_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_INTER] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `a:A`]
    QBAR_INERTIA_GROUP_FIXED_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:A` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `a:A`;
                   `y:A`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ring_sub k a y IN (m:A->bool)` THEN
    REWRITE_TAC[ring_sub; CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INTER] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:A) IN v` THEN
    UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->bool`; `subring_generated k (v:A->bool)`;
                 `m:A->bool`] INERTIA_GROUP_SUBFIELD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;
