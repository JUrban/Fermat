(* ========================================================================= *)
(* The residue pairing and Riemann-Roch in Kahler form over an algebraically *)
(* closed k, in every characteristic.                                        *)
(*                                                                           *)
(* CURVE_WEIL_KAEHLER_AGREE: for a nonzero differential om with divisor c    *)
(* and any family R of canonical residue data, a |-> curve_residue_sum (k,l) *)
(* h R om a is a nonzero Weil differential whose maximal divisor is c. It is *)
(* k-linear on the repartitions (the sums move to one finite set of places), *)
(* vanishes on A(c) (each term is a residue of a regular differential) and   *)
(* on the diagonal (the residue theorem of curveresthm.ml), and at a place v *)
(* the repartition (t g)^-1 at v and 0 elsewhere, where om = g dt, has       *)
(* residue sum 1 and lies in A(d) once d(v) > c(v). Riemann-Roch in Weil     *)
(* form (CURVE_GENUS_RIEMANN_ROCH, curveweil.ml) then gives                  *)
(* CURVE_KAHLER_RIEMANN_ROCH: ell d - ell(c - d) = deg d + 1 - g for every   *)
(* divisor d, deg c = 2g - 2 and ell c = g.                                  *)
(*                                                                           *)
(* The theorems: CURVE_RIEMANN_ROCH_OF_RESIDUE_THEOREM_K and                 *)
(* CURVE_RIEMANN_ROCH_ALGCLOSED with its _CURVE and _TRANSCENDENTAL forms;   *)
(* the degree and ell of a canonical divisor from Riemann-Roch (any field)   *)
(* and over an algebraically closed k; CURVE_GENUS_FORMULA_EQ; the dimension *)
(* of the regular differentials; a differential with simple poles exactly at *)
(* two given places. The comparison theorems                                 *)
(* CURVE_WEIL_KAEHLER_IN_WEIL_SPACE (perfect k, the residue theorem as a     *)
(* hypothesis) and CURVE_WEIL_KAEHLER_NONZERO_MAXIMAL (k algebraically       *)
(* closed). Also CURVE_WEIL_KAEHLER_SPACE_LE_CANONICAL (k algebraically      *)
(* closed).                                                                  *)
(*                                                                           *)
(* ell d is module_dimension k of the k-span of curve_lspace (k,l) h d; the  *)
(* genus is curve_genus (k,l) h except in CURVE_GENUS_FORMULA_EQ, which is   *)
(* about the formula: there the genus is written out, (deg of the divisor of *)
(* a chosen nonzero om + 2) DIV 2, and 0 when Omega is 0. Some hypotheses    *)
(* are kept where the proofs do not need them.                               *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 39 theorems of this file are kept.  *)

needs "FLT/curveresthm.ml";;
needs "FLT/curveweil.ml";;
needs "FLT/curvebcfibre.ml";;

(* ------------------------------------------------------------------------- *)
(* The residue pairing on the repartitions                                   *)
(* ------------------------------------------------------------------------- *)

(* The residue sum depends only on the values at the places                  *)
let CURVE_RESIDUE_SUM_RESTRICTION = prove
 (`!k l (h:A->B) R om a.
        curve_residue_sum (k,l) h R om
         (RESTRICTION {w | curve_place (k,l) h w} a) =
        curve_residue_sum (k,l) h R om a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_residue_sum; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION]);;

(* The residue sum lies in k                                                 *)
let CURVE_RESIDUE_SUM_IN_CARRIER = prove
 (`!k l (h:A->B) R om a.
        curve_residue_sum (k,l) h R om a IN ring_carrier k`,
  REWRITE_TAC[curve_residue_sum; RING_SUM]);;

(* The trace of a residue is additive                                        *)
let CURVE_RESIDUE_TRACE_ADD = prove
 (`!k l (h:A->B) w t res x z.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_canonical_residue_data (k,l) h w t res /\
        x IN ring_carrier l /\ z IN ring_carrier l
        ==> algebra_trace
             (k,quotient_ring (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
             (ring_coset (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
             (res(ring_add l x z)) =
            ring_add k
             (algebra_trace
               (k,quotient_ring (subring_generated l w)
                   {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
               (ring_coset (subring_generated l w)
                   {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
               (res x))
             (algebra_trace
               (k,quotient_ring (subring_generated l w)
                   {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
               (ring_coset (subring_generated l w)
                   {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
               (res z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [curve_canonical_residue_data]) THEN
  REWRITE_TAC[CURVE_LOCAL_RESIDUE_DATA_IFF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPECL [`x:B`; `z:B`] o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ALGEBRA_TRACE_ADD THEN ASM_SIMP_TAC[]);;

(* The trace of a residue is k-linear                                        *)
let CURVE_RESIDUE_TRACE_SCALAR = prove
 (`!k l (h:A->B) w t res c x.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_canonical_residue_data (k,l) h w t res /\
        c IN ring_carrier k /\ x IN ring_carrier l
        ==> algebra_trace
             (k,quotient_ring (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
             (ring_coset (subring_generated l w)
                 {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
             (res(ring_mul l (h c) x)) =
            ring_mul k c
             (algebra_trace
               (k,quotient_ring (subring_generated l w)
                   {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
               (ring_coset (subring_generated l w)
                   {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o h)
               (res x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [curve_canonical_residue_data]) THEN
  REWRITE_TAC[CURVE_LOCAL_RESIDUE_DATA_IFF] THEN
  ABBREV_TAC
   `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPECL [`c:A`; `x:B`] o CONJUNCT1 o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(REWRITE_RULE[o_THM] (ISPECL
    [`ring_coset (subring_generated l w) m o (h:A->B)`; `k:A ring`;
     `quotient_ring (subring_generated l w) (m:B->bool)`; `c:A`;
     `(res:B->B->bool) x`] ALGEBRA_TRACE_SCALAR)) THEN
  ASM_SIMP_TAC[]);;

(* The residue sum over a set s of places outside which every term is the    *)
(* residue of an element of O_w                                              *)
let CURVE_RESIDUE_SUM_SUPERSET = prove
 (`!k l (h:A->B) R om a s.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> curve_canonical_residue_data (k,l) h w
                  (curve_uniformizer l w) (R w)) /\
        s SUBSET {w | curve_place (k,l) h w} /\
        (!w. curve_place (k,l) h w /\ ~(w IN s)
             ==> ring_mul l (a w)
                  (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om) IN
                 w)
        ==> curve_residue_sum (k,l) h R om a =
            ring_sum k s
             (\w. algebra_trace
                   (k,quotient_ring (subring_generated l w)
                       {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})
                   (ring_coset (subring_generated l w)
                       {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} o
                    h)
                   (R w (ring_mul l (a w)
                          (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                            om))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[curve_residue_sum; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_RESIDUE_TERM_ZERO THEN
  EXISTS_TAC `curve_uniformizer l (w:B->bool)` THEN
  ASM_SIMP_TAC[]);;

(* The residue pairing is additive on the repartitions                       *)
let CURVE_RESIDUE_SUM_ADD = prove
 (`!k l (h:A->B) R om a b.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> curve_canonical_residue_data (k,l) h w
                  (curve_uniformizer l w) (R w)) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        a IN group_carrier(FST(curve_adele_space (k,l) h)) /\
        b IN group_carrier(FST(curve_adele_space (k,l) h))
        ==> curve_residue_sum (k,l) h R om
             (group_mul (FST(curve_adele_space (k,l) h)) a b) =
            ring_add k (curve_residue_sum (k,l) h R om a)
                       (curve_residue_sum (k,l) h R om b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
    THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `om:(B->B)->bool`]
    CURVE_KAHLER_COEFF_POLES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b:(B->bool)->B`]
    CURVE_ADELE_SPACE_CARRIER_ALT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:(B->bool)->B`]
    CURVE_ADELE_SPACE_CARRIER_ALT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CURVE_ADELE_SPACE_OPS; CURVE_RESIDUE_SUM_RESTRICTION] THEN
  ABBREV_TAC
   `S = {w | curve_place (k,l) (h:A->B) w /\ ~((a:(B->bool)->B) w IN w)}
        UNION {w | curve_place (k,l) h w /\ ~((b:(B->bool)->B) w IN w)}
        UNION {w | curve_place (k,l) h w /\
                   ~(curve_kahler_coeff (k,l) h (curve_uniformizer l w) om
                     IN w)}` THEN
  SUBGOAL_THEN `FINITE (S:(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[FINITE_UNION] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(S:(B->bool)->bool) SUBSET {w | curve_place (k,l) (h:A->B) w}`
  (LABEL_TAC "sub") THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w /\ ~(w IN S)
        ==> ring_mul l ((a:(B->bool)->B) w)
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om) IN w /\
            ring_mul l ((b:(B->bool)->B) w)
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om) IN w /\
            ring_mul l (ring_add l (a w) (b w))
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om) IN w`
  (LABEL_TAC "out") THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:(B->bool)->B) w IN w /\ (b:(B->bool)->B) w IN w /\
      curve_kahler_coeff (k,l) (h:A->B) (curve_uniformizer l w) om IN w`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((w:B->bool) IN S)` THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `R:(B->bool)->B->B->bool`; `om:(B->B)->bool`; `a:(B->bool)->B`;
    `S:(B->bool)->bool`] CURVE_RESIDUE_SUM_SUPERSET) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `R:(B->bool)->B->B->bool`; `om:(B->B)->bool`; `b:(B->bool)->B`;
    `S:(B->bool)->bool`] CURVE_RESIDUE_SUM_SUPERSET) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `R:(B->bool)->B->B->bool`; `om:(B->B)->bool`;
    `\w:B->bool. ring_add l ((a:(B->bool)->B) w) ((b:(B->bool)->B) w)`;
    `S:(B->bool)->bool`] CURVE_RESIDUE_SUM_SUPERSET) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  USE_THEN "sub" (MP_TAC o SPEC `w:B->bool` o
    REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; CURVE_KAHLER_COEFF_IN_CARRIER] THEN
  MATCH_MP_TAC CURVE_RESIDUE_TRACE_ADD THEN
  EXISTS_TAC `curve_uniformizer l (w:B->bool)` THEN
  ASM_SIMP_TAC[RING_MUL; CURVE_KAHLER_COEFF_IN_CARRIER]);;

(* The residue pairing is k-linear on the repartitions                       *)
let CURVE_RESIDUE_SUM_CMUL = prove
 (`!k l (h:A->B) R om c a.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> curve_canonical_residue_data (k,l) h w
                  (curve_uniformizer l w) (R w)) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        c IN ring_carrier k /\
        a IN group_carrier(FST(curve_adele_space (k,l) h))
        ==> curve_residue_sum (k,l) h R om
             (SND(curve_adele_space (k,l) h) c a) =
            ring_mul k c (curve_residue_sum (k,l) h R om a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
    THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `om:(B->B)->bool`]
    CURVE_KAHLER_COEFF_POLES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:(B->bool)->B`]
    CURVE_ADELE_SPACE_CARRIER_ALT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[CURVE_ADELE_SPACE_OPS; CURVE_RESIDUE_SUM_RESTRICTION] THEN
  ABBREV_TAC
   `S = {w | curve_place (k,l) (h:A->B) w /\ ~((a:(B->bool)->B) w IN w)}
        UNION {w | curve_place (k,l) h w /\
                   ~(curve_kahler_coeff (k,l) h (curve_uniformizer l w) om
                     IN w)}` THEN
  SUBGOAL_THEN `FINITE (S:(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[FINITE_UNION] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(S:(B->bool)->bool) SUBSET {w | curve_place (k,l) (h:A->B) w}`
  (LABEL_TAC "sub") THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w /\ ~(w IN S)
        ==> ring_mul l ((a:(B->bool)->B) w)
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om) IN w /\
            ring_mul l (ring_mul l (h c) (a w))
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om) IN w`
  (LABEL_TAC "out") THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:(B->bool)->B) w IN w /\
      curve_kahler_coeff (k,l) (h:A->B) (curve_uniformizer l w) om IN w`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((w:B->bool) IN S)` THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `R:(B->bool)->B->B->bool`; `om:(B->B)->bool`; `a:(B->bool)->B`;
    `S:(B->bool)->bool`] CURVE_RESIDUE_SUM_SUPERSET) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `R:(B->bool)->B->B->bool`; `om:(B->B)->bool`;
    `\w:B->bool. ring_mul l ((h:A->B) c) ((a:(B->bool)->B) w)`;
    `S:(B->bool)->bool`] CURVE_RESIDUE_SUM_SUPERSET) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN
  USE_THEN "sub" (MP_TAC o SPEC `w:B->bool` o
    REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; CURVE_KAHLER_COEFF_IN_CARRIER] THEN
  MATCH_MP_TAC CURVE_RESIDUE_TRACE_SCALAR THEN
  EXISTS_TAC `curve_uniformizer l (w:B->bool)` THEN
  ASM_SIMP_TAC[RING_MUL; CURVE_KAHLER_COEFF_IN_CARRIER]);;

(* The residue pairing is a k-linear form on the repartitions                *)
let CURVE_RESIDUE_SUM_DUAL = prove
 (`!k l (h:A->B) R om.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> curve_canonical_residue_data (k,l) h w
                  (curve_uniformizer l w) (R w)) /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
             (\a. curve_residue_sum (k,l) h R om a) IN
            group_carrier(FST(dual_module k (curve_adele_space (k,l) h)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
    THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP IN_DUAL_MODULE th]) THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; GROUP_MUL; CURVE_RESIDUE_SUM_IN_CARRIER;
               CURVE_RESIDUE_SUM_ADD; CURVE_RESIDUE_SUM_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* The pairing on A(c) and on the constants                                  *)
(* ------------------------------------------------------------------------- *)

(* x y lies in O_w when x = 0 or ord x + ord y >= 0                          *)
let CURVE_PLACE_MUL_ORD = prove
 (`!k l (h:A->B) w x y.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ y IN ring_carrier l /\
        (x = ring_0 l \/ &0 <= curve_ord l w x + curve_ord l w y)
        ==> ring_mul l x y IN w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  ASM_CASES_TAC `y:B = ring_0 l` THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `y:B`]
    CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `x:B = ring_0 l \/ &0 <= curve_ord l w x + curve_ord l w y` THEN
  ASM_REWRITE_TAC[]);;

(* The residue pairing vanishes on A(c), c the divisor of om                 *)
let CURVE_RESIDUE_SUM_BDD_ZERO = prove
 (`!k l (h:A->B) R om c a.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> curve_canonical_residue_data (k,l) h w
                  (curve_uniformizer l w) (R w)) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag c w =
                 curve_ord l w
                  (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om)) /\
        a IN curve_adele_bdd (k,l) h c
        ==> curve_residue_sum (k,l) h R om a = ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CURVE_ADELE_BDD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "c")
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:(B->bool)->B`]
    CURVE_ADELE_SPACE_CARRIER_ALT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[curve_residue_sum; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `w:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_RESIDUE_TERM_ZERO THEN
  EXISTS_TAC `curve_uniformizer l (w:B->bool)` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC CURVE_PLACE_MUL_ORD THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[CURVE_KAHLER_COEFF_IN_CARRIER] THEN
  REMOVE_THEN "c" (MP_TAC o SPEC `w:B->bool`) THEN
  REMOVE_THEN "bd" (MP_TAC o SPEC `w:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

(* The residue pairing vanishes on the constant families (the residue        *)
(* theorem)                                                                  *)
let CURVE_RESIDUE_SUM_DIAGONAL = prove
 (`!k l (h:A->B) R om x.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> curve_canonical_residue_data (k,l) h w
                  (curve_uniformizer l w) (R w)) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\ x IN ring_carrier l
        ==> curve_residue_sum (k,l) h R om
             (RESTRICTION {w | curve_place (k,l) h w} (\w. x)) = ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CURVE_RESIDUE_SUM_RESTRICTION] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x0:B`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC CURVE_RESIDUE_THEOREM_GEN THEN EXISTS_TAC `x0:B` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A repartition with residue sum 1                                          *)
(* ------------------------------------------------------------------------- *)

(* (a b)^-1 b = a^-1 in a field                                              *)
let FIELD_INV_MUL_RCANCEL = prove
 (`!(f:A ring) a b.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_0 f) /\ ~(b = ring_0 f)
        ==> ring_mul f (ring_inv f (ring_mul f a b)) b = ring_inv f a`,
  FIELD_TAC);;

(* At a place v, the repartition (t g)^-1 at v and 0 elsewhere (t the        *)
(* uniformizer, g the coefficient of om on dt) has residue sum 1 and lies in *)
(* A(d) when ord_v g < d(v)                                                  *)
let CURVE_RESIDUE_SUM_LOCAL_ADELE = prove
 (`!k l (h:A->B) R om v.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> curve_canonical_residue_data (k,l) h w
                  (curve_uniformizer l w) (R w)) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om = group_id(FST(kahler_module (k,l) h))) /\
        curve_place (k,l) h v
        ==> ?a. a IN group_carrier(FST(curve_adele_space (k,l) h)) /\
                curve_residue_sum (k,l) h R om a = ring_1 k /\
                !d. curve_ord l v
                     (curve_kahler_coeff (k,l) h (curve_uniformizer l v) om) <
                    dest_frag d v
                    ==> a IN curve_adele_bdd (k,l) h d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT)
    THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
    THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `curve_uniformizer l (v:B->bool)`; `om:(B->B)->bool`]
    CURVE_KAHLER_COEFF_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_canonical_residue_data (k,l) (h:A->B) v (curve_uniformizer l v)
     (R v)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `curve_uniformizer l (v:B->bool)`; `om:(B->B)->bool`]
    CURVE_KAHLER_COEFF_IN_CARRIER) THEN
  ABBREV_TAC `t = curve_uniformizer l (v:B->bool)` THEN
  ABBREV_TAC `g = curve_kahler_coeff (k,l) (h:A->B) t om` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l v (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord l v (ring_inv l (ring_mul l t (g:B))) =
    --(&1 + curve_ord l v g)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `ring_mul l t (g:B)`] CURVE_ORD_INV) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `t:B`; `g:B`] CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = RESTRICTION {w | curve_place (k,l) (h:A->B) w}
         (\w. if w = v then ring_inv l (ring_mul l t g) else ring_0 l)` THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> (a:(B->bool)->B) w =
            if w = v then ring_inv l (ring_mul l t g) else ring_0 l`
  (LABEL_TAC "aw") THENL
   [EXPAND_TAC "a" THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `EXTENSIONAL {w | curve_place (k,l) (h:A->B) w} (a:(B->bool)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:(B->bool)->B) v = ring_inv l (ring_mul l t g)`
  ASSUME_TAC THENL
   [USE_THEN "aw" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w /\ ~(w = v)
        ==> (a:(B->bool)->B) w = ring_0 l`
  ASSUME_TAC THENL
   [USE_THEN "aw" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> (a:(B->bool)->B) w IN ring_carrier l`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "aw" (fun th -> ASM_SIMP_TAC[th]) THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_INV; RING_MUL; RING_0];
    ALL_TAC] THEN
  REMOVE_THEN "aw" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(a:(B->bool)->B) IN
    group_carrier(FST(curve_adele_space (k,l) (h:A->B)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_ADELE_SPACE_CARRIER_ALT] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{v:B->bool}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `w:B->bool = v` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((a:(B->bool)->B) w IN w)` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `a:(B->bool)->B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `R:(B->bool)->B->B->bool`; `om:(B->B)->bool`; `a:(B->bool)->B`;
      `{v:B->bool}`] CURVE_RESIDUE_SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
        CURVE_PLACE_IMP) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; CURVE_KAHLER_COEFF_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_SUM_SING; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_inv l (ring_mul l t g)) g = ring_inv l (t:B)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_INV_MUL_RCANCEL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CURVE_RESIDUE_TERM_SIMPLE THEN EXISTS_TAC `t:B` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
      (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)]);
    X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[IN_CURVE_ADELE_BDD] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `w:B->bool = v` THENL
     [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
      UNDISCH_TAC `curve_ord l v (g:B) < dest_frag (d:(B->bool)frag) v` THEN
      INT_ARITH_TAC;
      DISJ1_TAC THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The Kahler-Weil comparison and Kahler Riemann-Roch                        *)
(* ------------------------------------------------------------------------- *)

(* The residue pairing of a nonzero differential om is a nonzero Weil        *)
(* differential with maximal divisor the divisor c of om (for the family R;  *)
(* k algebraically closed)                                                   *)
let CURVE_WEIL_KAEHLER_AGREE = prove
 (`!k l (h:A->B) R om c.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> curve_canonical_residue_data (k,l) h w
                  (curve_uniformizer l w) (R w)) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om = group_id(FST(kahler_module (k,l) h))) /\
        c IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag c w =
                 curve_ord l w
                  (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om))
        ==> ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
                  ==> curve_residue_sum (k,l) h R om a = ring_0 k) /\
            RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
             (\a. curve_residue_sum (k,l) h R om a) IN
            curve_weil_space (k,l) h c /\
            !d. d IN group_carrier(free_abelian_group
                                   {w | curve_place (k,l) h w}) /\
                RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
                 (\a. curve_residue_sum (k,l) h R om a) IN
                curve_weil_space (k,l) h d
                ==> !w. curve_place (k,l) h w
                        ==> dest_frag d w <= dest_frag c w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT)
    THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
    THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `v:B->bool` o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `R:(B->bool)->B->B->bool`; `om:(B->B)->bool`; `v:B->bool`]
      CURVE_RESIDUE_SUM_LOCAL_ADELE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:(B->bool)->B` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o SPEC `a:(B->bool)->B`) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `R:(B->bool)->B->B->bool`; `om:(B->B)->bool`] CURVE_RESIDUE_SUM_DUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[curve_weil_space; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `a:(B->bool)->B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:(B->bool)frag`]
        CURVE_ADELE_BDD_SUBSET_REPARTITIONS) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `a:(B->bool)->B`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
      MATCH_MP_TAC CURVE_RESIDUE_SUM_BDD_ZERO THEN
      EXISTS_TAC `c:(B->bool)frag` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
      MATCH_MP_TAC CURVE_RESIDUE_SUM_DIAGONAL THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `d:(B->bool)frag` THEN
    REWRITE_TAC[curve_weil_space; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "bdd") ASSUME_TAC))) THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `R:(B->bool)->B->B->bool`; `om:(B->B)->bool`; `v:B->bool`]
      CURVE_RESIDUE_SUM_LOCAL_ADELE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:(B->bool)->B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `d:(B->bool)frag`)))) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `dest_frag (c:(B->bool)frag) v < dest_frag (d:(B->bool)frag) v` THEN
      ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    REMOVE_THEN "bdd" (MP_TAC o SPEC `a:(B->bool)->B`) THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; FIELD_NONTRIVIAL]]);;

(* Kahler Riemann-Roch (k algebraically closed, every characteristic):       *)
(* for the divisor c of a nonzero differential, ell d - ell(c - d) =         *)
(* deg d + 1 - genus, deg c = 2 genus - 2 and ell c = genus                  *)
let CURVE_KAHLER_RIEMANN_ROCH = prove
 (`!k l (h:A->B) om c.
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om = group_id(FST(kahler_module (k,l) h))) /\
        c IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag c w =
                 curve_ord l w
                  (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om))
        ==> (!d. d IN
             group_carrier(free_abelian_group {w | curve_place (k,l) h w})
                 ==> &(module_dimension k
                       (submodule_generated k (algebra_module (k,l) h)
                         (curve_lspace (k,l) h d))) -
                     &(module_dimension k
                       (submodule_generated k (algebra_module (k,l) h)
                         (curve_lspace (k,l) h (frag_sub c d)))) =
                     curve_divisor_degree (k,l) h d + &1 -
                         &(curve_genus (k,l) h)) /\
            curve_divisor_degree (k,l) h c = &2 * &(curve_genus (k,l) h) -
                &2 /\
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h c)) = curve_genus (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
    THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RESIDUE_FAMILY_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `R:(B->bool)->B->B->bool`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `R:(B->bool)->B->B->bool`; `om:(B->B)->bool`; `c:(B->bool)frag`]
    CURVE_WEIL_KAEHLER_AGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RR_GENUS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC CURVE_GENUS_RIEMANN_ROCH THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
     (\a. curve_residue_sum (k,l) h R om a)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT; RESTRICTION_DEFINED]);;

(* ------------------------------------------------------------------------- *)
(* Riemann-Roch for a tower k(x) in l                                        *)
(* ------------------------------------------------------------------------- *)

(* Kahler Riemann-Roch at one divisor, for l finite over some k(x)           *)
let CURVE_KAHLER_RIEMANN_ROCH_TOWER = prove
 (`!k l (h:A->B) x om c d.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_over (k,l) h /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om = group_id(FST(kahler_module (k,l) h))) /\
        c IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag c w =
                 curve_ord l w
                  (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) -
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h (frag_sub c d)))) =
            curve_divisor_degree (k,l) h d + &1 - &(curve_genus (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `om:(B->B)->bool`;
                 `c:(B->bool)frag`] CURVE_KAHLER_RIEMANN_ROCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;

(* A curve has a nonzero differential                                        *)
let CURVE_KAHLER_NONZERO_EXISTS = prove
 (`!k l (h:A->B).
        field_extension (k,l) h /\ curve_over (k,l) h
        ==> ?om. om IN group_carrier(FST(kahler_module (k,l) h)) /\
                 ~(om = group_id(FST(kahler_module (k,l) h)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_KAHLER_D_NONZERO_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `kahler_d (k,l) (h:A->B) t` THEN
  ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The Riemann-Roch theorems                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_RIEMANN_ROCH_ALGCLOSED_CURVE = prove
 (`!k l (h:A->B) x.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\ transcendental_over (k,l) h x /\
        finite_extension
            (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
            (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_has_canonical_divisor (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> module_span l (kahler_module (k,l) h)
                  {kahler_d (k,l) h (curve_uniformizer l w)} =
                 group_carrier(FST(kahler_module (k,l) h))) /\
        (!w. curve_place (k,l) h w ==> ~(curve_place_degree (k,l) h w = 0)) /\
        ~(group_carrier(FST(kahler_module (k,l) h)) =
          {group_id(FST(kahler_module (k,l) h))}) /\
        curve_over (k,l) h /\
        curve_has_principal_divisors (k,l) h
        ==> curve_over (k,l) h /\ curve_has_canonical_divisor (k,l) h /\
            (!w. curve_place (k,l) h w
                 ==> module_span l (kahler_module (k,l) h)
                      {kahler_d (k,l) h (curve_uniformizer l w)} =
                     group_carrier(FST(kahler_module (k,l) h)))
            ==> !om c d.
                    om IN group_carrier(FST(kahler_module (k,l) h)) /\
                    ~(om = group_id(FST(kahler_module (k,l) h))) /\
                    c IN group_carrier(free_abelian_group
                                       {w | curve_place (k,l) h w}) /\
                    (!w. curve_place (k,l) h w
                         ==> dest_frag c w =
                             curve_ord l w
                              (curve_kahler_coeff (k,l) h
                               (curve_uniformizer l w) om)) /\
                    d IN group_carrier(free_abelian_group
                                       {w | curve_place (k,l) h w})
                    ==> &(module_dimension k
                           (submodule_generated k (algebra_module (k,l) h)
                             (curve_lspace (k,l) h d))) -
                        &(module_dimension k
                           (submodule_generated k (algebra_module (k,l) h)
                             (curve_lspace (k,l) h (frag_sub c d)))) =
                        curve_divisor_degree (k,l) h d + &1 -
                            &(curve_genus (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN MATCH_MP_TAC CURVE_KAHLER_RIEMANN_ROCH_TOWER THEN
  MAP_EVERY EXISTS_TAC [`x:B`; `om:(B->B)->bool`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Degree and dimension of a canonical divisor                               *)
(* ------------------------------------------------------------------------- *)

(* Any field: RR and curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)  *)
(* as hypotheses                                                             *)
let CURVE_DEGREE_CANONICAL_OF_RIEMANN_ROCH = prove
 (`!k l (h:A->B) om c.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        curve_has_canonical_divisor (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> module_span l (kahler_module (k,l) h)
                  {kahler_d (k,l) h (curve_uniformizer l w)} =
                 group_carrier(FST(kahler_module (k,l) h))) /\
        (curve_over (k,l) h /\ curve_has_canonical_divisor (k,l) h /\
         (!w. curve_place (k,l) h w
              ==> module_span l (kahler_module (k,l) h)
                   {kahler_d (k,l) h (curve_uniformizer l w)} =
                  group_carrier(FST(kahler_module (k,l) h)))
         ==> !om c d.
                 om IN group_carrier(FST(kahler_module (k,l) h)) /\
                 ~(om = group_id(FST(kahler_module (k,l) h))) /\
                 c IN group_carrier(free_abelian_group
                                    {w | curve_place (k,l) h w}) /\
                 (!w. curve_place (k,l) h w
                      ==> dest_frag c w =
                          curve_ord l w
                           (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                            om)) /\
                 d IN group_carrier(free_abelian_group
                                    {w | curve_place (k,l) h w})
                 ==> &(module_dimension k
                        (submodule_generated k (algebra_module (k,l) h)
                          (curve_lspace (k,l) h d))) -
                     &(module_dimension k
                        (submodule_generated k (algebra_module (k,l) h)
                          (curve_lspace (k,l) h (frag_sub c d)))) =
                     curve_divisor_degree (k,l) h d + &1 -
                         &(curve_genus (k,l) h)) /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om = group_id(FST(kahler_module (k,l) h))) /\
        c IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag c w =
                 curve_ord l w
                  (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om))
        ==> curve_divisor_degree (k,l) h c = &2 * &(curve_genus (k,l) h) -
            &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_RR_HYPOTHESIS_DEGREE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`om:(B->B)->bool`; `c:(B->bool)frag`; `d:(B->bool)frag`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Omega as a one-dimensional l-space                                        *)
(* ------------------------------------------------------------------------- *)

(* g om = 0 forces g = 0 or om = 0                                           *)
let KAHLER_MODULE_FIELD_SMUL_EQ_0 = prove
 (`!k l (h:A->B) g om.
        field l /\ g IN ring_carrier l /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        SND(kahler_module (k,l) h) g om = group_id(FST(kahler_module (k,l) h))
        ==> g = ring_0 l \/ om = group_id(FST(kahler_module (k,l) h))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `g = ring_0 (l:B ring)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_inv l (g:B)`; `g:B`;
                 `om:(B->B)->bool`] KAHLER_MODULE_MUL_SMUL) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV; KAHLER_MODULE_SMUL_1;
               KAHLER_MODULE_SMUL_ID]);;

(* g om = g' om with om nonzero forces g = g'                                *)
let KAHLER_MODULE_FIELD_SMUL_INJ = prove
 (`!k l (h:A->B) g g' om.
        field l /\ g IN ring_carrier l /\ g' IN ring_carrier l /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om = group_id(FST(kahler_module (k,l) h))) /\
        SND(kahler_module (k,l) h) g om = SND(kahler_module (k,l) h) g' om
        ==> g = g'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_sub l g (g':B)`;
                 `om:(B->B)->bool`] KAHLER_MODULE_FIELD_SMUL_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ring_sub; KAHLER_MODULE_ADD_SMUL; KAHLER_MODULE_NEG_SMUL;
               RING_NEG; GROUP_MUL_RINV; KAHLER_MODULE_SMUL]);;

(* On a curve every differential is a multiple of a nonzero one              *)
let CURVE_KAHLER_SMUL_SURJ = prove
 (`!k l (h:A->B) om0 om.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        om0 IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om0 = group_id(FST(kahler_module (k,l) h))) /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> ?g. g IN ring_carrier l /\ om = SND(kahler_module (k,l) h) g om0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [curve_over]) THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
              RING_MODULE_FST_SND; GROUP_ISOMORPHISM; group_homomorphism;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:((B->B)->bool)->B` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (LABEL_TAC "lin")) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "inj")))) THEN
  SUBGOAL_THEN `~((f:((B->B)->bool)->B) om0 = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(om0 = group_id(FST(kahler_module (k,l) (h:A->B))))` THEN
    REWRITE_TAC[] THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:((B->B)->bool)->B) om IN ring_carrier l /\
    f om0 IN ring_carrier l /\ ring_inv l (f om0) IN ring_carrier l /\
    ring_mul l (f om) (ring_inv l (f om0)) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul l ((f:((B->B)->bool)->B) om) (ring_inv l (f om0))` THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[KAHLER_MODULE_SMUL] THEN
  USE_THEN "lin" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_MUL_RID]);;

(* On a curve, g |-> g om0 is a k-isomorphism from l onto Omega              *)
let CURVE_KAHLER_SMUL_ISOMORPHISM = prove
 (`!k l (h:A->B) om0.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        om0 IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om0 = group_id(FST(kahler_module (k,l) h)))
        ==> module_isomorphism k
             (algebra_module (k,l) h,
              (FST(kahler_module (k,l) h),
               \c y. SND(kahler_module (k,l) h) (h c) y))
             (\g. SND(kahler_module (k,l) h) g om0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ring_additive_group l,FST(kahler_module (k,l) (h:A->B)))
     (\g. SND(kahler_module (k,l) h) g om0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                   `SND(kahler_module (k,l) (h:A->B))`; `om0:(B->B)->bool`]
      GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT) THEN
    ASM_REWRITE_TAC[KAHLER_MODULE_PAIR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
                  GROUP_ISOMORPHISM; algebra_module; FST; SND;
                  RING_ADDITIVE_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[KAHLER_MODULE_MUL_SMUL];
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:(B->B)->bool` THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[KAHLER_MODULE_SMUL];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `om0:(B->B)->bool`;
                     `z:(B->B)->bool`] CURVE_KAHLER_SMUL_SURJ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `g:B` THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`g:B`; `g':B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:B`; `g':B`;
                   `om0:(B->B)->bool`] KAHLER_MODULE_FIELD_SMUL_INJ) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Regular differentials                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_REGULAR_DIFFERENTIALS_DIMENSION = prove
 (`!k l (h:A->B).
        algebraically_closed_field k /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        curve_has_canonical_divisor (k,l) h
        ==> finitely_generated_module k
             (submodule_generated k
               (FST(kahler_module (k,l) h),
                \c y. SND(kahler_module (k,l) h) (h c) y)
               {om | om IN group_carrier(FST(kahler_module (k,l) h)) /\
                     !w. curve_place (k,l) h w
                         ==> ?f. f IN w /\
                                 om = SND(kahler_module (k,l) h) f
                                       (kahler_d (k,l) h
                                        (curve_uniformizer l w))}) /\
            module_dimension k
             (submodule_generated k
               (FST(kahler_module (k,l) h),
                \c y. SND(kahler_module (k,l) h) (h c) y)
               {om | om IN group_carrier(FST(kahler_module (k,l) h)) /\
                     !w. curve_place (k,l) h w
                         ==> ?f. f IN w /\
                                 om = SND(kahler_module (k,l) h) f
                                       (kahler_d (k,l) h
                                        (curve_uniformizer l w))}) =
            curve_genus (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
      THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT)
      THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_KAHLER_NONZERO_EXISTS)
      THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `om0:(B->B)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `om0:(B->B)->bool` o
    GEN_REWRITE_RULE I [curve_has_canonical_divisor]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `om0:(B->B)->bool`;
                 `kc:(B->bool)frag`] CURVE_KAHLER_RIEMANN_ROCH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h kc))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_LSPACE_ZERO_FINITE THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g w. g IN ring_carrier l /\ ~(g = ring_0 l) /\
          curve_place (k,l) (h:A->B) w
          ==> curve_ord l w
               (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
                (SND(kahler_module (k,l) h) g om0)) =
              curve_ord l w g + dest_frag kc w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                   `g:B`; `om0:(B->B)->bool`] CURVE_ORD_DIFF_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> curve_ord l w
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w)
              (group_id(FST(kahler_module (k,l) h)))) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_ORD_DIFF_ZERO THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `!w. curve_place (k,l) (h:A->B) w
        ==> dest_frag kc w =
            curve_ord l w
             (curve_kahler_coeff (k,l) h (curve_uniformizer l w) om0)` THEN
  DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC
   `rd = {om | om IN group_carrier(FST(kahler_module (k,l) (h:A->B))) /\
               !w. curve_place (k,l) h w
                   ==> ?f. f IN w /\
                           om = SND(kahler_module (k,l) h) f
                                 (kahler_d (k,l) h (curve_uniformizer l w))}`
  THEN
  SUBGOAL_THEN
   `submodule k (FST(kahler_module (k,l) (h:A->B)),
                 \c y. SND(kahler_module (k,l) h) (h c) y) rd`
  ASSUME_TAC THENL
   [EXPAND_TAC "rd" THEN MATCH_MP_TAC CURVE_REGULAR_DIFFS_SUBMODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\g. SND(kahler_module (k,l) (h:A->B)) g om0)
          (curve_lspace (k,l) h kc) = rd`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      CURVE_REGULAR_DIFFS_SET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:(B->B)->bool` THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `g:B` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
      ASM_CASES_TAC `g = ring_0 (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THENL
       [ASM_SIMP_TAC[KAHLER_MODULE_SMUL_0; GROUP_ID; INT_LE_REFL];
        ASM_SIMP_TAC[KAHLER_MODULE_SMUL]];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `om0:(B->B)->bool`;
                     `z:(B->B)->bool`] CURVE_KAHLER_SMUL_SURJ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:B`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      EXISTS_TAC `g:B` THEN REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `g = ring_0 (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h kc),
      submodule_generated k
       (FST(kahler_module (k,l) h),
        \c y. SND(kahler_module (k,l) h) (h c) y) rd)
     (\g. SND(kahler_module (k,l) h) g om0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE_GENERATED] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(FST(kahler_module (k,l) (h:A->B)),
        \c y. SND(kahler_module (k,l) h) (h c) y)`;
      `rd:((B->B)->bool)->bool`] SUBMODULE_GENERATED_OF_SUBMODULE) THEN
    ASM_SIMP_TAC[KAHLER_MODULE_RESTRICT_SCALARS] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_BETWEEN_SUBMODULES THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `om0:(B->B)->bool`]
        CURVE_KAHLER_SMUL_ISOMORPHISM) THEN
      ASM_REWRITE_TAC[algebra_module];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`]
        CURVE_LSPACE_SUBMODULE) THEN
      ASM_REWRITE_TAC[algebra_module]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module k (submodule_generated k (algebra_module (k,l) (h:A->B))
              (curve_lspace (k,l) h kc)) /\
    module k (submodule_generated k
               (FST(kahler_module (k,l) h),
                \c y. SND(kahler_module (k,l) h) (h c) y) rd)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; FIELD_EXTENSION_IMP_HOMOMORPHISM;
                 KAHLER_MODULE_RESTRICT_SCALARS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `submodule_generated k (algebra_module (k,l) (h:A->B))
        (curve_lspace (k,l) h kc)`;
      `submodule_generated k
        (FST(kahler_module (k,l) (h:A->B)),
         \c y. SND(kahler_module (k,l) h) (h c) y) rd`]
      FINITELY_GENERATED_MODULE_ISOMORPHIC) THEN
    ASM_REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN
    EXISTS_TAC `\g. SND(kahler_module (k,l) (h:A->B)) g om0` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients when d(t) spans Omega (no finiteness of l needed)            *)
(* ------------------------------------------------------------------------- *)

(* With d(t) spanning Omega: coefficients are l-linear and nonzero for a     *)
(* nonzero differential                                                      *)
let CURVE_KAHLER_COEFF_DCOORD = prove
 (`!k l (h:A->B) t om.
        field_extension (k,l) h /\ t IN ring_carrier l /\
        module_span l (kahler_module (k,l) h) {kahler_d (k,l) h t} =
        group_carrier(FST(kahler_module (k,l) h)) /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        ~(om = group_id(FST(kahler_module (k,l) h)))
        ==> curve_kahler_coeff (k,l) h t om IN ring_carrier l /\
            ~(curve_kahler_coeff (k,l) h t om = ring_0 l) /\
            !g. g IN ring_carrier l
                ==> curve_kahler_coeff (k,l) h t
                     (SND(kahler_module (k,l) h) g om) =
                    ring_mul l g (curve_kahler_coeff (k,l) h t om)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `kahler_d (k,l) (h:A->B) t IN group_carrier(FST(kahler_module (k,l) h))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(kahler_module (k,l) (h:A->B)))
        ==> ?a. a IN ring_carrier l /\
                z = SND(kahler_module (k,l) h) a (kahler_d (k,l) h t)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                   `SND(kahler_module (k,l) (h:A->B))`;
                   `kahler_d (k,l) (h:A->B) t`] MODULE_SPAN_SING) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; IN_ELIM_THM]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(kahler_d (k,l) (h:A->B) t = group_id(FST(kahler_module (k,l) h)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `om:(B->B)->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(om = group_id(FST(kahler_module (k,l) (h:A->B))))` THEN
    ASM_SIMP_TAC[KAHLER_MODULE_SMUL_ID];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `om:(B->B)->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  ASM_SIMP_TAC[CURVE_KAHLER_COEFF_SMUL_D_GEN] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(SND(kahler_module (k,l) (h:A->B)) a (kahler_d (k,l) h t) =
        group_id(FST(kahler_module (k,l) h)))` THEN
    ASM_SIMP_TAC[KAHLER_MODULE_SMUL_0];
    X_GEN_TAC `g:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM KAHLER_MODULE_MUL_SMUL; RING_MUL;
                 CURVE_KAHLER_COEFF_SMUL_D_GEN]]);;
