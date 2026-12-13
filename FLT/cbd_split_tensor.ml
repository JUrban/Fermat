(* ========================================================================= *)
(* The tensor rule at a split prime for cyclic base change of GL2: at a      *)
(* nonzero prime v of k that is not inert in a cyclic extension l of prime   *)
(* degree (then it splits completely), the pure tensor of local test         *)
(* functions at the primes above v matches their iterated convolution.       *)
(*                                                                           *)
(* Setting (FLT/splitfibre.ml, FLT/unitfactor.ml, FLT/semilocalcomp.ml,      *)
(* FLT/cbd_defs.ml):                                                         *)
(*   prime_fibre (k,l) h v, completion_fibre (k,l) h v (the fibre ring),     *)
(*   semilocal_haar, local_haar, sigma_tensor, completion_fibre_hom,         *)
(*   are_matching_local (are_matching_on of FLT/archadelic.ml at the fibre   *)
(*   ring), is_local_test_fn, is_semilocal_test_fn, cbd_local_convolution.   *)
(*                                                                           *)
(* Main results.                                                             *)
(*                                                                           *)
(*   LS_SPLIT_ISO: isomorphisms iso q of the completions above v onto the    *)
(*     completion at v that fix it (from PRIME_FIBRE_SPLIT_COMPLETELY).      *)
(*   LS_SPLIT_ISO_GROUP: for such isomorphisms the matrix maps of iso q are  *)
(*     isomorphisms of topological groups of GL2, carry the local integral   *)
(*     points onto each other, and turn the map of completions induced by    *)
(*     sg into the identity.                                                 *)
(*   LST_SPLIT_DATUM: for a list qs of the primes above v in the cyclic      *)
(*     order of sg, the map th g = (ring_matrix_map (iso q) of the component *)
(*     of g at q, q in qs) is an isomorphism of topological groups of GL2 of *)
(*     the fibre ring onto the power of GL2 of the completion at v; it turns *)
(*     the matrix map of sigma_tensor into the cyclic shift, sends the image *)
(*     of s under completion_fibre_hom to the constant tuple s, and carries  *)
(*     semilocal_haar to pi_measure of local_haar.                           *)
(*   LST_ABSTRACT_CLAUSE1 (no number fields): for a group G1 with such a     *)
(*     datum over a group G with a Haar measure, a function Ph o th with Ph  *)
(*     continuous with compact support on the power of G matches the fibre   *)
(*     integral of Ph (clause (1) of are_matching_on), by the fibre integral *)
(*     theorem TWISTED_CONJ_INTEGRAL_EQ_CONJ_FIBRE_INTEGRAL of               *)
(*     FLT/twistedorbital.ml (LST_FIBRE_STEP).                               *)
(*   PI_MEASURE_TENSOR_FIBRE_INTEGRAL: the fibre integral of a pure tensor   *)
(*     is the iterated convolution.                                          *)
(*   LS_SPLIT_TENSOR_GENERAL: the tensor rule, for local test functions.     *)
(*   ARE_MATCHING_ON_EQ_ON_GROUP: are_matching_on depends on the two         *)
(*     functions only through their values on the groups.                    *)
(*                                                                           *)
(* The proofs of the abstract part follow the local lemmas of                *)
(* FLT/splitmatching.ml (the unit function at a split prime) and of          *)
(* FLT/archsplitorbit.ml; where the text of a local lemma of these files is  *)
(* used, the comment of the lemma says so.                                   *)
(*                                                                           *)
(* The file sets the numeral priorities after its needs lines and restores   *)
(* the interface at the end; type_invention_error is switched off for the    *)
(* needs lines (files of the tree print such warnings) and on for the text.  *)
(* ========================================================================= *)

let cbd_split_tensor_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
type_invention_error := false;;
needs "FLT/archsplitorbit.ml";;
type_invention_error := true;;

let cbd_split_tensor_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Part 1. General lemmas on Haar measures, finite powers of a group and     *)
(* functions with compact support.                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A Haar measure on a second countable group is left invariant and          *)
(* sigma-finite, and multiplication, the map (x,y) |-> x^-1 y and inversion  *)
(* pull measurable sets back to measurable sets. Text of the local lemma     *)
(* FLS_LOCAL_GROUP_FACTS of FLT/splitmatching.ml.                            *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_GROUP_MAPS_MEASURABLE =
  let SPM_HAAR_SHEAR_NULL = prove
 (`!(G:A group) (top:A topology) (mu0:A measure_space) (sh:A#A->A) (a:A->A)
    (b:A->bool).
     haar_measure G top mu0 /\ second_countable top /\
     continuous_map (prod_topology top top,top) sh /\
     (!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> a x IN group_carrier G /\ sh(x,y) = group_mul G (a x) y) /\
     borel_in top b /\ measure_null mu0 b
     ==> measure_null (prod_measure mu0 mu0)
           {z | z IN group_carrier G CROSS group_carrier G /\ sh z IN b}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sigma_finite_measure (mu0:A measure_space)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu0:A measure_space)`) THEN
  REWRITE_TAC[haar_measure; radon_measure; topological_group] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!u:A->bool. open_in top u ==> u IN measure_sets mu0`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
    ASM_SIMP_TAC[borel_in_RULES];
    ALL_TAC] THEN
  MATCH_MP_TAC SPM_PROD_NULL_OF_SECTIONS THEN
  ASM_SIMP_TAC[PROD_SIGMA_FINITE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `top:A topology`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`prod_topology (top:A topology) top`; `top:A topology`;
                   `sh:A#A->A`; `b:A->bool`]
      BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `mu0:A measure_space`; `(a:A->A) x`;
                   `b:A->bool`] SPM_HAAR_TRANSLATE_NULL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`x:A`; `group_id G:A`] o
        check (fun th -> can (find_term ((=) `sh:A#A->A`)) (concl th))) THEN
      ASM_SIMP_TAC[GROUP_ID];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `s = t ==> measure_null (m:B measure_space) s ==> measure_null m t`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CROSS] THEN X_GEN_TAC `y:A` THEN
    ASM_CASES_TAC `(y:A) IN group_carrier G` THEN ASM_SIMP_TAC[]]) in
  let SPM_HAAR_SHEAR_SETS = prove
 (`!(G:A group) (top:A topology) (mu0:A measure_space) (sh:A#A->A) (a:A->A)
    (s:A->bool).
     haar_measure G top mu0 /\ second_countable top /\
     continuous_map (prod_topology top top,top) sh /\
     (!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> a x IN group_carrier G /\ sh(x,y) = group_mul G (a x) y) /\
     s IN measure_sets mu0
     ==> {z | z IN group_carrier G CROSS group_carrier G /\ sh z IN s} IN
         measure_sets (prod_measure mu0 mu0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sigma_finite_measure (mu0:A measure_space)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu0:A measure_space)`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `radon_measure top (mu0:A measure_space)`) THEN
  MP_TAC(ASSUME `topological_group (G:A group) top`) THEN
  REWRITE_TAC[radon_measure; topological_group] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u:A->bool. open_in top u ==> u IN measure_sets mu0`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && not(can (find_term is_exists) (concl th)) &&
      can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
    ASM_SIMP_TAC[borel_in_RULES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
    is_forall(concl th) && can (find_term is_exists) (concl th) &&
    can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`top:A topology`; `mu0:A measure_space`;
                 `((s:A->bool) DIFF t) UNION (t DIFF s)`]
    RADON_MEASURE_NULL_BOREL_HULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{z | z IN group_carrier G CROSS group_carrier G /\ (sh:A#A->A) z IN t} IN
    measure_sets (prod_measure mu0 mu0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `top:A topology`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`prod_topology (top:A topology) top`; `top:A topology`;
                   `sh:A#A->A`; `t:A->bool`]
      BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu0:A measure_space`;
                 `sh:A#A->A`; `a:A->A`; `d:A->bool`] SPM_HAAR_SHEAR_NULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN group_carrier G CROSS group_carrier G /\ (sh:A#A->A) z IN s} =
    ({z | z IN group_carrier G CROSS group_carrier G /\ sh z IN t} DIFF
     {z | z IN group_carrier G CROSS group_carrier G /\ sh z IN d}) UNION
    ({z | z IN group_carrier G CROSS group_carrier G /\ sh z IN s} INTER
     {z | z IN group_carrier G CROSS group_carrier G /\ sh z IN d})`
  SUBST1_TAC THENL
   [MP_TAC(ASSUME `((s:A->bool) DIFF t) UNION (t DIFF s) SUBSET d`) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_UNION THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_DIFF THEN ASM_SIMP_TAC[MEASURE_NULL_IMP_SETS];
    MATCH_MP_TAC MEASURE_NULL_IMP_SETS THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `{z | z IN group_carrier G CROSS group_carrier G /\
           (sh:A#A->A) z IN d}` THEN
    ASM_REWRITE_TAC[INTER_SUBSET]]) in
  let SPM_PUSHFORWARD_SELF_NULL = prove
 (`!(f:A->A) (u:A->bool) (m:A measure_space) (n:A->bool).
     (!x. x IN measure_carrier m ==> f x IN u) /\
     pushforward_measure f u m = m /\ measure_null m n
     ==> measure_null m {x | x IN measure_carrier m /\ f x IN n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->A`; `u:A->bool`; `m:A measure_space`]
    PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (MP_TAC o AP_TERM `(IN) (n:A->bool)`)
                     (MP_TAC o C AP_THM `n:A->bool`)))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  UNDISCH_TAC `measure_null (m:A measure_space) n` THEN
  REWRITE_TAC[measure_null] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o lhs o concl)) THEN
  ASM_REWRITE_TAC[]) in
  let SPM_HAAR_INV_NULL = prove
 (`!(G:A group) (top:A topology) (mu0:A measure_space) (n:A->bool).
     haar_measure G top mu0 /\ second_countable top /\ measure_null mu0 n
     ==> measure_null mu0 {x | x IN group_carrier G /\ group_inv G x IN n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu0:A measure_space)`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (mu0:A measure_space) = group_carrier G`
  ASSUME_TAC THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `mu0:A measure_space`; `n:A->bool`]
    RADON_MEASURE_NULL_BOREL_HULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu0:A measure_space`;
                 `\z:A#A. group_mul G (group_inv G (FST z)) (SND z)`;
                 `group_inv G:A->A`; `b:A->bool`] SPM_HAAR_SHEAR_NULL) THEN
  ASM_SIMP_TAC[GROUP_INV; FST; SND] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\z:A#A. SND z,FST z`;
    `measure_carrier (mu0:A measure_space) CROSS measure_carrier mu0`;
    `prod_measure (mu0:A measure_space) mu0`;
    `{z | z IN group_carrier G CROSS group_carrier G /\
          group_mul G (group_inv G (FST z)) (SND z) IN (b:A->bool)}`]
    SPM_PUSHFORWARD_SELF_NULL) THEN
  REWRITE_TAC[PROD_MEASURE_SWAP; PROD_MEASURE_CARRIER] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP PROD_NULL_SECTIONS) THEN
  REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?y:A. y IN group_carrier G /\ ~(y IN N)` STRIP_ASSUME_TAC
    THENL
   [MATCH_MP_TAC(SET_RULE `~(s SUBSET t) ==> ?y:A. y IN s /\ ~(y IN t)`) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~measure_null (mu0:A measure_space) (group_carrier G)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `N:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP SPM_HAAR_TRANSLATE_NULL
    (CONJ (ASSUME `left_invariant_measure (G:A group) mu0`)
          (CONJ (ASSUME `(y:A) IN group_carrier G`) th)))) THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
    (REWRITE_RULE[IMP_CONJ] MEASURE_NULL_SUBSET) th)) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CROSS; FST; SND] THEN
  X_GEN_TAC `w:A` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
               GROUP_MUL_LINV; GROUP_MUL_RID] THEN
  UNDISCH_TAC `(n:A->bool) SUBSET b` THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let SPM_HAAR_INV_SETS = prove
 (`!(G:A group) (top:A topology) (mu0:A measure_space) (s:A->bool).
     haar_measure G top mu0 /\ second_countable top /\ s IN measure_sets mu0
     ==> {x | x IN group_carrier G /\ group_inv G x IN s} IN measure_sets mu0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu0:A measure_space)`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `radon_measure top (mu0:A measure_space)`) THEN
  MP_TAC(ASSUME `topological_group (G:A group) top`) THEN
  REWRITE_TAC[radon_measure; topological_group] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
    is_forall(concl th) && can (find_term is_exists) (concl th) &&
    can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu0:A measure_space`;
                 `((s:A->bool) DIFF t) UNION (t DIFF s)`]
    SPM_HAAR_INV_NULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ group_inv G x IN (t:A->bool)} IN
    measure_sets mu0`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && not(can (find_term is_exists) (concl th)) &&
      can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
    MP_TAC(ISPECL [`top:A topology`; `top:A topology`;
                   `group_inv G:A->A`; `t:A->bool`]
      BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ group_inv G x IN (s:A->bool)} =
    ({x | x IN group_carrier G /\ group_inv G x IN t} DIFF
     {x | x IN group_carrier G /\ group_inv G x IN (s DIFF t) UNION (t DIFF
       s)})
    UNION
    ({x | x IN group_carrier G /\ group_inv G x IN s} INTER
     {x | x IN group_carrier G /\
          group_inv G x IN (s DIFF t) UNION (t DIFF s)})`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_UNION THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_DIFF THEN ASM_SIMP_TAC[MEASURE_NULL_IMP_SETS];
    MATCH_MP_TAC MEASURE_NULL_IMP_SETS THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `{x | x IN group_carrier G /\
           group_inv G x IN ((s:A->bool) DIFF t) UNION (t DIFF s)}` THEN
    ASM_REWRITE_TAC[INTER_SUBSET]]) in

  prove
 (`!(G:A group) (top:A topology) (mu0:A measure_space).
     haar_measure G top mu0 /\ second_countable top
     ==> left_invariant_measure G mu0 /\
         sigma_finite_measure mu0 /\
         (!s. s IN measure_sets mu0
              ==> {z | z IN group_carrier G CROSS group_carrier G /\
                       group_mul G (FST z) (SND z) IN s} IN
                  measure_sets (prod_measure mu0 mu0)) /\
         (!s. s IN measure_sets mu0
              ==> {z | z IN group_carrier G CROSS group_carrier G /\
                       group_mul G (group_inv G (FST z)) (SND z) IN s} IN
                  measure_sets (prod_measure mu0 mu0)) /\
         (!s. s IN measure_sets mu0
              ==> {x | x IN group_carrier G /\ group_inv G x IN s} IN
                  measure_sets mu0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group (G:A group) top` ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[haar_measure];
    ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SPM_HAAR_SHEAR_SETS THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `\x:A. x`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o REWRITE_RULE[topological_group] o check (fun th ->
        let c = fst(strip_comb(concl th)) in
        is_const c && fst(dest_const c) = "topological_group")) THEN
      SIMP_TAC[];
      SIMP_TAC[]];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SPM_HAAR_SHEAR_SETS THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `group_inv (G:A group)`] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND]];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SPM_HAAR_INV_SETS THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Continuous functions on a finite power of a second countable group are    *)
(* measurable for pi_measure of a Haar measure; the twisted conjugation map  *)
(* of the power is continuous. Text of FLS_PI_MEAS and FLS_R_CONT of         *)
(* FLT/splitmatching.ml.                                                     *)
(* ------------------------------------------------------------------------- *)

let LST_PI_MEAS = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) n
    (f0:(num->A)->complex).
     haar_measure G top m /\ second_countable top /\
     continuous_map (product_topology (0..n) (\j:num. top),euclidean) f0
     ==> measure_measurable (pi_measure n m) f0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `n:num`] SPM_PI_MEASURE_HAAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:complex->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `borel_in (product_topology (0..n) (\j:num. top))
     {x | x IN topspace (product_topology (0..n) (\j:num. (top:A topology)))
       /\
          (f0:(num->A)->complex) x IN u}`
  MP_TAC THENL
   [MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:complex topology` THEN ASM_SMT_TAC[OPEN_IN];
    ASM_SIMP_TAC[]]);;

let LST_R_CONT = prove
 (`!(G:A group) (top:A topology) n (delta:num->A).
     topological_group G top /\
     (!j. j <= SUC n ==> delta j IN group_carrier G)
     ==> continuous_map
          (product_topology (0..SUC n) (\j:num. top),
           product_topology (0..SUC n) (\j:num. top))
          (\t. RESTRICTION (0..SUC n)
                 (\j. group_mul G (group_mul G (group_inv G (t j)) (delta j))
                        (t((j + 1) MOD (n + 2)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN `(i + 1) MOD (n + 2) IN 0..SUC n` ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC n`; `i:num`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `i IN 0..SUC n` THEN
      REWRITE_TAC[IN_NUMSEG; LE_0] THEN ASM_SIMP_TAC[]];
    MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC n`;
                   `(i + 1) MOD (n + 2)`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The measure of a box for pi_measure. Text of FLS_PI_MEASURE_BOX of        *)
(* FLT/splitmatching.ml.                                                     *)
(* ------------------------------------------------------------------------- *)

let PI_MEASURE_BOX_VALUE = prove
 (`!(m:A measure_space) s.
      s IN measure_finite m
      ==> !n. cartesian_product (0..n) (\j. s) IN
              measure_finite (pi_measure n m) /\
              measure_value (pi_measure n m)
                (cartesian_product (0..n) (\j. s)) =
              measure_value m s pow (n + 1)`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_FINITE_SUBSET_CARRIER) THEN
  INDUCT_TAC THEN REWRITE_TAC[pi_measure] THENL
   [MP_TAC(ISPECL
     [`\a:A. \j:num. if j = 0 then a else ARB`;
      `cartesian_product (0..0) (\j:num. measure_carrier (m:A
        measure_space))`;
      `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                  LE_0; LE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\
           (\j:num. if j = 0 then x else ARB) IN
           cartesian_product (0..0) (\j. s)} = (s:A->bool)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; cartesian_product; EXTENSIONAL;
                  IN_NUMSEG; LE_0; LE] THEN
      SIMP_TAC[FORALL_UNWIND_THM2] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUBSET_CARTESIAN_PRODUCT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1];
    MP_TAC(ISPECL
     [`\p:(num->A)#A. \j:num. if j = SUC n then SND p else FST p j`;
      `cartesian_product (0..SUC n)
         (\j:num. measure_carrier (m:A measure_space))`;
      `prod_measure (pi_measure n (m:A measure_space)) m`]
      PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS;
                  PI_MEASURE_CARRIER] THEN
      REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                  LE_0] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[LE_REFL; LE; ARITH_RULE `!x n. ~(x <= SUC n) ==> ~(x <=
        n)`;
                    ARITH_RULE `!i n. i <= SUC n /\ ~(i = SUC n) ==> i <= n`];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `{p | p IN measure_carrier (prod_measure (pi_measure n m) m) /\
           (\j:num. if j = SUC n then SND p else FST p j) IN
           cartesian_product (0..SUC n) (\j. s)} =
      cartesian_product (0..n) (\j. s) CROSS (s:A->bool)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                  PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER] THEN
      MAP_EVERY X_GEN_TAC [`x:num->A`; `a:A`] THEN
      REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                  LE_0] THEN
      EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[LE_REFL; SUBSET; ARITH_RULE `!i n. i <= n ==> i <= SUC n`;
        ARITH_RULE `!i n. i <= SUC n /\ ~(i = SUC n) ==> i <= n`;
        ARITH_RULE `!x n. ~(x <= SUC n) ==> ~(x <= n)`;
        ARITH_RULE `~(SUC n <= n)`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`pi_measure n (m:A measure_space)`; `m:A measure_space`;
                   `cartesian_product (0..n) (\j:num. (s:A->bool))`;
                   `s:A->bool`] PROD_MEASURE_RECTANGLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SUBSET_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[ARITH_RULE `SUC n + 1 = SUC(n + 1)`; real_pow; REAL_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* The twisted centralizer {t | t d s(t)^-1 = d} of a group homomorphism s   *)
(* is a subgroup; a Haar measure of a subgroup lives on it. Text of          *)
(* fls_tc_subgroup and fls_haar_sub_carrier of FLT/splitmatching.ml.         *)
(* ------------------------------------------------------------------------- *)

let LST_TC_SUBGROUP = prove
 (`!(G:A group) (s:A->A) (d:A).
     group_homomorphism(G,G) s /\ d IN group_carrier G
     ==> {t | t IN group_carrier G /\
              group_mul G (group_mul G t d) (group_inv G (s t)) = d}
         subgroup_of G`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G /\
        group_mul G (group_mul G x d) (group_inv G ((s:A->A) x)) = d
        ==> group_mul G (group_mul G (group_inv G x) d)
              (group_inv G (s(group_inv G x))) = d`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
                  [SYM th])) THEN
    SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_INV; GROUP_INV] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_MUL_RID] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> group_mul G (group_mul G (group_mul G x y) d)
                (group_inv G ((s:A->A)(group_mul G x y))) =
              group_mul G
                (group_mul G x (group_mul G (group_mul G y d)
                   (group_inv G (s y))))
                (group_inv G (s x))`
  (LABEL_TAC "mi") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->A) x IN group_carrier G /\ s y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV]
      THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  USE_THEN "mi" (fun th -> REWRITE_TAC[MATCH_MP th
    (CONJ (ASSUME `x:A IN group_carrier G`)
          (ASSUME `y:A IN group_carrier G`))]) THEN
  ASM_REWRITE_TAC[]);;

let LST_HAAR_SUB_CARRIER = prove
 (`!(P:B group) (top:B topology) (s:B->bool) (nu:B measure_space).
     s subgroup_of P /\
     haar_measure (subgroup_generated P s) (subtopology top s) nu
     ==> measure_carrier nu = s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[haar_measure; radon_measure; topological_group] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The stabilizer of a tuple delta in G^(n+2) under twisted conjugation by   *)
(* the cyclic shift is abelian when the centralizer of the conjugated        *)
(* product gam of the delta j is. Text of the local lemma fls_stab_abelian   *)
(* of FLT/splitmatching.ml.                                                  *)
(* ------------------------------------------------------------------------- *)

let LST_TWISTED_STAB_ABELIAN =
let l600_itlist_in = prove
 (`!(G:A group) l b.
      ALL (\x. x IN group_carrier G) l /\ b IN group_carrier G
      ==> ITLIST (group_mul G) l b IN group_carrier G`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ITLIST; ALL; GROUP_MUL]) in
let l600_itlist_mul = prove
 (`!(G:A group) l b.
      ALL (\x. x IN group_carrier G) l /\ b IN group_carrier G
      ==> ITLIST (group_mul G) l b =
          group_mul G (ITLIST (group_mul G) l (group_id G)) b`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN SIMP_TAC[ITLIST; ALL; GROUP_MUL_LID]
    THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; l600_itlist_in; GROUP_ID]) in
let l600_all_seq = prove
 (`!(P:A->bool) d k. ALL P (list_of_seq d k) <=> !i. i < k ==> P (d i)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; ALL; ALL_APPEND; LT] THEN MESON_TAC[]) in
let l600_itlist_snoc = prove
 (`!(G:A group) l a.
      ALL (\x. x IN group_carrier G) l /\ a IN group_carrier G
      ==> ITLIST (group_mul G) (APPEND l [a]) (group_id G) =
          group_mul G (ITLIST (group_mul G) l (group_id G)) a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ITLIST_APPEND; ITLIST] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID] THEN MATCH_MP_TAC l600_itlist_mul THEN
  ASM_REWRITE_TAC[]) in
let MEMB = REPEAT((MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) ORELSE
                   MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[] in
let st1 = prove
(`!(G:A group) q a d x.
    q IN group_carrier G /\ a IN group_carrier G /\ d IN group_carrier G /\
    x IN group_carrier G /\
    group_mul G (group_mul G (group_inv G
      (group_mul G (group_mul G (group_inv G q) a) q)) d) x = d
    ==> x = group_mul G (group_mul G (group_inv G (group_mul G q d)) a)
              (group_mul G q d)`,
REPEAT STRIP_TAC THEN
SUBGOAL_THEN
 `group_mul G (group_inv G
    (group_mul G (group_mul G (group_inv G q) a) q)) d IN group_carrier (G:A
        group)` ASSUME_TAC THENL
 [MEMB; ALL_TAC] THEN
SUBGOAL_THEN `(x:A) = group_mul G (group_inv G (group_mul G (group_inv G
    (group_mul G (group_mul G (group_inv G q) a) q)) d)) d` SUBST1_TAC THENL
 [FIRST_X_ASSUM(MP_TAC o AP_TERM
   `group_mul G (group_inv G (group_mul G (group_inv G
    (group_mul G (group_mul G (group_inv G q) a) q)) d)):A->A`) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV];
  ALL_TAC] THEN
MATCH_MP_TAC(GROUP_RULE
 `group_mul (G:A group)
    (group_inv G (group_mul G (group_inv G
      (group_mul G (group_mul G (group_inv G q) a) q)) d)) d =
  group_mul G (group_mul G (group_inv G (group_mul G q d)) a)
    (group_mul G q d)`) THEN
ASM_REWRITE_TAC[]) in
let st1b = prove
 (`!(G:A group) w a.
      w IN group_carrier G /\ a IN group_carrier G /\
      a = group_mul G (group_mul G (group_inv G w) a) w
      ==> group_mul G a w = group_mul G w a`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul (G:A group) a w =
    group_mul G w (group_mul G (group_mul G (group_inv G w) a) w)`) THEN
  ASM_REWRITE_TAC[]) in
let cl = prove
 (`!(G:A group) n (delta:num->A) (t:num->A).
      (!j. j <= SUC n ==> delta j IN group_carrier G) /\
      (!j. j <= SUC n ==> t j IN group_carrier G) /\
      (!j. j <= SUC n
           ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                (t((j + 1) MOD (n + 2))) = delta j)
      ==> !j. j <= SUC n
              ==> t j =
                  group_mul G
                   (group_mul G
                     (group_inv G
                       (ITLIST (group_mul G) (list_of_seq delta j)
                         (group_id G))) (t 0))
                   (ITLIST (group_mul G) (list_of_seq delta j)
                     (group_id G))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw"))) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[list_of_seq; ITLIST; GROUP_INV_ID; GROUP_MUL_LID;
                 GROUP_MUL_RID; LE_0];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  USE_THEN "tw" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(j + 1) MOD (n + 2) = SUC j` SUBST1_TAC THENL
   [REWRITE_TAC[ADD1] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(delta:num->A) j IN group_carrier G /\ (t:num->A) j IN group_carrier G
     /\
    t (SUC j) IN group_carrier G /\ t 0 IN group_carrier G /\
    ITLIST (group_mul G) (list_of_seq delta j) (group_id G) IN
    group_carrier G /\
    ALL (\x. x IN group_carrier G) (list_of_seq delta j)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ c /\ d /\ (f ==> e) /\ f
                       ==> a /\ b /\ c /\ d /\ e /\ f`) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      DISCH_TAC THEN MATCH_MP_TAC l600_itlist_in THEN
      ASM_REWRITE_TAC[GROUP_ID];
      REWRITE_TAC[l600_all_seq] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[list_of_seq; l600_itlist_snoc] THEN
  MATCH_MP_TAC st1 THEN ASM_REWRITE_TAC[]) in
let cp = GROUP_RULE
 `group_mul (G:A group) (group_mul G (group_mul G (group_inv G q) a) q)
    (group_mul G (group_mul G (group_inv G q) b) q) =
  group_mul G (group_mul G (group_inv G q) (group_mul G a b)) q` in
let cc = prove
 (`!(G:A group) q u v.
      q IN group_carrier G /\ u IN group_carrier G /\ v IN group_carrier G
      ==> (group_mul G (group_mul G (group_inv G q) u) q =
           group_mul G (group_mul G (group_inv G q) v) q <=> u = v)`,
  SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_MUL_LCANCEL; GROUP_INV; GROUP_MUL]) in
prove
(`!(G:A group) n (delta:num->A) (y0:A) (gam:A) (ts:(num->A)->bool).
   (!j. j <= SUC n ==> delta j IN group_carrier G) /\
   ts = {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
             !j. j <= SUC n
                 ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                      (t((j + 1) MOD (n + 2))) = delta j} /\
   y0 IN group_carrier G /\
   gam = group_mul G (group_mul G (group_inv G y0)
             (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                (group_id G))) y0 /\
   (!x y. x IN group_centralizer G {gam} /\ y IN group_centralizer G {gam}
          ==> group_mul G x y = group_mul G y x)
   ==> !x y. x IN ts /\ y IN ts
             ==> group_mul (product_group (0..SUC n) (\j. G)) x y =
                 group_mul (product_group (0..SUC n) (\j. G)) y x`,
REPEAT GEN_TAC THEN
DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "ab"))))) THEN
SUBGOAL_THEN `!j. j <= n + 2 ==> (ITLIST (group_mul G) (list_of_seq
    (delta:num->A) j) (group_id G)) IN group_carrier G` ASSUME_TAC THENL
 [REPEAT STRIP_TAC THEN MATCH_MP_TAC l600_itlist_in THEN
  REWRITE_TAC[l600_all_seq; GROUP_ID] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
  ALL_TAC] THEN
SUBGOAL_THEN `(ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
    (group_id G)) IN group_carrier G /\ (ITLIST (group_mul G) (list_of_seq
        (delta:num->A) (SUC n)) (group_id G)) IN group_carrier G`
            STRIP_ASSUME_TAC THENL
 [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
SUBGOAL_THEN
 `!t. t IN ts
      ==> (!j. j <= SUC n ==> (t:num->A) j IN group_carrier G) /\
          (!j. j <= SUC n ==> t j = (group_mul G (group_mul G (group_inv G
              (ITLIST (group_mul G) (list_of_seq (delta:num->A) j) (group_id
                  G))) (t 0)) (ITLIST (group_mul G) (list_of_seq
                      (delta:num->A) j) (group_id G)))) /\
          group_mul G (t 0) (ITLIST (group_mul G) (list_of_seq (delta:num->
            A)
              (n + 2)) (group_id G)) = group_mul G (ITLIST (group_mul G)
                  (list_of_seq (delta:num->A) (n + 2)) (group_id G)) (t 0)`
ASSUME_TAC THENL
 [X_GEN_TAC `t:num->A` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "tw")) THEN
  MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`; `t:num->A`] cl) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cl") THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(t:num->A) 0 IN group_carrier G /\
    (delta:num->A) (SUC n) IN group_carrier G /\
    ALL (\x. x IN group_carrier G) (list_of_seq delta (SUC n))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      REWRITE_TAC[l600_all_seq] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
      (group_id G)) = group_mul G (ITLIST (group_mul G) (list_of_seq
          (delta:num->A) (SUC n)) (group_id G)) ((delta:num->A) (SUC n))`
              SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n)`] THEN
    MP_TAC(ISPECL [`G:A group`; `list_of_seq (delta:num->A) (SUC n)`;
                   `(delta:num->A) (SUC n)`] l600_itlist_snoc) THEN
    REWRITE_TAC[GSYM(CONJUNCT2 list_of_seq)] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "tw" (MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL] THEN
  SUBGOAL_THEN `(SUC n + 1) MOD (n + 2) = 0` SUBST1_TAC THENL
   [SIMP_TAC[ARITH_RULE `SUC n + 1 = n + 2`; MOD_REFL;
             ARITH_RULE `~(n + 2 = 0)`];
    ALL_TAC] THEN
  USE_THEN "cl" (MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC st1b THEN
  CONJ_TAC THENL [MEMB; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC st1 THEN ASM_REWRITE_TAC[];
  ALL_TAC] THEN
MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
FIRST_ASSUM(MP_TAC o SPEC `y:num->A`) THEN
FIRST_X_ASSUM(MP_TAC o SPEC `x:num->A`) THEN ASM_REWRITE_TAC[] THEN
DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin")
  (CONJUNCTS_THEN2 (LABEL_TAC "xcl") ASSUME_TAC)) THEN
DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin")
  (CONJUNCTS_THEN2 (LABEL_TAC "ycl") ASSUME_TAC)) THEN
SUBGOAL_THEN `(x:num->A) 0 IN group_carrier G /\ (y:num->A) 0 IN
    group_carrier G`
STRIP_ASSUME_TAC THENL
 [CONJ_TAC THENL
   [USE_THEN "xin" MATCH_MP_TAC THEN ARITH_TAC;
    USE_THEN "yin" MATCH_MP_TAC THEN ARITH_TAC];
  ALL_TAC] THEN
SUBGOAL_THEN
 `(group_mul G (group_mul G (group_inv G y0) ((x:num->A) 0)) y0) IN
     group_carrier G /\ (group_mul G (group_mul G (group_inv G y0)
         ((y:num->A) 0)) y0) IN group_carrier G /\
  (group_mul G (group_mul G (group_inv G y0) (ITLIST (group_mul G)
      (list_of_seq (delta:num->A) (n + 2)) (group_id G))) y0) IN
          group_carrier G`
STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN MEMB; ALL_TAC] THEN
SUBGOAL_THEN `group_mul G ((x:num->A) 0) ((y:num->A) 0) = group_mul G (y 0)
    (x 0)`
ASSUME_TAC THENL
 [REMOVE_THEN "xcl" (K ALL_TAC) THEN REMOVE_THEN "ycl" (K ALL_TAC) THEN
  REMOVE_THEN "ab" (MP_TAC o SPECL [`(group_mul G (group_mul G (group_inv G
      y0) ((x:num->A) 0)) y0)`; `(group_mul G (group_mul G (group_inv G y0)
          ((y:num->A) 0)) y0)`]) THEN
  ASM_SIMP_TAC[GROUP_CENTRALIZER; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2;
               IN_ELIM_THM; cp; cc; GROUP_MUL];
  ALL_TAC] THEN
REMOVE_THEN "ab" (K ALL_TAC) THEN
REWRITE_TAC[PRODUCT_GROUP] THEN BETA_TAC THEN
REWRITE_TAC[RESTRICTION_EXTENSION; IN_NUMSEG; LE_0] THEN
X_GEN_TAC `i:num` THEN DISCH_TAC THEN
REMOVE_THEN "xcl" (MP_TAC o SPEC `i:num`) THEN
REMOVE_THEN "ycl" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
REPEAT(DISCH_THEN SUBST1_TAC) THEN
SUBGOAL_THEN `(ITLIST (group_mul G) (list_of_seq (delta:num->A) i) (group_id
    G)) IN group_carrier G` ASSUME_TAC THENL
 [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
ASM_SIMP_TAC[cp]);;

(* ------------------------------------------------------------------------- *)
(* A group G1 with an isomorphism th onto the power G^(n+2) that turns a     *)
(* map sm into the cyclic shift: th maps the twisted centralizer of d onto   *)
(* the twisted stabilizer of th d, and carries a Haar measure of the one to  *)
(* a Haar measure of the other; a twisted section function w gives the       *)
(* weight w o gi in coordinates. Text of FLS_TORUS_HAAR_GEN and FLS_W0_GEN   *)
(* of FLT/splitmatching.ml.                                                  *)
(* ------------------------------------------------------------------------- *)

let LST_TORUS_HAAR_GEN =
  let fls_haar_subgroup_transport = prove
 (`!(G:A group) (H:B group) (top:A topology) (top':B topology) (f:A->B)
    (s:A->bool) (m:A measure_space).
     group_isomorphism (G,H) f /\ homeomorphic_map (top,top') f /\
     s subgroup_of G /\
     haar_measure (subgroup_generated G s) (subtopology top s) m
     ==> haar_measure (subgroup_generated H (IMAGE f s))
           (subtopology top' (IMAGE f s))
           (pushforward_measure f (IMAGE f s) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s subgroup_of H` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `G:A group`
     THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `topspace top INTER s = (s:A->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (subgroup_generated G s) (subtopology top s)
                   (m:A measure_space)` THEN
    REWRITE_TAC[haar_measure; topological_group; TOPSPACE_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (s:A->bool)`;
                 `subgroup_generated H (IMAGE (f:A->B) s)`;
                 `subtopology top (s:A->bool)`;
                 `subtopology top' (IMAGE (f:A->B) s)`;
                 `f:A->B`; `m:A measure_space`]
    HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
      check (can (find_term ((=) `group_isomorphism:A group#B
          group->(A->B)->bool`)) o concl)) THEN
    STRIP_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL];
      RULE_ASSUM_TAC(REWRITE_RULE[subgroup_of]) THEN ASM SET_TAC[]];
    MATCH_MP_TAC HOMEOMORPHIC_MAP_SUBTOPOLOGIES THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM SET_TAC[]]) in
  let fls_twisted_centralizer_image =
  let MEMB = REPEAT((MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) ORELSE
                     MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[] in
  let eqv = prove
   (`!(G:A group) a b c.
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G
        ==> (group_mul G (group_mul G a b) (group_inv G c) = b <=>
             group_mul G (group_mul G (group_inv G a) b) c = b)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `group_mul G a b = group_mul G b (c:A)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `group_mul G (group_mul G (group_mul G a b) (group_inv G c))
        c
          =
                  group_mul G b (c:A)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RCANCEL THEN REPEAT
           CONJ_TAC THEN MEMB;
        AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC(GROUP_RULE
         `group_mul (G:A group) (group_mul G (group_mul G a b) (group_inv G
           c))
             c =
          group_mul G a b`) THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `group_mul G a (group_mul G (group_mul G (group_inv G a) b)
        c)
          =
                  group_mul G a (b:A)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_RULE
         `group_mul (G:A group) a (group_mul G (group_mul G (group_inv G a) b)
             c) =
          group_mul G b c`] THEN MESON_TAC[];
        MATCH_MP_TAC GROUP_MUL_LCANCEL THEN REPEAT CONJ_TAC THEN MEMB]]) in
  prove
 (`!(G':B group) (G:A group) n (th:B->num->A) (sm:B->B) (d:B).
     group_isomorphism (G',product_group (0..SUC n) (\j. G)) th /\
     (!x. x IN group_carrier G'
          ==> sm x IN group_carrier G' /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     d IN group_carrier G'
     ==> IMAGE th {t | t IN group_carrier G' /\
                       group_mul G' (group_mul G' t d) (group_inv G' (sm t)) =
                       d} =
         {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
              !j. j <= SUC n
                  ==> group_mul G (group_mul G (group_inv G (t j)) (th d j))
                       (t((j + 1) MOD (n + 2))) = th d j}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM])
    THEN
  SUBGOAL_THEN `!j. (j + 1) MOD (n + 2) <= SUC n` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PRODUCT_GROUP]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G'
        ==> (th:B->num->A) x IN
            cartesian_product (0..SUC n) (\j. group_carrier G)`
  (LABEL_TAC "it") THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN cartesian_product (0..SUC n) (\j. group_carrier G)
        ==> ?x. x IN group_carrier G' /\ y = (th:B->num->A) x`
  (LABEL_TAC "sj") THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G'
        ==> (group_mul G' (group_mul G' x d) (group_inv G' (sm x)) = d <=>
             !j. j <= SUC n
                 ==> group_mul G (group_mul G (group_inv G ((th:B->num->A) x
                   j))
                       (th d j)) (th x ((j + 1) MOD (n + 2))) = th d j)`
  (LABEL_TAC "kc") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(sm:B->B) x IN group_carrier G'` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(th:B->num->A)
                 (group_mul G' (group_mul G' x d) (group_inv G' (sm x))) =
                th d` THEN
    CONJ_TAC THENL
     [EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN MEMB;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL th; MATCH_MP GROUP_HOMOMORPHISM_INV th])
          THEN
    REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_UNIQUE] THEN
    SUBGOAL_THEN `EXTENSIONAL (0..SUC n) ((th:B->num->A) d)` (fun th ->
        REWRITE_TAC[th])
    THENL [ASM_MESON_TAC[cartesian_product; IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN BETA_TAC THEN
    SUBGOAL_THEN
     `!j. j <= SUC n
          ==> (th:B->num->A) x j IN group_carrier G /\ th d j IN group_carrier
              G`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM; IN_NUMSEG;
                                  LE_0]) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0; eqv];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:num->A` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    REMOVE_THEN "kc" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN REMOVE_THEN "sj" (MP_TAC o SPEC `y:num->A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)
      THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "kc" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[]]) in
  prove
 (`!(G':B group) (G:A group) n (th:B->num->A) (sm:B->B) (d:B)
    (top':B topology) (top:A topology) (tc:B->bool) (ts:(num->A)->bool)
    (nu2:B measure_space).
     group_isomorphism (G',product_group (0..SUC n) (\j. G)) th /\
     homeomorphic_map (top',product_topology (0..SUC n) (\j. top)) th /\
     (!x. x IN group_carrier G'
          ==> sm x IN group_carrier G' /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     d IN group_carrier G' /\
     tc = {t | t IN group_carrier G' /\
               group_mul G' (group_mul G' t d) (group_inv G' (sm t)) = d} /\
     ts = {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
               !j. j <= SUC n
                   ==> group_mul G (group_mul G (group_inv G (t j)) (th d j))
                        (t((j + 1) MOD (n + 2))) = th d j} /\
     tc subgroup_of G' /\
     haar_measure (subgroup_generated G' tc) (subtopology top' tc) nu2
     ==> IMAGE th tc = ts /\
         haar_measure
           (subgroup_generated (product_group (0..SUC n) (\j. G)) ts)
           (subtopology (product_topology (0..SUC n) (\j. top)) ts)
           (pushforward_measure th ts nu2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (th:B->num->A) tc = ts` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC fls_twisted_centralizer_image THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC fls_haar_subgroup_transport THEN
  MAP_EVERY EXISTS_TAC [`G':B group`; `top':B topology`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LST_W0_GEN =
  let fls_w0_meas = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) n (tp2:B topology)
    (ps:(num->A)->B) (w:B->real).
     haar_measure G top m /\ second_countable top /\
     continuous_map (product_topology (0..n) (\j:num. top),tp2) ps /\
     borel_measurable_map (tp2,euclideanreal) w
     ==> measure_measurable (pi_measure n m) (lift o (\x. w(ps x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`; `n:num`]
    SPM_PI_MEASURE_HAAR) THEN
  ASM_REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `borel_measurable_map (product_topology (0..n) (\j:num. top),euclideanreal)
      ((w:B->real) o (ps:(num->A)->B))`
  MP_TAC THENL
   [MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `tp2:B topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP];
    ALL_TAC] THEN
  REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN; o_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `{y:real | y > t}` o CONJUNCT2) THEN
  REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_GT] THEN
  REWRITE_TAC[IN_ELIM_THM; real_gt]) in
  prove
 (`!(G':B group) (G:A group) n (th:B->num->A) (gi:(num->A)->B) (sm:B->B)
    (d:B) (top':B topology) (top:A topology) (mu0:A measure_space)
    (ts:(num->A)->bool) (nu2:B measure_space) (psi:B->complex)
    (Ph:(num->A)->complex) (w:B->real).
     group_isomorphism (G',product_group (0..SUC n) (\j. G)) th /\
     homeomorphic_maps (top',product_topology (0..SUC n) (\j. top)) (th,gi) /\
     topspace top' = group_carrier G' /\
     haar_measure G top mu0 /\ second_countable top /\
     measure_carrier nu2 SUBSET group_carrier G' /\
     (!s. s IN measure_carrier nu2 ==> th s IN ts) /\
     twisted_section_fn_on G' top' sm d nu2 psi w /\
     (!x. x IN group_carrier G'
          ==> Ph (RESTRICTION (0..SUC n)
                (\j. group_mul G (group_mul G (group_inv G (th x j)) (th d j))
                      (th x ((j + 1) MOD (n + 2))))) =
              psi (group_mul G' (group_inv G' x) (group_mul G' d (sm x))))
     ==> (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
              ==> &0 <= w (gi x)) /\
         measure_measurable (pi_measure (SUC n) mu0) (lift o (\x. w (gi x))) /\
         (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
              ~(Ph (RESTRICTION (0..SUC n)
                  (\j. group_mul G (group_mul G (group_inv G (x j)) (th d j))
                        (x((j + 1) MOD (n + 2))))) = Cx(&0))
              ==> measure_real_integral (pushforward_measure th ts nu2)
                   (\t. w (gi (group_mul (product_group (0..SUC n) (\j. G))
                                t x))) = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[twisted_section_fn_on] o
    check (fun t -> try fst(dest_const(repeat rator (concl t))) =
                        "twisted_section_fn_on" with Failure _ -> false)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sec")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[homeomorphic_maps] o
    check (fun t -> try fst(dest_const(repeat rator (concl t))) =
                        "homeomorphic_maps" with Failure _ -> false)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_homomorphism] o
    MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `topspace (product_topology (0..SUC n) (\j. top)) =
    cartesian_product (0..SUC n) (\j. group_carrier (G:A group))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[haar_measure; topological_group] o
      check (fun t -> try fst(dest_const(repeat rator (concl t))) =
                          "haar_measure" with Failure _ -> false)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC fls_w0_meas THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`; `top':B topology`]
      THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(gi:(num->A)->B) x IN group_carrier G' /\ th (gi x) = x`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `continuous_map (product_topology (0..SUC n) (\j. top),top')
                   (gi:(num->A)->B)` THEN
    REWRITE_TAC[continuous_map] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:num->A` o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`th:B->num->A`; `ts:(num->A)->bool`; `nu2:B measure_space`;
    `\t. (w:B->real) (gi (group_mul (product_group (0..SUC n) (\j. G))
                            t (x:num->A)))`]
                              MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT2)]
    THEN
  REWRITE_TAC[o_DEF] THEN
  TRANS_TAC EQ_TRANS
   `measure_real_integral (nu2:B measure_space)
     (\s. (w:B->real) (group_mul G' s (gi(x:num->A))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
     `!m (f:B->real) g0. (!x. x IN measure_carrier m ==> f x = g0 x)
       ==> measure_real_integral m f = measure_real_integral m g0`) THEN
    X_GEN_TAC `s:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(s:B) IN group_carrier G'` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (product_group (0..SUC n) (\j. G)) (th(s:B)) (x:num->A) =
      th(group_mul G' s (gi x))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  REMOVE_THEN "sec" MATCH_MP_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(gi:(num->A)->B) x` o check (fun t ->
    try fst(dest_var(fst(strip_comb(lhs(snd(dest_imp(snd(dest_forall
      (concl t))))))))) = "Ph" with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Products of a list in a group (ITLIST of group_mul over list_of_seq).     *)
(* Text of local lemmas of FLT/twistedorbital.ml and                         *)
(* FLT/splitmatching.ml.                                                     *)
(* ------------------------------------------------------------------------- *)

let ITLIST_GROUP_MUL_IN_CARRIER = prove
 (`!(G:A group) l b.
      ALL (\x. x IN group_carrier G) l /\ b IN group_carrier G
      ==> ITLIST (group_mul G) l b IN group_carrier G`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ITLIST; ALL; GROUP_MUL]);;

let ITLIST_GROUP_MUL_ASSOC_LAST = prove
 (`!(G:A group) l b.
      ALL (\x. x IN group_carrier G) l /\ b IN group_carrier G
      ==> ITLIST (group_mul G) l b =
          group_mul G (ITLIST (group_mul G) l (group_id G)) b`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN SIMP_TAC[ITLIST; ALL; GROUP_MUL_LID]
    THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; ITLIST_GROUP_MUL_IN_CARRIER; GROUP_ID]);;

let ALL_LIST_OF_SEQ_EQ = prove
 (`!(P:A->bool) d k. ALL P (list_of_seq d k) <=> !i. i < k ==> P (d i)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; ALL; ALL_APPEND; LT] THEN MESON_TAC[]);;

let ITLIST_GROUP_MUL_SNOC = prove
 (`!(G:A group) l a.
      ALL (\x. x IN group_carrier G) l /\ a IN group_carrier G
      ==> ITLIST (group_mul G) (APPEND l [a]) (group_id G) =
          group_mul G (ITLIST (group_mul G) l (group_id G)) a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ITLIST_APPEND; ITLIST] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID] THEN
  MATCH_MP_TAC ITLIST_GROUP_MUL_ASSOC_LAST THEN
  ASM_REWRITE_TAC[]);;

let GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER = prove
 (`!(G:A group) (c:num->A) m.
      (!i. i < m ==> c i IN group_carrier G)
      ==> ITLIST (group_mul G) (list_of_seq c m) (group_id G) IN
          group_carrier G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ITLIST_GROUP_MUL_IN_CARRIER THEN
  ASM_REWRITE_TAC[ALL_LIST_OF_SEQ_EQ; GROUP_ID]);;

let GROUP_PRODUCT_LIST_OF_SEQ_SUC = prove
 (`!(G:A group) (c:num->A) m.
      (!i. i <= m ==> c i IN group_carrier G)
      ==> ITLIST (group_mul G) (list_of_seq c (SUC m)) (group_id G) =
          group_mul G (ITLIST (group_mul G) (list_of_seq c m) (group_id G))
                      (c m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[list_of_seq] THEN
  MATCH_MP_TAC ITLIST_GROUP_MUL_SNOC THEN
  ASM_SIMP_TAC[ALL_LIST_OF_SEQ_EQ; LT_IMP_LE; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* A compact set of a finite power lies over a compact box of the first      *)
(* coordinates (text of the local lemma SPM_K_COMPACT of                     *)
(* FLT/archsplitorbit.ml); continuous maps are measurable for a Haar         *)
(* measure (text of the local lemma cmeas of FLT/splitmatching.ml).          *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_PRODUCT_SUPPORT_BOX =
 prove
 (`!(tops:num->B topology) n (c:(num->B)->bool).
   compact_in (product_topology (0..SUC n) tops) c
   ==> compact_in (product_topology (0..n) tops)
         (cartesian_product (0..n) (\j. IMAGE (\y:num->B. y j) c)) /\
       (!y. y IN c
            ==> RESTRICTION (0..n) y IN
                cartesian_product (0..n) (\j. IMAGE (\y:num->B. y j) c))`,
REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
 [REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `product_topology (0..SUC n) (tops:num->B topology)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
  REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_IMAGE] THEN
  MESON_TAC[]]);;

let HAAR_MEASURE_MEASURABLE_CONTINUOUS_MAP = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f0:A->complex).
     haar_measure G top m /\ continuous_map (top,euclidean) f0
     ==> measure_measurable m f0`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `haar_measure (G:A group) top (m:A measure_space)` THEN
  REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:complex->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `borel_in top {x | x IN topspace top /\ (f0:A->complex) x IN u}`
  MP_TAC THENL
   [MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:complex topology` THEN ASM_SMT_TAC[OPEN_IN];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An integral that depends continuously on a parameter and is supported     *)
(* in a fixed compact set of finite measure is continuous (text of the       *)
(* local lemma SPM_CONTINUOUS_PARAM_INTEGRAL of FLT/archsplitorbit.ml).      *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_CONTINUOUS_PARAMETER =
 prove
 (`!(m:A measure_space) (top1:A topology) (tp2:B topology)
  (Xi:A#B->complex) K0.
   compact_in top1 K0 /\ K0 IN measure_finite m /\
   measure_carrier m = topspace top1 /\
   continuous_map (prod_topology top1 tp2,euclidean) Xi /\
   (!c x. c IN topspace top1 /\ ~(c IN K0) /\ x IN topspace tp2
          ==> Xi(c,x) = Cx(&0)) /\
   (!x. x IN topspace tp2 ==> measure_integrable m (\c. Xi(c,x)))
   ==> continuous_map (tp2,euclidean)
         (\x. measure_integral m (\c. Xi(c,x)))`,
REPEAT STRIP_TAC THEN
REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC;
            MBALL_EUCLIDEAN; IN_BALL] THEN
X_GEN_TAC `x0:B` THEN DISCH_TAC THEN X_GEN_TAC `r:real` THEN DISCH_TAC THEN
ABBREV_TAC `M = measure_value (m:A measure_space) K0` THEN
SUBGOAL_THEN `&0 <= (M:real)` ASSUME_TAC THENL
 [EXPAND_TAC "M" THEN REWRITE_TAC[MEASURE_VALUE_POS]; ALL_TAC] THEN
MP_TAC(ISPECL [`top1:A topology`; `tp2:B topology`; `Xi:A#B->complex`;
               `K0:A->bool`; `x0:B`; `r / (&2 * (M + &1))`]
  SPM_TUBE_UNIFORM) THEN
ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= (M:real) ==> &0 < &2 * (M + &1)`]
  THEN
DISCH_THEN(X_CHOOSE_THEN `V0:B->bool` STRIP_ASSUME_TAC) THEN
EXISTS_TAC `V0:B->bool` THEN ASM_REWRITE_TAC[] THEN
X_GEN_TAC `y:B` THEN DISCH_TAC THEN
SUBGOAL_THEN `(y:B) IN topspace tp2` ASSUME_TAC THENL
 [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
MP_TAC(ISPECL [`m:A measure_space`; `\c:A. (Xi:A#B->complex)(c,y)`;
               `\c:A. (Xi:A#B->complex)(c,x0)`] MEASURE_INTEGRAL_SUB) THEN
ASM_SIMP_TAC[] THEN STRIP_TAC THEN
ONCE_REWRITE_TAC[DIST_SYM] THEN REWRITE_TAC[dist] THEN
FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
MATCH_MP_TAC REAL_LET_TRANS THEN
EXISTS_TAC `&2 * r / (&2 * (M + &1)) * M` THEN CONJ_TAC THENL
 [EXPAND_TAC "M" THEN MATCH_MP_TAC SPM_INTEGRAL_NORM_BOUND_SUPPORT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `c:A` THEN
  STRIP_TAC THENL
   [ASM_CASES_TAC `(c:A) IN K0` THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0; REAL_LE_DIV;
                   REAL_LT_IMP_LE; REAL_ARITH `&0 <= (M:real) ==> &0 <= &2 *
                     (M +
                     &1)`]];
    ASM_SIMP_TAC[COMPLEX_SUB_REFL]];
  ASM_SIMP_TAC[REAL_FIELD
   `&0 <= M /\ &0 < r ==> &2 * r / (&2 * (M + &1)) * M = r * M / (M + &1)`]
  THEN ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> (r * (x:real) < r <=> r * x < r *
    &1)`;
                    REAL_LT_LMUL_EQ; REAL_LT_LDIV_EQ;
                    REAL_ARITH `&0 <= (M:real) ==> &0 < M + &1`] THEN
  REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The map (c,x) |-> (c 0,..,c n,(c 0 * .. * c n)^-1 * x) from G^(n+1) x G   *)
(* to G^(n+2) is continuous for a topological group (the proofs follow       *)
(* SPM_SNOC_TOPSPACE and SPM_SNOC_CONTINUOUS of FLT/archsplitorbit.ml,       *)
(* which are for GL_2 of the infinite adeles); a continuous function that    *)
(* vanishes off a compact set is bounded.                                    *)
(* ------------------------------------------------------------------------- *)

let LST_SNOC_IN = prove
 (`!(u:A->bool) n (c:num->A) (x:A).
     c IN cartesian_product (0..n) (\j:num. u) /\ x IN u
     ==> (\j. if j = SUC n then x else c j) IN
           cartesian_product (0..SUC n) (\j:num. u) /\
         RESTRICTION (0..n) (\j. if j = SUC n then x else c j) = c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG; LE_0;
              FUN_EQ_THM; RESTRICTION] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_ARITH_TAC);;

let LST_SNOC_CONT = prove
 (`!(G:A group) (top:A topology) n.
     topological_group G top
     ==> continuous_map
          (prod_topology (product_topology (0..n) (\j:num. top)) top,
           product_topology (0..SUC n) (\j:num. top))
          (\z. \j. if j = SUC n
                   then group_mul G
                         (group_inv G
                           (ITLIST (group_mul G)
                              (list_of_seq (FST z) (n + 1)) (group_id G)))
                         (SND z)
                   else FST z j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              TOPSPACE_PROD_TOPOLOGY; FORALL_PAIR_THM; IN_CROSS;
              TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG; LE_0; o_THM] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:num->A`; `h:A`] THEN
    STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(j = SUC n) /\ ~((j:num) <= n)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((j:num) <= SUC n)` THEN MESON_TAC[LE; LE_REFL];
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `j = SUC n` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SPM_ITLIST_GROUP_MUL_CONTINUOUS THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(\z:(num->A)#A. FST z i) = (\x:num->A. x i) o FST`
         SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `product_topology (0..n) (\j:num. (top:A topology))` THEN
        REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
        MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..n`; `i:num`]
          CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
        REWRITE_TAC[IN_NUMSEG; LE_0] THEN
        ANTS_TAC THENL
         [UNDISCH_TAC `(i:num) < n + 1` THEN ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[o_DEF; ETA_AX];
        REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
        ASM_REWRITE_TAC[GROUP_ID]];
      SUBGOAL_THEN `(j:num) <= n` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`~(j = SUC n)`; `(j:num) <= SUC n`] THEN
        MESON_TAC[LE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\z:(num->A)#A. FST z j) = (\x:num->A. x j) o FST`
       SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology (0..n) (\j:num. (top:A topology))` THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
      MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..n`; `j:num`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0; o_DEF; ETA_AX]]]);;

let CONTINUOUS_MAP_VANISHING_OFF_COMPACT_BOUNDED = prove
 (`!(top:A topology) (f:A->complex) s.
     continuous_map (top,euclidean) f /\ compact_in top s /\
     (!x. x IN topspace top /\ ~(x IN s) ==> f x = Cx(&0))
     ==> ?b. !x. x IN topspace top ==> norm(f x) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `euclidean:complex topology`;
                 `f:A->complex`; `s:A->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:real` THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:A) IN s` THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The fibre integral of a continuous function Ph with                       *)
(* compact support on G^(n+2), over the first n+1 coordinates,               *)
(*   h |-> integral of Ph(c 0,..,c n,(c 0 * .. * c n)^-1 * h) dc,            *)
(* for a Haar measure of a second countable group: the integrand is          *)
(* integrable and the integral is continuous in h (LST_FIBRE_CONT; the proof *)
(* follows SPM_K3_FIB_CONT of FLT/archsplitorbit.ml, which is for GL_2 of    *)
(* the infinite adeles); the indicator of a compact box dominates the        *)
(* support in the first coordinates (LST_FIBRE_BETA, after SPM_K3_BETA); the *)
(* integral vanishes off the products of the points of the support           *)
(* (LST_FIBRE_SUPPORT).                                                      *)
(* ------------------------------------------------------------------------- *)

let LST_FIBRE_CONT = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space) n
    (Ph:(num->A)->complex) (s:(num->A)->bool).
     haar_measure G top m0 /\ second_countable top /\
     continuous_map
      (product_topology (0..SUC n) (\j:num. top),euclidean) Ph /\
     compact_in (product_topology (0..SUC n) (\j:num. top)) s /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
          ~(x IN s) ==> Ph x = Cx(&0))
     ==> (!h. h IN group_carrier G
              ==> measure_integrable (pi_measure n m0)
                   (\c. Ph (\j. if j = SUC n
                                then group_mul G
                                      (group_inv G
                                        (ITLIST (group_mul G)
                                           (list_of_seq c (n + 1))
                                           (group_id G))) h
                                else c j))) /\
         continuous_map (top,euclidean)
          (\h. measure_integral (pi_measure n m0)
                (\c. Ph (\j. if j = SUC n
                             then group_mul G
                                   (group_inv G
                                     (ITLIST (group_mul G)
                                        (list_of_seq c (n + 1))
                                        (group_id G))) h
                             else c j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group (G:A group) top` ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. topspace(product_topology (0..m) (\j:num. (top:A topology))) =
        cartesian_product (0..m) (\j. group_carrier (G:A group))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\j:num. (top:A topology)`; `n:num`; `s:(num->A)->bool`]
    COMPACT_IN_PRODUCT_SUPPORT_BOX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `K0 = cartesian_product (0..n) (\j. IMAGE (\y:num->A. y j) s)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `n:num`] SPM_PI_MEASURE_HAAR) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[haar_measure; radon_measure] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(K0:(num->A)->bool) IN measure_finite (pi_measure n m0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. open_in (product_topology (0..n) (\j:num. (top:A topology))) u
        ==> u IN measure_sets (pi_measure n (m0:A measure_space))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:num->A. c IN cartesian_product (0..n) (\j. group_carrier G)
               ==> ITLIST (group_mul G) (list_of_seq c (n + 1))
                     (group_id G) IN group_carrier G`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    STRIP_TAC THEN MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(c:num->A) (x:A).
      c IN cartesian_product (0..n) (\j. group_carrier G) /\
      ~(c IN K0) /\ x IN group_carrier G
      ==> (Ph:(num->A)->complex)
            (\j. if j = SUC n
                 then group_mul G
                       (group_inv G
                         (ITLIST (group_mul G) (list_of_seq c (n + 1))
                            (group_id G))) x
                 else c j) = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`group_carrier (G:A group)`; `n:num`; `c:num->A`;
      `group_mul G
         (group_inv G
           (ITLIST (group_mul G) (list_of_seq (c:num->A) (n + 1))
              (group_id G))) (x:A)`] LST_SNOC_IN) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; STRIP_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (prod_topology (product_topology (0..n) (\j:num. top)) top,euclidean)
     (\z. (Ph:(num->A)->complex)
            (\j. if j = SUC n
                 then group_mul G
                       (group_inv G
                         (ITLIST (group_mul G) (list_of_seq (FST z) (n + 1))
                            (group_id G))) (SND z)
                 else FST z j))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `n:num`]
      LST_SNOC_CONT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun sn -> MP_TAC(MATCH_MP CONTINUOUS_MAP_COMPOSE (CONJ sn
      (ASSUME `continuous_map
        (product_topology (0..SUC n) (\j:num. top),euclidean)
        (Ph:(num->A)->complex)`)))) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `h:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC SPM_INTEGRABLE_CONT_SUPPORT THEN
    EXISTS_TAC `product_topology (0..n) (\j:num. (top:A topology))` THEN
    EXISTS_TAC `K0:(num->A)->bool` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `continuous_map (product_topology (0..n) (\j:num. top),euclidean)
         ((\z. (Ph:(num->A)->complex)
            (\j. if j = SUC n
                 then group_mul G
                       (group_inv G
                         (ITLIST (group_mul G) (list_of_seq (FST z) (n + 1))
                            (group_id G))) (SND z)
                 else FST z j)) o
          (\c:num->A. (c,(h:A))))`
      MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC
         `prod_topology (product_topology (0..n) (\j:num. top))
                        (top:A topology)` THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                        CONTINUOUS_MAP_CONST];
        REWRITE_TAC[o_DEF; FST; SND]];
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`pi_measure n (m0:A measure_space)`;
      `product_topology (0..n) (\j:num. (top:A topology))`;
      `top:A topology`;
      `\z:(num->A)#A.
        (Ph:(num->A)->complex)
            (\j. if j = SUC n
                 then group_mul G
                       (group_inv G
                         (ITLIST (group_mul G) (list_of_seq (FST z) (n + 1))
                            (group_id G))) (SND z)
                 else FST z j)`;
      `K0:(num->A)->bool`] MEASURE_INTEGRAL_CONTINUOUS_PARAMETER) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]]]);;

let LST_FIBRE_BETA = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space) n
    (Ph:(num->A)->complex) (s:(num->A)->bool).
     haar_measure G top m0 /\ second_countable top /\
     compact_in (product_topology (0..SUC n) (\j:num. top)) s /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
          ~(x IN s) ==> Ph x = Cx(&0))
     ==> ?beta. (!c. c IN cartesian_product (0..n) (\j. group_carrier G)
                     ==> &0 <= beta c) /\
                measure_real_integrable (pi_measure n m0) beta /\
                (!c h. c IN cartesian_product (0..n)
                              (\j. group_carrier G) /\
                       h IN group_carrier G /\
                       ~(Ph (\j. if j = SUC n then h else c j) = Cx(&0))
                       ==> beta c = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\j:num. (top:A topology)`; `n:num`; `s:(num->A)->bool`]
    COMPACT_IN_PRODUCT_SUPPORT_BOX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `K0 = cartesian_product (0..n) (\j. IMAGE (\y:num->A. y j) s)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `n:num`] SPM_PI_MEASURE_HAAR) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[haar_measure; radon_measure] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(K0:(num->A)->bool) IN measure_finite (pi_measure n m0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `\c:num->A. if c IN K0 then (&1:real) else (&0:real)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`pi_measure n (m0:A measure_space)`;
                   `K0:(num->A)->bool`; `(&1:real)`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`group_carrier (G:A group)`; `n:num`; `c:num->A`;
                   `h:A`] LST_SNOC_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:num->A) IN K0` (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `(\j. if j = SUC n then h else (c:num->A) j) IN s`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[]]]);;

let LST_FIBRE_SUPPORT = prove
 (`!(G:A group) (m0:A measure_space) n (Ph:(num->A)->complex)
    (s:(num->A)->bool) (h:A).
     measure_carrier m0 = group_carrier G /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
          ~(x IN s) ==> Ph x = Cx(&0)) /\
     h IN group_carrier G /\
     ~(h IN IMAGE (\x. ITLIST (group_mul G) (list_of_seq x (n + 2))
                         (group_id G)) s)
     ==> measure_integral (pi_measure n m0)
          (\c. Ph (\j. if j = SUC n
                       then group_mul G
                             (group_inv G
                               (ITLIST (group_mul G)
                                  (list_of_seq c (n + 1)) (group_id G))) h
                       else c j)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral (pi_measure n (m0:A measure_space))
      (\c:num->A. Cx(&0))` THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]] THEN
  MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> f x = f' x)
    ==> measure_integral m (f:(num->A)->complex) = measure_integral m f'`) THEN
  ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN
  X_GEN_TAC `c:num->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ITLIST (group_mul G) (list_of_seq (c:num->A) (n + 1)) (group_id G) IN
    group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
    UNDISCH_TAC
     `(c:num->A) IN cartesian_product (0..n) (\j. group_carrier G)` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `p = ITLIST (group_mul G) (list_of_seq (c:num->A) (n + 1))
               (group_id G)` THEN
  MP_TAC(ISPECL [`group_carrier (G:A group)`; `n:num`; `c:num->A`;
                 `group_mul G (group_inv G p) (h:A)`] LST_SNOC_IN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; STRIP_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~((h:A) IN IMAGE (\x. ITLIST (group_mul G) (list_of_seq x (n + 2))
                            (group_id G)) s)` THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `\j. if j = SUC n then group_mul G (group_inv G p) (h:A)
        else (c:num->A) j` THEN
  ASM_REWRITE_TAC[ARITH_RULE `n + 2 = SUC(n + 1)`] THEN
  MP_TAC(ISPECL [`G:A group`;
    `\j. if j = SUC n then group_mul G (group_inv G p) (h:A)
         else (c:num->A) j`; `n + 1`] GROUP_PRODUCT_LIST_OF_SEQ_SUC) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    UNDISCH_TAC
     `(c:num->A) IN cartesian_product (0..n) (\j. group_carrier G)` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM ADD1] THEN
  SUBGOAL_THEN
   `list_of_seq
      (\j. if j = SUC n then group_mul G (group_inv G p) (h:A)
           else (c:num->A) j) (SUC n) =
    list_of_seq c (SUC n)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LIST_OF_SEQ_EQ_ON THEN
    SIMP_TAC[ARITH_RULE `i < SUC n ==> ~(i = SUC n)`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     is_var(rand(concl th)) && fst(dest_var(rand(concl th))) = "p")) THEN
  REWRITE_TAC[GSYM ADD1] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]);;

(* ========================================================================= *)
(* Part 2. The abstract fibre step: a group with coordinates in a finite     *)
(* power of a group with a Haar measure.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The "weights" lemmas for the fibre integral theorem                       *)
(* TWISTED_CONJ_INTEGRAL_EQ_CONJ_FIBRE_INTEGRAL of FLT/twistedorbital.ml     *)
(* (two of its hypotheses), for a Haar measure on an abelian subgroup of     *)
(* the power G^(n+2) and on an abelian centralizer; both are instances of    *)
(* SPM_SUBGROUP_WEIGHTS_HAAR of FLT/archsplitcouple.ml (the first is the     *)
(* text of the local lemma fls_weights_pi of FLT/splitmatching.ml).          *)
(* ------------------------------------------------------------------------- *)

let LST_WEIGHTS_PI = prove
(`!(G:A group) (top:A topology) (mu0:A measure_space) n
   (ts:(num->A)->bool) (tT:(num->A) measure_space).
    haar_measure G top mu0 /\ second_countable top /\
    ts subgroup_of product_group (0..SUC n) (\j. G) /\
    (!x y. x IN ts /\ y IN ts
           ==> group_mul (product_group (0..SUC n) (\j. G)) x y =
               group_mul (product_group (0..SUC n) (\j. G)) y x) /\
    haar_measure (subgroup_generated (product_group (0..SUC n) (\j. G)) ts)
      (subtopology (product_topology (0..SUC n) (\j. top)) ts) tT
    ==> !(f:(num->A)->complex) (w:(num->A)->real) (w':(num->A)->real).
          measure_measurable (pi_measure (SUC n) mu0) f /\
          (!t x. t IN ts /\
                 x IN cartesian_product (0..SUC n) (\j. group_carrier G)
                 ==> f(group_mul (product_group (0..SUC n) (\j. G)) t x) =
                     f x) /\
          (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
               ==> &0 <= w x /\ &0 <= w' x) /\
          measure_measurable (pi_measure (SUC n) mu0) (lift o w) /\
          measure_measurable (pi_measure (SUC n) mu0) (lift o w') /\
          (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
               ~(f x = Cx(&0))
               ==> measure_real_integral tT
                    (\t. w(group_mul (product_group (0..SUC n) (\j. G))
                            t x)) = &1 /\
                   measure_real_integral tT
                    (\t. w'(group_mul (product_group (0..SUC n) (\j. G))
                             t x)) = &1)
          ==> measure_integral (pi_measure (SUC n) mu0) (\x. f x * Cx(w x)) =
              measure_integral (pi_measure (SUC n) mu0) (\x. f x * Cx(w' x))`,
 REPEAT GEN_TAC THEN STRIP_TAC THEN
 MP_TAC(ISPECL [`product_group (0..SUC n) (\j:num. G:A group)`;
                `product_topology (0..SUC n) (\j:num. top:A topology)`;
                `pi_measure (SUC n) (mu0:A measure_space)`;
                `ts:(num->A)->bool`; `tT:(num->A) measure_space`]
   SPM_SUBGROUP_WEIGHTS_HAAR) THEN
 ASM_SIMP_TAC[SPM_PI_MEASURE_HAAR] THEN ANTS_TAC THENL
  [MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
   ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_NUMSEG];
   REWRITE_TAC[CONJUNCT1 PRODUCT_GROUP] THEN DISCH_THEN ACCEPT_TAC]);;

let LST_WEIGHTS_CENTRALIZER = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space) (gam:A)
    (tZ:A measure_space).
     haar_measure G top m0 /\ second_countable top /\
     gam IN group_carrier G /\
     (!x y. x IN group_centralizer G {gam} /\ y IN group_centralizer G {gam}
            ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated G (group_centralizer G {gam}))
       (subtopology top (group_centralizer G {gam})) tZ
     ==> !(f:A->complex) (w:A->real) (w':A->real).
           measure_measurable m0 f /\
           (!s h. s IN measure_carrier tZ /\ h IN group_carrier G
                  ==> f(group_mul G s h) = f h) /\
           (!h. h IN group_carrier G ==> &0 <= w h /\ &0 <= w' h) /\
           measure_measurable m0 (lift o w) /\
           measure_measurable m0 (lift o w') /\
           (!h. h IN group_carrier G /\ ~(f h = Cx(&0))
                ==> measure_real_integral tZ (\s. w(group_mul G s h)) = &1 /\
                    measure_real_integral tZ (\s. w'(group_mul G s h)) = &1)
           ==> measure_integral m0 (\h. f h * Cx(w h)) =
               measure_integral m0 (\h. f h * Cx(w' h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`;
                 `group_centralizer G {gam:A}`; `tZ:A measure_space`]
    LST_HAAR_SUB_CARRIER) THEN
  ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SPM_SUBGROUP_WEIGHTS_HAAR THEN
  EXISTS_TAC `top:A topology` THEN
  ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation h |-> h^-1 * a * h is continuous; composing a continuous      *)
(* function with a continuous self-map gives a measurable function for a     *)
(* Haar measure; the norm of a continuous complex function is continuous.    *)
(* ------------------------------------------------------------------------- *)

let LST_CONJ_CONT = prove
 (`!(G:A group) (top:A topology) (a:A).
     topological_group G top /\ a IN group_carrier G
     ==> continuous_map (top,top)
           (\h. group_mul G (group_mul G (group_inv G h) a) h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[topological_group]) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID]);;

let HAAR_MEASURE_MEASURABLE_CONTINUOUS_COMPOSE = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space) (q:A->A)
    (f0:A->complex).
     haar_measure G top m0 /\ continuous_map (top,top) q /\
     continuous_map (top,euclidean) f0
     ==> measure_measurable m0 (\h. f0 (q h))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAAR_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
  MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`top:A topology`; `top:A topology`;
                 `euclidean:complex topology`; `q:A->A`; `f0:A->complex`]
    CONTINUOUS_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let LST_NORM_CONT = prove
 (`!(top:A topology) (f:A->complex).
     continuous_map (top,euclidean) f
     ==> continuous_map (top,euclidean) (\x. Cx(norm(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `euclidean:complex topology`;
                 `euclidean:complex topology`; `f:A->complex`;
                 `\z:complex. Cx(norm z)`] CONTINUOUS_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[o_DEF; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
                  CONTINUOUS_ON_CX_NORM]);;

(* ------------------------------------------------------------------------- *)
(* The abstract fibre step: TWISTED_CONJ_INTEGRAL_EQ_CONJ_FIBRE_INTEGRAL of  *)
(* FLT/twistedorbital.ml for a second countable group G with Haar measure    *)
(* m0 and a continuous function Ph with compact support on G^(n+2), with     *)
(* its measure theoretic hypotheses discharged. What remains: the weights    *)
(* W0 and w0, Haar measures tT and tZ on the twisted stabilizer ts of delta  *)
(* and on the centralizer of gam (abelian) with the coupling, and a section  *)
(* function for gam and tZ on every compact set (used for the fibre          *)
(* integral of the norm of Ph).                                              *)
(* ------------------------------------------------------------------------- *)

let LST_FLIP_TAC (s:string) =
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = s));;

let lst_is_fdef th =
  try fst(dest_var(rator(lhs(snd(strip_forall(concl th)))))) = "f"
  with Failure _ -> false;;

let LST_FIBRE_STEP = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space) n (delta:num->A)
    (ts:(num->A)->bool) (tT:(num->A) measure_space) (y0:A) (gam:A)
    (Ph:(num->A)->complex) (sp:(num->A)->bool) (f:A->complex)
    (tZ:A measure_space) (W0:(num->A)->real) (w0:A->real).
     haar_measure G top m0 /\ second_countable top /\
     (!j. j <= SUC n ==> delta j IN group_carrier G) /\
     ts = {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
               !j. j <= SUC n
                   ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                        (t((j + 1) MOD (n + 2))) = delta j} /\
     y0 IN group_carrier G /\
     gam = group_mul G (group_mul G (group_inv G y0)
               (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                  (group_id G))) y0 /\
     (!x y. x IN group_centralizer G {gam} /\ y IN group_centralizer G {gam}
            ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated (product_group (0..SUC n) (\j. G)) ts)
       (subtopology (product_topology (0..SUC n) (\j. top)) ts) tT /\
     haar_measure (subgroup_generated G (group_centralizer G {gam}))
       (subtopology top (group_centralizer G {gam})) tZ /\
     pushforward_measure
      (\t. group_mul G (group_mul G (group_inv G y0) (t 0)) y0)
      (group_carrier G) tT =
     pushforward_measure (\s. s) (group_carrier G) tZ /\
     continuous_map
      (product_topology (0..SUC n) (\j:num. top),euclidean) Ph /\
     compact_in (product_topology (0..SUC n) (\j:num. top)) sp /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
          ~(x IN sp) ==> Ph x = Cx(&0)) /\
     (!h. f h =
          measure_integral (pi_measure n m0)
           (\c. Ph (\j. if j = SUC n
                        then group_mul G
                              (group_inv G (ITLIST (group_mul G)
                                 (list_of_seq c (n + 1)) (group_id G))) h
                        else c j))) /\
     (!k. compact_in top k
          ==> ?w1. (!h. h IN group_carrier G ==> &0 <= w1 h) /\
                   measure_real_integrable m0 w1 /\
                   (!h. h IN group_carrier G /\
                        group_mul G (group_mul G (group_inv G h) gam) h IN k
                        ==> measure_real_integral tZ
                              (\s. w1(group_mul G s h)) = &1)) /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
          ==> &0 <= W0 x) /\
     measure_measurable (pi_measure (SUC n) m0) (lift o W0) /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
          ~(Ph (RESTRICTION (0..SUC n)
                  (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                        (x((j + 1) MOD (n + 2))))) = Cx(&0))
          ==> measure_real_integral tT
               (\t. W0(group_mul (product_group (0..SUC n) (\j. G)) t x)) =
              &1) /\
     (!h. h IN group_carrier G ==> &0 <= w0 h) /\
     measure_measurable m0 (lift o w0) /\
     (!h. h IN group_carrier G /\
          ~(f(group_mul G (group_mul G (group_inv G h) gam) h) = Cx(&0))
          ==> measure_real_integral tZ (\s. w0(group_mul G s h)) = &1)
     ==> measure_integral (pi_measure (SUC n) m0)
          (\x. Ph (RESTRICTION (0..SUC n)
                     (\j. group_mul G
                           (group_mul G (group_inv G (x j)) (delta j))
                           (x((j + 1) MOD (n + 2))))) * Cx(W0 x)) =
         measure_integral m0
          (\h. f(group_mul G (group_mul G (group_inv G h) gam) h) *
               Cx(w0 h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  LST_FLIP_TAC "ts" THEN LST_FLIP_TAC "gam" THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\
    measure_carrier (m0:A measure_space) = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m0` THEN
    SIMP_TAC[haar_measure; left_invariant_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [UNDISCH_TAC `topological_group (G:A group) top` THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. topspace(product_topology (0..m) (\j:num. (top:A topology))) =
        cartesian_product (0..m) (\j. group_carrier (G:A group))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`]
    HAAR_MEASURE_GROUP_MAPS_MEASURABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2)) (group_id G) IN
    group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `i < n + 2` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(gam:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "gam" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `n:num`; `delta:num->A`]
    LST_R_CONT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (pi_measure (SUC n) (m0:A measure_space))
      (Ph:(num->A)->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LST_PI_MEAS THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (pi_measure (SUC n) (m0:A measure_space))
      (\x. (Ph:(num->A)->complex)
            (RESTRICTION (0..SUC n)
              (\j. group_mul G (group_mul G (group_inv G (x j)) (delta j))
                    (x((j + 1) MOD (n + 2))))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LST_PI_MEAS THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`product_topology (0..SUC n) (\j:num. top:A topology)`;
      `product_topology (0..SUC n) (\j:num. top:A topology)`;
      `euclidean:complex topology`;
      `\t:num->A. RESTRICTION (0..SUC n)
         (\j. group_mul G (group_mul G (group_inv G (t j)) (delta j))
                (t((j + 1) MOD (n + 2))))`;
      `Ph:(num->A)->complex`] CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`product_topology (0..SUC n) (\j:num. (top:A topology))`;
    `Ph:(num->A)->complex`; `sp:(num->A)->bool`]
    CONTINUOUS_MAP_VANISHING_OFF_COMPACT_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `n:num`; `Ph:(num->A)->complex`; `sp:(num->A)->bool`]
    LST_FIBRE_CONT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if lst_is_fdef th then REWRITE_TAC[GSYM th] else failwith "fdef") THEN
  REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (product_topology (0..SUC n) (\j:num. top),euclidean)
      (\x. Cx(norm((Ph:(num->A)->complex) x))) /\
    (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
         ~(x IN sp) ==> Cx(norm((Ph:(num->A)->complex) x)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LST_NORM_CONT; COMPLEX_NORM_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `n:num`; `\x:num->A. Cx(norm((Ph:(num->A)->complex) x))`;
                 `sp:(num->A)->bool`] LST_FIBRE_CONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `gam:A`] LST_CONJ_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_measurable (m0:A measure_space)
      (\h. (f:A->complex)
             (group_mul G (group_mul G (group_inv G h) gam) h))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_MEASURABLE_CONTINUOUS_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (m0:A measure_space)
     (\h. measure_integral (pi_measure n m0)
            (\c. Cx(norm((Ph:(num->A)->complex)
                 (\j. if j = SUC n
                      then group_mul G
                            (group_inv G (ITLIST (group_mul G)
                               (list_of_seq c (n + 1)) (group_id G)))
                            (group_mul G (group_mul G (group_inv G h) gam) h)
                      else c j)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
      `\h:A. group_mul G (group_mul G (group_inv G h) gam) h`;
      `\h:A. measure_integral (pi_measure n (m0:A measure_space))
            (\c. Cx(norm((Ph:(num->A)->complex)
                 (\j. if j = SUC n
                      then group_mul G
                            (group_inv G (ITLIST (group_mul G)
                               (list_of_seq c (n + 1)) (group_id G))) h
                      else c j))))`]
    HAAR_MEASURE_MEASURABLE_CONTINUOUS_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ts:(num->A)->bool) subgroup_of product_group (0..SUC n) (\j. G)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SPM_TWISTED_STAB_SUBGROUP THEN
    EXISTS_TAC `delta:num->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (tT:(num->A) measure_space) = ts`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LST_HAAR_SUB_CARRIER THEN
    MAP_EVERY EXISTS_TAC
     [`product_group (0..SUC n) (\j:num. (G:A group))`;
      `product_topology (0..SUC n) (\j:num. (top:A topology))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `gam:A`;
                 `tZ:A measure_space`] SPM_HAAR_CENTRALIZER_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `n:num`; `ts:(num->A)->bool`; `tT:(num->A) measure_space`]
    LST_WEIGHTS_PI) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LST_TWISTED_STAB_ABELIAN THEN
    MAP_EVERY EXISTS_TAC [`delta:num->A`; `y0:A`; `gam:A`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `gam:A`; `tZ:A measure_space`] LST_WEIGHTS_CENTRALIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `?w1. (!h. h IN group_carrier G ==> &0 <= w1 h) /\
         measure_real_integrable (m0:A measure_space) w1 /\
         (!h. h IN group_carrier G /\
              ~(measure_integral (pi_measure n m0)
                 (\c. Cx(norm((Ph:(num->A)->complex)
                   (\j. if j = SUC n
                        then group_mul G
                              (group_inv G (ITLIST (group_mul G)
                                 (list_of_seq c (n + 1)) (group_id G)))
                              (group_mul G (group_mul G (group_inv G h) gam)
                                 h)
                        else c j)))) = Cx(&0))
              ==> measure_real_integral (tZ:A measure_space)
                    (\s. w1(group_mul G s h)) = &1)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `IMAGE (\x:num->A. ITLIST (group_mul G) (list_of_seq x (n + 2))
                          (group_id G)) sp` o
     check (fun th -> is_forall(concl th) &&
                      fst(dest_var(fst(dest_forall(concl th)))) = "k")) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`;
        `product_topology (0..SUC n) (\j:num. (top:A topology))`;
        `\x:num->A. x`; `n + 2`; `\x:num->A. group_id (G:A group)`]
        SPM_ITLIST_GROUP_MUL_CONTINUOUS) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; GROUP_ID] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
      REWRITE_TAC[IN_NUMSEG] THEN UNDISCH_TAC `i < n + 2` THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w1:A->real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m0:A measure_space`; `n:num`;
      `\x:num->A. Cx(norm((Ph:(num->A)->complex) x))`;
      `sp:(num->A)->bool`;
      `group_mul G (group_mul G (group_inv G h) gam) (h:A)`]
      LST_FIBRE_SUPPORT) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `n:num`; `Ph:(num->A)->complex`; `sp:(num->A)->bool`]
    LST_FIBRE_BETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `m0:A measure_space`; `n:num`;
    `delta:num->A`; `ts:(num->A)->bool`; `tT:(num->A) measure_space`;
    `y0:A`; `gam:A`; `Ph:(num->A)->complex`; `f:A->complex`;
    `\h:A. measure_integral (pi_measure n (m0:A measure_space))
            (\c. Cx(norm((Ph:(num->A)->complex)
                 (\j. if j = SUC n
                      then group_mul G
                            (group_inv G (ITLIST (group_mul G)
                               (list_of_seq c (n + 1)) (group_id G))) h
                      else c j))))`;
    `tZ:A measure_space`; `W0:(num->A)->real`; `w0:A->real`]
    TWISTED_CONJ_INTEGRAL_EQ_CONJ_FIBRE_INTEGRAL) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    if lst_is_fdef th then REWRITE_TAC[GSYM th] else failwith "fdef") THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Coordinates. A group G1 with an isomorphism th onto the power G^(n+2)     *)
(* and a map sm of G1 that th turns into the cyclic shift:                   *)
(*   th (sm x) j = th x ((j + 1) MOD (n + 2)).                               *)
(* Then sm is an endomorphism (LST_SM_HOM), th turns twisted conjugation     *)
(* x^-1 * d * sm x into the twisted conjugation of tuples (LST_TH_TWIST) and *)
(* the twisted norm sigma_norm_pow into that of the shift (LST_TH_NORM), so  *)
(* that the norm of d conjugated by y has the coordinate 0                   *)
(* (th y 0)^-1 * (th d 0 * .. * th d (n+1)) * th y 0 (LST_NORM_COORD).       *)
(* ------------------------------------------------------------------------- *)

let LST_MOD_LE = prove
 (`!n j. (j + 1) MOD (n + 2) <= SUC n`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
  REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

let LST_TH_COORD = prove
 (`!(G1:B group) (G:A group) n (th:B->num->A).
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th
     ==> (!z. z IN group_carrier G1
              ==> EXTENSIONAL (0..SUC n) (th z) /\
                  (!j. j <= SUC n ==> th z j IN group_carrier G)) /\
         (!z. z IN group_carrier G1
              ==> th (group_inv G1 z) =
                  RESTRICTION (0..SUC n) (\i. group_inv G (th z i))) /\
         (!x y. x IN group_carrier G1 /\ y IN group_carrier G1
                ==> th (group_mul G1 x y) =
                    RESTRICTION (0..SUC n)
                      (\i. group_mul G (th x i) (th y i))) /\
         (!x y. x IN group_carrier G1 /\ y IN group_carrier G1 /\
                th x = th y ==> x = y) /\
         (!t. t IN cartesian_product (0..SUC n) (\j. group_carrier G)
              ==> ?x. x IN group_carrier G1 /\ th x = t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; group_homomorphism] THEN
  REWRITE_TAC[PRODUCT_GROUP] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(th:B->num->A) z IN
      cartesian_product (0..SUC n) (\j. group_carrier (G:A group))`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0];
    ASM SET_TAC[]]);;

let LST_SM_HOM = prove
 (`!(G1:B group) (G:A group) n (th:B->num->A) (sm:B->B).
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2)))
     ==> group_homomorphism (G1,G1) sm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LST_TH_COORD) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(sm:B->B) x IN group_carrier G1 /\ sm y IN group_carrier G1 /\
    sm (group_mul G1 x y) IN group_carrier G1 /\
    group_mul G1 x y IN group_carrier G1`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    type_of(lhs(snd(dest_imp(snd(strip_forall(concl th)))))) = `:B`)) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0; LST_MOD_LE]);;

let LST_TH_TWIST = prove
 (`!(G1:B group) (G:A group) n (th:B->num->A) (sm:B->B) (d:B) (x:B).
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     d IN group_carrier G1 /\ x IN group_carrier G1
     ==> th (group_mul G1 (group_inv G1 x) (group_mul G1 d (sm x))) =
         RESTRICTION (0..SUC n)
           (\j. group_mul G (group_mul G (group_inv G (th x j)) (th d j))
                            (th x ((j + 1) MOD (n + 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LST_TH_COORD) THEN
  SUBGOAL_THEN `(sm:B->B) x IN group_carrier G1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
  MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  ASM_SIMP_TAC[GROUP_INV; LST_MOD_LE]);;

let LST_TH_NORM = prove
 (`!(G1:B group) (G:A group) n (th:B->num->A) (sm:B->B) (d:B).
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     d IN group_carrier G1
     ==> !m. th (sigma_norm_pow G1 sm m d) =
             sigma_norm_pow (product_group (0..SUC n) (\i. G))
               (\x. RESTRICTION (0..SUC n) (\i. x((i + 1) MOD (n + 2))))
               m (th d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LST_TH_COORD) THEN
  SUBGOAL_THEN
   `!m. sigma_norm_pow G1 (sm:B->B) m d IN group_carrier G1`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[sigma_norm_pow] THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[PRODUCT_GROUP] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0]);;

let LST_NORM_COORD = prove
 (`!(G1:B group) (G:A group) n (th:B->num->A) (sm:B->B) (jm:A->B)
    (d:B) (c:A) (y:B).
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     d IN group_carrier G1 /\ y IN group_carrier G1 /\
     th (jm c) 0 = c /\
     jm c = group_mul G1 (group_inv G1 y)
              (group_mul G1 (sigma_norm_pow G1 sm (n + 2) d) y)
     ==> c = group_mul G
              (group_mul G (group_inv G (th y 0))
                 (ITLIST (group_mul G) (list_of_seq (th d) (n + 2))
                    (group_id G)))
              (th y 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LST_TH_COORD) THEN
  SUBGOAL_THEN
   `sigma_norm_pow G1 (sm:B->B) (n + 2) d IN group_carrier G1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                 `sm:B->B`; `d:B`] LST_TH_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n + 2`) THEN
  DISCH_THEN(MP_TAC o C AP_THM `0:num`) THEN
  SIMP_TAC[SPM_SHIFT_NORM_COMPONENT; LE_0; ADD_CLAUSES] THEN
  SUBGOAL_THEN
   `list_of_seq (\i. (th:B->num->A) d (i MOD (n + 2))) (n + 2) =
    list_of_seq (th d) (n + 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LIST_OF_SEQ_EQ_ON THEN SIMP_TAC[MOD_LT]; ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `(th:B->num->A) ((jm:A->B) c) 0 = c` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; RESTRICTION; IN_NUMSEG; LE_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  ASM_SIMP_TAC[GROUP_INV; LE_0] THEN
  MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `i < n + 2 ==> i <= SUC n`]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates, continued: the coupling of the Haar measures nu1 (on the     *)
(* centralizer of c in G) and nu2 (on the twisted centralizer in G1) in      *)
(* coordinates (LST_COUPLING_COORD: the hypothesis "pushforward" of the      *)
(* fibre theorem, with y0 = th y 0), from twisted_coupled and a map jm with  *)
(* th (jm s) 0 = s; a Borel measurable function is measurable for a Haar     *)
(* measure (HAAR_MEASURE_MEASURABLE_BOREL_MAP, after the local lemma         *)
(* fls_w0_meas of FLT/splitmatching.ml).                                     *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_MEASURABLE_BOREL_MAP = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (w:A->real).
     haar_measure G top m /\ borel_measurable_map (top,euclideanreal) w
     ==> measure_measurable m (lift o w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `borel_measurable_map (top,euclideanreal) (w:A->real)` THEN
  REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN] THEN
  DISCH_THEN(MP_TAC o SPEC `{y:real | y > t}` o CONJUNCT2) THEN
  REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_GT] THEN
  REWRITE_TAC[IN_ELIM_THM; real_gt]);;

let LST_COUPLING_COORD = prove
 (`!(G1:B group) (G:A group) n (th:B->num->A) (jm:A->B) (y:B)
    (ts:(num->A)->bool) (nu1:A measure_space) (nu2:B measure_space).
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     y IN group_carrier G1 /\
     measure_carrier nu1 SUBSET group_carrier G /\
     measure_carrier nu2 SUBSET group_carrier G1 /\
     (!x. x IN measure_carrier nu2 ==> th x IN ts) /\
     ts SUBSET cartesian_product (0..SUC n) (\j. group_carrier G) /\
     (!s. s IN group_carrier G
          ==> jm s IN group_carrier G1 /\ th (jm s) 0 = s) /\
     twisted_coupled G1 jm y nu1 nu2
     ==> pushforward_measure
          (\t. group_mul G (group_mul G (group_inv G (th y 0)) (t 0))
                           (th y 0))
          (group_carrier G) (pushforward_measure th ts nu2) =
         pushforward_measure (\s. s) (group_carrier G) nu1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[twisted_coupled] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LST_TH_COORD) THEN
  SUBGOAL_THEN
   `(!x. x IN measure_carrier (nu2:B measure_space)
         ==> x IN group_carrier G1) /\
    (!s. s IN measure_carrier (nu1:A measure_space)
         ==> s IN group_carrier G)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(th:B->num->A) y 0 IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`th:B->num->A`;
    `\t:num->A. group_mul G
       (group_mul G (group_inv G ((th:B->num->A) y 0)) (t 0)) (th y 0)`;
    `\x:B. group_mul G
       (group_mul G (group_inv G ((th:B->num->A) y 0)) (th x 0)) (th y 0)`;
    `ts:(num->A)->bool`; `group_carrier (G:A group)`;
    `nu2:B measure_space`] PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:num->A) 0 IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(ts:(num->A)->bool) SUBSET
        cartesian_product (0..SUC n) (\j. group_carrier G)` THEN
      REWRITE_TAC[SUBSET; cartesian_product; IN_ELIM_THM; IN_NUMSEG;
                  LE_0] THEN
      DISCH_THEN(MP_TAC o SPEC `t:num->A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT2) THEN REWRITE_TAC[LE_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; LE_0];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`jm:A->B`; `\x:B. (th:B->num->A) x 0`; `\s:A. s`;
    `group_carrier (G1:B group)`; `group_carrier (G:A group)`;
    `nu1:A measure_space`] PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_SIMP_TAC[LE_0]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
         "pushforward_measure"
     with Failure _ -> false))) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; RESTRICTION; IN_NUMSEG; LE_0;
               GROUP_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Clause (1) of are_matching_on in the abstract: G1 with a Haar measure m1, *)
(* an isomorphism and homeomorphism th onto G^(n+2) that turns sm into the   *)
(* cyclic shift and carries m1 to pi_measure (SUC n) m0, and a map jm with   *)
(* th (jm s) 0 = s. For psi = Ph o th with Ph continuous with compact        *)
(* support, and f equal on G to the fibre integral of Ph: the twisted        *)
(* orbital integral of psi at d (section function wt, measure nu2) is the    *)
(* orbital integral of f at c (section function w, measure nu1) whenever     *)
(* jm c is conjugate to the norm of d and the measures are coupled.          *)
(* ------------------------------------------------------------------------- *)

let LST_UNABBREV_TAC (s:string) =
  FIRST_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    if is_var r && fst(dest_var r) = s &&
       (try fst(dest_const(rator l)) = "GSPEC" with Failure _ -> false)
    then SUBST1_TAC(SYM th) THEN BETA_TAC
    else failwith "LST_UNABBREV_TAC");;

let LST_ABSTRACT_CLAUSE1 = prove
 (`!(G1:B group) (top1:B topology) (m1:B measure_space)
    (G:A group) (top:A topology) (m0:A measure_space) n
    (th:B->num->A) (sm:B->B) (jm:A->B)
    (psi:B->complex) (Ph:(num->A)->complex) (sp:(num->A)->bool)
    (f:A->complex) (d:B) (c:A) (y:B)
    (nu1:A measure_space) (nu2:B measure_space) (wt:B->real) (w:A->real).
     haar_measure G top m0 /\ second_countable top /\
     haar_measure G1 top1 m1 /\
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     homeomorphic_map (top1,product_topology (0..SUC n) (\j. top)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     pushforward_measure th
       (cartesian_product (0..SUC n) (\j. group_carrier G)) m1 =
     pi_measure (SUC n) m0 /\
     (!s. s IN group_carrier G
          ==> jm s IN group_carrier G1 /\ th (jm s) 0 = s) /\
     continuous_map
      (product_topology (0..SUC n) (\j:num. top),euclidean) Ph /\
     compact_in (product_topology (0..SUC n) (\j:num. top)) sp /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
          ~(x IN sp) ==> Ph x = Cx(&0)) /\
     (!x. x IN group_carrier G1 ==> psi x = Ph (th x)) /\
     (!h. h IN group_carrier G
          ==> f h =
              measure_integral (pi_measure n m0)
               (\z. Ph (\j. if j = SUC n
                            then group_mul G
                                  (group_inv G (ITLIST (group_mul G)
                                     (list_of_seq z (n + 1)) (group_id G))) h
                            else z j))) /\
     d IN group_carrier G1 /\ c IN group_carrier G /\
     y IN group_carrier G1 /\
     jm c = group_mul G1 (group_inv G1 y)
              (group_mul G1 (sigma_norm_pow G1 sm (n + 2) d) y) /\
     (!a b. a IN group_centralizer G {c} /\ b IN group_centralizer G {c}
            ==> group_mul G a b = group_mul G b a) /\
     haar_measure (subgroup_generated G (group_centralizer G {c}))
       (subtopology top (group_centralizer G {c})) nu1 /\
     haar_measure
       (subgroup_generated G1
         {t | t IN group_carrier G1 /\
              group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) = d})
       (subtopology top1
         {t | t IN group_carrier G1 /\
              group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) = d})
       nu2 /\
     twisted_coupled G1 jm y nu1 nu2 /\
     (!k. compact_in top k
          ==> ?w1. (!h. h IN group_carrier G ==> &0 <= w1 h) /\
                   measure_real_integrable m0 w1 /\
                   (!h. h IN group_carrier G /\
                        group_mul G (group_mul G (group_inv G h) c) h IN k
                        ==> measure_real_integral nu1
                              (\s. w1(group_mul G s h)) = &1)) /\
     twisted_section_fn_on G1 top1 sm d nu2 psi wt /\
     section_fn_on G top c nu1 f w
     ==> measure_integral m1
          (\x. wt x %
               psi (group_mul G1 (group_inv G1 x) (group_mul G1 d (sm x)))) =
         measure_integral m0
          (\x. w x % f (group_mul G (group_inv G x) (group_mul G c x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (try rator(lhs(concl th)) = `jm:A->B` with Failure _ -> false))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LST_TH_COORD) THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                 `sm:B->B`] LST_SM_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\
    measure_carrier (m0:A measure_space) = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m0` THEN
    SIMP_TAC[haar_measure; left_invariant_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group (G1:B group) top1 /\
    measure_carrier (m1:B measure_space) = group_carrier G1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G1:B group) top1 m1` THEN
    SIMP_TAC[haar_measure; left_invariant_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace top = group_carrier (G:A group) /\
    topspace top1 = group_carrier (G1:B group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?gi:(num->A)->B.
        homeomorphic_maps
         (top1,product_topology (0..SUC n) (\j. top)) (th,gi)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM HOMEOMORPHIC_MAP_MAPS] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G1 ==> (gi:(num->A)->B) ((th:B->num->A) x) = x`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `tc = {t | t IN group_carrier G1 /\
              group_mul G1 (group_mul G1 t d) (group_inv G1 ((sm:B->B) t)) =
              d}` THEN
  ABBREV_TAC
   `ts = {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
              !j. j <= SUC n
                  ==> group_mul G
                       (group_mul G (group_inv G (t j))
                                    ((th:B->num->A) d j))
                       (t((j + 1) MOD (n + 2))) = th d j}` THEN
  SUBGOAL_THEN `(tc:B->bool) subgroup_of G1` ASSUME_TAC THENL
   [EXPAND_TAC "tc" THEN MATCH_MP_TAC LST_TC_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                 `sm:B->B`; `d:B`; `top1:B topology`; `top:A topology`;
                 `tc:B->bool`; `ts:(num->A)->bool`; `nu2:B measure_space`]
    LST_TORUS_HAAR_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`G1:B group`; `top1:B topology`; `tc:B->bool`;
                 `nu2:B measure_space`] LST_HAAR_SUB_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(ts:(num->A)->bool) SUBSET
    cartesian_product (0..SUC n) (\j. group_carrier G)`
  ASSUME_TAC THENL
   [LST_UNABBREV_TAC "ts" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier (nu2:B measure_space)
        ==> (th:B->num->A) x IN ts`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    UNDISCH_TAC `IMAGE (th:B->num->A) tc = ts` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (nu2:B measure_space) SUBSET group_carrier G1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(tc:B->bool) subgroup_of G1` THEN
    SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `c:A`;
                 `nu1:A measure_space`] SPM_HAAR_CENTRALIZER_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (nu1:A measure_space) SUBSET group_carrier G`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                 `jm:A->B`; `y:B`; `ts:(num->A)->bool`;
                 `nu1:A measure_space`; `nu2:B measure_space`]
    LST_COUPLING_COORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                 `sm:B->B`; `jm:A->B`; `d:B`; `c:A`; `y:B`]
    LST_NORM_COORD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ASSUME_TAC o SYM)] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G1
        ==> (Ph:(num->A)->complex)
             (RESTRICTION (0..SUC n)
               (\j. group_mul G
                     (group_mul G (group_inv G ((th:B->num->A) x j))
                                  (th d j))
                     (th x ((j + 1) MOD (n + 2))))) =
            psi (group_mul G1 (group_inv G1 x)
                   (group_mul G1 d ((sm:B->B) x)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                   `sm:B->B`; `d:B`; `x:B`] LST_TH_TWIST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                 `gi:(num->A)->B`; `sm:B->B`; `d:B`; `top1:B topology`;
                 `top:A topology`; `m0:A measure_space`;
                 `ts:(num->A)->bool`; `nu2:B measure_space`;
                 `psi:B->complex`; `Ph:(num->A)->complex`; `wt:B->real`]
    LST_W0_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [section_fn_on]) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `w:A->real`] HAAR_MEASURE_MEASURABLE_BOREL_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier G
        ==> (f:A->complex)
              (group_mul G (group_inv G h) (group_mul G c h)) =
            measure_integral (pi_measure n (m0:A measure_space))
             (\z. (Ph:(num->A)->complex)
                   (\j. if j = SUC n
                        then group_mul G
                              (group_inv G (ITLIST (group_mul G)
                                 (list_of_seq z (n + 1)) (group_id G)))
                              (group_mul G (group_mul G (group_inv G h) c) h)
                        else z j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G h) (group_mul G c h) =
      group_mul G (group_mul G (group_inv G h) c) (h:A)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m0:A measure_space`; `n:num`;
    `(th:B->num->A) d`; `ts:(num->A)->bool`;
    `pushforward_measure (th:B->num->A) ts (nu2:B measure_space)`;
    `(th:B->num->A) y 0`; `c:A`; `Ph:(num->A)->complex`;
    `sp:(num->A)->bool`;
    `\h:A. measure_integral (pi_measure n (m0:A measure_space))
            (\z. (Ph:(num->A)->complex)
                  (\j. if j = SUC n
                       then group_mul G
                             (group_inv G (ITLIST (group_mul G)
                                (list_of_seq z (n + 1)) (group_id G))) h
                       else z j))`;
    `nu1:A measure_space`;
    `\x:num->A. (wt:B->real) ((gi:(num->A)->B) x)`; `w:A->real`]
    LST_FIBRE_STEP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o SYM)) THEN
    TRY(ASM_SIMP_TAC[LE_0] THEN NO_TAC) THEN
    X_GEN_TAC `h:A` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0];
    ALL_TAC] THEN
  DISCH_THEN(fun fi ->
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (lhs(concl fi)) THEN
    CONJ_TAC THENL [ALL_TAC; SUBST1_TAC fi]) THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(rhs(concl th))))) = "pi_measure"
       with Failure _ -> false))) THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
     [`th:B->num->A`;
      `cartesian_product (0..SUC n) (\j:num. group_carrier (G:A group))`;
      `m1:B measure_space`; rand(rhs w)] MEASURE_INTEGRAL_PUSHFORWARD)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m (f:B->complex) = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[o_THM] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_CMUL] THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m (f:A->complex) = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_CMUL] THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Pure tensors on a finite power of a second countable                      *)
(* group with Haar measure. For continuous functions fq q with compact       *)
(* support (q through a list ql of length m + 1) and a continuous g1, the    *)
(* function                                                                  *)
(*   c |-> product over j <= m of fq (EL j ql) (c j)                         *)
(*         times g1 ((c 0 * .. * c m)^-1 * h)                                *)
(* is integrable for pi_measure m m0 (PI_MEASURE_TENSOR_INTEGRABLE).         *)
(* ------------------------------------------------------------------------- *)

let GROUP_PRODUCT_LIST_OF_SEQ_CONS = prove
 (`!(G:A group) (c:num->A) m.
      (!i. i <= m ==> c i IN group_carrier G)
      ==> ITLIST (group_mul G) (list_of_seq c (SUC m)) (group_id G) =
          group_mul G (c 0)
            (ITLIST (group_mul G) (list_of_seq (\j. c (j + 1)) m)
                    (group_id G))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[list_of_seq; APPEND; ITLIST; LE] THEN
    SIMP_TAC[GROUP_MUL_RID; GROUP_ID];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `c:num->A`; `SUC m`]
    GROUP_PRODUCT_LIST_OF_SEQ_SUC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `\j. (c:num->A) (j + 1)`; `m:num`]
    GROUP_PRODUCT_LIST_OF_SEQ_SUC) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) then MP_TAC th else failwith "ih") THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ADD1] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_MUL_ASSOC THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let PI_MEASURE_TENSOR_INTEGRABLE = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space) (fq:K->A->complex)
    (g1:A->complex) (ql:K list) m (h:A).
     haar_measure G top m0 /\ second_countable top /\
     LENGTH ql = m + 1 /\
     (!q. MEM q ql
          ==> continuous_map (top,euclidean) (fq q) /\
              ?s. compact_in top s /\
                  !x. x IN topspace top /\ ~(x IN s) ==> fq q x = Cx(&0)) /\
     continuous_map (top,euclidean) g1 /\ h IN group_carrier G
     ==> measure_integrable (pi_measure m m0)
          (\c. cproduct (0..m) (\j. fq (EL j ql) (c j)) *
               g1 (group_mul G
                     (group_inv G
                       (ITLIST (group_mul G) (list_of_seq c (m + 1))
                               (group_id G))) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group (G:A group) top` ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m0` THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [UNDISCH_TAC `topological_group (G:A group) top` THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?sf:K->A->bool.
        !q. MEM q ql
            ==> compact_in top (sf q) /\
                !x. x IN group_carrier G /\ ~(x IN sf q)
                    ==> (fq:K->A->complex) q x = Cx(&0)`
  (X_CHOOSE_TAC `sf:K->A->bool`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `q:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o C MATCH_MP (ASSUME `MEM (q:K) ql`))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j <= m ==> MEM (EL j ql) (ql:K list)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(j:num) <= m` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `m:num`] SPM_PI_MEASURE_HAAR) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[haar_measure; radon_measure] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC SPM_INTEGRABLE_CONT_SUPPORT THEN
  EXISTS_TAC `product_topology (0..m) (\j:num. (top:A topology))` THEN
  EXISTS_TAC
   `cartesian_product (0..m) (\j. (sf:K->A->bool) (EL j (ql:K list)))` THEN
  ASM_SIMP_TAC[OPEN_IMP_BOREL_IN] THEN
  SUBGOAL_THEN
   `compact_in (product_topology (0..m) (\j:num. (top:A topology)))
      (cartesian_product (0..m) (\j. (sf:K->A->bool) (EL j (ql:K list))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`product_topology (0..m) (\j:num. (top:A topology))`;
        `\(c:num->A) (j:num). (fq:K->A->complex) (EL j ql) (c j)`;
        `0..m`] CONTINUOUS_MAP_CPRODUCT) THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`product_topology (0..m) (\j:num. (top:A topology))`;
        `top:A topology`; `euclidean:complex topology`;
        `\c:num->A. c (i:num)`; `(fq:K->A->complex) (EL i ql)`]
        CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..m`; `i:num`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
      MP_TAC(ISPECL
       [`product_topology (0..m) (\j:num. (top:A topology))`;
        `top:A topology`; `euclidean:complex topology`;
        `\c:num->A. group_mul G
            (group_inv G
              (ITLIST (group_mul G) (list_of_seq c (m + 1)) (group_id G)))
            (h:A)`;
        `g1:A->complex`] CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`;
        `product_topology (0..m) (\j:num. (top:A topology))`;
        `\x:num->A. x`; `m + 1`; `\x:num->A. group_id (G:A group)`]
        SPM_ITLIST_GROUP_MUL_CONTINUOUS) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; GROUP_ID] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
      REWRITE_TAC[IN_NUMSEG] THEN UNDISCH_TAC `i < m + 1` THEN ARITH_TAC];
    X_GEN_TAC `c:num->A` THEN
    ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; cartesian_product;
                    IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `cproduct (0..m) (\j. (fq:K->A->complex) (EL j ql) ((c:num->A) j)) =
      Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO]) THEN
    SIMP_TAC[CPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pure tensor of a list CONS hd t at a tuple x is the factor at x 0     *)
(* times the pure tensor of t at the shifted tuple, evaluated at (x 0)^-1 *  *)
(* z (the step of the induction for the fibre integral).                     *)
(* ------------------------------------------------------------------------- *)

let LST_TENSOR_CONS_POINT = prove
 (`!(G:A group) (fq:K->A->complex) (g1:A->complex) (hd:K) (t:K list) m
    (x:num->A) (z:A).
     x IN cartesian_product (0..SUC m) (\j. group_carrier G) /\
     z IN group_carrier G
     ==> cproduct (0..SUC m) (\j. fq (EL j (CONS hd t)) (x j)) *
         g1 (group_mul G
               (group_inv G
                 (ITLIST (group_mul G) (list_of_seq x (SUC (SUC m)))
                         (group_id G))) z) =
         fq hd (x 0) *
         (cproduct (0..m)
            (\j. fq (EL j t) (RESTRICTION (0..m) (\j. x (j + 1)) j)) *
          g1 (group_mul G
                (group_inv G
                  (ITLIST (group_mul G)
                     (list_of_seq (RESTRICTION (0..m) (\j. x (j + 1)))
                                  (m + 1))
                     (group_id G)))
                (group_mul G (group_inv G (x 0)) z)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC (SUC m) = SUC (m + 1)`] THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `cproduct (0..SUC m)
      (\j. (fq:K->A->complex) (EL j (CONS hd t)) ((x:num->A) j)) =
    fq hd (x 0) *
    cproduct (0..m)
      (\j. fq (EL j t) (RESTRICTION (0..m) (\j. x (j + 1)) j))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV
     [MATCH_MP CPRODUCT_CLAUSES_LEFT (SPEC `SUC m` LE_0)] THEN
    REWRITE_TAC[EL; HD] THEN
    AP_TERM_TAC THEN REWRITE_TAC[ADD1; CPRODUCT_OFFSET] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0; GSYM EL_TL; TL];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `list_of_seq (RESTRICTION (0..m) (\j. (x:num->A) (j + 1))) (m + 1) =
    list_of_seq (\j. x (j + 1)) (m + 1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LIST_OF_SEQ_EQ_ON THEN
    SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0;
             ARITH_RULE `i < m + 1 ==> i <= m`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `x:num->A`; `m + 1`]
    GROUP_PRODUCT_LIST_OF_SEQ_CONS) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ITLIST (group_mul G) (list_of_seq (\j. (x:num->A) (j + 1)) (m + 1))
           (group_id G) IN group_carrier G /\
    x 0 IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The induction step of PI_MEASURE_TENSOR_FIBRE_INTEGRAL below as a tactic  *)
(* of its own: in the context of that proof (list CONS h t with LENGTH t = m *)
(* + 1, point z, the abbreviation tha of the integrand on the product of m0  *)
(* and pi_measure m m0) it splits off the first coordinate.                  *)
(* ------------------------------------------------------------------------- *)

let LST_TENSOR_FIBRE_TAC =
  let uncons = `\x:num->A. x 0,RESTRICTION (0..m) (\j. x (j + 1))` in
  SUBGOAL_THEN
   `!q. MEM q (t:K list)
        ==> continuous_map (top,euclidean) ((fq:K->A->complex) q) /\
            ?s. compact_in top s /\
                !x. x IN topspace top /\ ~(x IN s) ==> fq q x = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:K` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "q")) THEN
    ASM_REWRITE_TAC[MEM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `fq:K->A->complex`; `g1:A->complex`; `CONS (h:K) t`;
                 `SUC m`; `z:A`] PI_MEASURE_TENSOR_INTEGRABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC m + 1 = SUC (SUC m)`] THEN
  DISCH_THEN(LABEL_TAC "s1") THEN
  SUBGOAL_THEN
   `!x:num->A.
      x IN cartesian_product (0..SUC m) (\j. group_carrier G)
      ==> cproduct (0..SUC m)
            (\j. (fq:K->A->complex) (EL j (CONS h t)) (x j)) *
          (g1:A->complex)
            (group_mul G
              (group_inv G
                (ITLIST (group_mul G) (list_of_seq x (SUC (SUC m)))
                        (group_id G))) (z:A)) =
          (tha:A#(num->A)->complex)
            (x 0,RESTRICTION (0..m) (\j. x (j + 1)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "tha" THEN REWRITE_TAC[FST; SND] THEN
    MATCH_MP_TAC LST_TENSOR_CONS_POINT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
   [`pi_measure (SUC m) (m0:A measure_space)`; rand(lhs w);
    mk_comb(mk_comb(`(o):(A#(num->A)->complex)->((num->A)->A#(num->A))
                         ->(num->A)->complex`,
                    `tha:A#(num->A)->complex`),uncons)]
   MEASURE_INTEGRAL_EQ_ON)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PI_MEASURE_CARRIER; o_THM] THEN ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") SUBST1_TAC)] THEN
  MP_TAC(ISPECL
   [uncons;
    `group_carrier (G:A group) CROSS
     cartesian_product (0..m) (\j:num. group_carrier (G:A group))`;
    `pi_measure (SUC m) (m0:A measure_space)`;
    `tha:A#(num->A)->complex`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
  MP_TAC(ISPECL [`m:num`; `m0:A measure_space`] PI_MEASURE_CONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PI_MEASURE_CARRIER] THEN
    ASM_REWRITE_TAC[IN_CROSS; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (SUBST1_TAC o SYM))] THEN
  MP_TAC(ISPECL [`m0:A measure_space`; `pi_measure m (m0:A measure_space)`;
                 `tha:A#(num->A)->complex`] PROD_FUBINI_VECTOR) THEN
  ANTS_TAC THENL
   [USE_THEN "f1" (fun f1 -> REWRITE_TAC[f1]) THEN
    USE_THEN "e1" (fun e1 -> REWRITE_TAC[GSYM e1]) THEN
    USE_THEN "s1" ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2)] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> f x = f' x)
    ==> measure_integral m (f:A->complex) = measure_integral m f'`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  EXPAND_TAC "tha" THEN REWRITE_TAC[FST; SND] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `fq:K->A->complex`; `g1:A->complex`; `t:K list`; `m:num`;
                 `group_mul G (group_inv G a) (z:A)`]
    PI_MEASURE_TENSOR_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN(fun ig ->
    MP_TAC(SPEC `(fq:K->A->complex) h a`
            (MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL ig))) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];;

(* ------------------------------------------------------------------------- *)
(* The fibre integral of a pure tensor is the iterated                       *)
(* convolution. For continuous fq q with compact support (q in the list ql,  *)
(* of length m + 1), a continuous g1 and z in G:                             *)
(*   integral over pi_measure m m0 of                                        *)
(*     (product over j <= m of fq (EL j ql) (c j)) *                         *)
(*     g1 ((c 0 * .. * c m)^-1 * z)                                          *)
(*   = (fq (EL 0 ql) * (fq (EL 1 ql) * .. * (fq (EL m ql) * g1))) z          *)
(* with (f1 * f2) x = integral of f1 y * f2 (y^-1 * x) dy on G and 0 off G.  *)
(* Induction over the list: the first coordinate is split off by             *)
(* PI_MEASURE_CONS and PROD_FUBINI_VECTOR of FLT/measureproduct.ml.          *)
(* ------------------------------------------------------------------------- *)

let PI_MEASURE_TENSOR_FIBRE_INTEGRAL = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space) (fq:K->A->complex)
    (g1:A->complex).
     haar_measure G top m0 /\ second_countable top /\
     continuous_map (top,euclidean) g1
     ==> !ql. ~(ql = []) /\
              (!q. MEM q ql
                   ==> continuous_map (top,euclidean) (fq q) /\
                       ?s. compact_in top s /\
                           !x. x IN topspace top /\ ~(x IN s)
                               ==> fq q x = Cx(&0))
              ==> !z. z IN group_carrier G
                      ==> measure_integral (pi_measure (LENGTH ql - 1) m0)
                           (\c. cproduct (0..LENGTH ql - 1)
                                  (\j. fq (EL j ql) (c j)) *
                                g1 (group_mul G
                                     (group_inv G
                                       (ITLIST (group_mul G)
                                          (list_of_seq c (LENGTH ql))
                                          (group_id G))) z)) =
                          ITLIST
                           (\q acc x.
                              if x IN group_carrier G
                              then measure_integral m0
                                    (\y. fq q y *
                                         acc (group_mul G (group_inv G y) x))
                              else Cx(&0)) ql g1 z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier (m0:A measure_space) = group_carrier G /\
    sigma_finite_measure m0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `haar_measure (G:A group) top m0` THEN
      SIMP_TAC[haar_measure; left_invariant_measure];
      ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE]];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  DISCH_TAC THEN ASM_CASES_TAC `t:K list = []` THENL
   [ASM_REWRITE_TAC[LENGTH; ITLIST; SUC_SUB1] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1 pi_measure] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
     [`\a:A. \j:num. if j = 0 then a else ARB`;
      `cartesian_product (0..0)
         (\j:num. measure_carrier (m0:A measure_space))`;
      `m0:A measure_space`; rand(lhs w)] MEASURE_INTEGRAL_PUSHFORWARD)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                  LE_0; LE] THEN
      SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m (f:A->complex) = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[o_THM] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; EL; HD; list_of_seq; APPEND;
                ITLIST] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `?m. LENGTH (t:K list) = m + 1` (X_CHOOSE_TAC `m:num`) THENL
   [EXISTS_TAC `LENGTH (t:K list) - 1` THEN
    UNDISCH_TAC `~(t:K list = [])` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:K` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "q")) THEN
    ASM_REWRITE_TAC[MEM] THEN SIMP_TAC[];
    ASM_REWRITE_TAC[ADD_SUB] THEN DISCH_TAC] THEN
  ASM_REWRITE_TAC[LENGTH; SUC_SUB1; ITLIST] THEN
  REWRITE_TAC[GSYM ADD1] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tha = \p:A#(num->A).
            (fq:K->A->complex) h (FST p) *
            (cproduct (0..m) (\j. fq (EL j t) (SND p j)) *
             (g1:A->complex)
               (group_mul G
                 (group_inv G
                   (ITLIST (group_mul G) (list_of_seq (SND p) (m + 1))
                           (group_id G)))
                 (group_mul G (group_inv G (FST p)) (z:A))))` THEN
  LST_TENSOR_FIBRE_TAC);;

(* ========================================================================= *)
(* Part 3. The split prime: the completions above v in the coordinates iso.  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The completion map of an extension of number fields reflects integrality  *)
(* (LST_ACFH_INTEGRAL), and so does an isomorphism of the completion above   *)
(* onto the completion below that is left inverse to it (LST_E_INTEGRAL).    *)
(* Text of the local lemmas FLS_OV_VAL, FLS_ACFH_INTEGRAL, FLS_E_INTEGRAL of *)
(* FLT/splitmatching.ml.                                                     *)
(* ------------------------------------------------------------------------- *)

let LST_OV_VAL = prove
 (`!r (P:A->bool) y.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        y IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> (y IN IMAGE (ring_fractionate (adic_completion_ring r P)
                          {a | ring_regular (adic_completion_ring r P) a})
                        (ring_carrier(adic_completion_ring r P)) <=>
             y = ring_0(fraction_ring(adic_completion_ring r P)) \/
             &0 <= dedekind_valuation
                    (adic_completion_ring r P,
                     fraction_ring(adic_completion_ring r P))
                    (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a})
                    (ideal_generated (adic_completion_ring r P)
                      (IMAGE (adic_completion_ring_map r P) P))
                    y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
      {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
      (IMAGE (adic_completion_ring_map r P) (P:A->bool))`]
   DVR_DEDEKIND_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let LST_ACFH_INTEGRAL = prove
 (`!k:A ring l:B ring h p Q t.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\
        Q IN prime_fibre (k,l) h p /\
        t IN ring_carrier(fraction_ring(adic_completion_ring
                            (ring_of_integers k) p))
        ==> (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
              h p Q t IN
             IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers l) Q)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) Q) a})
                   (ring_carrier(adic_completion_ring (ring_of_integers l) Q))
             <=>
             t IN
             IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) p)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) p) a})
                   (ring_carrier(adic_completion_ring (ring_of_integers k)
                     p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers l) (Q:B->bool) /\
                IMAGE (h:A->B) p SUBSET Q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[prime_fibre; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `f = adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) (h:A->B) p Q` THEN
  SUBGOAL_THEN
   `(f:((num->A->bool)#(num->A->bool)->bool)->
       (num->B->bool)#(num->B->bool)->bool) t IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l) Q))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`;
                 `(f:((num->A->bool)#(num->A->bool)->bool)->
                     (num->B->bool)#(num->B->bool)->bool) t`]
    LST_OV_VAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`;
                 `t:(num->A->bool)#(num->A->bool)->bool`]
    LST_OV_VAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC
   `t = ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
                                                   (p:A->bool)))`
  THENL
   [ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0
     THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((f:((num->A->bool)#(num->A->bool)->bool)->
        (num->B->bool)#(num->B->bool)->bool) t =
      ring_0(fraction_ring(adic_completion_ring (ring_of_integers l) Q)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(t = ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
                                                     (p:A->bool))))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ASSUME
     `ring_monomorphism
       (fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool)),
        fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool)))
       (f:((num->A->bool)#(num->A->bool)->bool)->
          (num->B->bool)#(num->B->bool)->bool)`) THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`;
                 `t:(num->A->bool)#(num->A->bool)->bool`]
    PRIME_FIBRE_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
  ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `Q:B->bool`]
    DEDEKIND_RAMIFICATION_INDEX_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!n x. ~(n = 0) ==> (&0 <= &n * x <=> &0 <= x:int)`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&0:int`; `x:int`; `&n:int`] INT_LE_LMUL_EQ) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_OF_NUM_LT; LT_NZ]);;

let LST_E_INTEGRAL = prove
 (`!k:A ring l:B ring h v P
    (f:((num->B->bool)#(num->B->bool)->bool)->
       (num->A->bool)#(num->A->bool)->bool) x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        P IN prime_fibre (k,l) h v /\
        ring_isomorphism
         (fraction_ring(adic_completion_ring (ring_of_integers l) P),
          fraction_ring(adic_completion_ring (ring_of_integers k) v)) f /\
        (!a. a IN ring_carrier
                   (fraction_ring(adic_completion_ring (ring_of_integers k)
                     v))
             ==> f (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h v P a) = a) /\
        x IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers l) P))
        ==> (f x IN
             IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) v)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) v) a})
                   (ring_carrier(adic_completion_ring (ring_of_integers k) v))
             <=>
             x IN
             IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers l) P)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) P) a})
                   (ring_carrier(adic_completion_ring (ring_of_integers l)
                     P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(v = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers l) (P:B->bool) /\
                IMAGE (h:A->B) v SUBSET P` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[prime_fibre; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:((num->B->bool)#(num->B->bool)->bool)->
       (num->A->bool)#(num->A->bool)->bool) x IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k) v))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) v P
      ((f:((num->B->bool)#(num->B->bool)->bool)->
          (num->A->bool)#(num->A->bool)->bool) x) = x`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM (ASSUME
     `ring_isomorphism
       (fraction_ring(adic_completion_ring (ring_of_integers l) (P:B->bool)),
        fraction_ring(adic_completion_ring (ring_of_integers k) (v:A->bool)))
       (f:((num->B->bool)#(num->B->bool)->bool)->
          (num->A->bool)#(num->A->bool)->bool)`)) THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`;
                 `(f:((num->B->bool)#(num->B->bool)->bool)->
                     (num->A->bool)#(num->A->bool)->bool) x`]
    LST_ACFH_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* LS_SPLIT_ISO: a prime with more than one prime above it splits            *)
(* completely (PRIME_FIBRE_SPLIT_COMPLETELY of FLT/splitfibre.ml with the    *)
(* definition of cbd_cyclic_extension).                                      *)
(* ------------------------------------------------------------------------- *)

let LS_SPLIT_ISO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w})
     ==> prime_fibre (k,l) h v HAS_SIZE extension_degree (k,l) h /\
         (!Q. Q IN prime_fibre (k,l) h v
              ==> ramification_index
                    (ring_of_integers k,ring_of_integers l) h Q = 1) /\
         ?ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
             ->(num->A->bool)#(num->A->bool)->bool.
            !P. P IN prime_fibre (k,l) h v
                ==> ring_isomorphism
                      (fraction_ring
                         (adic_completion_ring (ring_of_integers l) P),
                       fraction_ring
                         (adic_completion_ring (ring_of_integers k) v))
                      (ee P) /\
                    (!a. a IN ring_carrier
                               (fraction_ring
                                 (adic_completion_ring (ring_of_integers k)
                                    v))
                         ==> ee P (adic_completion_field_hom
                                    (ring_of_integers k,ring_of_integers l)
                                    h v P a) = a)`,
  REWRITE_TAC[cbd_cyclic_extension] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC PRIME_FIBRE_SPLIT_COMPLETELY THEN
  EXISTS_TAC `sg:B->B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two continuous ring homomorphisms that are inverse to each other give,    *)
(* entrywise, mutually inverse isomorphisms of the general linear groups     *)
(* that are homeomorphisms.                                                  *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_INVERSE_RING_MAPS = prove
 (`!(r:A ring) (s:B ring) (top1:A topology) (tp2:B topology)
    (f:A->B) (f':B->A).
     topspace top1 = ring_carrier r /\ topspace tp2 = ring_carrier s /\
     ring_homomorphism(r,s) f /\ ring_homomorphism(s,r) f' /\
     continuous_map (top1,tp2) f /\ continuous_map (tp2,top1) f' /\
     (!x. x IN ring_carrier r ==> f'(f x) = x) /\
     (!y. y IN ring_carrier s ==> f(f' y) = y)
     ==> group_isomorphisms
          (general_linear_group r:(A^N^N)group,general_linear_group s)
          (ring_matrix_map f,ring_matrix_map f') /\
         homeomorphic_maps
          (general_linear_topology r top1:(A^N^N)topology,
           general_linear_topology s tp2)
          (ring_matrix_map f,ring_matrix_map f')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!m:A^N^N. ring_matrix r m
               ==> ring_matrix_map f' (ring_matrix_map (f:A->B) m) = m) /\
    (!m:B^N^N. ring_matrix s m
               ==> ring_matrix_map f (ring_matrix_map (f':B->A) m) = m)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix] THEN
    SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_isomorphisms; homeomorphic_maps] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
               CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A prime q above v with an isomorphism e of the completion at q onto the   *)
(* completion at v that is left inverse to the completion map ph of h: then  *)
(* ph is the inverse of e, and both are continuous (ph is a closed           *)
(* embedding: ADIC_COMPLETION_FIELD_HOM_CLOSED_EMBEDDING of                  *)
(* FLT/first_inequality.ml, and it is onto).                                 *)
(* ------------------------------------------------------------------------- *)

let LST_ISO_RING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (q:B->bool)
    (e:((num->B->bool)#(num->B->bool)->bool)
       ->((num->A->bool)#(num->A->bool)->bool)).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     q IN prime_fibre (k,l) h v /\
     ring_isomorphism
       (fraction_ring(adic_completion_ring (ring_of_integers l) q),
        fraction_ring(adic_completion_ring (ring_of_integers k) v)) e /\
     (!a. a IN ring_carrier
               (fraction_ring(adic_completion_ring (ring_of_integers k) v))
          ==> e (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h v q a) = a)
     ==> ring_homomorphism
           (fraction_ring(adic_completion_ring (ring_of_integers l) q),
            fraction_ring(adic_completion_ring (ring_of_integers k) v)) e /\
         ring_homomorphism
           (fraction_ring(adic_completion_ring (ring_of_integers k) v),
            fraction_ring(adic_completion_ring (ring_of_integers l) q))
           (adic_completion_field_hom
              (ring_of_integers k,ring_of_integers l) h v q) /\
         (!b. b IN ring_carrier
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers l) q))
              ==> adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers l) h v q (e b) =
                  b) /\
         topspace(adic_completion_field_topology (ring_of_integers k) v) =
         ring_carrier
           (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
         topspace(adic_completion_field_topology (ring_of_integers l) q) =
         ring_carrier
           (fraction_ring(adic_completion_ring (ring_of_integers l) q)) /\
         continuous_map
           (adic_completion_field_topology (ring_of_integers k) v,
            adic_completion_field_topology (ring_of_integers l) q)
           (adic_completion_field_hom
              (ring_of_integers k,ring_of_integers l) h v q) /\
         continuous_map
           (adic_completion_field_topology (ring_of_integers l) q,
            adic_completion_field_topology (ring_of_integers k) v) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers (l:B ring)) q /\
    IMAGE (h:A->B) v SUBSET q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    ADIC_COMPLETION_FIELD_HOM_CLOSED_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
             GEN_REWRITE_RULE I [topological_ring] o CONJUNCT1) THEN
  MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `q:B->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
             GEN_REWRITE_RULE I [topological_ring] o CONJUNCT1) THEN
  ABBREV_TAC
   `kv = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`
  THEN
  ABBREV_TAC
   `lq = fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q)`
  THEN
  ABBREV_TAC
   `ph = adic_completion_field_hom
           (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
           (h:A->B) v q` THEN
  ABBREV_TAC
   `tk = adic_completion_field_topology (ring_of_integers (k:A ring)) v`
  THEN
  ABBREV_TAC
   `tl = adic_completion_field_topology (ring_of_integers (l:B ring)) q`
  THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier kv
         ==> (ph:((num->A->bool)#(num->A->bool)->bool)
                 ->((num->B->bool)#(num->B->bool)->bool)) a IN
             ring_carrier lq) /\
    (!x. x IN ring_carrier lq
         ==> (e:((num->B->bool)#(num->B->bool)->bool)
                ->((num->A->bool)#(num->A->bool)->bool)) x IN
             ring_carrier kv)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier lq
        ==> (ph:((num->A->bool)#(num->A->bool)->bool)
                ->((num->B->bool)#(num->B->bool)->bool))
              ((e:((num->B->bool)#(num->B->bool)->bool)
                  ->((num->A->bool)#(num->A->bool)->bool)) b) = b`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_isomorphism (lq,kv)
        (e:((num->B->bool)#(num->B->bool)->bool)
           ->((num->A->bool)#(num->A->bool)->bool))` THEN
    REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `e':((num->A->bool)#(num->A->bool)->bool)
         ->((num->B->bool)#(num->B->bool)->bool)` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `b:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `(e':((num->A->bool)#(num->A->bool)->bool)
          ->((num->B->bool)#(num->B->bool)->bool))
      ((e:((num->B->bool)#(num->B->bool)->bool)
          ->((num->A->bool)#(num->A->bool)->bool))
       ((ph:((num->A->bool)#(num->A->bool)->bool)
            ->((num->B->bool)#(num->B->bool)->bool)) (e b)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `(e:((num->B->bool)#(num->B->bool)->bool)
           ->((num->A->bool)#(num->A->bool)->bool))
        ((ph:((num->A->bool)#(num->A->bool)->bool)
             ->((num->B->bool)#(num->B->bool)->bool)) (e b)) = e b`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`tk:((num->A->bool)#(num->A->bool)->bool)topology`;
    `tl:((num->B->bool)#(num->B->bool)->bool)topology`;
    `ph:((num->A->bool)#(num->A->bool)->bool)
        ->((num->B->bool)#(num->B->bool)->bool)`]
   SURJECTIVE_EMBEDDING_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (ph:((num->A->bool)#(num->A->bool)->bool)
              ->((num->B->bool)#(num->B->bool)->bool))
          (ring_carrier kv) = ring_carrier lq`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
    X_GEN_TAC `b:(num->B->bool)#(num->B->bool)->bool` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN
      EXISTS_TAC
       `(e:((num->B->bool)#(num->B->bool)->bool)
           ->((num->A->bool)#(num->A->bool)->bool)) b` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `g0:((num->B->bool)#(num->B->bool)->bool)
       ->((num->A->bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `g0:((num->B->bool)#(num->B->bool)->bool)
       ->((num->A->bool)#(num->A->bool)->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g0:((num->B->bool)#(num->B->bool)->bool)
        ->((num->A->bool)#(num->A->bool)->bool)) b IN ring_carrier kv`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `continuous_map (tl,tk)
        (g0:((num->B->bool)#(num->B->bool)->bool)
            ->((num->A->bool)#(num->A->bool)->bool))` THEN
    REWRITE_TAC[continuous_map] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `(e:((num->B->bool)#(num->B->bool)->bool)
       ->((num->A->bool)#(num->A->bool)->bool))
    ((ph:((num->A->bool)#(num->A->bool)->bool)
         ->((num->B->bool)#(num->B->bool)->bool))
     (g0 (b:(num->B->bool)#(num->B->bool)->bool)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
    AP_TERM_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The groups GL2 of the completions: for a prime q above v with an          *)
(* isomorphism e as in LS_SPLIT_ISO, ring_matrix_map e and the matrix map of *)
(* the completion map are mutually inverse isomorphisms of topological       *)
(* groups, and ring_matrix_map e reflects the integral points (LST_ISO_GL).  *)
(* The isomorphisms at q and at IMAGE sg q are related through the           *)
(* completion map of sg (LST_ISO_SIGMA, from SIGMA_TENSOR_COMPONENT and      *)
(* PRIME_FIBRE_SPLIT_SIGMA of FLT/splitfibre.ml).                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_IN_CARRIER = prove
 (`!(G:A group) (H:B group) (f:A->B) x.
     group_homomorphism(G,H) f /\ x IN group_carrier G
     ==> f x IN group_carrier H`,
  REWRITE_TAC[group_homomorphism] THEN SET_TAC[]);;

let LST_ISO_GL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (q:B->bool)
    (e:((num->B->bool)#(num->B->bool)->bool)
       ->((num->A->bool)#(num->A->bool)->bool)).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     q IN prime_fibre (k,l) h v /\
     ring_isomorphism
       (fraction_ring(adic_completion_ring (ring_of_integers l) q),
        fraction_ring(adic_completion_ring (ring_of_integers k) v)) e /\
     (!a. a IN ring_carrier
               (fraction_ring(adic_completion_ring (ring_of_integers k) v))
          ==> e (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h v q a) = a)
     ==> group_isomorphisms
          (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers l) q)),
           general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          ((ring_matrix_map e:
              ((num->B->bool)#(num->B->bool)->bool)^2^2
              ->((num->A->bool)#(num->A->bool)->bool)^2^2),
           ring_matrix_map
             (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers l) h v q)) /\
         homeomorphic_maps
          (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers l) q))
             (adic_completion_field_topology (ring_of_integers l) q),
           general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers k) v))
             (adic_completion_field_topology (ring_of_integers k) v))
          ((ring_matrix_map e:
              ((num->B->bool)#(num->B->bool)->bool)^2^2
              ->((num->A->bool)#(num->A->bool)->bool)^2^2),
           ring_matrix_map
             (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers l) h v q)) /\
         (!x:((num->B->bool)#(num->B->bool)->bool)^2^2.
            x IN group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers l) q)))
            ==> (ring_matrix_map e x IN local_integral_set k v <=>
                 x IN local_integral_set l q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`;
    `e:((num->B->bool)#(num->B->bool)->bool)
       ->((num->A->bool)#(num->A->bool)->bool)`] LST_ISO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
    `adic_completion_field_topology (ring_of_integers (l:B ring)) q`;
    `adic_completion_field_topology (ring_of_integers (k:A ring)) v`;
    `e:((num->B->bool)#(num->B->bool)->bool)
       ->((num->A->bool)#(num->A->bool)->bool)`;
    `adic_completion_field_hom
       (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
       (h:A->B) v q`]
   (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_INVERSE_RING_MAPS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:((num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  SUBGOAL_THEN
   `(ring_matrix_map e:
       ((num->B->bool)#(num->B->bool)->bool)^2^2
       ->((num->A->bool)#(num->A->bool)->bool)^2^2) x IN
    group_carrier
     (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)))
    /\
    group_inv
     (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)))
     (ring_matrix_map e x) =
    ring_matrix_map e
     (group_inv
       (general_linear_group
         (fraction_ring
           (adic_completion_ring (ring_of_integers (l:B ring)) q))) x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
      CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
           ==> (x:((num->B->bool)#(num->B->bool)->bool)^2^2)$i$j IN
               ring_carrier
                (fraction_ring
                  (adic_completion_ring (ring_of_integers (l:B ring)) q))) /\
    (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
           ==> (group_inv
                 (general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers (l:B ring)) q)))
                 (x:((num->B->bool)#(num->B->bool)->bool)^2^2))$i$j IN
               ring_carrier
                (fraction_ring
                  (adic_completion_ring (ring_of_integers (l:B ring)) q)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group
        (fraction_ring
          (adic_completion_ring (ring_of_integers (l:B ring)) q))
       :(((num->B->bool)#(num->B->bool)->bool)^2^2)group`;
      `x:((num->B->bool)#(num->B->bool)->bool)^2^2`] GROUP_INV) THEN
    UNDISCH_TAC
     `(x:((num->B->bool)#(num->B->bool)->bool)^2^2) IN
      group_carrier
       (general_linear_group
         (fraction_ring
           (adic_completion_ring (ring_of_integers (l:B ring)) q)))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                DIMINDEX_2] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier
              (fraction_ring
                (adic_completion_ring (ring_of_integers (l:B ring)) q))
        ==> ((e:((num->B->bool)#(num->B->bool)->bool)
                ->((num->A->bool)#(num->A->bool)->bool)) b IN
             IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers (k:A ring)) v)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) v) a})
                   (ring_carrier
                     (adic_completion_ring (ring_of_integers k) v)) <=>
             b IN
             IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers l) q)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) q) a})
                   (ring_carrier
                     (adic_completion_ring (ring_of_integers l) q)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LST_E_INTEGRAL THEN
    EXISTS_TAC `h:A->B` THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[local_integral_set; integral_units_set; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING
    (SPEC_ALL SUBRING_ADIC_COMPLETION_INTEGERS)] THEN
  REWRITE_TAC[integral_matrix_set; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  ASM_SIMP_TAC[]);;

let LST_ISO_SIGMA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
    (ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
        ->(num->A->bool)#(num->A->bool)->bool)
    (P:B->bool) a.
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     (!P. P IN prime_fibre (k,l) h v
          ==> ring_isomorphism
                (fraction_ring(adic_completion_ring (ring_of_integers l) P),
                 fraction_ring(adic_completion_ring (ring_of_integers k) v))
                (ee P) /\
              (!a. a IN ring_carrier
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))
                   ==> ee P (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h v P
                              a) = a)) /\
     P IN prime_fibre (k,l) h v /\
     a IN ring_carrier
           (fraction_ring(adic_completion_ring (ring_of_integers l) P))
     ==> IMAGE sg P IN prime_fibre (k,l) h v /\
         ee (IMAGE sg P)
            (adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) sg P (IMAGE sg P) a) =
         ee P a`,
  REWRITE_TAC[cbd_cyclic_extension] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `x = RESTRICTION (prime_fibre (k:A ring,l:B ring) h v)
         (\Q. if Q = P then a
              else ring_0 (fraction_ring
                     (adic_completion_ring (ring_of_integers l) Q)))` THEN
  SUBGOAL_THEN
   `x IN ring_carrier (completion_fibre (k:A ring,l:B ring) h v) /\
    x (P:B->bool) = (a:(num->B->bool)#(num->B->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
                  RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[RING_0];
      ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `P:B->bool`;
                 `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
    SIGMA_TENSOR_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
        ->(num->A->bool)#(num->A->bool)->bool`;
    `P:B->bool`; `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
    PRIME_FIBRE_SPLIT_SIGMA) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LS_SPLIT_ISO_GROUP: the isomorphisms ee P of LS_SPLIT_ISO give            *)
(* isomorphisms of topological groups of the groups GL2 of the completions,  *)
(* carry the integral points onto the integral points, and are related at P  *)
(* and at IMAGE sg P through the completion map of sg.                       *)
(* ------------------------------------------------------------------------- *)

let LS_SPLIT_ISO_GROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
   (ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
       ->(num->A->bool)#(num->A->bool)->bool).
   cbd_cyclic_extension (k,l) h sg /\
   prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
   ~(?w. prime_fibre (k,l) h v = {w}) /\
   (!P. P IN prime_fibre (k,l) h v
        ==> ring_isomorphism
              (fraction_ring(adic_completion_ring (ring_of_integers l) P),
               fraction_ring(adic_completion_ring (ring_of_integers k) v))
              (ee P) /\
            (!a. a IN ring_carrier
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v))
                 ==> ee P (adic_completion_field_hom
                            (ring_of_integers k,ring_of_integers l) h v P
                            a) = a))
   ==> !P. P IN prime_fibre (k,l) h v
           ==> group_isomorphism
                 (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers l) P)),
                  general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))
                 (ring_matrix_map (ee P):
                    ((num->B->bool)#(num->B->bool)->bool)^2^2
                    ->((num->A->bool)#(num->A->bool)->bool)^2^2) /\
               homeomorphic_map
                 (general_linear_topology
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers l) P))
                    (adic_completion_field_topology (ring_of_integers l) P),
                  general_linear_topology
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) v))
                    (adic_completion_field_topology (ring_of_integers k) v))
                 (ring_matrix_map (ee P):
                    ((num->B->bool)#(num->B->bool)->bool)^2^2
                    ->((num->A->bool)#(num->A->bool)->bool)^2^2) /\
               IMAGE (ring_matrix_map (ee P):
                        ((num->B->bool)#(num->B->bool)->bool)^2^2
                        ->((num->A->bool)#(num->A->bool)->bool)^2^2)
                     (local_integral_set l P) = local_integral_set k v /\
               IMAGE sg P IN prime_fibre (k,l) h v /\
               (!x:((num->B->bool)#(num->B->bool)->bool)^2^2.
                    x IN group_carrier
                           (general_linear_group
                              (fraction_ring
                                 (adic_completion_ring
                                    (ring_of_integers l) P)))
                    ==> ring_matrix_map (ee (IMAGE sg P))
                          (ring_matrix_map
                             (adic_completion_field_hom
                                (ring_of_integers l,ring_of_integers l) sg P
                                (IMAGE sg P)) x) =
                        (ring_matrix_map (ee P) x:
                           ((num->A->bool)#(num->A->bool)->bool)^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
  THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
    is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "P")) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`;
    `(ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->(num->A->bool)#(num->A->bool)->bool) P`] LST_ISO_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  SUBGOAL_THEN
   `(!z. z IN local_integral_set (k:A ring) v
         ==> z IN group_carrier
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v)))) /\
    (!x. x IN local_integral_set (l:B ring) P
         ==> x IN group_carrier
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers l) P))))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[local_integral_set; integral_units_set; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_isomorphism] THEN
    EXISTS_TAC
     `ring_matrix_map
       (adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
         (h:A->B) v P):
      ((num->A->bool)#(num->A->bool)->bool)^2^2
      ->((num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    EXISTS_TAC
     `ring_matrix_map
       (adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
         (h:A->B) v P):
      ((num->A->bool)#(num->A->bool)->bool)^2^2
      ->((num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    X_GEN_TAC `z:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN
       `x:((num->B->bool)#(num->B->bool)->bool)^2^2` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN
      EXISTS_TAC
       `ring_matrix_map
         (adic_completion_field_hom
           (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
           (h:A->B) v P)
         (z:((num->A->bool)#(num->A->bool)->bool)^2^2):
        ((num->B->bool)#(num->B->bool)->bool)^2^2` THEN
      SUBGOAL_THEN
       `ring_matrix_map
         (adic_completion_field_hom
           (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
           (h:A->B) v P)
         (z:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
        group_carrier
         (general_linear_group
           (fraction_ring
             (adic_completion_ring (ring_of_integers (l:B ring)) P)))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[GROUP_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `ring_matrix_map
         (adic_completion_field_hom
           (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
           (h:A->B) v P)
         (z:((num->A->bool)#(num->A->bool)->bool)^2^2):
        ((num->B->bool)#(num->B->bool)->bool)^2^2` o
       check (fun th -> is_forall(concl th) &&
         is_eq(snd(dest_imp(snd(dest_forall(concl th))))) &&
         type_of(lhs(snd(dest_imp(snd(dest_forall(concl th)))))) =
         bool_ty)) THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC GALOIS_PRIME_FIBRE_IMAGE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:((num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                DIMINDEX_2] THEN
    STRIP_TAC THEN
    SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
      `ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
          ->(num->A->bool)#(num->A->bool)->bool`;
      `P:B->bool`;
      `(x:((num->B->bool)#(num->B->bool)->bool)^2^2)$i$j`]
      LST_ISO_SIGMA) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fibre ring above v in coordinates: for an enumeration Q of the primes *)
(* above v by 0..m and isomorphisms e as in LS_SPLIT_ISO, the map            *)
(*  g |-> RESTRICTION (0..m) (\j. ring_matrix_map (\x. e (Q j) (x (Q j))) g) *)
(* is an isomorphism of GL2 of the fibre ring onto the power of GL2 of the   *)
(* completion at v, and a homeomorphism (LST_TH_GL). Text of the local       *)
(* lemmas FLS_THETA_RING_HOM, FLS_GL_TUPLE_ISO, FLS_GL_TUPLE_HOMEO,          *)
(* FLS_RING_HOMEO_MAPS, FLS_TH_RING_ISO, FLS_TH_HOMEO, FLS_TOPSPACES and     *)
(* FLS_TH_GL of FLT/splitmatching.ml; LST_E_HOMEO replaces its FLS_E_HOMEO   *)
(* (here from LST_ISO_RING).                                                 *)
(* ------------------------------------------------------------------------- *)

let LST_THETA_RING_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
       ->(num->A->bool)#(num->A->bool)->bool)
    (P:B->bool).
      (!P. P IN prime_fibre (k,l) h v
           ==> ring_isomorphism
                 (fraction_ring(adic_completion_ring (ring_of_integers l) P),
                  fraction_ring(adic_completion_ring (ring_of_integers k) v))
                 (e P) /\
               (!a. a IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))
                    ==> e P (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h v P
                              a) = a)) /\
      P IN prime_fibre (k,l) h v
      ==> ring_homomorphism
            (completion_fibre (k,l) h v,
             fraction_ring(adic_completion_ring (ring_of_integers k) v))
            (\x. e P (x P)) /\
          (!a. a IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))
               ==> e P (completion_fibre_hom (k,l) h v a P) = a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x. (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
             ->(num->A->bool)#(num->A->bool)->bool) P (x P)) =
      e P o (\x. x P)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`
       THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    REWRITE_TAC[completion_fibre] THEN
    MP_TAC(ISPECL
     [`\P. fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
       P)`;
      `{P | prime_ideal (ring_of_integers (l:B ring)) P /\
            IMAGE (h:A->B) v SUBSET P}`; `P:B->bool`]
     RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(P:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
      REWRITE_TAC[prime_fibre];
      REWRITE_TAC[]];
    UNDISCH_TAC `(P:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
    REWRITE_TAC[prime_fibre] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[completion_fibre_hom; RESTRICTION]]);;

let LST_GL_TUPLE_ISO = prove
 (`!(r:A ring) (s:K->B ring) k0 (th:A->K->B).
     ring_isomorphism(r,product_ring k0 s) th
     ==> group_isomorphism
          (general_linear_group r:(A^N^N)group,
           product_group k0 (\j. general_linear_group (s j):(B^N^N)group))
          (\m. RESTRICTION k0 (\j. ring_matrix_map (\z. th z j) m))`,
  let hom_in = prove
   (`!r r' (f:C->D) x.
       ring_homomorphism(r,r') f /\ x IN ring_carrier r
       ==> f x IN ring_carrier r'`,
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:(K->B)->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j. j IN k0
        ==> ring_homomorphism(r,(s:K->B ring) j) (\z. (th:A->K->B) z j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\z. (th:A->K->B) z j) = (\x. x j) o th` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `product_ring k0 (s:K->B ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group r:(A^N^N)group,
      product_group k0 (\j. general_linear_group ((s:K->B ring) j)))
     (\m. RESTRICTION k0
            (\j. ring_matrix_map (\z. (th:A->K->B) z j) m))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!j. j IN k0
          ==> group_homomorphism
               (general_linear_group r:(A^N^N)group,
                general_linear_group ((s:K->B ring) j))
               (ring_matrix_map (\z. (th:A->K->B) z j))`
    MP_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; PRODUCT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
                RESTRICTION_EXTENSION] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    SIMP_TAC[EXTENSIONAL; IN_ELIM_THM; RESTRICTION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]);
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `M:K->B^N^N` THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                                EXTENSIONAL]) THEN
    SUBGOAL_THEN
     `!a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
            ==> RESTRICTION k0 (\j. ((M:K->B^N^N) j)$a$b) IN
                ring_carrier(product_ring k0 (s:K->B ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[RESTRICTION; EXTENSIONAL; IN_ELIM_THM] THEN
          ASM_SMT_TAC[ring_matrix];
      ALL_TAC] THEN
    ABBREV_TAC
     `P:(K->B)^N^N = lambda a b. RESTRICTION k0 (\j. ((M:K->B^N^N) j)$a$b)`
       THEN
    SUBGOAL_THEN `ring_matrix (product_ring k0 (s:K->B ring)) (P:(K->B)^N^N)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix] THEN EXPAND_TAC "P" THEN
      ASM_SIMP_TAC[LAMBDA_BETA];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:(K->B)^N^N) IN
      group_carrier(general_linear_group(product_ring k0 (s:K->B ring)))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      REWRITE_TAC[RING_UNIT_PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`product_ring k0 (s:K->B ring)`; `P:(K->B)^N^N`]
          RING_MATRIX_DET) THEN
        SIMP_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT];
        ALL_TAC] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`product_ring k0 (s:K->B ring)`; `(s:K->B ring) i`;
                     `\x:K->B. x i`; `P:(K->B)^N^N`] RING_MATRIX_DET_MAP) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `ring_matrix_map (\x:K->B. x i) (P:(K->B)^N^N) = (M:K->B^N^N) i`
      SUBST1_TAC THENL
       [EXPAND_TAC "P" THEN
        SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
        ASM_REWRITE_TAC[RESTRICTION];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `ring_matrix_map (g0:(K->B)->A) (P:(K->B)^N^N)` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:K` THEN
      REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
       [ALL_TAC; ASM_SMT_TAC[]] THEN
      EXPAND_TAC "P" THEN
      SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      MP_TAC(ISPECL [`product_ring k0 (s:K->B ring)`; `r:A ring`;
                     `g0:(K->B)->A`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)
                         THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
  MAP_EVERY X_GEN_TAC [`x:A^N^N`; `y:A^N^N`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "eq"))) THEN
  REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(th:A->K->B) ((x:A^N^N)$a$b) = th((y:A^N^N)$a$b)` ASSUME_TAC
      THENL
   [ALL_TAC; ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN
   `(th:A->K->B) ((x:A^N^N)$a$b) IN ring_carrier(product_ring k0 s) /\
    th((y:A^N^N)$a$b) IN ring_carrier(product_ring k0 s)`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC hom_in THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:K` THEN
  ASM_CASES_TAC `(j:K) IN k0` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  USE_THEN "eq" (MP_TAC o C AP_THM `j:K`) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\m:B^N^N. m$a$b`) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

let LST_GL_TUPLE_HOMEO =
  let SPM_GL_ENTRY_CONTINUOUS = prove
 (`!(r:A ring) (top:A topology) a b.
     topspace top = ring_carrier r /\
     1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
     ==> continuous_map (general_linear_topology r top:(A^N^N)topology,top)
           (\m. m$a$b) /\
         continuous_map (general_linear_topology r top:(A^N^N)topology,top)
           (\m. (ring_matrix_inv r m)$a$b)`,
  (* FLT/gltopology.ml *)
  ACCEPT_TAC CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY) in
  let SPM_GL_TUPLE_PACK = prove
 (`!(s:K->B ring) k0 (M:K->B^N^N).
     M IN cartesian_product k0 (\j. group_carrier(general_linear_group (s j)))
     ==> ((lambda a b. RESTRICTION k0 (\j. M j$a$b)):(K->B)^N^N) IN
         group_carrier(general_linear_group(product_ring k0 s)) /\
         (!j. j IN k0
              ==> ring_matrix_map (\x:K->B. x j)
                    ((lambda a b. RESTRICTION k0 (\j. M j$a$b)):(K->B)^N^N) =
                  M j) /\
         (!j. j IN k0
              ==> ring_matrix_map (\x:K->B. x j)
                    (ring_matrix_inv (product_ring k0 s)
                      ((lambda a b. RESTRICTION k0 (\j. M j$a$b))
                       :(K->B)^N^N)) =
                  ring_matrix_inv (s j) (M j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                              EXTENSIONAL]) THEN
  ABBREV_TAC
   `P:(K->B)^N^N = lambda a b. RESTRICTION k0 (\j. ((M:K->B^N^N) j)$a$b)` THEN
  SUBGOAL_THEN `ring_matrix (product_ring k0 (s:K->B ring)) (P:(K->B)^N^N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix] THEN EXPAND_TAC "P" THEN SIMP_TAC[LAMBDA_BETA]
     THEN
    REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[RESTRICTION; EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ring_matrix];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k0
        ==> ring_matrix_map (\x:K->B. x i) (P:(K->B)^N^N) = (M:K->B^N^N) i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "P" THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:(K->B)^N^N) IN
    group_carrier(general_linear_group(product_ring k0 (s:K->B ring)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    REWRITE_TAC[RING_UNIT_PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`product_ring k0 (s:K->B ring)`; `P:(K->B)^N^N`]
        RING_MATRIX_DET) THEN
      SIMP_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`product_ring k0 (s:K->B ring)`; `(s:K->B ring) i`;
                   `\x:K->B. x i`; `P:(K->B)^N^N`] RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`product_ring k0 (s:K->B ring)`; `(s:K->B ring) j`;
                 `\x:K->B. x j`; `P:(K->B)^N^N`] RING_MATRIX_MAP_INV) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION]) in
  let SPM_GL_TUPLE_CONTINUOUS = prove
 (`!(r:A ring) (top:A topology) (s:K->B ring) (tops:K->B topology) k0
    (th:A->K->B).
     ring_homomorphism(r,product_ring k0 s) th /\
     continuous_map(top,product_topology k0 tops) th /\
     topspace top = ring_carrier r /\
     (!j. j IN k0 ==> topspace(tops j) = ring_carrier(s j))
     ==> continuous_map
          (general_linear_topology r top:(A^N^N)topology,
           product_topology k0
             (\j. general_linear_topology (s j) (tops j):(B^N^N)topology))
          (\m. RESTRICTION k0 (\j. ring_matrix_map (\z. th z j) m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j IN k0
        ==> ring_homomorphism(r,(s:K->B ring) j) (\z. (th:A->K->B) z j) /\
            continuous_map(top,(tops:K->B topology) j) (\z. th z j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\z. (th:A->K->B) z j) = (\x. x j) o th` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `product_ring k0 (s:K->B ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology k0 (tops:K->B topology)` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION]];
    ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A^N^N` THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]
     THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(s:K->B ring) j`; `\z. (th:A->K->B) z j`]
      GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `top:A topology`; `a:num`; `b:num`]
    SPM_GL_ENTRY_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
    SUBGOAL_THEN
     `(\x:A^N^N. (th:A->K->B) (x$a$b) j) = (\z. th z j) o (\x. x$a$b)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `(\z. (th:A->K->B) z j) o (\x:A^N^N. (ring_matrix_inv r x)$a$b)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM] THEN
      X_GEN_TAC `x:A^N^N` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `(s:K->B ring) j`; `\z. (th:A->K->B) z j`;
                     `x:A^N^N`] RING_MATRIX_MAP_INV) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_SIMP_TAC[]]]) in
  let SPM_GL_UNPACK_CONTINUOUS = prove
 (`!(r:A ring) (top:A topology) (s:K->B ring) (tops:K->B topology) k0
    (g0:(K->B)->A).
     ring_homomorphism(product_ring k0 s,r) g0 /\
     continuous_map(product_topology k0 tops,top) g0 /\
     topspace top = ring_carrier r /\
     (!j. j IN k0 ==> topspace(tops j) = ring_carrier(s j))
     ==> continuous_map
          (product_topology k0
             (\j. general_linear_topology (s j) (tops j):(B^N^N)topology),
           general_linear_topology r top:(A^N^N)topology)
          (\M. ring_matrix_map g0
                 ((lambda a b. RESTRICTION k0 (\j. M j$a$b)):(K->B)^N^N))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY] THEN
  REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
              o_DEF] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `M:K->B^N^N` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP SPM_GL_TUPLE_PACK) THEN
    MP_TAC(ISPECL [`product_ring k0 (s:K->B ring)`; `r:A ring`;
                   `g0:(K->B)->A`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)
                     THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map
     (product_topology k0
       (\j. general_linear_topology ((s:K->B ring) j)
              ((tops:K->B topology) j):(B^N^N)topology),
      product_topology k0 tops)
     (\M:K->B^N^N. RESTRICTION k0 (\j. M j$a$b)) /\
    continuous_map
     (product_topology k0
       (\j. general_linear_topology ((s:K->B ring) j)
              ((tops:K->B topology) j):(B^N^N)topology),
      product_topology k0 tops)
     (\M:K->B^N^N. RESTRICTION k0 (\j. (ring_matrix_inv (s j) (M j))$a$b))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`(s:K->B ring) j`; `(tops:K->B topology) j`;
                   `a:num`; `b:num`] SPM_GL_ENTRY_CONTINUOUS) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THENL
     [SUBGOAL_THEN
       `(\M:K->B^N^N. M j$a$b) = (\m:B^N^N. m$a$b) o (\M. M j)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC];
      SUBGOAL_THEN
       `(\M:K->B^N^N. (ring_matrix_inv ((s:K->B ring) j) (M j))$a$b) =
        (\m:B^N^N. (ring_matrix_inv (s j) m)$a$b) o (\M. M j)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology ((s:K->B ring) j)
                  ((tops:K->B topology) j):(B^N^N)topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `(g0:(K->B)->A) o (\M:K->B^N^N. RESTRICTION k0 (\j. M j$a$b))`
        THEN
    CONJ_TAC THENL
     [REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT;
         LAMBDA_BETA];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology k0 (tops:K->B topology)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `(g0:(K->B)->A) o
    (\M:K->B^N^N. RESTRICTION k0
                    (\j. (ring_matrix_inv ((s:K->B ring) j) (M j))$a$b))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology k0 (tops:K->B topology)` THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[o_THM; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  X_GEN_TAC `M:K->B^N^N` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SPM_GL_TUPLE_PACK) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "inv"))) THEN
  MP_TAC(ISPECL [`product_ring k0 (s:K->B ring)`; `r:A ring`; `g0:(K->B)->A`;
                 `(lambda a b. RESTRICTION k0 (\j. (M:K->B^N^N) j$a$b))
                  :(K->B)^N^N`] RING_MATRIX_MAP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
  REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
   [REMOVE_THEN "inv" (MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\m:B^N^N. m$a$b`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
    MP_TAC(ISPECL [`product_ring k0 (s:K->B ring)`;
                   `(lambda a b. RESTRICTION k0 (\j. (M:K->B^N^N) j$a$b))
                    :(K->B)^N^N`] RING_MATRIX_INV) THEN
    REWRITE_TAC[ring_matrix; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]) in
  let SPM_GL_TUPLE_HOMEO = prove
 (`!(r:A ring) (top:A topology) (s:K->B ring) (tops:K->B topology) k0
    (th:A->K->B) g0.
     ring_isomorphisms(r,product_ring k0 s) (th,g0) /\
     homeomorphic_maps(top,product_topology k0 tops) (th,g0) /\
     topspace top = ring_carrier r /\
     (!j. j IN k0 ==> topspace(tops j) = ring_carrier(s j))
     ==> homeomorphic_maps
          (general_linear_topology r top:(A^N^N)topology,
           product_topology k0
             (\j. general_linear_topology (s j) (tops j):(B^N^N)topology))
          ((\m. RESTRICTION k0 (\j. ring_matrix_map (\z. th z j) m)),
           (\M. ring_matrix_map g0
                  ((lambda a b. RESTRICTION k0 (\j. M j$a$b)):(K->B)^N^N)))`,
  let hom_in = prove
   (`!r r' (f:C->D) x.
       ring_homomorphism(r,r') f /\ x IN ring_carrier r
       ==> f x IN ring_carrier r'`,
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphisms; homeomorphic_maps] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SPM_GL_TUPLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SPM_GL_UNPACK_CONTINUOUS THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM; ring_matrix] THEN
    X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN
    REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA] THEN
    TRANS_TAC EQ_TRANS `(g0:(K->B)->A) ((th:A->K->B) ((m:A^N^N)$a$b))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `i:K` THEN REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
    MP_TAC(ISPECL [`r:A ring`; `product_ring k0 (s:K->B ring)`;
                   `th:A->K->B`; `(m:A^N^N)$a$b`] hom_in) THEN
    ASM_SIMP_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
                 IN_ELIM_THM];
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    X_GEN_TAC `M:K->B^N^N` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:K` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC
       `(M:K->B^N^N) IN
        cartesian_product k0
          (\x. group_carrier(general_linear_group((s:K->B ring) x)))` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
      ASM_MESON_TAC[]] THEN
    REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA] THEN
    SUBGOAL_THEN
     `RESTRICTION k0 (\j. (M:K->B^N^N) j$a$b) IN
      ring_carrier(product_ring k0 (s:K->B ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
      SIMP_TAC[RESTRICTION; EXTENSIONAL; IN_ELIM_THM] THEN
      UNDISCH_TAC
       `(M:K->B^N^N) IN
        cartesian_product k0
          (\x. group_carrier(general_linear_group((s:K->B ring) x)))` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                  ring_matrix] THEN
      ASM_MESON_TAC[];
      ASM_SIMP_TAC[RESTRICTION]]]) in
  SPM_GL_TUPLE_HOMEO;;

let LST_RING_HOMEO_MAPS = prove
 (`!(r:A ring) (r':B ring) (top:A topology) (top':B topology) f g0.
     ring_isomorphisms(r,r') (f,g0) /\ homeomorphic_map(top,top') f /\
     topspace top = ring_carrier r /\ topspace top' = ring_carrier r'
     ==> homeomorphic_maps(top,top') (f,g0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_isomorphisms; HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps]
    THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g2:B->A` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `g2:B->A` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE; SUBSET; IN_IMAGE];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let LST_TH_RING_ISO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
       ->(num->A->bool)#(num->A->bool)->bool)
    (Q:num->B->bool) m.
      (!P. P IN prime_fibre (k,l) h v
           ==> ring_isomorphism
                 (fraction_ring(adic_completion_ring (ring_of_integers l) P),
                  fraction_ring(adic_completion_ring (ring_of_integers k) v))
                 (e P) /\
               (!a. a IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))
                    ==> e P (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h v P
                              a) = a)) /\
      (!j. j IN 0..m ==> Q j IN prime_fibre (k,l) h v) /\
      (!i j. i IN 0..m /\ j IN 0..m /\ Q i = Q j ==> i = j) /\
      (!P. P IN prime_fibre (k,l) h v ==> ?j. j IN 0..m /\ Q j = P)
      ==> ring_isomorphism
           (completion_fibre (k,l) h v,
            product_ring (0..m)
             (\j. fraction_ring(adic_completion_ring (ring_of_integers k) v)))
           (\x. RESTRICTION (0..m) (\j. e (Q j) (x (Q j))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?f. !P. P IN prime_fibre (k:A ring,l:B ring) h v
            ==> ring_isomorphisms
                 (fraction_ring(adic_completion_ring (ring_of_integers l) P),
                  fraction_ring(adic_completion_ring (ring_of_integers k) v))
                 ((e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                     ->(num->A->bool)#(num->A->bool)->bool) P,f P)`
  (X_CHOOSE_THEN
    `f:(B->bool)->((num->A->bool)#(num->A->bool)->bool)
       ->(num->B->bool)#(num->B->bool)->bool` (LABEL_TAC "fiso")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_EXISTS_IMP_THM] THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM; GSYM ring_isomorphism] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?q. !P. P IN prime_fibre (k:A ring,l:B ring) h v
            ==> q P IN 0..m /\ (Q:num->B->bool) (q P) = P`
  (X_CHOOSE_THEN `q:(B->bool)->num` (LABEL_TAC "q")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN 0..m
        ==> ring_homomorphism
             (completion_fibre (k:A ring,l:B ring) h v,
              fraction_ring(adic_completion_ring (ring_of_integers k) v))
             (\x. (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                     ->(num->A->bool)#(num->A->bool)->bool)
                  ((Q:num->B->bool) j) (x (Q j)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->(num->A->bool)#(num->A->bool)->bool`;
      `(Q:num->B->bool) j`] LST_THETA_RING_HOM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (completion_fibre (k:A ring,l:B ring) h v,
      product_ring (0..m)
       (\j. fraction_ring(adic_completion_ring (ring_of_integers k) v)))
     (\x. RESTRICTION (0..m)
           (\j. (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                   ->(num->A->bool)#(num->A->bool)->bool)
                ((Q:num->B->bool) j) (x (Q j))))`
  ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN
    REWRITE_TAC[ring_homomorphism; PRODUCT_RING; SUBSET; FORALL_IN_IMAGE;
                IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
                RESTRICTION_EXTENSION] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_ISOMORPHISM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [ring_homomorphism]);
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `y:num->(num->A->bool)#(num->A->bool)->bool` THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `RESTRICTION (prime_fibre (k:A ring,l:B ring) h v)
        (\P. (f:(B->bool)->((num->A->bool)#(num->A->bool)->bool)
                ->(num->B->bool)#(num->B->bool)->bool) P
             ((y:num->(num->A->bool)#(num->A->bool)->bool)
              ((q:(B->bool)->num) P)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(Q:num->B->bool) j IN prime_fibre (k:A ring,l:B ring) h v`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(q:(B->bool)->num) ((Q:num->B->bool) j) = j`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "fiso" (STRIP_ASSUME_TAC o REWRITE_RULE[ring_isomorphisms] o
        C MATCH_MP (ASSUME `(Q:num->B->bool) j IN prime_fibre (k:A ring,l:B
          ring) h v`)) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[completion_fibre; PRODUCT_RING] THEN
      REWRITE_TAC[GSYM prime_fibre; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "fiso" (STRIP_ASSUME_TAC o
        REWRITE_RULE[ring_isomorphisms; ring_homomorphism; SUBSET;
                     FORALL_IN_IMAGE] o
        C MATCH_MP (ASSUME `(P:B->bool) IN prime_fibre (k:A ring,l:B ring) h
          v`)) THEN
      ASM_SMT_TAC[]];
    REWRITE_TAC[completion_fibre; PRODUCT_RING] THEN
    REWRITE_TAC[GSYM prime_fibre] THEN
    MAP_EVERY X_GEN_TAC
     [`x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
      `x':(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `prime_fibre (k:A ring,l:B ring) h v` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[IN]; ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(q:(B->bool)->num) P IN 0..m /\ (Q:num->B->bool) (q P) = P`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(q:(B->bool)->num) P`) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fiso" (STRIP_ASSUME_TAC o REWRITE_RULE[ring_isomorphisms] o
      C MATCH_MP (ASSUME `(P:B->bool) IN prime_fibre (k:A ring,l:B ring) h
        v`)) THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `(f:(B->bool)->((num->A->bool)#(num->A->bool)->bool)
         ->(num->B->bool)#(num->B->bool)->bool) P`) THEN
    ASM_SIMP_TAC[]]);;

let LST_E_HOMEO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (P:B->bool)
    (f:((num->B->bool)#(num->B->bool)->bool)->
       (num->A->bool)#(num->A->bool)->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\
     P IN prime_fibre (k,l) h v /\
     ring_isomorphism
       (fraction_ring(adic_completion_ring (ring_of_integers l) P),
        fraction_ring(adic_completion_ring (ring_of_integers k) v)) f /\
     (!a. a IN ring_carrier
                (fraction_ring(adic_completion_ring (ring_of_integers k) v))
          ==> f (adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers l) h v P a) = a)
     ==> homeomorphic_maps
           (adic_completion_field_topology (ring_of_integers l) P,
            adic_completion_field_topology (ring_of_integers k) v)
           (f,adic_completion_field_hom
                (ring_of_integers k,ring_of_integers l) h v P)`,
  REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`;
    `f:((num->B->bool)#(num->B->bool)->bool)->
       (num->A->bool)#(num->A->bool)->bool`] LST_ISO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[homeomorphic_maps]);;

let LST_TH_HOMEO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
       ->(num->A->bool)#(num->A->bool)->bool)
    (Q:num->B->bool) m.
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      prime_ideal (ring_of_integers k) v /\
      ~(v = {ring_0(ring_of_integers k)}) /\
      (!P. P IN prime_fibre (k,l) h v
           ==> ring_isomorphism
                 (fraction_ring(adic_completion_ring (ring_of_integers l) P),
                  fraction_ring(adic_completion_ring (ring_of_integers k) v))
                 (e P) /\
               (!a. a IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))
                    ==> e P (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h v P
                              a) = a)) /\
      (!j. j IN 0..m ==> Q j IN prime_fibre (k,l) h v) /\
      (!i j. i IN 0..m /\ j IN 0..m /\ Q i = Q j ==> i = j) /\
      (!P. P IN prime_fibre (k,l) h v ==> ?j. j IN 0..m /\ Q j = P)
      ==> homeomorphic_map
           (product_topology (prime_fibre (k,l) h v)
             (\P. adic_completion_field_topology (ring_of_integers l) P),
            product_topology (0..m)
             (\j. adic_completion_field_topology (ring_of_integers k) v))
           (\x. RESTRICTION (0..m) (\j. e (Q j) (x (Q j))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN prime_fibre (k:A ring,l:B ring) h v
        ==> continuous_map
             (adic_completion_field_topology (ring_of_integers l) P,
              adic_completion_field_topology (ring_of_integers k) v)
             ((e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                 ->(num->A->bool)#(num->A->bool)->bool) P) /\
            continuous_map
             (adic_completion_field_topology (ring_of_integers k) v,
              adic_completion_field_topology (ring_of_integers l) P)
             (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers l) h v P) /\
            (!x. x IN topspace
                   (adic_completion_field_topology (ring_of_integers l) P)
                 ==> adic_completion_field_hom
                       (ring_of_integers k,ring_of_integers l) h v P
                       (e P x) = x) /\
            (!y. y IN topspace
                   (adic_completion_field_topology (ring_of_integers k) v)
                 ==> e P (adic_completion_field_hom
                           (ring_of_integers k,ring_of_integers l) h v P
                           y) = y)`
  (LABEL_TAC "hm") THENL
   [REWRITE_TAC[GSYM homeomorphic_maps] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LST_E_HOMEO THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?q. !P. P IN prime_fibre (k:A ring,l:B ring) h v
            ==> q P IN 0..m /\ (Q:num->B->bool) (q P) = P`
  (X_CHOOSE_THEN `q:(B->bool)->num` (LABEL_TAC "q")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  EXISTS_TAC
   `\y:num->(num->A->bool)#(num->A->bool)->bool.
      RESTRICTION (prime_fibre (k:A ring,l:B ring) h v)
       (\P. adic_completion_field_hom
              (ring_of_integers k,ring_of_integers l) h v P
              (y ((q:(B->bool)->num) P)))` THEN
  REWRITE_TAC[homeomorphic_maps; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
              IN_CARTESIAN_PRODUCT; CONTINUOUS_MAP_COMPONENTWISE; SUBSET;
              FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(Q:num->B->bool) j IN prime_fibre (k:A ring,l:B ring) h v`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `(\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
        (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
           ->(num->A->bool)#(num->A->bool)->bool) (Q j) (x (Q j))) =
      e (Q j) o (\x. x ((Q:num->B->bool) j))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `adic_completion_field_topology (ring_of_integers l)
        ((Q:num->B->bool) j)` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`\P:B->bool. adic_completion_field_topology (ring_of_integers l) P`;
      `prime_fibre (k:A ring,l:B ring) h v`; `(Q:num->B->bool) j`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "q" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(P:B->bool) IN prime_fibre (k:A ring,l:B ring) h v`)) THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `(\y:num->(num->A->bool)#(num->A->bool)->bool.
        adic_completion_field_hom
          (ring_of_integers k,ring_of_integers l) h v P
          (y ((q:(B->bool)->num) P))) =
      adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h v P o
      (\y. y (q P))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `adic_completion_field_topology (ring_of_integers (k:A ring)) v` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`\j:num. adic_completion_field_topology (ring_of_integers (k:A ring))
                 v`;
      `0..m`; `(q:(B->bool)->num) P`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
    STRIP_TAC THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "q" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(P:B->bool) IN prime_fibre (k:A ring,l:B ring) h v`)) THEN
        ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `y:num->(num->A->bool)#(num->A->bool)->bool` THEN
    STRIP_TAC THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(Q:num->B->bool) j IN prime_fibre (k:A ring,l:B ring) h v`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(q:(B->bool)->num) ((Q:num->B->bool) j) = j`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

let LST_TOPSPACES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      prime_ideal (ring_of_integers k) v /\
      ~(v = {ring_0(ring_of_integers k)})
      ==> topspace(adic_completion_field_topology (ring_of_integers k) v) =
          ring_carrier(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) v)) /\
          (!P. P IN prime_fibre (k,l) h v
               ==> topspace(adic_completion_field_topology
                              (ring_of_integers l) P) =
                   ring_carrier(fraction_ring(adic_completion_ring
                                                (ring_of_integers l) P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `v:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    SMT_TAC[topological_ring];
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime_ideal (ring_of_integers l) (P:B->bool) /\
                  IMAGE (h:A->B) v SUBSET P` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(P:B->bool) IN prime_fibre (k,l) (h:A->B) v` THEN
      REWRITE_TAC[prime_fibre; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `P:B->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    SMT_TAC[topological_ring]]);;

let LST_TH_GL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
       ->(num->A->bool)#(num->A->bool)->bool)
    (Q:num->B->bool) m.
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      prime_ideal (ring_of_integers k) v /\
      ~(v = {ring_0(ring_of_integers k)}) /\
      (!P. P IN prime_fibre (k,l) h v
           ==> ring_isomorphism
                 (fraction_ring(adic_completion_ring (ring_of_integers l) P),
                  fraction_ring(adic_completion_ring (ring_of_integers k) v))
                 (e P) /\
               (!a. a IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))
                    ==> e P (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h v P
                              a) = a)) /\
      (!j. j IN 0..m ==> Q j IN prime_fibre (k,l) h v) /\
      (!i j. i IN 0..m /\ j IN 0..m /\ Q i = Q j ==> i = j) /\
      (!P. P IN prime_fibre (k,l) h v ==> ?j. j IN 0..m /\ Q j = P)
      ==> group_isomorphism
           (general_linear_group (completion_fibre (k,l) h v),
            product_group (0..m)
             (\j. general_linear_group
                   (fraction_ring(adic_completion_ring
                                    (ring_of_integers k) v))))
           (\g0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
              RESTRICTION (0..m)
               (\j. ring_matrix_map (\x. e (Q j) (x (Q j))) g0)) /\
          homeomorphic_map
           (general_linear_topology (completion_fibre (k,l) h v)
              (product_topology (prime_fibre (k,l) h v)
                (\P. adic_completion_field_topology (ring_of_integers l) P)),
            product_topology (0..m)
             (\j. general_linear_topology
                   (fraction_ring(adic_completion_ring
                                    (ring_of_integers k) v))
                   (adic_completion_field_topology (ring_of_integers k) v)))
           (\g0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
              RESTRICTION (0..m)
               (\j. ring_matrix_map (\x. e (Q j) (x (Q j))) g0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `th = \x:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
           RESTRICTION (0..m)
            (\j. (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                    ->(num->A->bool)#(num->A->bool)->bool)
                 ((Q:num->B->bool) j) (x (Q j)))` THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (completion_fibre (k:A ring,l:B ring) h v,
      product_ring (0..m)
       (\j. fraction_ring(adic_completion_ring (ring_of_integers k) v)))
     (th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)
         ->num->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN MATCH_MP_TAC LST_TH_RING_ISO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `homeomorphic_map
     (product_topology (prime_fibre (k:A ring,l:B ring) h v)
       (\P. adic_completion_field_topology (ring_of_integers l) P),
      product_topology (0..m)
       (\j. adic_completion_field_topology (ring_of_integers k) v))
     (th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)
         ->num->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN MATCH_MP_TAC LST_TH_HOMEO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\g0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
       RESTRICTION (0..m)
        (\j. ring_matrix_map
              (\x. (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                      ->(num->A->bool)#(num->A->bool)->bool)
                   ((Q:num->B->bool) j) (x (Q j))) g0)) =
    (\g0. RESTRICTION (0..m)
          (\j. ring_matrix_map
                (\z. (th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)
                        ->num->(num->A->bool)#(num->A->bool)->bool) z j) g0))`
  SUBST1_TAC THENL
   [EXPAND_TAC "th" THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `g0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    LST_TOPSPACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topspace(product_topology (prime_fibre (k:A ring,l:B ring) h v)
       (\P. adic_completion_field_topology (ring_of_integers l) P)) =
    ring_carrier(completion_fibre (k,l) h v)`
  ASSUME_TAC THENL
   [REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; completion_fibre; PRODUCT_RING;
                o_DEF] THEN
    REWRITE_TAC[GSYM prime_fibre] THEN
    REWRITE_TAC[EXTENSION; IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace(product_topology (0..m)
       (\j. adic_completion_field_topology (ring_of_integers (k:A ring)) v)) =
    ring_carrier(product_ring (0..m)
       (\j. fraction_ring(adic_completion_ring (ring_of_integers k) v)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING; o_DEF];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LST_GL_TUPLE_ISO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC
   `g0:(num->(num->A->bool)#(num->A->bool)->bool)
      ->(B->bool)->(num->B->bool)#(num->B->bool)->bool` o
   GEN_REWRITE_RULE I [ring_isomorphism] o
   check (fun th -> is_comb(concl th) &&
     fst(dest_const(fst(strip_comb(concl th)))) = "ring_isomorphism")) THEN
  MP_TAC(ISPECL
   [`completion_fibre (k:A ring,l:B ring) h v`;
    `product_ring (0..m)
       (\j. fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) v))`;
    `product_topology (prime_fibre (k:A ring,l:B ring) h v)
       (\P. adic_completion_field_topology (ring_of_integers l) P)`;
    `product_topology (0..m)
       (\j. adic_completion_field_topology (ring_of_integers (k:A ring)) v)`;
    `th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)
        ->num->(num->A->bool)#(num->A->bool)->bool`;
    `g0:(num->(num->A->bool)#(num->A->bool)->bool)
       ->(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
    LST_RING_HOMEO_MAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  EXISTS_TAC
   `\M:num->((num->A->bool)#(num->A->bool)->bool)^2^2.
      ring_matrix_map
       (g0:(num->(num->A->bool)#(num->A->bool)->bool)
          ->(B->bool)->(num->B->bool)#(num->B->bool)->bool)
       ((lambda a b. RESTRICTION (0..m) (\j. M j$a$b))
        :(num->(num->A->bool)#(num->A->bool)->bool)^2^2)` THEN
  MATCH_MP_TAC LST_GL_TUPLE_HOMEO THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integral points in coordinates: a matrix of GL2 of the fibre ring is  *)
(* in semilocal_integral_set iff all its coordinates are integral points of  *)
(* GL2 of the completion at v (LST_TH_SIS). Text of the local lemmas         *)
(* FLS_TH_IMS and FLS_TH_SIS of FLT/splitmatching.ml.                        *)
(* ------------------------------------------------------------------------- *)

let LST_TH_IMS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
       ->(num->A->bool)#(num->A->bool)->bool)
    (Q:num->B->bool) m
    (g0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      prime_ideal (ring_of_integers k) v /\
      ~(v = {ring_0(ring_of_integers k)}) /\
      (!P. P IN prime_fibre (k,l) h v
           ==> ring_isomorphism
                 (fraction_ring(adic_completion_ring (ring_of_integers l) P),
                  fraction_ring(adic_completion_ring (ring_of_integers k) v))
                 (e P) /\
               (!a. a IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))
                    ==> e P (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h v P
                              a) = a)) /\
      (!j. j IN 0..m ==> Q j IN prime_fibre (k,l) h v) /\
      (!P. P IN prime_fibre (k,l) h v ==> ?j. j IN 0..m /\ Q j = P) /\
      ring_matrix (completion_fibre (k,l) h v) g0
      ==> (g0 IN integral_matrix_set (semilocal_integers (k,l) h v) <=>
           !j. j IN 0..m
               ==> ring_matrix_map (\x. e (Q j) (x (Q j))) g0 IN
                   integral_matrix_set
                    (ring_carrier
                      (subring_generated
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) v))
                        (IMAGE (ring_fractionate
                                 (adic_completion_ring (ring_of_integers k) v)
                                 {a | ring_regular
                                       (adic_completion_ring
                                         (ring_of_integers k) v) a})
                               (ring_carrier
                                 (adic_completion_ring
                                   (ring_of_integers k) v))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; completion_fibre;
    PRODUCT_RING; IN_CARTESIAN_PRODUCT; prime_fibre; IN_ELIM_THM]) THEN
  REWRITE_TAC[semilocal_integers; integral_matrix_set; IN_ELIM_THM;
              prime_fibre] THEN
  REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING
    (SPEC_ALL SUBRING_ADIC_COMPLETION_INTEGERS)] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!j' i j. j' IN 0..m /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
             ==> ((e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                    ->(num->A->bool)#(num->A->bool)->bool) (Q j')
                   (((g0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
                    $i$j) (Q j')) IN
                  IMAGE (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) v)
                          {a | ring_regular
                                (adic_completion_ring (ring_of_integers k) v)
                                a})
                        (ring_carrier
                          (adic_completion_ring (ring_of_integers k) v)) <=>
                  (g0$i$j) (Q j') IN
                  IMAGE (ring_fractionate
                          (adic_completion_ring (ring_of_integers l) (Q j'))
                          {a | ring_regular
                                (adic_completion_ring (ring_of_integers l)
                                  (Q j')) a})
                        (ring_carrier
                          (adic_completion_ring (ring_of_integers l) (Q
                            j'))))`
  (LABEL_TAC "EI") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `prime_ideal (ring_of_integers l) ((Q:num->B->bool) j') /\
                  IMAGE (h:A->B) v SUBSET Q j'`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `(Q:num->B->bool) j'`;
                   `(e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                      ->(num->A->bool)#(num->A->bool)->bool)
                    ((Q:num->B->bool) j')`;
                   `((g0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
                     $i$j) ((Q:num->B->bool) j')`]
      LST_E_INTEGRAL) THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[]; ASM_SIMP_TAC[];
    SUBGOAL_THEN `?j'. j' IN 0..m /\ (Q:num->B->bool) j' = i'`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    REMOVE_THEN "EI" (MP_TAC o SPECL [`j':num`; `i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[]]);;

let LST_TH_SIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
       ->(num->A->bool)#(num->A->bool)->bool)
    (Q:num->B->bool) m
    (g0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      prime_ideal (ring_of_integers k) v /\
      ~(v = {ring_0(ring_of_integers k)}) /\
      (!P. P IN prime_fibre (k,l) h v
           ==> ring_isomorphism
                 (fraction_ring(adic_completion_ring (ring_of_integers l) P),
                  fraction_ring(adic_completion_ring (ring_of_integers k) v))
                 (e P) /\
               (!a. a IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))
                    ==> e P (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h v P
                              a) = a)) /\
      (!j. j IN 0..m ==> Q j IN prime_fibre (k,l) h v) /\
      (!i j. i IN 0..m /\ j IN 0..m /\ Q i = Q j ==> i = j) /\
      (!P. P IN prime_fibre (k,l) h v ==> ?j. j IN 0..m /\ Q j = P) /\
      g0 IN group_carrier(general_linear_group (completion_fibre (k,l) h v))
      ==> (g0 IN semilocal_integral_set (k,l) h v <=>
           RESTRICTION (0..m)
            (\j. ring_matrix_map (\x. e (Q j) (x (Q j))) g0) IN
           cartesian_product (0..m) (\j. local_integral_set k v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                    ->(num->A->bool)#(num->A->bool)->bool`;
                 `Q:num->B->bool`; `m:num`] LST_TH_GL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN DISCH_TAC THEN
  ABBREV_TAC
   `(G:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group) =
    general_linear_group (completion_fibre (k,l) (h:A->B) v)` THEN
  SUBGOAL_THEN `group_inv G (g0:((B->bool)->(num->B->bool)#(num->B->bool)
                  ->bool)^2^2) IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> !j. j IN 0..m
                ==> ring_matrix_map (\x. e ((Q:num->B->bool) j) (x (Q j)))
                     (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
                    IN group_carrier(general_linear_group
                      (fraction_ring(adic_completion_ring
                        (ring_of_integers k) (v:A->bool))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PRODUCT_GROUP;
                IN_CARTESIAN_PRODUCT; RESTRICTION] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN 0..m
        ==> ring_matrix_map (\x. e ((Q:num->B->bool) j) (x (Q j)))
             (group_inv G (g0:((B->bool)->(num->B->bool)#(num->B->bool)
                             ->bool)^2^2)) =
            group_inv (general_linear_group
                      (fraction_ring(adic_completion_ring
                        (ring_of_integers k) (v:A->bool))))
             (ring_matrix_map (\x. e (Q j) (x (Q j))) g0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `g0:((B->bool)->(num->B->bool)#(num->B->bool)
                  ->bool)^2^2` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[PRODUCT_GROUP] THEN
    DISCH_THEN(MP_TAC o C AP_THM `j:num`) THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> ring_matrix (completion_fibre (k,l) (h:A->B) v)
             (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[semilocal_integral_set; local_integral_set;
              integral_units_set; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `e:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                    ->(num->A->bool)#(num->A->bool)->bool`;
                 `Q:num->B->bool`; `m:num`] LST_TH_IMS) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The list qs of the primes above v in the order of the orbit of sg:        *)
(* IMAGE sg (EL (i + 1) qs) = EL i qs. It has extension_degree (k,l) h =     *)
(* n + 2 members, EL enumerates the primes above v by 0..SUC n, and the      *)
(* order closes up cyclically: IMAGE sg (EL 0 qs) = EL (SUC n) qs, because   *)
(* EL (SUC n - j) qs = IMAGE (ITER j sg) (EL (SUC n) qs) and ITER (n + 2) sg *)
(* is the identity (NUMBER_FIELD_GALOIS_GROUP_CYCLIC_ITER of                 *)
(* FLT/splitfibre.ml).                                                       *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_RING_MATRIX_MAP = prove
 (`!(f:B->C) (f':A->B) (m:A^N^M).
     ring_matrix_map f (ring_matrix_map f' m) =
     ring_matrix_map (\x. f (f' x)) m`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT]);;

let LST_QS_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
    (qs:(B->bool)list) n.
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     set_of_list qs = prime_fibre (k,l) h v /\
     PAIRWISE (\q q'. ~(q = q')) qs /\
     (!i. i + 1 < LENGTH qs ==> IMAGE sg (EL (i + 1) qs) = EL i qs) /\
     extension_degree (k,l) h = n + 2
     ==> LENGTH qs = n + 2 /\
         (!j. j IN 0..SUC n ==> EL j qs IN prime_fibre (k,l) h v) /\
         (!i j. i IN 0..SUC n /\ j IN 0..SUC n /\ EL i qs = EL j qs
                ==> i = j) /\
         (!P. P IN prime_fibre (k,l) h v
              ==> ?j. j IN 0..SUC n /\ EL j qs = P) /\
         (!j. j <= SUC n
              ==> IMAGE sg (EL ((j + 1) MOD (n + 2)) qs) = EL j qs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
  THEN
  SUBGOAL_THEN `LENGTH (qs:(B->bool)list) = n + 2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
      PRIME_FIBRE_SPLIT_HAS_SIZE) THEN
    MP_TAC(ISPEC `qs:(B->bool)list` HAS_SIZE_SET_OF_LIST) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN 0..SUC n
        ==> EL j (qs:(B->bool)list) IN prime_fibre (k:A ring,l:B ring) h v`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG; LE_0] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `prime_fibre (k:A ring,l:B ring) h v = set_of_list qs`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_SET_OF_LIST] THEN MATCH_MP_TAC MEM_EL THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `j <= SUC n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN prime_fibre (k:A ring,l:B ring) h v
        ==> ?j. j IN 0..SUC n /\ EL j (qs:(B->bool)list) = P`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `prime_fibre (k:A ring,l:B ring) h v = set_of_list qs`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_SET_OF_LIST; MEM_EXISTS_EL] THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `P:B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i < n + 2` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN 0..SUC n /\ j IN 0..SUC n /\
          EL i (qs:(B->bool)list) = EL j qs ==> i = j`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`0..SUC n`; `prime_fibre (k:A ring,l:B ring) h v`;
      `\j. EL j (qs:(B->bool)list)`] SURJECTIVE_IFF_INJECTIVE_GEN) THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; SUBSET; FORALL_IN_IMAGE] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
        PRIME_FIBRE_SPLIT_HAS_SIZE) THEN
      ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j. j <= SUC n
        ==> EL (SUC n - j) (qs:(B->bool)list) =
            IMAGE (ITER j (sg:B->B)) (EL (SUC n) qs)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[SUB_0; ITER_POINTLESS; IMAGE_I]; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[ITER_POINTLESS; IMAGE_o] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && is_eq(snd(dest_imp(concl th)))
      then MP_TAC th else failwith "ih") THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC j <= SUC n` THEN ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n - SUC j` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
      is_imp(snd(dest_forall(concl th))) &&
      is_eq(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `SUC n - SUC j + 1 = SUC n - j` SUBST1_TAC THENL
     [UNDISCH_TAC `SUC j <= SUC n` THEN ARITH_TAC; ALL_TAC] THEN
    ANTS_TAC THENL [ARITH_TAC; DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j = SUC n` THENL
   [ASM_REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`; MOD_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN
    REWRITE_TAC[LE_REFL; SUB_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM IMAGE_o; GSYM(CONJUNCT2 ITER_POINTLESS)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
      NUMBER_FIELD_GALOIS_GROUP_CYCLIC_ITER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE o
               SPECL [`SUC(SUC n)`; `0`] o CONJUNCT2) THEN
    REWRITE_TAC[ARITH_RULE `SUC(SUC n) = n + 2`] THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ITER_POINTLESS; IMAGE_I];
    SUBGOAL_THEN `(j + 1) MOD (n + 2) = j + 1` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MAP_EVERY UNDISCH_TAC [`~(j = SUC n)`; `j <= SUC n`] THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
      is_imp(snd(dest_forall(concl th))) &&
      is_eq(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`~(j = SUC n)`; `j <= SUC n`] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The last step of LST_SPLIT_DATUM below as a tactic of its own (the Haar   *)
(* measures): in the context of that proof it shows that the pushforward of  *)
(* semilocal_haar under th is pi_measure (SUC n) (local_haar k v).           *)
(* ------------------------------------------------------------------------- *)

let LST_SPLIT_HAAR_TAC =
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SEMILOCAL_HAAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `second_countable
     (general_linear_topology
        (fraction_ring
          (adic_completion_ring (ring_of_integers (k:A ring)) v))
        (adic_completion_field_topology (ring_of_integers k) v)
      :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC
      SECOND_COUNTABLE_GENERAL_LINEAR_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`local_haar (k:A ring) v`; `local_integral_set (k:A ring) v`]
    PI_MEASURE_BOX_VALUE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `SUC n`)] THEN
  ASM_REWRITE_TAC[REAL_POW_ONE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier (semilocal_haar (k:A ring,l:B ring) h v) =
    group_carrier
     (general_linear_group (completion_fibre (k:A ring,l:B ring) h v))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure
       (general_linear_group (completion_fibre (k:A ring,l:B ring) h v))
       (general_linear_topology (completion_fibre (k,l) h v)
         (product_topology (prime_fibre (k,l) h v)
           (\P. adic_completion_field_topology (ring_of_integers l) P)))
       (semilocal_haar (k,l) h v)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LST_TH_COORD) THEN
  SUBGOAL_THEN
   `!z. z IN local_integral_set (k:A ring) v
        ==> z IN group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[local_integral_set; integral_units_set; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAAR_MEASURE_UNIQUE_NORMALIZED THEN
  MAP_EVERY EXISTS_TAC
   [`product_group (0..SUC n)
      (\j:num. general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers (k:A ring)) v))
               :(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`;
    `product_topology (0..SUC n)
      (\j:num. general_linear_topology
                (fraction_ring
                  (adic_completion_ring (ring_of_integers (k:A ring)) v))
                (adic_completion_field_topology (ring_of_integers k) v)
               :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology)`;
    `cartesian_product (0..SUC n)
      (\j:num. local_integral_set (k:A ring) v)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SPM_PI_MEASURE_HAAR THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`general_linear_group (completion_fibre (k:A ring,l:B ring) h v)
       :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group`;
      `product_group (0..SUC n)
        (\j:num. general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers (k:A ring)) v))
                 :(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`;
      `general_linear_topology (completion_fibre (k:A ring,l:B ring) h v)
         (product_topology (prime_fibre (k,l) h v)
           (\P. adic_completion_field_topology (ring_of_integers l) P))
       :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology`;
      `product_topology (0..SUC n)
        (\j:num. general_linear_topology
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers (k:A ring)) v))
                  (adic_completion_field_topology (ring_of_integers k) v)
                 :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology)`;
      `th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
          ->num->((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `semilocal_haar (k:A ring,l:B ring) h v`]
      HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[PRODUCT_GROUP];
    MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_NUMSEG];
    MP_TAC(ISPECL
     [`th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
          ->num->((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `cartesian_product (0..SUC n)
        (\j:num. group_carrier
           (general_linear_group
             (fraction_ring
               (adic_completion_ring (ring_of_integers (k:A ring)) v))
            :(((num->A->bool)#(num->A->bool)->bool)^2^2)group))`;
      `semilocal_haar (k:A ring,l:B ring) h v`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(fun t -> REWRITE_TAC[t])] THEN
    SUBGOAL_THEN
     `cartesian_product (0..SUC n)
        (\j:num. local_integral_set (k:A ring) v) SUBSET
      cartesian_product (0..SUC n)
        (\j:num. group_carrier
           (general_linear_group
             (fraction_ring
               (adic_completion_ring (ring_of_integers (k:A ring)) v))))`
     (fun t -> REWRITE_TAC[t]) THENL
     [REWRITE_TAC[SUBSET_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
      ASM_REWRITE_TAC[SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier
                 (general_linear_group
                   (completion_fibre (k:A ring,l:B ring) h v)) /\
           (th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
               ->num->((num->A->bool)#(num->A->bool)->bool)^2^2) x IN
           cartesian_product (0..SUC n)
             (\j:num. local_integral_set (k:A ring) v)} =
      semilocal_integral_set (k,l) h v`
    SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "th" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    ASM_CASES_TAC
     `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
      group_carrier
       (general_linear_group (completion_fibre (k:A ring,l:B ring) h v))`
    THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
             ->((num->A->bool)#(num->A->bool)->bool)`;
        `\j. EL j (qs:(B->bool)list)`; `SUC n`;
        `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
        LST_TH_SIS) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
      REWRITE_TAC[semilocal_integral_set; integral_units_set;
                  IN_ELIM_THM] THEN
      MESON_TAC[]];
    REWRITE_TAC[REAL_OF_NUM_EQ] THEN ARITH_TAC];;

(* The image of an element of GL2 under the matrix map of a ring             *)
(* homomorphism that is among the assumptions lies in GL2.                   *)

let LST_GL_HOM_IN_TAC =
  MATCH_MP_TAC GROUP_HOMOMORPHISM_IN_CARRIER THEN
  FIRST_ASSUM(fun th ->
    EXISTS_TAC (rand(rand(concl th))) THEN CONJ_TAC THENL
     [MATCH_MP_TAC(INST_TYPE [`:2`,`:N`]
        GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ACCEPT_TAC th]);;

(* ------------------------------------------------------------------------- *)
(* The split prime as a datum for LST_ABSTRACT_CLAUSE1: with                 *)
(*   th g = RESTRICTION (0..SUC n)                                           *)
(*            (\j. ring_matrix_map (\x. iso (EL j qs) (x (EL j qs))) g),     *)
(* sm the matrix map of sigma_tensor and jm that of completion_fibre_hom:    *)
(* th is an isomorphism of topological groups of GL2 of the fibre ring onto  *)
(* the power of GL2 of the completion at v, turns sm into the cyclic shift   *)
(* (PRIME_FIBRE_SPLIT_SIGMA of FLT/splitfibre.ml), sends jm s to the         *)
(* constant tuple s, and carries semilocal_haar to pi_measure of local_haar  *)
(* (both are Haar measures with the value 1 on the box of integral points:   *)
(* HAAR_MEASURE_UNIQUE_NORMALIZED of FLT/splitfibre.ml).                     *)
(* ------------------------------------------------------------------------- *)

let LST_SPLIT_DATUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
    (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->((num->A->bool)#(num->A->bool)->bool))
    (qs:(B->bool)list) n
    (th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->num->((num->A->bool)#(num->A->bool)->bool)^2^2)
    (sm:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
    (jm:((num->A->bool)#(num->A->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     (!q. q IN prime_fibre (k,l) h v
          ==> ring_isomorphism
                (fraction_ring(adic_completion_ring (ring_of_integers l) q),
                 fraction_ring(adic_completion_ring (ring_of_integers k) v))
                (iso q) /\
              (!a. a IN ring_carrier
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))
                   ==> iso q (adic_completion_field_hom
                               (ring_of_integers k,ring_of_integers l) h v q
                               a) = a)) /\
     set_of_list qs = prime_fibre (k,l) h v /\
     PAIRWISE (\q q'. ~(q = q')) qs /\
     (!i. i + 1 < LENGTH qs ==> IMAGE sg (EL (i + 1) qs) = EL i qs) /\
     extension_degree (k,l) h = n + 2 /\
     th = (\g0. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\x. iso (EL j qs) (x (EL j qs))) g0)) /\
     sm = ring_matrix_map (sigma_tensor (k,l) h v sg) /\
     jm = ring_matrix_map (completion_fibre_hom (k,l) h v)
     ==> group_isomorphism
          (general_linear_group (completion_fibre (k,l) h v),
           product_group (0..SUC n)
            (\j. general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v)))) th /\
         homeomorphic_map
          (general_linear_topology (completion_fibre (k,l) h v)
             (product_topology (prime_fibre (k,l) h v)
               (\P. adic_completion_field_topology (ring_of_integers l) P)),
           product_topology (0..SUC n)
            (\j. general_linear_topology
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v))
                  (adic_completion_field_topology (ring_of_integers k) v)))
          th /\
         (!x. x IN group_carrier
                    (general_linear_group (completion_fibre (k,l) h v))
              ==> sm x IN group_carrier
                            (general_linear_group
                              (completion_fibre (k,l) h v)) /\
                  !j. j <= SUC n
                      ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
         (!s j. s IN group_carrier
                      (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) v))) /\
                j <= SUC n
                ==> jm s IN group_carrier
                              (general_linear_group
                                (completion_fibre (k,l) h v)) /\
                    th (jm s) j = s) /\
         pushforward_measure th
          (cartesian_product (0..SUC n)
            (\j. group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))))
          (semilocal_haar (k,l) h v) =
         pi_measure (SUC n) (local_haar k v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  LST_FLIP_TAC "th" THEN LST_FLIP_TAC "sm" THEN LST_FLIP_TAC "jm" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `qs:(B->bool)list`; `n:num`] LST_QS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(v = {ring_0 (ring_of_integers (k:A ring))})`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->((num->A->bool)#(num->A->bool)->bool)`;
    `\j. EL j (qs:(B->bool)list)`; `SUC n`] LST_TH_GL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x j. j <= SUC n
          ==> (th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
                  ->num->((num->A->bool)#(num->A->bool)->bool)^2^2) x j =
              ring_matrix_map
                (\y. (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                          ->((num->A->bool)#(num->A->bool)->bool))
                     (EL j qs) (y (EL j qs))) x`
  ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    SIGMA_TENSOR_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [EXPAND_TAC "sm" THEN
      LST_GL_HOM_IN_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LST_MOD_LE] THEN EXPAND_TAC "sm" THEN
    UNDISCH_TAC
     `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
      group_carrier
       (general_linear_group (completion_fibre (k:A ring,l:B ring) h v))`
    THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                DIMINDEX_2] THEN
    STRIP_TAC THEN
    SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
    X_GEN_TAC `i1:num` THEN STRIP_TAC THEN
    X_GEN_TAC `i2:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
      `iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
           ->((num->A->bool)#(num->A->bool)->bool)`;
      `EL ((j + 1) MOD (n + 2)) (qs:(B->bool)list)`;
      `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)$i1$i2`]
      PRIME_FIBRE_SPLIT_SIGMA) THEN
    ASM_SIMP_TAC[IN_NUMSEG; LE_0; LST_MOD_LE];
    MAP_EVERY X_GEN_TAC
     [`s:((num->A->bool)#(num->A->bool)->bool)^2^2`; `j:num`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [EXPAND_TAC "jm" THEN
      LST_GL_HOM_IN_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "jm" THEN
    UNDISCH_TAC
     `(s:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
      group_carrier
       (general_linear_group
         (fraction_ring
           (adic_completion_ring (ring_of_integers (k:A ring)) v)))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                DIMINDEX_2] THEN
    STRIP_TAC THEN
    SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
    X_GEN_TAC `i1:num` THEN STRIP_TAC THEN
    X_GEN_TAC `i2:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
           ->((num->A->bool)#(num->A->bool)->bool)`;
      `EL j (qs:(B->bool)list)`] LST_THETA_RING_HOM) THEN
    ASM_SIMP_TAC[IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  LST_SPLIT_HAAR_TAC);;

(* ========================================================================= *)
(* Part 4. The tensor rule at a split prime.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* BUTLAST and LAST of a list of length m + 2 through EL;                    *)
(* a pure tensor of continuous functions with compact support on a finite    *)
(* power is continuous with compact support. Local test functions are        *)
(* continuous with compact support.                                          *)
(* ------------------------------------------------------------------------- *)

let BUTLAST_LAST_EL = prove
 (`!(l:A list) m.
     LENGTH l = m + 2
     ==> ~(BUTLAST l = []) /\ LENGTH (BUTLAST l) = m + 1 /\
         (!j. j <= m ==> EL j (BUTLAST l) = EL j l) /\
         LAST l = EL (SUC m) l /\
         (!q. MEM q (BUTLAST l) ==> MEM q l) /\ MEM (LAST l) l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(l:A list = [])` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP APPEND_BUTLAST_LAST) THEN
  ABBREV_TAC `b = BUTLAST (l:A list)` THEN
  ABBREV_TAC `x = LAST (l:A list)` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND; LENGTH]) THEN
  SUBGOAL_THEN `LENGTH (b:A list) = m + 1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && free_in `LENGTH (b:A list)` (concl th))) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL; EL_APPEND; MEM_APPEND; MEM] THEN
  REWRITE_TAC[ARITH_RULE
   `~(m + 1 = 0) /\ ~(SUC m < m + 1) /\ SUC m - (m + 1) = 0`; EL; HD] THEN
  SIMP_TAC[ARITH_RULE `j <= m ==> j < m + 1`]);;

let LST_LOCAL_TEST_FN_CONT = prove
 (`!(k:A ring) (v:A->bool) f.
     is_local_test_fn k v f
     ==> continuous_map
          (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers k) v))
             (adic_completion_field_topology (ring_of_integers k) v),
           euclidean) f /\
         ?s. compact_in
              (general_linear_topology
                (fraction_ring(adic_completion_ring (ring_of_integers k) v))
                (adic_completion_field_topology (ring_of_integers k) v)) s /\
             !x. x IN topspace
                       (general_linear_topology
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))
                         (adic_completion_field_topology
                           (ring_of_integers k) v)) /\
                 ~(x IN s)
                 ==> f x = Cx(&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV];
    ASM_MESON_TAC[]]);;

let CPRODUCT_TENSOR_CONTINUOUS_COMPACT_SUPPORT = prove
 (`!(top:A topology) (fs:num->A->complex) m.
     (!j. j <= m
          ==> continuous_map (top,euclidean) (fs j) /\
              ?s. compact_in top s /\
                  !x. x IN topspace top /\ ~(x IN s) ==> fs j x = Cx(&0))
     ==> continuous_map
          (product_topology (0..m) (\j:num. top),euclidean)
          (\t. cproduct (0..m) (\j. fs j (t j))) /\
         ?sp. compact_in (product_topology (0..m) (\j:num. top)) sp /\
              !t. t IN topspace(product_topology (0..m) (\j:num. top)) /\
                  ~(t IN sp)
                  ==> cproduct (0..m) (\j. fs j (t j)) = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`product_topology (0..m) (\j:num. (top:A topology))`;
      `\(t:num->A) (j:num). (fs:num->A->complex) j (t j)`;
      `0..m`] CONTINUOUS_MAP_CPRODUCT) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`product_topology (0..m) (\j:num. (top:A topology))`;
      `top:A topology`; `euclidean:complex topology`;
      `\t:num->A. t (i:num)`; `(fs:num->A->complex) i`]
      CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..m`; `i:num`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?sf:num->A->bool.
        !j. j <= m
            ==> compact_in top (sf j) /\
                !x. x IN topspace top /\ ~(x IN sf j)
                    ==> (fs:num->A->complex) j x = Cx(&0)`
  (X_CHOOSE_TAC `sf:num->A->bool`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `cartesian_product (0..m) (sf:num->A->bool)` THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `t:num->A` THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; cartesian_product;
                IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    STRIP_TAC THEN
    SIMP_TAC[CPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Every element is a norm in the coordinates: the element d with            *)
(* th d = (c,1,..,1) has the twisted norm jm c, because each cyclic product  *)
(* of the tuple contains c once and 1 otherwise (LST_NORM_SURJ; in the       *)
(* model this is FLS_NORM_SURJ). The list lemmas are general.                *)
(* ------------------------------------------------------------------------- *)

let GROUP_PRODUCT_LIST_OF_SEQ_ID = prove
 (`!(G:A group) (u:num->A) m.
     (!i. i < m ==> u i = group_id G)
     ==> ITLIST (group_mul G) (list_of_seq u m) (group_id G) = group_id G`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[list_of_seq; ITLIST]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:num->A`; `m:num`]
    GROUP_PRODUCT_LIST_OF_SEQ_SUC) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `i <= m ==> i < SUC m`; GROUP_ID];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) then MP_TAC th else failwith "ih") THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `m < SUC m`; GROUP_MUL_LID; GROUP_ID]);;

let GROUP_PRODUCT_LIST_OF_SEQ_SINGLE = prove
 (`!(G:A group) (u:num->A) a m i0.
     a IN group_carrier G /\ i0 < m /\
     (!i. i < m ==> u i = if i = i0 then a else group_id G)
     ==> ITLIST (group_mul G) (list_of_seq u m) (group_id G) = a`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT]; ALL_TAC] THEN
  X_GEN_TAC `i0:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i <= m ==> (u:num->A) i IN group_carrier G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `i <= m ==> i < SUC m`] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `u:num->A`; `m:num`]
    GROUP_PRODUCT_LIST_OF_SEQ_SUC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `i0:num = m` THENL
   [UNDISCH_THEN `i0:num = m` SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `u:num->A`; `m:num`]
      GROUP_PRODUCT_LIST_OF_SEQ_ID) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `i < m ==> i < SUC m /\ ~(i = m)`];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `m < SUC m`; GROUP_MUL_LID];
    FIRST_X_ASSUM(MP_TAC o SPEC `i0:num` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "i0")) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`i0 < SUC m`; `~(i0:num = m)`] THEN ARITH_TAC;
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `m < SUC m`; GROUP_MUL_RID]]);;

let MOD_ADD_EQ_0_INDEX = prove
 (`!n j i. j <= SUC n /\ i < n + 2
           ==> ((j + i) MOD (n + 2) = 0 <=>
                i = if j = 0 then 0 else (n + 2) - j)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j + i < n + 2` THENL
   [ASM_SIMP_TAC[MOD_LT] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `(j + i) MOD (n + 2) = (j + i) - (n + 2)` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
      COND_CASES_TAC THEN ASM_ARITH_TAC]]);;

let LST_NORM_SURJ = prove
 (`!(G1:B group) (G:A group) n (th:B->num->A) (sm:B->B) (jm:A->B) (c:A).
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     jm c IN group_carrier G1 /\ (!j. j <= SUC n ==> th (jm c) j = c) /\
     c IN group_carrier G
     ==> ?d. d IN group_carrier G1 /\
             th d = RESTRICTION (0..SUC n)
                      (\j. if j = 0 then c else group_id G) /\
             sigma_norm_pow G1 sm (n + 2) d = jm c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LST_TH_COORD) THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `RESTRICTION (0..SUC n) (\j. if j = 0 then (c:A) else group_id G)` o
   check (fun th -> is_forall(concl th) &&
                    fst(dest_var(fst(dest_forall(concl th)))) = "t")) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sigma_norm_pow G1 (sm:B->B) (n + 2) d IN group_carrier G1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    try type_of(lhs(snd(dest_imp(snd(strip_forall(concl th)))))) = `:B`
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `0..SUC n` THEN
  REWRITE_TAC[ISPEC `EXTENSIONAL (0..SUC n):(num->A)->bool` IN] THEN
  ASM_SIMP_TAC[IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                 `sm:B->B`; `d:B`] LST_TH_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun t -> REWRITE_TAC[t]) THEN
  ASM_SIMP_TAC[SPM_SHIFT_NORM_COMPONENT] THEN
  MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_SINGLE THEN
  EXISTS_TAC `if j = 0 then 0 else (n + 2) - j` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(j + i) MOD (n + 2) <= SUC n` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
  ASM_SIMP_TAC[MOD_ADD_EQ_0_INDEX]);;

(* ------------------------------------------------------------------------- *)
(* A product over a finite set enumerated by a list is the product over the  *)
(* indices; a pure tensor of locally constant functions composed with a      *)
(* continuous map into a finite power is locally constant; compact support   *)
(* passes along a homeomorphism; together: the transport of the two clauses  *)
(* of a test function to a pure tensor in coordinates.                       *)
(* ------------------------------------------------------------------------- *)

let CPRODUCT_LIST_ENUMERATION = prove
 (`!(ql:K list) m (s:K->bool) (f:K->complex).
     (!j. j IN 0..m ==> EL j ql IN s) /\
     (!i j. i IN 0..m /\ j IN 0..m /\ EL i ql = EL j ql ==> i = j) /\
     (!P. P IN s ==> ?j. j IN 0..m /\ EL j ql = P)
     ==> cproduct s f = cproduct (0..m) (\j. f (EL j ql))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s = IMAGE (\j. EL j (ql:K list)) (0..m)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\j. EL j (ql:K list)`; `f:K->complex`; `0..m`]
    CPRODUCT_IMAGE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let CPRODUCT_TENSOR_LOCALLY_CONSTANT = prove
 (`!(top1:B topology) (top:A topology) m (th:B->num->A)
    (fs:num->A->complex).
     continuous_map (top1,product_topology (0..m) (\j:num. top)) th /\
     (!j x. j <= m /\ x IN topspace top
            ==> ?u. open_in top u /\ x IN u /\
                    !y. y IN u ==> fs j y = fs j x)
     ==> !a. a IN topspace top1
             ==> ?u. open_in top1 u /\ a IN u /\
                     !b. b IN u
                         ==> cproduct (0..m) (\j. fs j (th b j)) =
                             cproduct (0..m) (\j. fs j (th a j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`top1:B topology`;
                 `product_topology (0..m) (\j:num. (top:A topology))`;
                 `th:B->num->A`] CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_PRODUCT_TOPOLOGY;
                  o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?uf:num->A->bool.
        !j. j <= m
            ==> open_in top (uf j) /\ (th:B->num->A) a j IN uf j /\
                !y. y IN uf j ==> (fs:num->A->complex) j y = fs j (th a j)`
  (X_CHOOSE_TAC `uf:num->A->bool`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `{x | x IN topspace top1 /\
         (th:B->num->A) x IN cartesian_product (0..m) (uf:num->A->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `product_topology (0..m) (\j:num. (top:A topology))` THEN
    ASM_REWRITE_TAC[OPEN_IN_CARTESIAN_PRODUCT_GEN] THEN DISJ2_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..m` THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN SET_TAC[];
      REWRITE_TAC[IN_NUMSEG; LE_0] THEN ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[IN_ELIM_THM; cartesian_product; IN_NUMSEG; LE_0] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `b:B` THEN
    REWRITE_TAC[IN_ELIM_THM; cartesian_product; IN_NUMSEG; LE_0] THEN
    STRIP_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) && free_in `uf:num->A->bool` (concl th) &&
      free_in `fs:num->A->complex` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let HOMEOMORPHIC_MAP_COMPACT_SUPPORT = prove
 (`!(top1:B topology) (tp2:C topology) (th:B->C) (Ph:C->complex) sp.
     homeomorphic_map (top1,tp2) th /\ compact_in tp2 sp /\
     (!t. t IN topspace tp2 /\ ~(t IN sp) ==> Ph t = Cx(&0))
     ==> ?c. compact_in top1 c /\
             !a. a IN topspace top1 /\ ~(a IN c) ==> Ph (th a) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `gi:C->B` STRIP_ASSUME_TAC)
                             STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (gi:C->B) sp` THEN CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `tp2:C topology` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `continuous_map (top1,tp2) (th:B->C)` THEN
      REWRITE_TAC[continuous_map] THEN
      DISCH_THEN(MP_TAC o SPEC `a:B` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~(a IN IMAGE (gi:C->B) sp)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(th:B->C) a` THEN
      ASM_SIMP_TAC[]]]);;

let CPRODUCT_TENSOR_TEST_FN_TRANSPORT = prove
 (`!(top1:B topology) (top:A topology) m (th:B->num->A)
    (fs:num->A->complex) (psi:B->complex).
     homeomorphic_map (top1,product_topology (0..m) (\j:num. top)) th /\
     (!j. j <= m
          ==> (!x. x IN topspace top
                   ==> ?u. open_in top u /\ x IN u /\
                           !y. y IN u ==> fs j y = fs j x) /\
              continuous_map (top,euclidean) (fs j) /\
              ?s. compact_in top s /\
                  !x. x IN topspace top /\ ~(x IN s) ==> fs j x = Cx(&0)) /\
     (!a. a IN topspace top1
          ==> psi a = cproduct (0..m) (\j. fs j (th a j)))
     ==> (!a. a IN topspace top1
              ==> ?u. open_in top1 u /\ a IN u /\
                      !b. b IN u ==> psi b = psi a) /\
         (?c. compact_in top1 c /\
              !a. a IN topspace top1 /\ ~(a IN c) ==> psi a = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`top1:B topology`; `top:A topology`; `m:num`;
                   `th:B->num->A`; `fs:num->A->complex`]
      CPRODUCT_TENSOR_LOCALLY_CONSTANT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      DISCH_THEN(MP_TAC o SPEC `a:B`)] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `u:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_FORALL THEN
    X_GEN_TAC `b:B` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(b:B) IN topspace top1` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    MP_TAC(ISPECL [`top:A topology`; `fs:num->A->complex`; `m:num`]
      CPRODUCT_TENSOR_CONTINUOUS_COMPACT_SUPPORT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sp:(num->A)->bool` STRIP_ASSUME_TAC o
      CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`top1:B topology`;
      `product_topology (0..m) (\j:num. (top:A topology))`;
      `th:B->num->A`;
      `\t:num->A. cproduct (0..m) (\j. (fs:num->A->complex) j (t j))`;
      `sp:(num->A)->bool`] HOMEOMORPHIC_MAP_COMPACT_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `c:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A locally constant real function whose support has compact closure        *)
(* is integrable for a Haar measure (through                                 *)
(* SPM_INTEGRABLE_CONT_SUPPORT of FLT/archsplitorbit.ml).                    *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_INTEGRABLE_LOCALLY_CONSTANT = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space) (w:A->real).
     haar_measure G top m0 /\
     compact_in top (top closure_of {x | ~(w x = &0)}) /\
     (!x. x IN topspace top
          ==> ?u. open_in top u /\ x IN u /\ !y. y IN u ==> w y = w x)
     ==> measure_real_integrable m0 w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `measure_integrable (m0:A measure_space) (\x. Cx(w x))`
  MP_TAC THENL
   [MATCH_MP_TAC SPM_INTEGRABLE_CONT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`top:A topology`; `top closure_of {x:A | ~(w x = &0)}`] THEN
    ASM_SIMP_TAC[OPEN_IMP_BOREL_IN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV; CX_INJ] THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `x:A` THEN
      REWRITE_TAC[CX_INJ; IN_CLOSURE_OF; IN_ELIM_THM] THEN MESON_TAC[]];
    REWRITE_TAC[measure_integrable] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; RE_CX; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The measures of the split prime: local_haar and semilocal_haar are Haar   *)
(* measures and GL2 of the completion is second countable.                   *)
(* ------------------------------------------------------------------------- *)

let LST_LOCAL_SETUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})
     ==> haar_measure
          (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          (general_linear_topology
            (fraction_ring(adic_completion_ring (ring_of_integers k) v))
            (adic_completion_field_topology (ring_of_integers k) v))
          (local_haar k v) /\
         second_countable
          (general_linear_topology
            (fraction_ring(adic_completion_ring (ring_of_integers k) v))
            (adic_completion_field_topology (ring_of_integers k) v)
           :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology) /\
         haar_measure (general_linear_group (completion_fibre (k,l) h v))
          (general_linear_topology (completion_fibre (k,l) h v)
            (product_topology (prime_fibre (k,l) h v)
              (\P. adic_completion_field_topology (ring_of_integers l) P)))
          (semilocal_haar (k,l) h v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(v = {ring_0 (ring_of_integers (k:A ring))})`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[LOCAL_HAAR; SEMILOCAL_HAAR] THEN
  MATCH_MP_TAC
    SECOND_COUNTABLE_GENERAL_LINEAR_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Section functions at a regular element of GL2 of the completion: for a    *)
(* compact set k0 there is a nonnegative integrable w1 whose integrals over  *)
(* the centralizer of c are 1 at every x with x^-1 c x in k0 (hypothesis (E) *)
(* of LST_ABSTRACT_CLAUSE1). From                                            *)
(* SECTION_FN_ON_EXISTS_LOCALLY_CONSTANT_ADIC_COMPLETION of                  *)
(* FLT/twistedorbital.ml at the indicator function of k0.                    *)
(* ------------------------------------------------------------------------- *)

let LST_IND_VEC = prove
 (`!p. ~((if p then vec 1 else (vec 0:real^1)) = vec 0) <=> p`,
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[VEC_EQ; ARITH_EQ]);;

let LST_SECTION_EXISTS_GEN = prove
 (`!(k:A ring) (v:A->bool) r G top
    (c:((num->A->bool)#(num->A->bool)->bool)^2^2) nu1.
     number_field k /\ prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0 k}) /\
     r = fraction_ring(adic_completion_ring (ring_of_integers k) v) /\
     G = general_linear_group r /\
     top = general_linear_topology r
             (adic_completion_field_topology (ring_of_integers k) v) /\
     c IN group_carrier G /\ gl2_regular_semisimple r c /\
     haar_measure (subgroup_generated G (group_centralizer G {c}))
       (subtopology top (group_centralizer G {c})) nu1
     ==> (!a b. a IN group_centralizer G {c} /\
                b IN group_centralizer G {c}
                ==> group_mul G a b = group_mul G b a) /\
         (!k0. compact_in top k0
               ==> ?w1. (!x. x IN group_carrier G ==> &0 <= w1 x) /\
                        measure_real_integrable (local_haar k v) w1 /\
                        (!x. x IN group_carrier G /\
                             group_mul G (group_mul G (group_inv G x) c) x
                             IN k0
                             ==> measure_real_integral nu1
                                   (\s. w1(group_mul G s x)) = &1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `c:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `k0:((num->A->bool)#(num->A->bool)->bool)^2^2->bool` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] LOCAL_HAAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS(GEN_REWRITE_RULE I [haar_measure] th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`;
    `c:((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `nu1:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space`;
    `\x:((num->A->bool)#(num->A->bool)->bool)^2^2.
        if x IN k0 then vec 1 else (vec 0:real^1)`]
    SECTION_FN_ON_EXISTS_LOCALLY_CONSTANT_ADIC_COMPLETION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LST_IND_VEC; IN_GSPEC] THEN
    ASM_SIMP_TAC[CLOSURE_OF_CLOSED_IN; COMPACT_IN_IMP_CLOSED_IN];
    ALL_TAC] THEN
  REWRITE_TAC[section_fn_on; LST_IND_VEC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `w1:((num->A->bool)#(num->A->bool)->bool)^2^2->real`
   STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w1:((num->A->bool)#(num->A->bool)->bool)^2^2->real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_MP_TAC
     (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
        HAAR_MEASURE_INTEGRABLE_LOCALLY_CONSTANT) th)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]]);;

(* The same with the group and the topology written out (the form used in   *)
(* the proof of LS_SPLIT_TENSOR_GENERAL).                                    *)

let LST_SECTION_EXISTS =
  (GENL [`k:A ring`; `v:A->bool`] o REWRITE_RULE[] o ISPECL
   [`k:A ring`; `v:A->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
    `general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `general_linear_topology
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
      (adic_completion_field_topology (ring_of_integers k) v)
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`])
  LST_SECTION_EXISTS_GEN;;

(* ------------------------------------------------------------------------- *)
(* The fibre integral of the pure tensor of a list ql of length n + 2 in the *)
(* form that LST_ABSTRACT_CLAUSE1 asks for (last coordinate determined by    *)
(* the others and the point z): it is the iterated convolution of the        *)
(* functions of BUTLAST ql with that of LAST ql                              *)
(* (PI_MEASURE_TENSOR_FIBRE_INTEGRAL). And the iterated                      *)
(* cbd_local_convolution is that iterated convolution for GL2 of the         *)
(* completion with local_haar.                                               *)
(* ------------------------------------------------------------------------- *)

let PI_MEASURE_TENSOR_FIBRE_INTEGRAL_LIST = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space) (fq:K->A->complex)
    (ql:K list) n.
     haar_measure G top m0 /\ second_countable top /\
     LENGTH ql = n + 2 /\
     (!q. MEM q ql
          ==> continuous_map (top,euclidean) (fq q) /\
              ?s. compact_in top s /\
                  !x. x IN topspace top /\ ~(x IN s) ==> fq q x = Cx(&0))
     ==> !z. z IN group_carrier G
             ==> measure_integral (pi_measure n m0)
                  (\c. cproduct (0..SUC n)
                         (\j. fq (EL j ql)
                                (if j = SUC n
                                 then group_mul G
                                       (group_inv G
                                         (ITLIST (group_mul G)
                                            (list_of_seq c (n + 1))
                                            (group_id G))) z
                                 else c j))) =
                 ITLIST
                  (\q acc x.
                     if x IN group_carrier G
                     then measure_integral m0
                           (\y. fq q y *
                                acc (group_mul G (group_inv G y) x))
                     else Cx(&0)) (BUTLAST ql) (fq (LAST ql)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP BUTLAST_LAST_EL th) in
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 4 ths; el 5 ths; SYM(el 3 ths)]) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `fq:K->A->complex`; `(fq:K->A->complex) (LAST ql)`]
    PI_MEASURE_TENSOR_FIBRE_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `BUTLAST (ql:K list)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_SUB] THEN MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `z:A` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; LE_0] THEN BINOP_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= n ==> ~(j = SUC n)`];
    ASM_REWRITE_TAC[]]);;

let LST_CONVOLUTION_ITLIST = prove
 (`!(k:A ring) (v:A->bool)
    (fq:K->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) ql g1.
     ITLIST (\q acc. cbd_local_convolution k v (fq q) acc) ql g1 =
     ITLIST
      (\q acc x.
         if x IN group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))
         then measure_integral (local_haar k v)
               (\y. fq q y *
                    acc (group_mul
                          (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers k) v)))
                          (group_inv
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                  (ring_of_integers k) v))) y) x))
         else Cx(&0)) ql g1`,
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; cbd_local_convolution; GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Small facts for the assembly: the three properties of a local test        *)
(* function in the shape of CPRODUCT_TENSOR_TEST_FN_TRANSPORT; the carrier   *)
(* of a group with a Haar measure is the space of its topology; an element   *)
(* that is a twisted norm is conjugate to a twisted norm (by the identity).  *)
(* ------------------------------------------------------------------------- *)

let LST_LOCAL_TEST_FN_FACTS = prove
 (`!(k:A ring) (v:A->bool) f.
     is_local_test_fn k v f
     ==> (!x. x IN topspace
                    (general_linear_topology
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v))
                      (adic_completion_field_topology (ring_of_integers k) v))
              ==> ?u. open_in
                       (general_linear_topology
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))
                         (adic_completion_field_topology
                           (ring_of_integers k) v)) u /\
                      x IN u /\ !y. y IN u ==> f y = f x) /\
         continuous_map
          (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers k) v))
             (adic_completion_field_topology (ring_of_integers k) v),
           euclidean) f /\
         ?s. compact_in
              (general_linear_topology
                (fraction_ring(adic_completion_ring (ring_of_integers k) v))
                (adic_completion_field_topology (ring_of_integers k) v)) s /\
             !x. x IN topspace
                       (general_linear_topology
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))
                         (adic_completion_field_topology
                           (ring_of_integers k) v)) /\
                 ~(x IN s)
                 ==> f x = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP LST_LOCAL_TEST_FN_CONT th]) THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let HAAR_MEASURE_TOPSPACE = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space).
     haar_measure G top m0 ==> topspace top = group_carrier G`,
  SIMP_TAC[haar_measure; topological_group]);;

let SIGMA_NORM_POW_CONJ_EXISTS = prove
 (`!(G1:B group) (sm:B->B) m (d0:B) (x:B).
     x IN group_carrier G1 /\ d0 IN group_carrier G1 /\
     sigma_norm_pow G1 sm m d0 = x
     ==> ?d y. d IN group_carrier G1 /\ y IN group_carrier G1 /\
               x = group_mul G1 (group_inv G1 y)
                     (group_mul G1 (sigma_norm_pow G1 sm m d) y)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`d0:B`; `group_id G1:B`] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Clause (1) of are_matching_on in the abstract for a pure tensor: the      *)
(* setting of LST_ABSTRACT_CLAUSE1 with psi the tensor of the functions      *)
(* fs j (j <= SUC n) in the coordinates th, each continuous with compact     *)
(* support, and f the fibre integral of the tensor.                          *)
(* ------------------------------------------------------------------------- *)

let LST_TENSOR_CLAUSE1 = prove
 (`!(G1:B group) (top1:B topology) (m1:B measure_space)
    (G:A group) (top:A topology) (m0:A measure_space) n
    (th:B->num->A) (sm:B->B) (jm:A->B)
    (psi:B->complex) (fs:num->A->complex)
    (f:A->complex) (d:B) (c:A) (y:B)
    (nu1:A measure_space) (nu2:B measure_space) (wt:B->real) (w:A->real).
     haar_measure G top m0 /\ second_countable top /\
     haar_measure G1 top1 m1 /\
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     homeomorphic_map (top1,product_topology (0..SUC n) (\j. top)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     pushforward_measure th
       (cartesian_product (0..SUC n) (\j. group_carrier G)) m1 =
     pi_measure (SUC n) m0 /\
     (!s j. s IN group_carrier G /\ j <= SUC n
            ==> jm s IN group_carrier G1 /\ th (jm s) j = s) /\
     (!j. j <= SUC n
          ==> continuous_map (top,euclidean) (fs j) /\
              ?s. compact_in top s /\
                  !x. x IN topspace top /\ ~(x IN s) ==> fs j x = Cx(&0)) /\
     (!x. x IN group_carrier G1
          ==> psi x = cproduct (0..SUC n) (\j. fs j (th x j))) /\
     (!z. z IN group_carrier G
          ==> f z =
              measure_integral (pi_measure n m0)
               (\t. cproduct (0..SUC n)
                     (\j. fs j
                           (if j = SUC n
                            then group_mul G
                                  (group_inv G (ITLIST (group_mul G)
                                     (list_of_seq t (n + 1)) (group_id G))) z
                            else t j)))) /\
     d IN group_carrier G1 /\ c IN group_carrier G /\
     y IN group_carrier G1 /\
     jm c = group_mul G1 (group_inv G1 y)
              (group_mul G1 (sigma_norm_pow G1 sm (n + 2) d) y) /\
     (!a b. a IN group_centralizer G {c} /\ b IN group_centralizer G {c}
            ==> group_mul G a b = group_mul G b a) /\
     haar_measure (subgroup_generated G (group_centralizer G {c}))
       (subtopology top (group_centralizer G {c})) nu1 /\
     haar_measure
       (subgroup_generated G1
         {t | t IN group_carrier G1 /\
              group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) = d})
       (subtopology top1
         {t | t IN group_carrier G1 /\
              group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) = d})
       nu2 /\
     twisted_coupled G1 jm y nu1 nu2 /\
     (!k. compact_in top k
          ==> ?w1. (!h. h IN group_carrier G ==> &0 <= w1 h) /\
                   measure_real_integrable m0 w1 /\
                   (!h. h IN group_carrier G /\
                        group_mul G (group_mul G (group_inv G h) c) h IN k
                        ==> measure_real_integral nu1
                              (\s. w1(group_mul G s h)) = &1)) /\
     twisted_section_fn_on G1 top1 sm d nu2 psi wt /\
     section_fn_on G top c nu1 f w
     ==> measure_integral m1
          (\x. wt x %
               psi (group_mul G1 (group_inv G1 x) (group_mul G1 d (sm x)))) =
         measure_integral m0
          (\x. w x % f (group_mul G (group_inv G x) (group_mul G c x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_TOPSPACE THEN
    EXISTS_TAC `m0:A measure_space` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> (jm:A->B) s IN group_carrier G1 /\ (th:B->num->A) (jm s) 0 = s`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:A`; `0`]) THEN
    ASM_REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `fs:num->A->complex`; `SUC n`]
    CPRODUCT_TENSOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `sp:(num->A)->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`G1:B group`; `top1:B topology`; `m1:B measure_space`;
    `G:A group`; `top:A topology`; `m0:A measure_space`; `n:num`;
    `th:B->num->A`; `sm:B->B`; `jm:A->B`; `psi:B->complex`;
    `\t:num->A. cproduct (0..SUC n) (\j. (fs:num->A->complex) j (t j))`;
    `sp:(num->A)->bool`; `f:A->complex`; `d:B`; `c:A`; `y:B`;
    `nu1:A measure_space`; `nu2:B measure_space`; `wt:B->real`;
    `w:A->real`] LST_ABSTRACT_CLAUSE1) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the split prime for the tensor rule in one lemma: the Haar   *)
(* measures (LST_LOCAL_SETUP), the datum (LST_SPLIT_DATUM), the function psi *)
(* of the statement in the coordinates th, continuity and compact support of *)
(* the local functions along the list, the iterated convolution as the fibre *)
(* integral of the tensor (PI_MEASURE_TENSOR_FIBRE_INTEGRAL_LIST) and the    *)
(* test function conjunct (CPRODUCT_TENSOR_TEST_FN_TRANSPORT).               *)
(* ------------------------------------------------------------------------- *)

let LST_SPLIT_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
    (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->((num->A->bool)#(num->A->bool)->bool))
    (qs:(B->bool)list)
    (fq:(B->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) n
    (th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->num->((num->A->bool)#(num->A->bool)->bool)^2^2)
    (sm:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
    (jm:((num->A->bool)#(num->A->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
    (psi:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     (!q. q IN prime_fibre (k,l) h v
          ==> ring_isomorphism
                (fraction_ring(adic_completion_ring (ring_of_integers l) q),
                 fraction_ring(adic_completion_ring (ring_of_integers k) v))
                (iso q) /\
              (!a. a IN ring_carrier
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))
                   ==> iso q (adic_completion_field_hom
                               (ring_of_integers k,ring_of_integers l) h v q
                               a) = a)) /\
     set_of_list qs = prime_fibre (k,l) h v /\
     PAIRWISE (\q q'. ~(q = q')) qs /\
     (!i. i + 1 < LENGTH qs ==> IMAGE sg (EL (i + 1) qs) = EL i qs) /\
     (!q. q IN prime_fibre (k,l) h v ==> is_local_test_fn k v (fq q)) /\
     extension_degree (k,l) h = n + 2 /\
     th = (\g0. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\x. iso (EL j qs) (x (EL j qs))) g0)) /\
     sm = ring_matrix_map (sigma_tensor (k,l) h v sg) /\
     jm = ring_matrix_map (completion_fibre_hom (k,l) h v) /\
     psi = (\x. if x IN group_carrier
                         (general_linear_group (completion_fibre (k,l) h v))
                then cproduct (prime_fibre (k,l) h v)
                       (\q. fq q (ring_matrix_map (iso q)
                                   (ring_matrix_map (\y. y q) x)))
                else Cx(&0))
     ==> haar_measure
          (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          (general_linear_topology
            (fraction_ring(adic_completion_ring (ring_of_integers k) v))
            (adic_completion_field_topology (ring_of_integers k) v))
          (local_haar k v) /\
         second_countable
          (general_linear_topology
            (fraction_ring(adic_completion_ring (ring_of_integers k) v))
            (adic_completion_field_topology (ring_of_integers k) v)
           :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology) /\
         haar_measure (general_linear_group (completion_fibre (k,l) h v))
          (general_linear_topology (completion_fibre (k,l) h v)
            (product_topology (prime_fibre (k,l) h v)
              (\P. adic_completion_field_topology (ring_of_integers l) P)))
          (semilocal_haar (k,l) h v) /\
         group_isomorphism
          (general_linear_group (completion_fibre (k,l) h v),
           product_group (0..SUC n)
            (\j. general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v)))) th /\
         homeomorphic_map
          (general_linear_topology (completion_fibre (k,l) h v)
             (product_topology (prime_fibre (k,l) h v)
               (\P. adic_completion_field_topology (ring_of_integers l) P)),
           product_topology (0..SUC n)
            (\j. general_linear_topology
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v))
                  (adic_completion_field_topology (ring_of_integers k) v)))
          th /\
         (!x. x IN group_carrier
                    (general_linear_group (completion_fibre (k,l) h v))
              ==> sm x IN group_carrier
                            (general_linear_group
                              (completion_fibre (k,l) h v)) /\
                  !j. j <= SUC n
                      ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
         (!s j. s IN group_carrier
                      (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) v))) /\
                j <= SUC n
                ==> jm s IN group_carrier
                              (general_linear_group
                                (completion_fibre (k,l) h v)) /\
                    th (jm s) j = s) /\
         pushforward_measure th
          (cartesian_product (0..SUC n)
            (\j. group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))))
          (semilocal_haar (k,l) h v) =
         pi_measure (SUC n) (local_haar k v) /\
         (!x. x IN group_carrier
                    (general_linear_group (completion_fibre (k,l) h v))
              ==> psi x = cproduct (0..SUC n) (\j. fq (EL j qs) (th x j))) /\
         (!j. j <= SUC n
              ==> continuous_map
                   (general_linear_topology
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v))
                      (adic_completion_field_topology (ring_of_integers k) v),
                    euclidean) (fq (EL j qs)) /\
                  ?s. compact_in
                       (general_linear_topology
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))
                         (adic_completion_field_topology
                           (ring_of_integers k) v)) s /\
                      !x. x IN topspace
                                (general_linear_topology
                                  (fraction_ring
                                    (adic_completion_ring
                                      (ring_of_integers k) v))
                                  (adic_completion_field_topology
                                    (ring_of_integers k) v)) /\
                          ~(x IN s)
                          ==> fq (EL j qs) x = Cx(&0)) /\
         (!z. z IN group_carrier
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
              ==> ITLIST (\q acc. cbd_local_convolution k v (fq q) acc)
                         (BUTLAST qs) (fq (LAST qs)) z =
                  measure_integral (pi_measure n (local_haar k v))
                   (\t. cproduct (0..SUC n)
                         (\j. fq (EL j qs)
                               (if j = SUC n
                                then group_mul
                                      (general_linear_group
                                        (fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers k) v)))
                                      (group_inv
                                        (general_linear_group
                                          (fraction_ring
                                            (adic_completion_ring
                                              (ring_of_integers k) v)))
                                        (ITLIST
                                          (group_mul
                                            (general_linear_group
                                              (fraction_ring
                                                (adic_completion_ring
                                                  (ring_of_integers k) v))))
                                          (list_of_seq t (n + 1))
                                          (group_id
                                            (general_linear_group
                                              (fraction_ring
                                                (adic_completion_ring
                                                  (ring_of_integers k)
                                                  v)))))) z
                                else t j)))) /\
         is_semilocal_test_fn (k,l) h v psi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  LST_FLIP_TAC "th" THEN LST_FLIP_TAC "sm" THEN LST_FLIP_TAC "jm" THEN
  LST_FLIP_TAC "psi" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    LST_LOCAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->((num->A->bool)#(num->A->bool)->bool)`;
    `qs:(B->bool)list`; `n:num`;
    `th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->num->((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `sm:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `jm:((num->A->bool)#(num->A->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`]
    LST_SPLIT_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `qs:(B->bool)list`; `n:num`] LST_QS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "psi" THEN ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
     [`qs:(B->bool)list`; `SUC n`; rand(rator(lhs w)); rand(lhs w)]
     CPRODUCT_LIST_ENUMERATION)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    EXPAND_TAC "th" THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0;
                    RING_MATRIX_MAP_RING_MATRIX_MAP];
    DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC LST_LOCAL_TEST_FN_CONT THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
    REWRITE_TAC[LST_CONVOLUTION_ITLIST] THEN
    GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV) [EQ_SYM_EQ] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] PI_MEASURE_TENSOR_FIBRE_INTEGRAL_LIST)
      th)) THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC LST_LOCAL_TEST_FN_CONT THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[is_semilocal_test_fn; LET_DEF; LET_END_DEF] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] CPRODUCT_TENSOR_TEST_FN_TRANSPORT) th)) THEN
    EXISTS_TAC
     `\j. (fq:(B->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2
              ->complex) (EL j qs)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC LST_LOCAL_TEST_FN_FACTS THEN
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
      EVERY_ASSUM(fun th ->
        try SUBST1_TAC(MATCH_MP HAAR_MEASURE_TOPSPACE th)
        with Failure _ -> ALL_TAC) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The two clauses of are_matching_on in the proof of the general tensor     *)
(* rule LS_SPLIT_TENSOR_GENERAL below as tactics of their own: in the        *)
(* context of that proof (n with extension_degree (k,l) h = n + 2, the       *)
(* abbreviations psi, sm, jm, th and the conclusions of LST_SPLIT_FACTS)     *)
(* clause (1) is LST_TENSOR_CLAUSE1 with LST_SECTION_EXISTS, and clause (2)  *)
(* is empty because every element is a twisted norm (LST_NORM_SURJ).         *)
(* ------------------------------------------------------------------------- *)

let LST_SPLIT_CLAUSE1_TAC =
  MAP_EVERY X_GEN_TAC
   [`d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `c:((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `nu1:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space`;
    `nu2:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
         measure_space`;
    `z:complex`; `z':complex`] THEN
  REWRITE_TAC[is_twisted_orbital_integral_on; is_orbital_integral_on] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`;
    `c:((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `nu1:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space`]
    LST_SECTION_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (completion_fibre (k:A ring,l:B ring) h v)
     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group`;
    `general_linear_topology (completion_fibre (k:A ring,l:B ring) h v)
      (product_topology (prime_fibre (k,l) h v)
        (\P. adic_completion_field_topology (ring_of_integers l) P))
     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology`;
    `semilocal_haar (k:A ring,l:B ring) h v`;
    `general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `general_linear_topology
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
      (adic_completion_field_topology (ring_of_integers k) v)
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
    `local_haar (k:A ring) v`; `n:num`;
    `th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->num->((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `sm:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `jm:((num->A->bool)#(num->A->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `psi:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
    `\j. (fq:(B->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2
             ->complex) (EL j qs)`;
    `ITLIST
      (\q acc. cbd_local_convolution (k:A ring) v
                ((fq:(B->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2
                     ->complex) q) acc)
      (BUTLAST qs) (fq (LAST qs))`;
    `d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `c:((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `nu1:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space`;
    `nu2:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
         measure_space`;
    `w:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->real`;
    `w':((num->A->bool)#(num->A->bool)->bool)^2^2->real`]
    LST_TENSOR_CLAUSE1) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

let LST_SPLIT_CLAUSE2_TAC =
  MAP_EVERY X_GEN_TAC
   [`c:((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `nu1:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space`;
    `z:complex`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`c:((num->A->bool)#(num->A->bool)->bool)^2^2`; `0`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_0]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`sm:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `jm:((num->A->bool)#(num->A->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `c:((num->A->bool)#(num->A->bool)->bool)^2^2`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] LST_NORM_SURJ)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`c:((num->A->bool)#(num->A->bool)->bool)^2^2`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN
     `d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
     STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_exists(rand(concl th)) &&
    fst(dest_var(fst(dest_exists(rand(concl th))))) = "d")) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  MATCH_MP_TAC SIGMA_NORM_POW_CONJ_EXISTS THEN
  EXISTS_TAC `d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* LS-T in the general form: for local test functions fq q at the primes q   *)
(* over a split prime v, listed as qs in the cyclic order of the Frobenius   *)
(* generator, the pure tensor on GL2 of the fibre ring is a semilocal test   *)
(* function and matches the iterated convolution of the fq q.                *)
(* ------------------------------------------------------------------------- *)

let LS_SPLIT_TENSOR_GENERAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
    (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->((num->A->bool)#(num->A->bool)->bool)) qs
    (fq:(B->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     (!q. q IN prime_fibre (k,l) h v
          ==> ring_isomorphism
                (fraction_ring(adic_completion_ring (ring_of_integers l) q),
                 fraction_ring(adic_completion_ring (ring_of_integers k) v))
                (iso q) /\
              (!a. a IN ring_carrier
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))
                   ==> iso q (adic_completion_field_hom
                               (ring_of_integers k,ring_of_integers l) h v q
                               a) = a)) /\
     set_of_list qs = prime_fibre (k,l) h v /\
     PAIRWISE (\q q'. ~(q = q')) qs /\
     (!i. i + 1 < LENGTH qs ==> IMAGE sg (EL (i + 1) qs) = EL i qs) /\
     (!q. q IN prime_fibre (k,l) h v ==> is_local_test_fn k v (fq q))
     ==> is_semilocal_test_fn (k,l) h v
           (\x. if x IN group_carrier
                         (general_linear_group(completion_fibre (k,l) h v)
                          :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)
                            ^2^2)group)
                then cproduct (prime_fibre (k,l) h v)
                       (\q. fq q (ring_matrix_map (iso q)
                                   (ring_matrix_map (\y. y q) x)))
                else Cx(&0)) /\
         are_matching_local (k,l) h v sg
           (\x. if x IN group_carrier
                         (general_linear_group(completion_fibre (k,l) h v)
                          :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)
                            ^2^2)group)
                then cproduct (prime_fibre (k,l) h v)
                       (\q. fq q (ring_matrix_map (iso q)
                                   (ring_matrix_map (\y. y q) x)))
                else Cx(&0))
           (ITLIST (\q acc. cbd_local_convolution k v (fq q) acc)
                   (BUTLAST qs) (fq (LAST qs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
  THEN
  SUBGOAL_THEN `?n. extension_degree (k:A ring,l:B ring) h = n + 2`
  (X_CHOOSE_TAC `n:num`) THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    MESON_TAC[ARITH_RULE `2 <= d ==> d = (d - 2) + 2`];
    ALL_TAC] THEN
  ABBREV_TAC
   `psi =
    \x. if x IN group_carrier
                 (general_linear_group(completion_fibre (k,l) h v)
                  :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
                   group)
        then cproduct (prime_fibre (k:A ring,l:B ring) h v)
               (\q. (fq:(B->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2
                        ->complex) q
                     (ring_matrix_map
                       ((iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                             ->((num->A->bool)#(num->A->bool)->bool)) q)
                       (ring_matrix_map (\y. y q) x)))
        else Cx(&0)` THEN
  REWRITE_TAC[are_matching_local; are_matching_on; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `sm = ring_matrix_map (sigma_tensor (k:A ring,l:B ring) h v sg)
         :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
          ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  ABBREV_TAC
   `jm = ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h v)
         :((num->A->bool)#(num->A->bool)->bool)^2^2
          ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  ABBREV_TAC
   `th = \g0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
           RESTRICTION (0..SUC n)
            (\j. ring_matrix_map
                   (\x. (iso:(B->bool)
                              ->((num->B->bool)#(num->B->bool)->bool)
                              ->((num->A->bool)#(num->A->bool)->bool))
                         (EL j qs) (x (EL j qs))) g0)` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->((num->A->bool)#(num->A->bool)->bool)`;
    `qs:(B->bool)list`;
    `fq:(B->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `n:num`;
    `th:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->num->((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `sm:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `jm:((num->A->bool)#(num->A->bool)->bool)^2^2
        ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;
    `psi:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`]
    LST_SPLIT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [LST_SPLIT_CLAUSE1_TAC; LST_SPLIT_CLAUSE2_TAC]);;

(* ========================================================================= *)
(* Part 5. Matching depends on the functions only through their values on    *)
(* the groups.                                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A (twisted) orbital integral of psi at d depends on psi only through its  *)
(* values on the group, when the measure lives on the group and the          *)
(* twisting map preserves it.                                                *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_CARRIER = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space).
     haar_measure G top m0 ==> measure_carrier m0 = group_carrier G`,
  SIMP_TAC[haar_measure; left_invariant_measure]);;

let IS_TWISTED_ORBITAL_INTEGRAL_ON_EQ_ON_GROUP = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (mu0:A measure_space)
    (nu:A measure_space) (psi:A->real^N) (psi':A->real^N) (v:real^N).
     measure_carrier mu0 = group_carrier G /\ d IN group_carrier G /\
     (!x. x IN group_carrier G ==> s x IN group_carrier G) /\
     (!x. x IN group_carrier G ==> psi' x = psi x)
     ==> (is_twisted_orbital_integral_on G top s d mu0 nu psi' v <=>
          is_twisted_orbital_integral_on G top s d mu0 nu psi v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (psi':A->real^N)
              (group_mul G (group_inv G x) (group_mul G d (s x))) =
            psi (group_mul G (group_inv G x) (group_mul G d (s x)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  REWRITE_TAC[is_twisted_orbital_integral_on; twisted_section_fn_on] THEN
  AP_TERM_TAC THEN ABS_TAC THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_SIMP_TAC[];
    AP_TERM_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m (f:A->real^N) = measure_integral m f'`) THEN
    ASM_SIMP_TAC[]]);;

let IS_ORBITAL_INTEGRAL_ON_EQ_ON_GROUP = prove
 (`!(G:A group) (top:A topology) (d:A) (mu0:A measure_space)
    (nu:A measure_space) (psi:A->real^N) (psi':A->real^N) (v:real^N).
     measure_carrier mu0 = group_carrier G /\ d IN group_carrier G /\
     (!x. x IN group_carrier G ==> psi' x = psi x)
     ==> (is_orbital_integral_on G top d mu0 nu psi' v <=>
          is_orbital_integral_on G top d mu0 nu psi v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
  MATCH_MP_TAC IS_TWISTED_ORBITAL_INTEGRAL_ON_EQ_ON_GROUP THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement of the interface.                                           *)
(* ------------------------------------------------------------------------- *)

let ARE_MATCHING_ON_EQ_ON_GROUP = prove
 (`!(rk:A ring) topk (rl:B ring) topl (j:A->B) (s:B->B) (n:num)
    (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (ph:B^2^2->complex) (ph':B^2^2->complex)
    (f:A^2^2->complex) (f':A^2^2->complex).
     haar_measure (general_linear_group rl)
                  (general_linear_topology rl topl) mul /\
     haar_measure (general_linear_group rk)
                  (general_linear_topology rk topk) muk /\
     ring_homomorphism (rl,rl) s /\
     (!x. x IN group_carrier(general_linear_group rl) ==> ph' x = ph x) /\
     (!x. x IN group_carrier(general_linear_group rk) ==> f' x = f x)
     ==> (are_matching_on rk topk rl topl j s n mul muk ph' f' <=>
          are_matching_on rk topk rl topl j s n mul muk ph f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP HAAR_MEASURE_CARRIER)) THEN
  SUBGOAL_THEN
   `!x:B^2^2. x IN group_carrier (general_linear_group rl)
              ==> ring_matrix_map (s:B->B) x IN
                  group_carrier (general_linear_group rl)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[are_matching_on; LET_DEF; LET_END_DEF] THEN
  BINOP_TAC THEN REPEAT(AP_TERM_TAC THEN ABS_TAC) THENL
   [ASM_CASES_TAC `(d:B^2^2) IN group_carrier (general_linear_group rl)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(c:A^2^2) IN group_carrier (general_linear_group rk)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group (rl:B ring):(B^2^2)group`;
      `general_linear_topology (rl:B ring) topl:(B^2^2)topology`;
      `ring_matrix_map (s:B->B):B^2^2->B^2^2`; `d:B^2^2`;
      `mul:(B^2^2)measure_space`; `nu2:(B^2^2)measure_space`;
      `ph:B^2^2->complex`; `ph':B^2^2->complex`; `v':complex`]
      IS_TWISTED_ORBITAL_INTEGRAL_ON_EQ_ON_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group (rk:A ring):(A^2^2)group`;
      `general_linear_topology (rk:A ring) topk:(A^2^2)topology`;
      `c:A^2^2`; `muk:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
      `f:A^2^2->complex`; `f':A^2^2->complex`; `v:complex`]
      IS_ORBITAL_INTEGRAL_ON_EQ_ON_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ASM_CASES_TAC `(c:A^2^2) IN group_carrier (general_linear_group rk)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group (rk:A ring):(A^2^2)group`;
      `general_linear_topology (rk:A ring) topk:(A^2^2)topology`;
      `c:A^2^2`; `muk:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
      `f:A^2^2->complex`; `f':A^2^2->complex`; `v:complex`]
      IS_ORBITAL_INTEGRAL_ON_EQ_ON_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_split_tensor_saved_interface;;
type_invention_error := cbd_split_tensor_saved_tie;;

