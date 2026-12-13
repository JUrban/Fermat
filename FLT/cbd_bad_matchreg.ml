(* ========================================================================= *)
(* cbd_bad_matchreg.ml -- the matching functions at the non-split bad places *)
(* of GL2 (Langlands-Tunnell): theorem A, a matching function for the test   *)
(* functions supported near a point whose twisted norm is regular            *)
(* semisimple.                                                               *)
(*                                                                           *)
(* Main theorem:                                                             *)
(*                                                                           *)
(*   MATCH_REGULAR   for a cyclic pair of local fields of degree 2 or 3 and  *)
(*                   d0 in GL2(rl) with regular semisimple twisted norm      *)
(*                   there is an open set u containing d0 such that every    *)
(*                   test function ph on GL2(rl) that vanishes off u has a   *)
(*                   matching test function f on GL2(rk) (are_matching_on).  *)
(*                                                                           *)
(* Method.                                                                   *)
(* After a sigma-conjugation by y (CBDA_NORM_BASE: the companion matrix of   *)
(* the trace and the determinant of the norm) the base point d1 has norm     *)
(* jm c0 with c0 regular in GL2(rk). The slice of cbd_bad_slice.ml           *)
(* (REGULAR_SLICE_CHART, REGULAR_SLICE_SEPARATION) parametrizes a            *)
(* neighbourhood of d1 by x^-1 (jm u * d1) s(x), u in an open part wt of     *)
(* the centralizer T of c0. The descent of cbd_bad_descent.ml along H = jm   *)
(* T, which is commutative, gives the twisted orbital integral of ph at jm   *)
(* u * d1, for any Haar measure nu2 of H, as (eta(V) / nu2(V)) psi(jm u):    *)
(* psi is the fibre integral of ph, V a compact open subgroup of H, eta a    *)
(* Haar measure of H (CBDA_DESCENT_COMMUTATIVE: the section function is      *)
(* 1_V / nu2(V)). The function f on GL2(rk) lives on the box of conjugates   *)
(* h^-1 (u^n c0) h,                                                          *)
(* h in GL2(O), u in wt, where f = q u = (eta(V) / muk(GL2(O))) psi(jm u)    *)
(* (CBDA_BOX_FUNCTION; the n-th root of cbd_bad_root.ml makes the box open,  *)
(* CBDA_TORUS_ROOT and CBDA_BOX_CHART). ORBITAL_INTEGRAL_BOX computes its    *)
(* orbital integrals, and the coupling of the measures gives nu2(V) = nu1(T  *)
(* meet GL2(O)) (CBDA_COUPLED_VALUE), hence the equality of the two          *)
(* integrals (CBDA_REGULAR_TRANSFER).                                        *)
(* ARE_MATCHING_ON_REPRESENTATIVES with the base triples (jm u * d1, u^n c0, *)
(* 1) finishes (CBDA_MATCH_REGULAR_BASE, MATCH_REGULAR).                     *)
(*                                                                           *)
(* The test function is not transported by the sigma-conjugation (the        *)
(* representatives absorb it; only the neighbourhood is pulled back), and    *)
(* neither existence nor uniqueness of a Haar measure on H is used (if H     *)
(* has no Haar measure, f = 0 matches).                                      *)
(*                                                                           *)
(* The file needs cbd_bad_descent.ml, cbd_bad_orbcalc.ml and                 *)
(* cbd_bad_root.ml, and cbd_bad_localpair.ml, cbd_bad_normclass.ml and       *)
(* cbd_bad_slice.ml.                                                         *)
(* ========================================================================= *)

let cbd_bad_matchreg_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_bad_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_localpair.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_root.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_normclass.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_descent.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_orbcalc.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_slice.ml";;
type_invention_error := true;;
let cbd_bad_matchreg_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Folding of the abbreviations of the setting. The lemmas below are stated  *)
(* with variables gk, gl, tk, tl, jm, sm for the two groups GL2, their       *)
(* topologies and the entrywise maps of j and s, tied to the pair by         *)
(* hypotheses "general_linear_group rk = gk" and so on; CBDA_FOLD_TAC        *)
(* rewrites the goal with these hypotheses (an instance of a theorem of      *)
(* another file is brought into the form of the lemmas by it). The names oe, *)
(* orr, hh, xz are abbreviations (ABBREV_TAC) of tubes and of the image of   *)
(* GL2(rk) in some proofs and are folded as well.                            *)
(* ------------------------------------------------------------------------- *)

let cbda_fold_names =
  ["gk"; "gl"; "tk"; "tl"; "jm"; "sm"; "oe"; "orr"; "hh"; "xz"];;

let CBDA_FOLD_TAC : tactic =
  fun (asl,w) ->
    let ok th =
      let c = concl th in
      is_eq c && is_var(rand c) && not(is_var(lhand c)) &&
      mem (fst(dest_var(rand c))) cbda_fold_names in
    REWRITE_TAC (filter ok (map snd asl)) (asl,w);;

(* CBDA_USE lab tms atac: the assumption labelled lab, specialized to tms,   *)
(* as an antecedent of the goal; its own antecedent (if any) is proved by    *)
(* atac. (ASM_REWRITE_TAC would rewrite an instance of an assumption that is *)
(* an implication to T.)                                                     *)

let CBDA_USE (lab:string) (tms:term list) (atac:tactic) : tactic =
  USE_THEN lab (fun th ->
    let th1 = ISPECL tms th in
    if is_imp(concl th1)
    then MP_TAC th1 THEN ANTS_TAC THENL [atac; ALL_TAC]
    else MP_TAC th1);;

(* CBDA_ASM_SIMP_TAC: ASM_SIMP_TAC without the assumptions that have a     *)
(* conjunct "x = t" in their conclusion with x universally quantified in     *)
(* the assumption (injectivity and separation statements such as             *)
(* "!c c'. ... /\ jm c = jm c' ==> c = c'"): as conditional rewrites they    *)
(* match every term of that type, and the search for their conditions makes  *)
(* the simplifier very slow.                                                 *)

let CBDA_ASM_SIMP_TAC (thl:thm list) : tactic =
  fun (asl,w) ->
    let bad th =
      let vs,c = strip_forall(concl th) in
      let c' = if is_imp c then rand c else c in
      exists (fun t -> is_eq t && is_var(lhand t) && mem (lhand t) vs)
             (conjuncts c') in
    SIMP_TAC (filter (not o bad) (map snd asl) @ thl) (asl,w);;

(* CBDA_FLIP_LAST_RULE: from |- !x. p x ==> a1 /\ ... /\ ak /\ l = r to   *)
(* |- !x. p x ==> a1 /\ ... /\ ak /\ r = l (flat). A chart statement        *)
(* "d = b d * ..." with the variable on the left is a looping conditional    *)
(* rewrite for ASM_SIMP_TAC when it is an assumption; the reversed form is   *)
(* harmless.                                                                 *)

let CBDA_FLIP_LAST_RULE (th:thm) : thm =
  let v,bod = dest_forall(concl th) in
  let cs = CONJUNCTS(UNDISCH(SPEC v th)) in
  let th2 = end_itlist CONJ (butlast cs @ [SYM(last cs)]) in
  GEN v (DISCH (lhand bod) th2);;

(* ------------------------------------------------------------------------- *)
(* Test functions.                                                           *)
(* ------------------------------------------------------------------------- *)

(* The support of a test function is open, closed and compact.               *)

let CBDA_TEST_FN_SUPPORT = prove
 (`!(top:A topology) (f:A->complex).
     is_test_fn_on top f
     ==> open_in top {x | x IN topspace top /\ ~(f x = Cx(&0))} /\
         closed_in top {x | x IN topspace top /\ ~(f x = Cx(&0))} /\
         compact_in top {x | x IN topspace top /\ ~(f x = Cx(&0))}`,
  EVERY
   [REPEAT GEN_TAC THEN REWRITE_TAC[is_test_fn_on] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lc")
      (X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC));
    SUBGOAL_THEN
     `open_in top {x:A | x IN topspace top /\ ~(f x = Cx(&0))} /\
      open_in top {x:A | x IN topspace top /\ f x = Cx(&0)}`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
      REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN X_GEN_TAC `x:A` THEN
      STRIP_TAC THEN
      CBDA_USE "lc" [`x:A`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `v:A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vc")))) THEN
      EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      CBDA_USE "vc" [`y:A`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `open_in top (v:A->bool)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `closed_in top {x:A | x IN topspace top /\ ~(f x = Cx(&0))}`
    ASSUME_TAC THENL
     [REWRITE_TAC[closed_in; SUBSET_RESTRICT] THEN
      SUBGOAL_THEN
       `topspace top DIFF {x:A | x IN topspace top /\ ~(f x = Cx(&0))} =
        {x | x IN topspace top /\ f x = Cx(&0)}`
      SUBST1_TAC THENL [SET_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `c:A->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* A function that vanishes off a compact set and is locally constant at     *)
(* the points of that set is a test function.                                *)

let CBDA_TEST_FN_COMPACT_LOCAL = prove
 (`!(top:A topology) (f:A->complex) k.
     hausdorff_space top /\ compact_in top k /\
     (!x. x IN topspace top /\ ~(x IN k) ==> f x = Cx(&0)) /\
     (!x. x IN k
          ==> ?v. open_in top v /\ x IN v /\ !y. y IN v ==> f y = f x)
     ==> is_test_fn_on top f`,
  EVERY
   [REPEAT STRIP_TAC THEN REWRITE_TAC[is_test_fn_on];
    CONJ_TAC THENL
     [ALL_TAC; EXISTS_TAC `k:A->bool` THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(g:A) IN k` THENL [ASM_SIMP_TAC[]; ALL_TAC];
    EXISTS_TAC `topspace top DIFF k:A->bool` THEN
    ASM_SIMP_TAC[OPEN_IN_DIFF; OPEN_IN_TOPSPACE; COMPACT_IN_IMP_CLOSED_IN;
                 IN_DIFF] THEN
    ASM_MESON_TAC[]]);;

(* A locally constant function composed with a continuous map is locally    *)
(* constant.                                                                 *)

let CBDA_LOCALLY_CONSTANT_PREIMAGE = prove
 (`!(top:A topology) (top':B topology) (p:A->B) (f:B->complex) x.
     continuous_map (top,top') p /\ x IN topspace top /\
     (!g. g IN topspace top'
          ==> ?v. open_in top' v /\ g IN v /\ !g'. g' IN v ==> f g' = f g)
     ==> ?v. open_in top v /\ x IN v /\ !y. y IN v ==> f(p y) = f(p x)`,
  EVERY
   [REPEAT STRIP_TAC;
    SUBGOAL_THEN `(p:A->B) x IN topspace top'` ASSUME_TAC THENL
     [ASM_SMT_TAC[continuous_map]; ALL_TAC];
    FIRST_X_ASSUM(MP_TAC o SPEC `(p:A->B) x`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vc"))));
    EXISTS_TAC `{y:A | y IN topspace top /\ (p:A->B) y IN v}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top':B topology` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:A` THEN STRIP_TAC THEN USE_THEN "vc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A Haar measure and a left translation.                                    *)
(* ------------------------------------------------------------------------- *)

let CBDA_HAAR_TRANSLATE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (a:A) (v:A->bool).
     haar_measure G top m /\ a IN group_carrier G /\ v IN measure_finite m
     ==> {x | x IN group_carrier G /\ group_mul G a x IN v} IN
         measure_finite m /\
         measure_value m {x | x IN group_carrier G /\ group_mul G a x IN v} =
         measure_value m v`,
  EVERY
   [REPEAT GEN_TAC THEN STRIP_TAC;
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDOI_HAAR_MEASURE_FACTS);
    MP_TAC(ISPECL [`\y:A. group_mul G a y`; `group_carrier (G:A group)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(AP_THM (CONJUNCT2(CONJUNCT2(CONJUNCT2 th))) `v:A->bool`) THEN
      MP_TAC(AP_TERM `(IN) (v:A->bool):((A->bool)->bool)->bool`
               (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))));
    ASM_SIMP_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Regular semisimple elements under a field embedding.                      *)
(* ------------------------------------------------------------------------- *)

let CBDA_REGULAR_MAP = prove
 (`!(rk:A ring) (rl:B ring) (j:A->B) (c:A^2^2).
     field rk /\ field rl /\ ring_monomorphism (rk,rl) j /\
     c IN group_carrier(general_linear_group rk)
     ==> (gl2_regular_semisimple rl (ring_matrix_map j c) <=>
          gl2_regular_semisimple rk c)`,
  EVERY
   [REPEAT STRIP_TAC;
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM);
    SUBGOAL_THEN `ring_matrix rk (c:A^2^2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC];
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier rk ==> (j:A->B) x IN ring_carrier rl`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (rk,rl) (j:A->B)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC];
    ASM_SIMP_TAC[gl2_regular_semisimple; RING_MATRIX_TRACE_MAP;
                 RING_MATRIX_DET_MAP];
    MP_TAC(ISPECL [`rk:A ring`; `c:A^2^2`] RING_MATRIX_TRACE_IN_CARRIER) THEN
    MP_TAC(ISPECL [`rk:A ring`; `c:A^2^2`] RING_MATRIX_DET) THEN
    SPEC_TAC(`ring_matrix_det rk (c:A^2^2)`,`b:A`) THEN GEN_TAC THEN
    SPEC_TAC(`ring_matrix_trace rk (c:A^2^2)`,`a:A`) THEN GEN_TAC THEN
    REPEAT DISCH_TAC;
    SUBGOAL_THEN
     `ring_sub rl (ring_pow rl ((j:A->B) a) 2)
                  (ring_mul rl (ring_of_num rl 4) (j b)) =
      j(ring_sub rk (ring_pow rk a 2) (ring_mul rk (ring_of_num rk 4) b))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                     MATCH_MP RING_HOMOMORPHISM_POW th;
                     MATCH_MP RING_HOMOMORPHISM_MUL th;
                     MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                     RING_POW; RING_MUL; RING_OF_NUM]);
      ALL_TAC];
    MP_TAC(ISPECL
     [`rk:A ring`; `rl:B ring`; `j:A->B`;
      `ring_sub rk (ring_pow rk a 2)
                   (ring_mul rk (ring_of_num rk 4) b):A`]
     RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_POW; RING_MUL; RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* A radius in the value group below |n|^2.                                  *)
(* ------------------------------------------------------------------------- *)

let CBDA_RADIUS = prove
 (`!(k:A ring) (f:A->real) n.
     local_field_absolute_value k f /\ ring_char k = 0 /\ ~(n = 0)
     ==> ?r. &0 < r /\ r < f(ring_of_num k n) pow 2 /\
             ?c. c IN ring_carrier k /\ f c = r`,
  EVERY
   [REPEAT STRIP_TAC;
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE);
    MP_TAC(ISPEC `k:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A`);
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `t:A`]
      LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)));
    SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `local_uniformizer k (t:A)` THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[local_uniformizer;
        MATCH_MP CBDROOT_LOCAL_INTEGERS_CARRIER th]) THEN
      SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `&0 < (f:A->real)(ring_of_num k n) pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN
      MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `ring_of_num k n:A`]
        ABSOLUTE_VALUE_EQ_0) THEN
      MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `ring_of_num k n:A`]
        ABSOLUTE_VALUE_POS) THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN
      UNDISCH_TAC `ring_char (k:A ring) = 0` THEN
      REWRITE_TAC[RING_CHAR_EQ_0] THEN
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      ALL_TAC];
    MP_TAC(ISPECL [`(f:A->real) t`; `(f:A->real)(ring_of_num k n) pow 2`]
      REAL_ARCH_POW_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:num`);
    EXISTS_TAC `(f:A->real) t pow m` THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    EXISTS_TAC `ring_pow k (t:A) m` THEN ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* The root of cbd_bad_root.ml with its equivariance, in one statement.      *)
(* ------------------------------------------------------------------------- *)

let CBDA_ROOT = prove
 (`!(rl:B ring) (fl:B->real) (n:num) (r:real).
     local_field_absolute_value rl fl /\ ring_char rl = 0 /\
     (n = 2 \/ n = 3) /\ &0 < r /\ r < fl(ring_of_num rl n) pow 2 /\
     (?c. c IN ring_carrier rl /\ fl c = r)
     ==> ?rt:B^2^2->B^2^2.
           continuous_map
            (subtopology
              (general_linear_topology rl
                (mtopology(absolute_value_metric rl fl)))
              (gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))),
             general_linear_topology rl
              (mtopology(absolute_value_metric rl fl))) rt /\
           (!h. h IN gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))
                ==> rt h IN gl2_unipotent_tube (rl,fl) r /\
                    group_pow (general_linear_group rl) (rt h) n = h) /\
           (!g. g IN gl2_unipotent_tube (rl,fl) r
                ==> group_pow (general_linear_group rl) g n IN
                    gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n)) /\
                    rt(group_pow (general_linear_group rl) g n) = g) /\
           (!h x. h IN gl2_unipotent_tube (rl,fl)
                         (r * fl(ring_of_num rl n)) /\
                  x IN group_carrier(general_linear_group rl)
                  ==> rt(group_mul (general_linear_group rl)
                          (group_inv (general_linear_group rl) x)
                          (group_mul (general_linear_group rl) h x)) =
                      group_mul (general_linear_group rl)
                        (group_inv (general_linear_group rl) x)
                        (group_mul (general_linear_group rl) (rt h) x)) /\
           (!h a. h IN gl2_unipotent_tube (rl,fl)
                         (r * fl(ring_of_num rl n)) /\
                  ring_automorphism rl a /\
                  (!x. x IN ring_carrier rl ==> fl(a x) = fl x)
                  ==> rt(ring_matrix_map a h) = ring_matrix_map a (rt h))`,
  EVERY
   [REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`]
      GL2_POWER_HOMEOMORPHISM_UNIPOTENT_TUBE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `rt:B^2^2->B^2^2`);
    EXISTS_TAC `rt:B^2^2->B^2^2`;
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDROOT_HOMEOMORPHIC_MAPS_ROOT);
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`;
                   `rt:B^2^2->B^2^2`] CBDROOT_ROOT_CONJUGATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`;
                   `rt:B^2^2->B^2^2`] CBDROOT_ROOT_AUTOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];
    SUBGOAL_THEN
     `!g:B^2^2. g IN gl2_unipotent_tube (rl,fl) r
                ==> group_pow (general_linear_group rl) g n IN
                    gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
      REWRITE_TAC[continuous_map; TOPSPACE_SUBTOPOLOGY;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_INTER] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN MATCH_MP_TAC MONO_FORALL THEN
      X_GEN_TAC `g:B^2^2` THEN REWRITE_TAC[CBDROOT_IN_TUBE] THEN
      MESON_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `continuous_map
       (subtopology
         (general_linear_topology rl
           (mtopology(absolute_value_metric rl fl)))
         (gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))),
        general_linear_topology rl
         (mtopology(absolute_value_metric rl fl)))
       (rt:B^2^2->B^2^2)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
      SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY];
      ALL_TAC];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The setting: what a local cyclic pair gives for the two groups GL2.       *)
(* ------------------------------------------------------------------------- *)

let CBDA_SETUP = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm
     ==> local_field_absolute_value rk fk /\
         local_field_absolute_value rl fl /\
         field rk /\ field rl /\ ring_char rk = 0 /\ ring_char rl = 0 /\
         ring_monomorphism (rk,rl) j /\ ring_homomorphism (rk,rl) j /\
         ring_automorphism rl s /\
         (!x. x IN ring_carrier rl ==> fl(s x) = fl x) /\
         topological_group gk tk /\ hausdorff_space tk /\
         locally_compact_space tk /\ second_countable tk /\
         topspace tk = group_carrier gk /\
         (!v. open_in tk v /\ group_id gk IN v
              ==> ?u. u subgroup_of gk /\ open_in tk u /\
                      compact_in tk u /\ u SUBSET v) /\
         topological_group gl tl /\ hausdorff_space tl /\
         locally_compact_space tl /\ second_countable tl /\
         topspace tl = group_carrier gl /\
         (!v. open_in tl v /\ group_id gl IN v
              ==> ?u. u subgroup_of gl /\ open_in tl u /\
                      compact_in tl u /\ u SUBSET v) /\
         group_homomorphism (gl,gl) sm /\
         (!g. g IN group_carrier gl ==> sm g IN group_carrier gl) /\
         sm(group_id gl) = group_id gl /\
         (!x. x IN group_carrier gl
              ==> sm(group_inv gl x) = group_inv gl (sm x)) /\
         (!x y. x IN group_carrier gl /\ y IN group_carrier gl
                ==> sm(group_mul gl x y) = group_mul gl (sm x) (sm y)) /\
         continuous_map (tl,tl) sm /\
         group_monomorphism (gk,gl) jm /\ group_homomorphism (gk,gl) jm /\
         (!c. c IN group_carrier gk ==> jm c IN group_carrier gl) /\
         jm(group_id gk) = group_id gl /\
         (!x. x IN group_carrier gk
              ==> jm(group_inv gk x) = group_inv gl (jm x)) /\
         (!x y. x IN group_carrier gk /\ y IN group_carrier gk
                ==> jm(group_mul gk x y) = group_mul gl (jm x) (jm y)) /\
         (!x m. x IN group_carrier gk
                ==> jm(group_pow gk x m) = group_pow gl (jm x) m) /\
         (!c c'. c IN group_carrier gk /\ c' IN group_carrier gk /\
                 jm c = jm c'
                 ==> c = c') /\
         embedding_map (tk,tl) jm /\ continuous_map (tk,tl) jm /\
         closed_in tl (IMAGE jm (group_carrier gk)) /\
         (!g. g IN group_carrier gl
              ==> (sm g = g <=> ?c. c IN group_carrier gk /\ g = jm c)) /\
         (!d. d IN group_carrier gl
              ==> twisted_centralizer gl sm d subgroup_of gl /\
                  closed_in tl (twisted_centralizer gl sm d)) /\
         (!x a. x IN group_carrier gk /\ a IN group_carrier gk
                ==> jm(group_mul gk (group_inv gk x) (group_mul gk a x)) =
                    group_mul gl (group_inv gl (jm x))
                      (group_mul gl (jm a) (jm x)))`,
  EVERY
   [REPEAT GEN_TAC THEN STRIP_TAC;
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC;
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `n:num`]
      LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1);
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_GL2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC;
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC;
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC;
    SUBGOAL_THEN
     `topspace tk = group_carrier (gk:(A^2^2)group) /\
      topspace tl = group_carrier (gl:(B^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(MESON[topological_group]
       `!(G:C group) top. topological_group G top
                          ==> topspace top = group_carrier G`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `group_homomorphism (gk,gl) (jm:A^2^2->B^2^2)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_monomorphism (gk,gl) (jm:A^2^2->B^2^2)` THEN
      SIMP_TAC[group_monomorphism];
      ALL_TAC];
    SUBGOAL_THEN
     `(!c:A^2^2. c IN group_carrier gk
                 ==> (jm:A^2^2->B^2^2) c IN group_carrier gl) /\
      jm(group_id gk) = group_id gl /\
      (!x. x IN group_carrier gk
           ==> jm(group_inv gk x) = group_inv gl (jm x)) /\
      (!x y. x IN group_carrier gk /\ y IN group_carrier gk
             ==> jm(group_mul gk x y) = group_mul gl (jm x) (jm y))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (gk,gl) (jm:A^2^2->B^2^2)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `(!g:B^2^2. g IN group_carrier gl
                 ==> (sm:B^2^2->B^2^2) g IN group_carrier gl) /\
      sm(group_id gl) = group_id gl /\
      (!x. x IN group_carrier gl
           ==> sm(group_inv gl x) = group_inv gl (sm x)) /\
      (!x y. x IN group_carrier gl /\ y IN group_carrier gl
             ==> sm(group_mul gl x y) = group_mul gl (sm x) (sm y))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (gl,gl) (sm:B^2^2->B^2^2)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!(x:A^2^2) m. x IN group_carrier gk
                    ==> (jm:A^2^2->B^2^2)(group_pow gk x m) =
                        group_pow gl (jm x) m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!c c':A^2^2. c IN group_carrier gk /\ c' IN group_carrier gk /\
                   (jm:A^2^2->B^2^2) c = jm c'
                   ==> c = c'`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_monomorphism (gk,gl) (jm:A^2^2->B^2^2)` THEN
      REWRITE_TAC[group_monomorphism] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
      ALL_TAC];
    SUBGOAL_THEN
     `!x a:A^2^2.
        x IN group_carrier gk /\ a IN group_carrier gk
        ==> (jm:A^2^2->B^2^2)
             (group_mul gk (group_inv gk x) (group_mul gk a x)) =
            group_mul gl (group_inv gl (jm x)) (group_mul gl (jm a) (jm x))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC];
    SUBGOAL_THEN `continuous_map (tk,tl) (jm:A^2^2->B^2^2)` ASSUME_TAC THENL
     [MATCH_MP_TAC EMBEDDING_IMP_CONTINUOUS_MAP THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `ring_homomorphism (rk,rl) (j:A->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The descent for a commutative closed subgroup hh: the twisted orbital     *)
(* integral at u0 d0 for ANY Haar measure nu of hh is the fibre integral at  *)
(* u0 times et(v1) / nu(v1), v1 a compact open subgroup of hh (section       *)
(* function 1_v1 / nu(v1) on hh in DESCENT_TWISTED_ORBITAL_INTEGRAL).        *)
(* ------------------------------------------------------------------------- *)

let CBDA_DESCENT_COMMUTATIVE = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space) (hh:A->bool)
    (et:A measure_space) (d0:A) (ph:A->complex) (al:A->real) (yy:A->bool)
    (nu:A measure_space) (u0:A) (v1:A->bool).
     topological_group G top /\ hausdorff_space top /\
     locally_compact_space top /\ second_countable top /\
     group_homomorphism (G,G) s /\ continuous_map (top,top) s /\
     haar_measure G top mu /\
     hh subgroup_of G /\ closed_in top hh /\
     (!x y. x IN hh /\ y IN hh ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated G hh) (subtopology top hh) et /\
     d0 IN group_carrier G /\ hh SUBSET twisted_centralizer G s d0 /\
     is_test_fn_on top ph /\
     (!x. &0 <= al x) /\ is_test_fn_on top (\x. Cx(al x)) /\
     yy SUBSET group_carrier G /\
     (!h y. h IN hh /\ y IN yy ==> group_mul G h y IN yy) /\
     (!x. x IN yy
          ==> measure_real_integral et
                (\h. al(group_mul G (group_inv G h) x)) = &1) /\
     haar_measure (subgroup_generated G hh) (subtopology top hh) nu /\
     u0 IN hh /\
     (!x. x IN group_carrier G /\
          ~(ph(group_mul G (group_inv G x)
                 (group_mul G (group_mul G u0 d0) (s x))) = Cx(&0))
          ==> x IN yy) /\
     v1 subgroup_of G /\ v1 SUBSET hh /\
     open_in (subtopology top hh) v1 /\ compact_in top v1
     ==> is_twisted_orbital_integral_on G top s (group_mul G u0 d0) mu nu ph
           (Cx(measure_value et v1 / measure_value nu v1) *
            measure_integral mu
              (\x. al x %
                   ph(group_mul G (group_inv G x)
                        (group_mul G (group_mul G u0 d0) (s x)))))`,
  EVERY
   [REPEAT GEN_TAC THEN STRIP_TAC;
    MP_TAC(ISPECL [`G:A group`; `hh:A->bool`]
      CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC;
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `hh:A->bool`;
                   `et:A measure_space`] CBDOI_HAAR_SUBGROUP_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
                         ASSUME_TAC(el 6 (CONJUNCTS th)));
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `hh:A->bool`;
                   `nu:A measure_space`] CBDOI_HAAR_SUBGROUP_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
                         ASSUME_TAC(el 6 (CONJUNCTS th)));
    SUBGOAL_THEN `compact_in (subtopology top hh) (v1:A->bool)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY]; ALL_TAC];
    SUBGOAL_THEN
     `(v1:A->bool) IN measure_finite et /\ v1 IN measure_finite nu`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `(!x:A. x IN hh ==> x IN group_carrier G) /\
      (!x:A. x IN v1 ==> x IN hh) /\
      (!x:A. x IN v1 ==> x IN group_carrier G)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `hh:A->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
      UNDISCH_TAC `(v1:A->bool) SUBSET hh` THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `~(measure_value nu (v1:A->bool) = &0)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subgroup_generated G (hh:A->bool)`;
                     `subtopology top (hh:A->bool)`; `nu:A measure_space`;
                     `v1:A->bool`] HAAR_MEASURE_OPEN_POS) THEN
      ASM_REWRITE_TAC[measure_null] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `group_id G:A` THEN
      UNDISCH_TAC `(v1:A->bool) subgroup_of G` THEN
      SIMP_TAC[subgroup_of];
      ALL_TAC];
    SUBGOAL_THEN
     `?w:A->real. !h. w h = if h IN v1 then inv(measure_value nu v1) else &0`
    (X_CHOOSE_THEN `w:A->real` (LABEL_TAC "w")) THENL
     [EXISTS_TAC `\h:A. if h IN v1 then inv(measure_value nu v1) else &0` THEN
      REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `!x:A. &0 <= w x` ASSUME_TAC THENL
     [USE_THEN "w" (fun th -> REWRITE_TAC[th]) THEN GEN_TAC THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[REAL_LE_REFL; REAL_LE_INV_EQ; MEASURE_VALUE_POS];
      ALL_TAC];
    SUBGOAL_THEN
     `borel_measurable_map (subtopology top hh,euclideanreal) (w:A->real)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      MATCH_MP_TAC CONTINUOUS_MAP_OPEN_SUBGROUP_INVARIANT THEN
      MAP_EVERY EXISTS_TAC
       [`subgroup_generated G (hh:A->bool)`; `v1:A->bool`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC TOPOLOGICAL_GROUP_SUBGROUP THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
        MAP_EVERY X_GEN_TAC [`x:A`; `k:A`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `group_mul G x k IN v1 <=> (x:A) IN v1`
         (fun th -> REWRITE_TAC[th]) THEN
        SUBGOAL_THEN `(x:A) IN group_carrier G /\ k IN group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        EQ_TAC THEN DISCH_TAC THENL
         [SUBGOAL_THEN
           `x:A = group_mul G (group_mul G x k) (group_inv G k)`
          SUBST1_TAC THENL
           [GROUP_TAC;
            ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]];
          ASM_SIMP_TAC[IN_SUBGROUP_MUL]]];
      ALL_TAC];
    SUBGOAL_THEN
     `compact_in (subtopology top hh)
        (subtopology top hh closure_of {x:A | ~(w x = &0)})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `v1:A->bool` THEN
      ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
      MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN CONJ_TAC THENL
       [USE_THEN "w" (fun th -> REWRITE_TAC[th; SUBSET; IN_ELIM_THM]) THEN
        GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HAUSDORFF_SPACE_SUBTOPOLOGY THEN ASM_REWRITE_TAC[]];
      ALL_TAC];
    SUBGOAL_THEN
     `!x:A. x IN hh
            ==> measure_real_integral nu
                  (\t. (w:A->real)(group_mul G t x)) = &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`subgroup_generated G (hh:A->bool)`;
                     `subtopology top (hh:A->bool)`; `nu:A measure_space`;
                     `x:A`; `v1:A->bool`] CBDA_HAAR_TRANSLATE) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `measure_real_integral nu
         (\t:A. if t IN {t | t IN hh /\ group_mul G x t IN v1}
                then inv(measure_value nu v1) else &0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
          `(!x. x IN measure_carrier m ==> (f:A->real) x = g x)
           ==> measure_real_integral m f = measure_real_integral m g`) THEN
        X_GEN_TAC `t:A` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `group_mul G t x:A = group_mul G x t` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REFL_TAC];
        MP_TAC(ISPECL [`nu:A measure_space`;
                       `{t:A | t IN hh /\ group_mul G x t IN v1}`;
                       `inv(measure_value nu (v1:A->bool))`]
          MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
        MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REWRITE_TAC[]];
      ALL_TAC];
    ABBREV_TAC
     `c:complex =
      measure_integral mu
       (\x:A. (al:A->real) x %
              (ph:A->complex)(group_mul G (group_inv G x)
                   (group_mul G (group_mul G u0 d0) (s x))))`;
    SUBGOAL_THEN
     `measure_integral et
       (\h:A. (w:A->real) h %
              measure_integral mu
               (\x. al x %
                    (ph:A->complex)(group_mul G (group_inv G x)
                         (group_mul G
                           (group_mul G
                             (group_mul G (group_inv G h)
                                          (group_mul G u0 h)) d0)
                           (s x))))) =
      Cx(measure_value et v1 / measure_value nu v1) * c`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `measure_integral et
         (\h:A. if h IN v1 then inv(measure_value nu v1) % (c:complex)
                else vec 0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
          `(!x. x IN measure_carrier m ==> (f:A->complex) x = g x)
           ==> measure_integral m f = measure_integral m g`) THEN
        X_GEN_TAC `h:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(h:A) IN group_carrier G /\ u0 IN group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul G (group_inv G h) (group_mul G u0 h):A = u0`
        SUBST1_TAC THENL
         [SUBGOAL_THEN `group_mul G u0 h:A = group_mul G h u0`
          SUBST1_TAC THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            GROUP_TAC];
          ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
          REWRITE_TAC[VECTOR_MUL_LZERO]];
        MP_TAC(ISPECL [`et:A measure_space`; `v1:A->bool`;
                       `inv(measure_value nu (v1:A->bool)) % (c:complex)`]
          MEASURE_INTEGRAL_INDICATOR_CONST) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
        REWRITE_TAC[COMPLEX_CMUL; real_div; CX_MUL; COMPLEX_MUL_ASSOC]];
      ALL_TAC];
    REMOVE_THEN "w" (K ALL_TAC);
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `s:A->A`; `mu:A measure_space`;
      `hh:A->bool`; `et:A measure_space`; `d0:A`; `ph:A->complex`;
      `al:A->real`; `yy:A->bool`; `hh:A->bool`; `nu:A measure_space`;
      `u0:A`; `w:A->real`] DESCENT_TWISTED_ORBITAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; section_fn_on;
                    CONJUNCT2 SUBGROUP_GENERATED] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Coupled measures at the conjugator 1 give equal values on a set and its   *)
(* image.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CBDA_COUPLED_VALUE = prove
 (`!(gl:B group) (gk:A group) (jm:A->B) (nu1:A measure_space)
    (nu2:B measure_space) (hk:A->bool) (w:A->bool).
     (!c. c IN group_carrier gk ==> jm c IN group_carrier gl) /\
     (!c c'. c IN group_carrier gk /\ c' IN group_carrier gk /\ jm c = jm c'
             ==> c = c') /\
     hk SUBSET group_carrier gk /\
     measure_carrier nu1 = hk /\ measure_carrier nu2 = IMAGE jm hk /\
     w SUBSET hk /\
     twisted_coupled gl jm (group_id gl) nu1 nu2
     ==> measure_value nu2 (IMAGE jm w) = measure_value nu1 w`,
  EVERY
   [REPEAT GEN_TAC THEN REWRITE_TAC[twisted_coupled] THEN STRIP_TAC;
    SUBGOAL_THEN
     `(!x:B. x IN IMAGE (jm:A->B) hk ==> x IN group_carrier gl) /\
      IMAGE (jm:A->B) w SUBSET group_carrier gl`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[SUBSET];
      ALL_TAC];
    SUBGOAL_THEN
     `!x:B. x IN IMAGE (jm:A->B) hk
            ==> group_mul gl (group_inv gl (group_id gl))
                  (group_mul gl x (group_id gl)) = x`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier gl` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID;
                   GROUP_MUL];
      ALL_TAC];
    SUBGOAL_THEN `{x:A | x IN hk /\ (jm:A->B) x IN IMAGE jm w} = w`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC];
    SUBGOAL_THEN
     `{x:B | x IN IMAGE (jm:A->B) hk /\
             group_mul gl (group_inv gl (group_id gl))
               (group_mul gl x (group_id gl)) IN IMAGE jm w} =
      IMAGE jm w`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
      ASM_CASES_TAC `(x:B) IN IMAGE (jm:A->B) hk` THENL
       [ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~((x:B) IN IMAGE (jm:A->B) hk)` THEN
        REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[SUBSET]];
      ALL_TAC];
    MP_TAC(ISPECL
     [`\t:B. group_mul gl (group_inv gl (group_id gl))
               (group_mul gl t (group_id gl))`;
      `group_carrier (gl:B group)`; `nu2:B measure_space`]
     PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `IMAGE (jm:A->B) w` o
               CONJUNCT2 o CONJUNCT2 o CONJUNCT2);
    MP_TAC(ISPECL [`jm:A->B`; `group_carrier (gl:B group)`;
                   `nu1:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `IMAGE (jm:A->B) w` o
               CONJUNCT2 o CONJUNCT2 o CONJUNCT2);
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      REWRITE_TAC[TRANS (SYM th2) th1]))]);;

(* ------------------------------------------------------------------------- *)
(* Compactness modulo the subgroup along a slice with a continuous chart     *)
(* (b,tt) on u1 and separation on w1: the x with x^-1 (h d1) s(x), read      *)
(* through the twisted conjugation by y, in a compact subset s1 of u1 lie    *)
(* in hh times a compact set, and h is read off by tt.                       *)
(* ------------------------------------------------------------------------- *)

let CBDA_SLICE_COMPACT = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d1:A) (u1:A->bool) (b:A->A)
    (tt:A->A) (w1:A->bool) (hh:A->bool) (y:A) (s1:A->bool).
     topological_group G top /\ group_homomorphism (G,G) s /\
     d1 IN group_carrier G /\ y IN group_carrier G /\ hh subgroup_of G /\
     w1 SUBSET group_carrier G /\
     compact_in top s1 /\ s1 SUBSET u1 /\
     continuous_map (subtopology top u1,top) b /\
     (!d. d IN u1
          ==> b d IN group_carrier G /\ tt d IN w1 /\
              group_mul G (b d)
                (group_mul G (group_mul G (tt d) d1)
                             (group_inv G (s(b d)))) = d) /\
     (!h h' x x'.
          h IN w1 /\ h' IN w1 /\
          x IN group_carrier G /\ x' IN group_carrier G /\
          group_mul G (group_inv G x)
            (group_mul G (group_mul G h d1) (s x)) =
          group_mul G (group_inv G x')
            (group_mul G (group_mul G h' d1) (s x'))
          ==> h' = h /\ group_mul G x' (group_inv G x) IN hh)
     ==> ?ck. compact_in top ck /\
              !x h. x IN group_carrier G /\ h IN w1 /\
                    group_mul G (group_inv G (group_mul G x y))
                      (group_mul G (group_mul G h d1)
                                   (s(group_mul G x y))) IN s1
                    ==> tt(group_mul G (group_inv G (group_mul G x y))
                            (group_mul G (group_mul G h d1)
                                         (s(group_mul G x y)))) = h /\
                        ?h0 c. h0 IN hh /\ c IN ck /\
                               x = group_mul G h0 c`,
  EVERY
   [REPEAT GEN_TAC THEN
    INTRO_TAC "tg hom d1 y hsub wsub cpt s1sub bcont chart sep";
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [USE_THEN "tg" MP_TAC THEN SIMP_TAC[topological_group]; ALL_TAC];
    SUBGOAL_THEN
     `(!x:A. x IN group_carrier G ==> s x IN group_carrier G) /\
      (!x. x IN group_carrier G ==> s(group_inv G x) = group_inv G (s x))`
    (CONJUNCTS_THEN2 (LABEL_TAC "scar") (LABEL_TAC "sinv")) THENL
     [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC];
    EXISTS_TAC
     `IMAGE (\d:A. group_mul G (group_inv G ((b:A->A) d)) (group_inv G y))
            s1`;
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `subtopology top (u1:A->bool)` THEN
      ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
        ASM_REWRITE_TAC[ETA_AX];
        REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
        ASM_SIMP_TAC[GROUP_INV]];
      ALL_TAC];
    MAP_EVERY X_GEN_TAC [`x:A`; `h:A`] THEN STRIP_TAC;
    SUBGOAL_THEN `group_mul G x y:A IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC];
    ABBREV_TAC
     `d:A = group_mul G (group_inv G (group_mul G x y))
              (group_mul G (group_mul G h d1) (s(group_mul G x y)))`;
    SUBGOAL_THEN `(d:A) IN u1` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC];
    CBDA_USE "chart" [`d:A`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC));
    USE_THEN "sep" (MP_TAC o SPECL
     [`h:A`; `(tt:A->A) d`; `group_mul G x y:A`;
      `group_inv G ((b:A->A) d)`]) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `group_inv G (group_inv G ((b:A->A) d)) = b d /\
        (s:A->A)(group_inv G (b d)) = group_inv G (s (b d))`
       (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_INV_INV THEN ASM_REWRITE_TAC[];
          USE_THEN "sinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_INV THEN
        ASM_REWRITE_TAC[]];
      STRIP_TAC];
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];
    MAP_EVERY EXISTS_TAC
     [`group_inv G (group_mul G (group_inv G ((b:A->A) d))
                              (group_inv G (group_mul G x y)))`;
      `group_mul G (group_inv G ((b:A->A) d)) (group_inv G y)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[];
      GROUP_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The setting as a list of terms, and the tactic that adds the facts of     *)
(* CBDA_SETUP to the assumptions under fixed labels.                         *)
(* ------------------------------------------------------------------------- *)

let cbda_setting =
 [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`; `s:B->B`;
  `n:num`; `gk:(A^2^2)group`; `gl:(B^2^2)group`; `tk:(A^2^2)topology`;
  `tl:(B^2^2)topology`; `jm:A^2^2->B^2^2`; `sm:B^2^2->B^2^2`];;

let cbda_setup_labels =
 ["lfak"; "lfal"; "fldk"; "fldl"; "chark"; "charl"; "jmono"; "jhom";
  "saut"; "sabs"; "tgk"; "hdk"; "lck"; "sck"; "topk"; "smallk"; "tgl";
  "hdl"; "lcl"; "scl"; "topl"; "smalll"; "smhom"; "smcar"; "smid";
  "sminv"; "smmul"; "smcont"; "jmmono"; "jmhom"; "jmcar"; "jmid"; "jminv";
  "jmmul"; "jmpow"; "jminj"; "jmemb"; "jmcont"; "jmclosed"; "smfix";
  "tcsub"; "jmconj"];;

let CBDA_SETUP_TAC : tactic =
  MP_TAC(ISPECL cbda_setting CBDA_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    if length cs <> length cbda_setup_labels
    then failwith "CBDA_SETUP_TAC: number of conjuncts"
    else EVERY (map2 LABEL_TAC cbda_setup_labels cs));;

(* ------------------------------------------------------------------------- *)
(* Equal conjugates.                                                         *)
(* ------------------------------------------------------------------------- *)

let CBDA_CONJ_EQ = prove
 (`!(G:A group) a a' h h'.
     a IN group_carrier G /\ a' IN group_carrier G /\
     h IN group_carrier G /\ h' IN group_carrier G /\
     group_mul G (group_inv G h) (group_mul G a h) =
     group_mul G (group_inv G h') (group_mul G a' h')
     ==> a' = group_mul G (group_inv G (group_mul G h (group_inv G h')))
                (group_mul G a (group_mul G h (group_inv G h')))`,
  EVERY
   [REPEAT STRIP_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN GROUP_TAC]);;

let CBDA_CONJ_CONJ = prove
 (`!(G:A group) a h h'.
     a IN group_carrier G /\ h IN group_carrier G /\ h' IN group_carrier G
     ==> group_mul G (group_inv G h')
           (group_mul G (group_mul G (group_inv G h) (group_mul G a h)) h') =
         group_mul G (group_inv G (group_mul G h h'))
           (group_mul G a (group_mul G h h'))`,
  EVERY [REPEAT STRIP_TAC; GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The root for the pair: the root of jm c is jm p with p^n = c, and p       *)
(* commutes with everything in GL2(rk) that commutes with c.                 *)
(* ------------------------------------------------------------------------- *)

let CBDA_PAIR_ROOT = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2) (r:real).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm /\
     &0 < r /\ r < fl(ring_of_num rl n) pow 2 /\
     (?c. c IN ring_carrier rl /\ fl c = r)
     ==> ?rt:B^2^2->B^2^2.
           continuous_map
            (subtopology tl
              (gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))),tl)
            rt /\
           (!h. h IN gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))
                ==> rt h IN gl2_unipotent_tube (rl,fl) r /\
                    group_pow gl (rt h) n = h) /\
           (!g. g IN gl2_unipotent_tube (rl,fl) r
                ==> group_pow gl g n IN
                    gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n)) /\
                    rt(group_pow gl g n) = g) /\
           (!c. c IN group_carrier gk /\
                jm c IN
                gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))
                ==> ?p. p IN group_carrier gk /\ rt(jm c) = jm p /\
                        jm p IN gl2_unipotent_tube (rl,fl) r /\
                        group_pow gk p n = c /\
                        (!x. x IN group_carrier gk /\
                             group_mul gk x c = group_mul gk c x
                             ==> group_mul gk x p = group_mul gk p x))`,
  EVERY
   [REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);
    CBDA_SETUP_TAC;
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`]
      CBDA_ROOT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `rt:B^2^2->B^2^2` (fun th ->
      LABEL_TAC "rt1" (el 0 (CONJUNCTS th)) THEN
      LABEL_TAC "rt2" (el 1 (CONJUNCTS th)) THEN
      LABEL_TAC "rt3" (el 2 (CONJUNCTS th)) THEN
      LABEL_TAC "rt4" (el 3 (CONJUNCTS th)) THEN
      LABEL_TAC "rt5" (el 4 (CONJUNCTS th))));
    EXISTS_TAC `rt:B^2^2->B^2^2` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `c:A^2^2` THEN STRIP_TAC;
    SUBGOAL_THEN `(jm:A^2^2->B^2^2) c IN group_carrier gl` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC];
    SUBGOAL_THEN `(sm:B^2^2->B^2^2)((jm:A^2^2->B^2^2) c) = jm c`
    ASSUME_TAC THENL
     [CBDA_USE "smfix" [`(jm:A^2^2->B^2^2) c`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `c:A^2^2` THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    CBDA_USE "rt2" [`(jm:A^2^2->B^2^2) c`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC;
    SUBGOAL_THEN
     `(rt:B^2^2->B^2^2)((jm:A^2^2->B^2^2) c) IN group_carrier gl`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(rt:B^2^2->B^2^2)((jm:A^2^2->B^2^2) c) IN
        gl2_unipotent_tube (rl,fl) r` THEN
      REWRITE_TAC[CBDROOT_IN_TUBE] THEN CBDA_FOLD_TAC THEN SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `(sm:B^2^2->B^2^2)((rt:B^2^2->B^2^2)((jm:A^2^2->B^2^2) c)) =
      rt(jm c)`
    ASSUME_TAC THENL
     [CBDA_USE "rt5" [`(jm:A^2^2->B^2^2) c`; `s:B->B`]
        (ASM_REWRITE_TAC[]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC];
    CBDA_USE "smfix" [`(rt:B^2^2->B^2^2)((jm:A^2^2->B^2^2) c)`]
      (ASM_REWRITE_TAC[]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A^2^2` STRIP_ASSUME_TAC);
    SUBGOAL_THEN
     `(jm:A^2^2->B^2^2) p IN gl2_unipotent_tube (rl,fl) r /\
      group_pow gl (jm p) n = jm(c:A^2^2)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_pow gl ((rt:B^2^2->B^2^2)((jm:A^2^2->B^2^2) c)) n = jm c` THEN
      UNDISCH_TAC
       `(rt:B^2^2->B^2^2)((jm:A^2^2->B^2^2) c) IN
        gl2_unipotent_tube (rl,fl) r` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `group_pow gk (p:A^2^2) n = c` ASSUME_TAC THENL
     [USE_THEN "jminj" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC];
    SUBGOAL_THEN
     `!x:A^2^2. x IN group_carrier gk /\
                group_mul gk x c = group_mul gk c x
                ==> group_mul gk x p = group_mul gk p x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul gl (group_inv gl ((jm:A^2^2->B^2^2) x))
          (group_mul gl (jm c) (jm x)) = jm(c:A^2^2)`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `group_mul gk (group_inv gk x) (group_mul gk c x) = c:A^2^2`
         (MP_TAC o AP_TERM `jm:A^2^2->B^2^2`) THENL
         [UNDISCH_TAC `group_mul gk x c = group_mul gk c (x:A^2^2)` THEN
          GROUP_TAC;
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `p:A^2^2 = group_mul gk (group_inv gk x) (group_mul gk p x)`
      MP_TAC THENL
       [USE_THEN "jminj" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
        CBDA_USE "rt4" [`(jm:A^2^2->B^2^2) c`; `(jm:A^2^2->B^2^2) x`]
          (ASM_SIMP_TAC[]) THEN
        ASM_REWRITE_TAC[];
        GROUP_TAC];
      ALL_TAC];
    EXISTS_TAC `p:A^2^2` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The n-th power map u |-> u^n c0 on the centralizer of c0, near 1, has a   *)
(* continuous inverse qr on an open subset dn of the centralizer.            *)
(* ------------------------------------------------------------------------- *)

let CBDA_TORUS_ROOT = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2) (c0:A^2^2)
    (r:real).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm /\
     c0 IN group_carrier gk /\
     &0 < r /\ r < fl(ring_of_num rl n) pow 2 /\
     (?c. c IN ring_carrier rl /\ fl c = r)
     ==> ?(qr:A^2^2->A^2^2) dn.
           open_in (subtopology tk (group_centralizer gk {c0})) dn /\
           continuous_map
            (subtopology tk dn,subtopology tk (group_centralizer gk {c0}))
            qr /\
           (!t. t IN dn
                ==> jm(qr t) IN gl2_unipotent_tube (rl,fl) r /\
                    group_mul gk (group_pow gk (qr t) n) c0 = t) /\
           (!u. u IN group_centralizer gk {c0} /\
                jm u IN gl2_unipotent_tube (rl,fl) r
                ==> group_mul gk (group_pow gk u n) c0 IN dn /\
                    qr(group_mul gk (group_pow gk u n) c0) = u)`,
  EVERY
   [REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);
    CBDA_SETUP_TAC;
    MP_TAC(ISPECL (cbda_setting @ [`r:real`]) CBDA_PAIR_ROOT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `rt:B^2^2->B^2^2` (fun th ->
      LABEL_TAC "rt1" (el 0 (CONJUNCTS th)) THEN
      LABEL_TAC "rt2" (el 1 (CONJUNCTS th)) THEN
      LABEL_TAC "rt3" (el 2 (CONJUNCTS th)) THEN
      LABEL_TAC "rtp" (el 3 (CONJUNCTS th))));
    SUBGOAL_THEN
     `?jmi:B^2^2->A^2^2.
        continuous_map
         (subtopology tl (IMAGE (jm:A^2^2->B^2^2) (group_carrier gk)),tk)
         jmi /\
        (!x. x IN group_carrier gk ==> jmi(jm x) = x)`
    (X_CHOOSE_THEN `jmi:B^2^2->A^2^2`
      (CONJUNCTS_THEN2 (LABEL_TAC "jmic") (LABEL_TAC "jmi"))) THENL
     [USE_THEN "jmemb" MP_TAC THEN
      REWRITE_TAC[embedding_map; HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!t:A^2^2. t IN group_centralizer gk {c0} <=>
                t IN group_carrier gk /\
                group_mul gk t c0 = group_mul gk c0 t`
    (LABEL_TAC "cent") THENL
     [ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING]; ALL_TAC];
    SUBGOAL_THEN `group_inv gk (c0:A^2^2) IN group_carrier gk`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC];
    SUBGOAL_THEN
     `&0 < r * (fl:B->real)(ring_of_num rl n)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`]
        CBDROOT_LAMBDA) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC];
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`;
                   `r * (fl:B->real)(ring_of_num rl n)`]
      GL2_UNIPOTENT_TUBE_CLOPEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tubo") (K ALL_TAC));
    SUBGOAL_THEN
     `continuous_map (tk,tl)
       (\t:A^2^2. (jm:A^2^2->B^2^2)(group_mul gk t (group_inv gk c0)))`
    (LABEL_TAC "cmap") THENL
     [MP_TAC(ISPECL
       [`tk:(A^2^2)topology`; `tk:(A^2^2)topology`; `tl:(B^2^2)topology`;
        `\t:A^2^2. group_mul gk t (group_inv gk c0)`;
        `jm:A^2^2->B^2^2`] CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      ALL_TAC];
    (* the root on the torus: properties of jmi(rt(jm(t c0^-1))) *)
    SUBGOAL_THEN
     `!t:A^2^2.
        t IN group_carrier gk /\ group_mul gk t c0 = group_mul gk c0 t /\
        (jm:A^2^2->B^2^2)(group_mul gk t (group_inv gk c0)) IN
        gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))
        ==> ?p. p IN group_carrier gk /\
                group_mul gk p c0 = group_mul gk c0 p /\
                (rt:B^2^2->B^2^2)(jm(group_mul gk t (group_inv gk c0))) =
                jm p /\
                (jmi:B^2^2->A^2^2)(rt(jm(group_mul gk t (group_inv gk c0)))) =
                p /\
                jm p IN gl2_unipotent_tube (rl,fl) r /\
                group_mul gk (group_pow gk p n) c0 = t`
    (LABEL_TAC "f1") THENL
     [X_GEN_TAC `t:A^2^2` THEN STRIP_TAC THEN
      USE_THEN "rtp" (MP_TAC o
        SPEC `group_mul gk t (group_inv gk c0):A^2^2`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A^2^2` (fun th ->
        let cs = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC (butlast cs) THEN
        LABEL_TAC "pcom" (last cs))) THEN
      EXISTS_TAC `p:A^2^2` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "pcom" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `group_mul gk t c0 = group_mul gk c0 (t:A^2^2)` THEN
        GROUP_TAC;
        GROUP_TAC];
      ALL_TAC];
    SUBGOAL_THEN
     `!u:A^2^2.
        u IN group_carrier gk /\ group_mul gk u c0 = group_mul gk c0 u /\
        (jm:A^2^2->B^2^2) u IN gl2_unipotent_tube (rl,fl) r
        ==> group_mul gk (group_pow gk u n) c0 IN group_carrier gk /\
            group_mul gk (group_mul gk (group_pow gk u n) c0) c0 =
            group_mul gk c0 (group_mul gk (group_pow gk u n) c0) /\
            jm(group_mul gk (group_mul gk (group_pow gk u n) c0)
                            (group_inv gk c0)) IN
            gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n)) /\
            (jmi:B^2^2->A^2^2)
             ((rt:B^2^2->B^2^2)
               (jm(group_mul gk (group_mul gk (group_pow gk u n) c0)
                                (group_inv gk c0)))) = u`
    (LABEL_TAC "f2") THENL
     [X_GEN_TAC `u:A^2^2` THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_pow gk (u:A^2^2) n IN group_carrier gk`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul gk (group_pow gk u n) c0 =
        group_mul gk c0 (group_pow gk (u:A^2^2) n)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_COMMUTES_POW THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul gk (group_mul gk (group_pow gk u n) c0)
                     (group_inv gk c0) = group_pow gk (u:A^2^2) n`
      SUBST1_TAC THENL
       [UNDISCH_TAC `group_pow gk (u:A^2^2) n IN group_carrier gk` THEN
        SPEC_TAC(`group_pow gk (u:A^2^2) n`,`v:A^2^2`) THEN
        REPEAT STRIP_TAC THEN GROUP_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      UNDISCH_TAC
       `group_mul gk (group_pow gk u n) c0 =
        group_mul gk c0 (group_pow gk (u:A^2^2) n)` THEN
      UNDISCH_TAC `group_pow gk (u:A^2^2) n IN group_carrier gk` THEN
      SPEC_TAC(`group_pow gk (u:A^2^2) n`,`v:A^2^2`) THEN
      GEN_TAC THEN DISCH_TAC THEN GROUP_TAC;
      ALL_TAC];
    SUBGOAL_THEN
     `?dn:A^2^2->bool.
        !t. t IN dn <=>
            t IN group_carrier gk /\
            group_mul gk t c0 = group_mul gk c0 t /\
            (jm:A^2^2->B^2^2)(group_mul gk t (group_inv gk c0)) IN
            gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))`
    (X_CHOOSE_THEN `dn:A^2^2->bool` (LABEL_TAC "dn")) THENL
     [EXISTS_TAC
       `{t:A^2^2 | t IN group_carrier gk /\
                   group_mul gk t c0 = group_mul gk c0 t /\
                   (jm:A^2^2->B^2^2)(group_mul gk t (group_inv gk c0)) IN
                   gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))}` THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC];
    EXISTS_TAC
     `\t:A^2^2. (jmi:B^2^2->A^2^2)((rt:B^2^2->B^2^2)
         ((jm:A^2^2->B^2^2)(group_mul gk t (group_inv gk c0))))` THEN
    EXISTS_TAC `dn:A^2^2->bool` THEN REWRITE_TAC[];
    (* dn is open in the centralizer *)
    CONJ_TAC THENL
     [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
      EXISTS_TAC
       `{t:A^2^2 | t IN topspace tk /\
                   (\t. (jm:A^2^2->B^2^2)(group_mul gk t (group_inv gk c0)))
                   t IN
                   gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `tl:(B^2^2)topology` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN GEN_TAC THEN CONV_TAC TAUT];
      ALL_TAC];
    (* continuity of the inverse *)
    CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`subtopology tk (dn:A^2^2->bool)`;
          `subtopology tl (IMAGE (jm:A^2^2->B^2^2) (group_carrier gk))`;
          `tk:(A^2^2)topology`;
          `\t:A^2^2. (rt:B^2^2->B^2^2)
             ((jm:A^2^2->B^2^2)(group_mul gk t (group_inv gk c0)))`;
          `jmi:B^2^2->A^2^2`] CONTINUOUS_MAP_COMPOSE) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL
           [`subtopology tk (dn:A^2^2->bool)`;
            `subtopology tl
              (gl2_unipotent_tube (rl,fl)
                 (r * (fl:B->real)(ring_of_num rl n)))`;
            `tl:(B^2^2)topology`;
            `\t:A^2^2. (jm:A^2^2->B^2^2)(group_mul gk t (group_inv gk c0))`;
            `rt:B^2^2->B^2^2`] CONTINUOUS_MAP_COMPOSE) THEN
          REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
           [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
            ASM_REWRITE_TAC[];
            REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                        IN_INTER] THEN
            ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                      IN_INTER] THEN
          X_GEN_TAC `t:A^2^2` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          CBDA_USE "f1" [`t:A^2^2`] (ASM_REWRITE_TAC[]) THEN
          DISCH_THEN(X_CHOOSE_THEN `p:A^2^2` STRIP_ASSUME_TAC) THEN
          ASM_REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `p:A^2^2` THEN
          ASM_REWRITE_TAC[]];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                    IN_INTER] THEN
        X_GEN_TAC `t:A^2^2` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        CBDA_USE "f1" [`t:A^2^2`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(X_CHOOSE_THEN `p:A^2^2` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC];
    CONJ_TAC THENL
     [X_GEN_TAC `t:A^2^2` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      CBDA_USE "f1" [`t:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A^2^2` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `u:A^2^2` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      CBDA_USE "f2" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The box of conjugates is open: every point u0^n c0, u0 in wt, has a       *)
(* neighbourhood whose elements are h^-1 (u^n c0) h with h in the open       *)
(* subgroup uu, u in wt, and q u = q u0 for a given locally constant q       *)
(* (GL2_REGULAR_CONJUGATION_CHART and CBDA_TORUS_ROOT).                      *)
(* ------------------------------------------------------------------------- *)

let CBDA_BOX_CHART = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2) (c0:A^2^2)
    (r:real) (wt:A^2^2->bool) (uu:A^2^2->bool) (q:A^2^2->complex)
    (u0:A^2^2).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm /\
     c0 IN group_carrier gk /\ gl2_regular_semisimple rk c0 /\
     &0 < r /\ r < fl(ring_of_num rl n) pow 2 /\
     (?c. c IN ring_carrier rl /\ fl c = r) /\
     open_in (subtopology tk (group_centralizer gk {c0})) wt /\
     (!u. u IN wt
          ==> jm u IN gl2_unipotent_tube (rl,fl) r /\
              gl2_regular_semisimple rk
                (group_mul gk (group_pow gk u n) c0)) /\
     uu subgroup_of gk /\ open_in tk uu /\
     (!u. u IN group_centralizer gk {c0}
          ==> ?v. open_in (subtopology tk (group_centralizer gk {c0})) v /\
                  u IN v /\ !u'. u' IN v ==> q u' = q u) /\
     u0 IN wt
     ==> ?v. open_in tk v /\
             group_mul gk (group_pow gk u0 n) c0 IN v /\
             !g. g IN v
                 ==> ?h u. h IN uu /\ u IN wt /\ q u = q u0 /\
                           g = group_mul gk (group_inv gk h)
                                 (group_mul gk
                                   (group_mul gk (group_pow gk u n) c0) h)`,
  EVERY
   [REPEAT GEN_TAC THEN
    INTRO_TAC "lcp deg egk egl etk etl ejm esm c0 reg rpos rlt rval wto wt \
               usub uop qlc u0";
    CBDA_SETUP_TAC;
    MP_TAC(ISPECL (cbda_setting @ [`c0:A^2^2`; `r:real`])
      CBDA_TORUS_ROOT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `qr:A^2^2->A^2^2`
     (X_CHOOSE_THEN `dn:A^2^2->bool` (fun th ->
        LABEL_TAC "ddo" (el 0 (CONJUNCTS th)) THEN
        LABEL_TAC "qrc" (el 1 (CONJUNCTS th)) THEN
        LABEL_TAC "qr1" (el 2 (CONJUNCTS th)) THEN
        LABEL_TAC "qr2" (el 3 (CONJUNCTS th)))));
    SUBGOAL_THEN
     `!t:A^2^2. t IN group_centralizer gk {c0} <=>
                t IN group_carrier gk /\
                group_mul gk t c0 = group_mul gk c0 t`
    (LABEL_TAC "cent") THENL
     [CBDA_ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING]; ALL_TAC];
    SUBGOAL_THEN
     `!u:A^2^2. u IN wt
                ==> u IN group_carrier gk /\
                    group_mul gk u c0 = group_mul gk c0 u`
    (LABEL_TAC "wtc") THENL
     [USE_THEN "wto" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; IN_INTER] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!t:A^2^2. t IN dn
                ==> t IN group_carrier gk /\
                    group_mul gk t c0 = group_mul gk c0 t`
    (LABEL_TAC "ddc") THENL
     [USE_THEN "ddo" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; IN_INTER] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `group_id gk:A^2^2 IN uu` ASSUME_TAC THENL
     [USE_THEN "usub" MP_TAC THEN SIMP_TAC[subgroup_of]; ALL_TAC];
    CBDA_USE "wtc" [`u0:A^2^2`] (ASM_REWRITE_TAC[]) THEN STRIP_TAC;
    CBDA_USE "wt" [`u0:A^2^2`] (ASM_REWRITE_TAC[]) THEN STRIP_TAC;
    CBDA_USE "qr2" [`u0:A^2^2`] (ASM_REWRITE_TAC[]) THEN STRIP_TAC;
    CBDA_USE "ddc" [`group_mul gk (group_pow gk u0 n) c0:A^2^2`]
      (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC;
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `c0:A^2^2`;
      `group_mul gk (group_pow gk u0 n) c0:A^2^2`]
     GL2_REGULAR_CONJUGATION_CHART) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A^2^2->bool`
     (X_CHOOSE_THEN `yc:A^2^2->A^2^2`
       (X_CHOOSE_THEN `tc:A^2^2->A^2^2` (fun th ->
          let cs = CONJUNCTS th in
          MAP_EVERY ASSUME_TAC (butlast cs) THEN
          LABEL_TAC "ch" (CBDA_FLIP_LAST_RULE(last cs))))));
    SUBGOAL_THEN `!g:A^2^2. g IN v ==> g IN group_carrier gk`
    (LABEL_TAC "vsub") THENL
     [MP_TAC(ISPECL [`tk:(A^2^2)topology`; `v:A^2^2->bool`]
        OPEN_IN_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN SIMP_TAC[];
      ALL_TAC];
    CBDA_USE "qlc" [`u0:A^2^2`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `v0:A^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "v0c"))));
    SUBGOAL_THEN
     `?oo:A^2^2->bool.
        open_in tk oo /\
        !x. x IN group_carrier gk /\ group_mul gk x c0 = group_mul gk c0 x
            ==> (x IN oo <=>
                 x IN dn /\ (qr:A^2^2->A^2^2) x IN v0 /\ qr x IN wt)`
    (X_CHOOSE_THEN `oo:A^2^2->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "oo"))) THENL
     [MP_TAC(ISPECL
       [`qr:A^2^2->A^2^2`; `subtopology tk (dn:A^2^2->bool)`;
        `subtopology tk (group_centralizer gk {c0:A^2^2})`;
        `(v0:A^2^2->bool) INTER wt`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      CBDA_ASM_SIMP_TAC[OPEN_IN_INTER] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`tk:(A^2^2)topology`;
        `{x:A^2^2 | x IN topspace(subtopology tk dn) /\
                    (qr:A^2^2->A^2^2) x IN v0 INTER wt}`;
        `dn:A^2^2->bool`; `group_centralizer gk {c0:A^2^2}`]
       OPEN_IN_TRANS) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `oo:A^2^2->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:A^2^2` THEN
      CONV_TAC TAUT;
      ALL_TAC];
    SUBGOAL_THEN `group_mul gk (group_pow gk u0 n) c0:A^2^2 IN oo`
    ASSUME_TAC THENL
     [CBDA_USE "oo" [`group_mul gk (group_pow gk u0 n) c0:A^2^2`]
        (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `open_in tk {g:A^2^2 | g IN v /\ (yc:A^2^2->A^2^2) g IN uu /\
                            (tc:A^2^2->A^2^2) g IN oo}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC OPEN_IN_TRANS_FULL THEN EXISTS_TAC `v:A^2^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `{g:A^2^2 | g IN v /\ (yc:A^2^2->A^2^2) g IN uu /\
                   (tc:A^2^2->A^2^2) g IN oo} =
        {g | g IN topspace(subtopology tk v) /\ yc g IN uu} INTER
        {g | g IN topspace(subtopology tk v) /\ tc g IN oo}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM;
                    TOPSPACE_SUBTOPOLOGY] THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "vsub" (fun th -> MESON_TAC[th]);
        MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
        MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `tk:(A^2^2)topology` THEN ASM_REWRITE_TAC[]];
      ALL_TAC];
    EXISTS_TAC
     `{g:A^2^2 | g IN v /\ (yc:A^2^2->A^2^2) g IN uu /\
                 (tc:A^2^2->A^2^2) g IN oo}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    X_GEN_TAC `g:A^2^2` THEN STRIP_TAC;
    CBDA_USE "ch" [`g:A^2^2`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (butlast cs) THEN MP_TAC(SYM(last cs)));
    CBDA_USE "oo" [`(tc:A^2^2->A^2^2) g`] (ASM_REWRITE_TAC[]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC;
    CBDA_USE "qr1" [`(tc:A^2^2->A^2^2) g`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC;
    DISCH_THEN(fun th ->
      MAP_EVERY EXISTS_TAC
       [`(yc:A^2^2->A^2^2) g`; `(qr:A^2^2->A^2^2)((tc:A^2^2->A^2^2) g)`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "v0c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ACCEPT_TAC th])]);;

(* ------------------------------------------------------------------------- *)
(* The function on the box of conjugates: f(h^-1 (u^n c0) h) = q u for h in  *)
(* uu and u in wt, f = 0 elsewhere; it is a test function when q is locally  *)
(* constant on the centralizer and vanishes on wt off a compact subset k0.   *)
(* ------------------------------------------------------------------------- *)

let CBDA_BOX_FUNCTION = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2) (c0:A^2^2)
    (r:real) (wt:A^2^2->bool) (uu:A^2^2->bool) (q:A^2^2->complex)
    (k0:A^2^2->bool).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm /\
     c0 IN group_carrier gk /\ gl2_regular_semisimple rk c0 /\
     &0 < r /\ r < fl(ring_of_num rl n) pow 2 /\
     (?c. c IN ring_carrier rl /\ fl c = r) /\
     open_in (subtopology tk (group_centralizer gk {c0})) wt /\
     (!u. u IN wt
          ==> jm u IN gl2_unipotent_tube (rl,fl) r /\
              gl2_regular_semisimple rk
                (group_mul gk (group_pow gk u n) c0)) /\
     (!u u' y. u IN wt /\ u' IN wt /\ y IN group_carrier gl /\
               jm(group_mul gk (group_pow gk u' n) c0) =
               group_mul gl (group_inv gl y)
                 (group_mul gl (jm(group_mul gk (group_pow gk u n) c0)) y)
               ==> u' = u) /\
     uu subgroup_of gk /\ open_in tk uu /\ compact_in tk uu /\
     (!u. u IN group_centralizer gk {c0}
          ==> ?v. open_in (subtopology tk (group_centralizer gk {c0})) v /\
                  u IN v /\ !u'. u' IN v ==> q u' = q u) /\
     compact_in tk k0 /\ k0 SUBSET wt /\
     (!u. u IN wt /\ ~(q u = Cx(&0)) ==> u IN k0)
     ==> ?f:A^2^2->complex.
           is_test_fn_on tk f /\
           (!h u. h IN uu /\ u IN wt
                  ==> f(group_mul gk (group_inv gk h)
                         (group_mul gk
                           (group_mul gk (group_pow gk u n) c0) h)) = q u) /\
           (!g. ~(f g = Cx(&0))
                ==> ?h u. h IN uu /\ u IN wt /\
                          g = group_mul gk (group_inv gk h)
                                (group_mul gk
                                  (group_mul gk (group_pow gk u n) c0) h))`,
  EVERY
   [REPEAT GEN_TAC THEN
    INTRO_TAC "lcp deg egk egl etk etl ejm esm c0 reg rpos rlt rval wto wt \
               inj usub uop ucp qlc kcp ksub supp";
    CBDA_SETUP_TAC;
    SUBGOAL_THEN
     `!t:A^2^2. t IN group_centralizer gk {c0} <=>
                t IN group_carrier gk /\
                group_mul gk t c0 = group_mul gk c0 t`
    (LABEL_TAC "cent") THENL
     [CBDA_ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING]; ALL_TAC];
    SUBGOAL_THEN
     `!u:A^2^2. u IN wt
                ==> u IN group_carrier gk /\
                    group_mul gk u c0 = group_mul gk c0 u`
    (LABEL_TAC "wtc") THENL
     [USE_THEN "wto" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; IN_INTER] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `(!h:A^2^2. h IN uu ==> h IN group_carrier gk) /\
      group_id gk IN uu /\
      (!h:A^2^2. h IN uu ==> group_inv gk h IN uu) /\
      (!h h':A^2^2. h IN uu /\ h' IN uu ==> group_mul gk h h' IN uu)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "usub" MP_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
      SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!u:A^2^2. u IN wt
                ==> group_mul gk (group_pow gk u n) c0 IN group_carrier gk`
    (LABEL_TAC "pcar") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_POW THEN
      CBDA_USE "wtc" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN SIMP_TAC[];
      ALL_TAC];
    (* the function *)
    SUBGOAL_THEN
     `?f:A^2^2->complex.
        !g. f g =
            if ?h u. h IN uu /\ u IN wt /\
                     g = group_mul gk (group_inv gk h)
                           (group_mul gk
                             (group_mul gk (group_pow gk u n) c0) h)
            then q(@u. u IN wt /\
                       ?h. h IN uu /\
                           g = group_mul gk (group_inv gk h)
                                 (group_mul gk
                                   (group_mul gk (group_pow gk u n) c0) h))
            else Cx(&0)`
    (X_CHOOSE_THEN `f:A^2^2->complex` (LABEL_TAC "fdef")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; EXISTS_REFL]; ALL_TAC];
    (* well defined *)
    SUBGOAL_THEN
     `!h u h' u':A^2^2.
        h IN uu /\ u IN wt /\ h' IN uu /\ u' IN wt /\
        group_mul gk (group_inv gk h)
          (group_mul gk (group_mul gk (group_pow gk u n) c0) h) =
        group_mul gk (group_inv gk h')
          (group_mul gk (group_mul gk (group_pow gk u' n) c0) h')
        ==> u' = u`
    (LABEL_TAC "W") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(h:A^2^2) IN group_carrier gk /\ h' IN group_carrier gk /\
        group_mul gk (group_pow gk u n) c0 IN group_carrier gk /\
        group_mul gk (group_pow gk u' n) c0 IN group_carrier gk`
      STRIP_ASSUME_TAC THENL [CBDA_ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`gk:(A^2^2)group`; `group_mul gk (group_pow gk u n) c0:A^2^2`;
        `group_mul gk (group_pow gk u' n) c0:A^2^2`; `h:A^2^2`; `h':A^2^2`]
       CBDA_CONJ_EQ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      SUBGOAL_THEN
       `group_mul gk h (group_inv gk h'):A^2^2 IN group_carrier gk`
      ASSUME_TAC THENL
       [CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      USE_THEN "inj" MATCH_MP_TAC THEN
      EXISTS_TAC `(jm:A^2^2->B^2^2)(group_mul gk h (group_inv gk h'))` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "jmcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "jmconj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC];
    (* values *)
    SUBGOAL_THEN
     `!h u:A^2^2.
        h IN uu /\ u IN wt
        ==> (f:A^2^2->complex)
             (group_mul gk (group_inv gk h)
               (group_mul gk (group_mul gk (group_pow gk u n) c0) h)) = q u`
    (LABEL_TAC "V") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "fdef" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      SUBGOAL_THEN
       `?h' u':A^2^2.
          h' IN uu /\ u' IN wt /\
          group_mul gk (group_inv gk h)
            (group_mul gk (group_mul gk (group_pow gk u n) c0) h) =
          group_mul gk (group_inv gk h')
            (group_mul gk (group_mul gk (group_pow gk u' n) c0) h')`
       (fun th -> REWRITE_TAC[th]) THENL
       [MAP_EVERY EXISTS_TAC [`h:A^2^2`; `u:A^2^2`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
      X_GEN_TAC `u':A^2^2` THEN REWRITE_TAC[] THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `h':A^2^2` STRIP_ASSUME_TAC)) THEN
        USE_THEN "W" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`h:A^2^2`; `h':A^2^2`] THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `h:A^2^2` THEN ASM_REWRITE_TAC[]];
      ALL_TAC];
    (* support *)
    SUBGOAL_THEN
     `!g:A^2^2.
        ~((f:A^2^2->complex) g = Cx(&0))
        ==> ?h u. h IN uu /\ u IN wt /\
                  g = group_mul gk (group_inv gk h)
                        (group_mul gk
                          (group_mul gk (group_pow gk u n) c0) h)`
    (LABEL_TAC "Z") THENL
     [GEN_TAC THEN
      USE_THEN "fdef" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th]) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    REMOVE_THEN "fdef" (K ALL_TAC);
    (* invariance under conjugation by uu *)
    SUBGOAL_THEN
     `!h g:A^2^2.
        h IN uu /\ g IN group_carrier gk
        ==> (f:A^2^2->complex)
             (group_mul gk (group_inv gk h) (group_mul gk g h)) = f g`
    (LABEL_TAC "INV") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(h:A^2^2) IN group_carrier gk` ASSUME_TAC THENL
       [CBDA_ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC
       `?h2 u:A^2^2.
          h2 IN uu /\ u IN wt /\
          g = group_mul gk (group_inv gk h2)
                (group_mul gk (group_mul gk (group_pow gk u n) c0) h2)`
      THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `h2:A^2^2`
         (X_CHOOSE_THEN `u:A^2^2` STRIP_ASSUME_TAC)) THEN
        FIRST_X_ASSUM SUBST_ALL_TAC THEN
        MP_TAC(ISPECL
         [`gk:(A^2^2)group`; `group_mul gk (group_pow gk u n) c0:A^2^2`;
          `h2:A^2^2`; `h:A^2^2`] CBDA_CONJ_CONJ) THEN
        CBDA_ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        CBDA_ASM_SIMP_TAC[];
        SUBGOAL_THEN
         `(f:A^2^2->complex) g = Cx(&0) /\
          f(group_mul gk (group_inv gk h) (group_mul gk g h)) = Cx(&0)`
         (fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
        USE_THEN "Z" (fun z -> DISCH_THEN(MP_TAC o MATCH_MP z)) THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(X_CHOOSE_THEN `h3:A^2^2`
           (X_CHOOSE_THEN `u:A^2^2` STRIP_ASSUME_TAC)) THEN
          FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
          REWRITE_TAC[] THEN
          MAP_EVERY EXISTS_TAC
           [`group_mul gk h3 (group_inv gk h):A^2^2`; `u:A^2^2`] THEN
          CBDA_ASM_SIMP_TAC[] THEN
          MATCH_MP_TAC CBDA_CONJ_EQ THEN CBDA_ASM_SIMP_TAC[]]];
      ALL_TAC];
    (* compactness of the box over k0 *)
    SUBGOAL_THEN
     `continuous_map (prod_topology tk tk,tk)
       (\z:A^2^2#A^2^2.
          group_mul gk (group_inv gk (FST z))
            (group_mul gk (group_mul gk (group_pow gk (SND z) n) c0)
                          (FST z)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
        ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
        MP_TAC(ISPECL
         [`prod_topology (tk:(A^2^2)topology) tk`; `tk:(A^2^2)topology`;
          `tk:(A^2^2)topology`; `SND:A^2^2#A^2^2->A^2^2`;
          `\x:A^2^2. group_pow gk x n`] CONTINUOUS_MAP_COMPOSE) THEN
        REWRITE_TAC[o_DEF; CONTINUOUS_MAP_SND] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC CBDROOT_CONTINUOUS_MAP_GROUP_POW THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC];
    SUBGOAL_THEN
     `compact_in tk
       (IMAGE (\z:A^2^2#A^2^2.
                 group_mul gk (group_inv gk (FST z))
                   (group_mul gk (group_mul gk (group_pow gk (SND z) n) c0)
                                 (FST z)))
              (uu CROSS k0))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `prod_topology (tk:(A^2^2)topology) tk` THEN
      ASM_REWRITE_TAC[COMPACT_IN_CROSS];
      ALL_TAC];
    EXISTS_TAC `f:A^2^2->complex` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CBDA_TEST_FN_COMPACT_LOCAL THEN
    EXISTS_TAC
     `IMAGE (\z:A^2^2#A^2^2.
               group_mul gk (group_inv gk (FST z))
                 (group_mul gk (group_mul gk (group_pow gk (SND z) n) c0)
                               (FST z)))
            (uu CROSS k0)` THEN
    ASM_REWRITE_TAC[];
    (* f vanishes off the compact set *)
    CONJ_TAC THENL
     [X_GEN_TAC `g:A^2^2` THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN
      CBDA_USE "Z" [`g:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `h:A^2^2`
       (X_CHOOSE_THEN `u:A^2^2` STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY EXISTS_TAC [`h:A^2^2`; `u:A^2^2`] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "supp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CBDA_USE "V" [`h:A^2^2`; `u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    (* f is locally constant at the points of the compact set *)
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`h0:A^2^2`; `u0:A^2^2`] THEN STRIP_TAC;
    SUBGOAL_THEN `(u0:A^2^2) IN wt` ASSUME_TAC THENL
     [USE_THEN "ksub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `(h0:A^2^2) IN group_carrier gk /\
      group_inv gk h0 IN group_carrier gk /\
      group_mul gk (group_pow gk u0 n) c0 IN group_carrier gk`
    STRIP_ASSUME_TAC THENL
     [CBDA_ASM_SIMP_TAC[GROUP_INV]; ALL_TAC];
    MP_TAC(ISPECL
     (cbda_setting @
      [`c0:A^2^2`; `r:real`; `wt:A^2^2->bool`; `uu:A^2^2->bool`;
       `q:A^2^2->complex`; `u0:A^2^2`]) CBDA_BOX_CHART) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vch"))));
    SUBGOAL_THEN
     `group_mul gk (h0:A^2^2)
        (group_mul gk
          (group_mul gk (group_inv gk h0)
            (group_mul gk (group_mul gk (group_pow gk u0 n) c0) h0))
          (group_inv gk h0)) =
      group_mul gk (group_pow gk u0 n) c0 /\
      group_mul gk (group_inv gk h0)
        (group_mul gk (group_mul gk (group_pow gk u0 n) c0) h0) IN
      group_carrier gk`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_mul gk (group_pow gk u0 n) c0:A^2^2 IN group_carrier gk` THEN
      SPEC_TAC(`group_mul gk (group_pow gk u0 n) c0:A^2^2`,`a:A^2^2`) THEN
      REPEAT STRIP_TAC THENL
       [GROUP_TAC; CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
      ALL_TAC];
    SUBGOAL_THEN
     `(f:A^2^2->complex)
       (group_mul gk (group_inv gk h0)
         (group_mul gk (group_mul gk (group_pow gk u0 n) c0) h0)) = q u0`
    ASSUME_TAC THENL
     [USE_THEN "V" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC];
    EXISTS_TAC
     `{g:A^2^2 | g IN topspace tk /\
                 (\g. group_mul gk h0 (group_mul gk g (group_inv gk h0))) g
                 IN v}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `tk:(A^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      ALL_TAC];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:A^2^2` THEN STRIP_TAC;
    CBDA_USE "vch"
      [`group_mul gk h0 (group_mul gk y (group_inv gk h0)):A^2^2`]
      (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `h:A^2^2`
     (X_CHOOSE_THEN `u:A^2^2` STRIP_ASSUME_TAC));
    SUBGOAL_THEN
     `y:A^2^2 =
      group_mul gk (group_inv gk h0)
        (group_mul gk
          (group_mul gk h0 (group_mul gk y (group_inv gk h0))) h0)`
    SUBST1_TAC THENL [GROUP_TAC; ALL_TAC];
    CBDA_USE "INV"
     [`h0:A^2^2`;
      `group_mul gk h0 (group_mul gk y (group_inv gk h0)):A^2^2`]
     (CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    CBDA_USE "V" [`h:A^2^2`; `u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* More general lemmas (the zero test function; the image of a relatively    *)
(* open set under an embedding; twisted conjugation twice).                  *)
(* ------------------------------------------------------------------------- *)

let CBDA_TEST_FN_ZERO = prove
 (`!top:A topology. is_test_fn_on top (\x. Cx(&0))`,
  EVERY
   [GEN_TAC THEN REWRITE_TAC[is_test_fn_on];
    CONJ_TAC THENL
     [MESON_TAC[OPEN_IN_TOPSPACE]; MESON_TAC[COMPACT_IN_EMPTY]]]);;

let CBDA_EMBEDDING_OPEN_IMAGE = prove
 (`!(top:A topology) (top':B topology) (f:A->B) h u.
     embedding_map (top,top') f /\ h SUBSET topspace top /\ open_in top u
     ==> open_in (subtopology top' (IMAGE f h)) (IMAGE f (h INTER u))`,
  EVERY
   [REPEAT STRIP_TAC;
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET);
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP EMBEDDING_IMP_INJECTIVE_MAP);
    MP_TAC(ISPECL
     [`f:A->B`; `top:A topology`;
      `subtopology top' (IMAGE (f:A->B) (topspace top))`; `u:A->bool`]
     HOMEOMORPHIC_MAP_OPENNESS) THEN
    ASM_REWRITE_TAC[GSYM embedding_map] THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    DISCH_THEN(X_CHOOSE_THEN `oo:B->bool` STRIP_ASSUME_TAC);
    EXISTS_TAC `oo:B->bool` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE] THEN
    ASM_SMT_TAC[SUBSET]]);;

let CBDA_TWIST_TWIST = prove
 (`!(G:A group) (s:A->A) x y a.
     group_homomorphism (G,G) s /\
     x IN group_carrier G /\ y IN group_carrier G /\ a IN group_carrier G
     ==> group_mul G (group_inv G y)
           (group_mul G
             (group_mul G (group_inv G x) (group_mul G a (s x))) (s y)) =
         group_mul G (group_inv G (group_mul G x y))
           (group_mul G a (s(group_mul G x y)))`,
  EVERY
   [REPEAT STRIP_TAC;
    SUBGOAL_THEN
     `(s:A->A) x IN group_carrier G /\ s y IN group_carrier G /\
      s(group_mul G x y) = group_mul G (s x) (s y)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      CBDA_ASM_SIMP_TAC[];
      ALL_TAC];
    ASM_REWRITE_TAC[] THEN GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The image under jm of hk meet uu, for a closed subgroup hk and a compact  *)
(* open subgroup uu of GL2(rk): a compact open subgroup of jm(hk).           *)
(* ------------------------------------------------------------------------- *)

let CBDA_IMAGE_SUBGROUP = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2)
    (hk:A^2^2->bool) (uu:A^2^2->bool).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm /\
     hk subgroup_of gk /\ closed_in tk hk /\
     uu subgroup_of gk /\ open_in tk uu /\ compact_in tk uu
     ==> IMAGE jm (hk INTER uu) subgroup_of gl /\
         IMAGE jm (hk INTER uu) SUBSET IMAGE jm hk /\
         open_in (subtopology tl (IMAGE jm hk)) (IMAGE jm (hk INTER uu)) /\
         compact_in tl (IMAGE jm (hk INTER uu))`,
  EVERY
   [REPEAT GEN_TAC THEN STRIP_TAC;
    CBDA_SETUP_TAC;
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `gk:(A^2^2)group` THEN CBDA_ASM_SIMP_TAC[SUBGROUP_OF_INTER];
      MATCH_MP_TAC IMAGE_SUBSET THEN REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC CBDA_EMBEDDING_OPEN_IMAGE THEN
      EXISTS_TAC `tk:(A^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `tk:(A^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A point with regular norm is sigma-conjugate to a point whose norm is     *)
(* the image of a regular element of GL2(rk) (the companion matrix of the    *)
(* trace and the determinant of the norm).                                   *)
(* ------------------------------------------------------------------------- *)

let CBDA_NORM_BASE = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2) (d0:B^2^2).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm /\
     d0 IN group_carrier gl /\
     gl2_regular_semisimple rl (sigma_norm_pow gl sm n d0)
     ==> ?y c0. y IN group_carrier gl /\ c0 IN group_carrier gk /\
                gl2_regular_semisimple rk c0 /\
                sigma_norm_pow gl sm n
                  (group_mul gl (group_inv gl y) (group_mul gl d0 (sm y))) =
                jm c0`,
  EVERY
   [REPEAT GEN_TAC THEN STRIP_TAC;
    CBDA_SETUP_TAC;
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `d0:B^2^2`] TWISTED_NORM_TRACE_DET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC));
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `d0:B^2^2`; `d0:B^2^2`] TWISTED_NORM_SIGMA_CONJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1);
    SUBGOAL_THEN `(b:A) IN ring_carrier rk` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC];
    SUBGOAL_THEN
     `ring_sub rk (ring_mul rk (ring_0 rk) a)
                  (ring_mul rk (ring_neg rk b) (ring_1 rk)) = b:A`
    ASSUME_TAC THENL [RING_TAC; ALL_TAC];
    ABBREV_TAC
     `c0:A^2^2 = ring_mat2 (ring_0 rk) (ring_neg rk b) (ring_1 rk) (a:A)`;
    SUBGOAL_THEN
     `(c0:A^2^2) IN group_carrier gk /\ ring_matrix_trace rk c0 = a /\
      ring_matrix_det rk c0 = b`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "gk" THEN EXPAND_TAC "c0" THEN
      CBDA_ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MATRIX_TRACE_MAT2;
                   RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_NEG;
                   RING_ADD_LZERO];
      ALL_TAC];
    SUBGOAL_THEN `ring_matrix rk (c0:A^2^2)` ASSUME_TAC THENL
     [UNDISCH_TAC `(c0:A^2^2) IN group_carrier gk` THEN
      EXPAND_TAC "gk" THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      ALL_TAC];
    SUBGOAL_THEN
     `ring_matrix_trace rl ((jm:A^2^2->B^2^2) c0) = (j:A->B) a /\
      ring_matrix_det rl (jm c0) = j b`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "jm" THEN
      CBDA_ASM_SIMP_TAC[RING_MATRIX_TRACE_MAP; RING_MATRIX_DET_MAP];
      ALL_TAC];
    SUBGOAL_THEN `gl2_regular_semisimple rl ((jm:A^2^2->B^2^2) c0)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `gl2_regular_semisimple rl (sigma_norm_pow gl sm n (d0:B^2^2))` THEN
      ASM_REWRITE_TAC[gl2_regular_semisimple];
      ALL_TAC];
    SUBGOAL_THEN `gl2_regular_semisimple rk (c0:A^2^2)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c0:A^2^2`]
        CBDA_REGULAR_MAP) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    MP_TAC(ISPECL
     [`rl:B ring`; `sigma_norm_pow gl sm n (d0:B^2^2)`;
      `(jm:A^2^2->B^2^2) c0`] CBDOI_GL2_REGULAR_CONJUGATE) THEN
    CBDA_ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B^2^2` STRIP_ASSUME_TAC);
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `d0:B^2^2`; `g:B^2^2`] TWISTED_NORM_SIGMA_CONJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1);
    MAP_EVERY EXISTS_TAC [`g:B^2^2`; `c0:A^2^2`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The transfer along a regular slice: the function on the box whose         *)
(* orbital integrals at u^n c0 are the twisted orbital integrals of ph at    *)
(* jm u * d1, u in wt, for coupled measures at the conjugator 1.             *)
(* ------------------------------------------------------------------------- *)

let CBDA_REGULAR_TRANSFER = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2) (d1:B^2^2)
    (c0:A^2^2) (r:real) (wt:A^2^2->bool) (k0:A^2^2->bool) (ck:B^2^2->bool)
    (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (ph:B^2^2->complex).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm /\
     d1 IN group_carrier gl /\ c0 IN group_carrier gk /\
     gl2_regular_semisimple rk c0 /\
     &0 < r /\ r < fl(ring_of_num rl n) pow 2 /\
     (?c. c IN ring_carrier rl /\ fl c = r) /\
     twisted_centralizer gl sm d1 = IMAGE jm (group_centralizer gk {c0}) /\
     (!u. u IN group_centralizer gk {c0}
          ==> sigma_norm_pow gl sm n (group_mul gl (jm u) d1) =
              jm(group_mul gk (group_pow gk u n) c0)) /\
     open_in (subtopology tk (group_centralizer gk {c0})) wt /\
     (!u. u IN wt
          ==> jm u IN gl2_unipotent_tube (rl,fl) r /\
              gl2_regular_semisimple rk
                (group_mul gk (group_pow gk u n) c0) /\
              group_centralizer gk {group_mul gk (group_pow gk u n) c0} =
              group_centralizer gk {c0} /\
              twisted_centralizer gl sm (group_mul gl (jm u) d1) =
              IMAGE jm (group_centralizer gk {c0})) /\
     (!u u' y. u IN wt /\ u' IN wt /\ y IN group_carrier gl /\
               jm(group_mul gk (group_pow gk u' n) c0) =
               group_mul gl (group_inv gl y)
                 (group_mul gl (jm(group_mul gk (group_pow gk u n) c0)) y)
               ==> u' = u) /\
     compact_in tk k0 /\ k0 SUBSET wt /\ compact_in tl ck /\
     (!x u. x IN group_carrier gl /\ u IN wt /\
            ~(ph(group_mul gl (group_inv gl x)
                   (group_mul gl (group_mul gl (jm u) d1) (sm x))) = Cx(&0))
            ==> u IN k0 /\
                ?h0 c. h0 IN IMAGE jm (group_centralizer gk {c0}) /\
                       c IN ck /\ x = group_mul gl h0 c) /\
     haar_measure gl tl mul /\ haar_measure gk tk muk /\
     is_test_fn_on tl ph
     ==> ?f:A^2^2->complex.
           is_test_fn_on tk f /\
           (!g. ~(f g = Cx(&0))
                ==> ?h u. h IN group_carrier gk /\ u IN wt /\
                          g = group_mul gk (group_inv gk h)
                                (group_mul gk
                                  (group_mul gk (group_pow gk u n) c0) h)) /\
           (!u nu1 nu2 v v'.
                u IN wt /\
                haar_measure
                  (subgroup_generated gk
                    (group_centralizer gk
                      {group_mul gk (group_pow gk u n) c0}))
                  (subtopology tk
                    (group_centralizer gk
                      {group_mul gk (group_pow gk u n) c0}))
                  nu1 /\
                haar_measure
                  (subgroup_generated gl
                    (twisted_centralizer gl sm (group_mul gl (jm u) d1)))
                  (subtopology tl
                    (twisted_centralizer gl sm (group_mul gl (jm u) d1)))
                  nu2 /\
                twisted_coupled gl jm (group_id gl) nu1 nu2 /\
                is_twisted_orbital_integral_on gl tl sm
                  (group_mul gl (jm u) d1) mul nu2 ph v' /\
                is_orbital_integral_on gk tk
                  (group_mul gk (group_pow gk u n) c0) muk nu1 f v
                ==> v' = v)`,
  EVERY
   [REPEAT GEN_TAC THEN
    INTRO_TAC "lcp deg egk egl etk etl ejm esm d1 c0 reg rpos rlt rval tceq \
               npow wto wt inj kcp ksub ccp cov hmul hmuk tph";
    CBDA_SETUP_TAC;
    CBDA_USE "tcsub" [`d1:B^2^2`] (ASM_REWRITE_TAC[]) THEN
    USE_THEN "tceq" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hsub") (LABEL_TAC "hcl"));
    (* if the image of the centralizer has no Haar measure, f = 0 *)
    ASM_CASES_TAC
     `?et:(B^2^2)measure_space.
        haar_measure
         (subgroup_generated gl
           (IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0})))
         (subtopology tl
           (IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0}))) et`
    THENL
     [ALL_TAC;
      EXISTS_TAC `\g:A^2^2. Cx(&0)` THEN REWRITE_TAC[CBDA_TEST_FN_ZERO] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      CBDA_USE "wt" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      EXISTS_TAC `nu2:(B^2^2)measure_space` THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(X_CHOOSE_THEN `et:(B^2^2)measure_space`
      (LABEL_TAC "het"));
    (* a compact open subgroup of GL2(rk) *)
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "usub" (el 4 cs) THEN LABEL_TAC "uop" (el 5 cs) THEN
      LABEL_TAC "ucp" (el 6 cs));
    ABBREV_TAC
     `uu:A^2^2->bool =
      group_carrier(general_linear_group(local_integers (rk:A ring)))`;
    SUBGOAL_THEN `group_centralizer gk {c0:A^2^2} subgroup_of gk`
    (LABEL_TAC "csub") THENL
     [REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER]; ALL_TAC];
    SUBGOAL_THEN `closed_in tk (group_centralizer gk {c0:A^2^2})`
    (LABEL_TAC "ccl") THENL
     [MATCH_MP_TAC CBDOI_GROUP_CENTRALIZER_CLOSED THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!u:A^2^2. u IN group_centralizer gk {c0} ==> u IN group_carrier gk`
    (LABEL_TAC "ccar") THENL
     [REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!u:A^2^2. u IN wt ==> u IN group_centralizer gk {c0}`
    (LABEL_TAC "wtc") THENL
     [USE_THEN "wto" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; IN_INTER] THEN SIMP_TAC[];
      ALL_TAC];
    MP_TAC(ISPECL
     (cbda_setting @ [`group_centralizer gk {c0:A^2^2}`; `uu:A^2^2->bool`])
     CBDA_IMAGE_SUBGROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "vsub" (el 0 cs) THEN LABEL_TAC "vinc" (el 1 cs) THEN
      LABEL_TAC "vop" (el 2 cs) THEN LABEL_TAC "vcp" (el 3 cs));
    SUBGOAL_THEN
     `!x y:B^2^2.
        x IN IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0}) /\
        y IN IMAGE jm (group_centralizer gk {c0})
        ==> group_mul gl x y = group_mul gl y x`
    (LABEL_TAC "habel") THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:A^2^2` THEN DISCH_TAC THEN
      X_GEN_TAC `b:A^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `group_mul gk a b = group_mul gk b (a:A^2^2)`
       (MP_TAC o AP_TERM `jm:A^2^2->B^2^2`) THENL
       [MP_TAC(ISPECL [`rk:A ring`; `c0:A^2^2`; `a:A^2^2`; `b:A^2^2`]
          GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN) THEN
        REWRITE_TAC[GSYM gl2_regular_semisimple] THEN ASM_REWRITE_TAC[];
        CBDA_ASM_SIMP_TAC[]];
      ALL_TAC];
    SUBGOAL_THEN `~(measure_value muk (uu:A^2^2->bool) = &0)`
    (LABEL_TAC "muu") THENL
     [MP_TAC(ISPECL [`gk:(A^2^2)group`; `tk:(A^2^2)topology`;
                     `muk:(A^2^2)measure_space`] CBDOI_HAAR_MEASURE_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `uu:A^2^2->bool` o last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`gk:(A^2^2)group`; `tk:(A^2^2)topology`;
                     `muk:(A^2^2)measure_space`; `uu:A^2^2->bool`]
        HAAR_MEASURE_OPEN_POS) THEN
      ASM_REWRITE_TAC[measure_null] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `group_id gk:A^2^2` THEN
      USE_THEN "usub" MP_TAC THEN SIMP_TAC[subgroup_of];
      ALL_TAC];
    SUBGOAL_THEN `measure_carrier mul = group_carrier (gl:(B^2^2)group)`
    (LABEL_TAC "mulcar") THENL
     [MP_TAC(ISPECL [`gl:(B^2^2)group`; `tl:(B^2^2)topology`;
                     `mul:(B^2^2)measure_space`] CBDOI_HAAR_MEASURE_FACTS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC];
    (* the weight and the fibre integral *)
    MP_TAC(ISPECL
     [`gl:(B^2^2)group`; `tl:(B^2^2)topology`;
      `IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0})`;
      `et:(B^2^2)measure_space`; `ck:B^2^2->bool`] DESCENT_WEIGHT_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `al:B^2^2->real`
     (CONJUNCTS_THEN2 (LABEL_TAC "alpos")
       (CONJUNCTS_THEN2 (LABEL_TAC "altest") (LABEL_TAC "alint"))));
    MP_TAC(ISPECL
     [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `sm:B^2^2->B^2^2`;
      `mul:(B^2^2)measure_space`;
      `IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0})`;
      `d1:B^2^2`; `ph:B^2^2->complex`; `al:B^2^2->real`] DESCENT_TEST_FN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ABBREV_TAC
     `psi = \u:B^2^2.
              measure_integral mul
               (\x:B^2^2. (al:B^2^2->real) x %
                          (ph:B^2^2->complex)
                           (group_mul gl (group_inv gl x)
                             (group_mul gl (group_mul gl u d1) (sm x))))` THEN
    DISCH_THEN(LABEL_TAC "psit");
    (* the set H C *)
    SUBGOAL_THEN
     `?yy:B^2^2->bool.
        !x. x IN yy <=>
            ?h c. h IN IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0}) /\
                  c IN ck /\ x = group_mul gl h c`
    (X_CHOOSE_THEN `yy:B^2^2->bool` (LABEL_TAC "yy")) THENL
     [EXISTS_TAC
       `{x:B^2^2 |
         ?h c. h IN IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0}) /\
               c IN ck /\ x = group_mul gl h c}` THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC];
    SUBGOAL_THEN
     `(!h:B^2^2. h IN IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0})
                 ==> h IN group_carrier gl) /\
      (!c:B^2^2. c IN ck ==> c IN group_carrier gl)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "hsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN SIMP_TAC[];
        USE_THEN "ccp" (MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
        ASM_REWRITE_TAC[SUBSET] THEN SIMP_TAC[]];
      ALL_TAC];
    SUBGOAL_THEN `(yy:B^2^2->bool) SUBSET group_carrier gl`
    (LABEL_TAC "y1") THENL
     [REWRITE_TAC[SUBSET] THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      CBDA_ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC];
    SUBGOAL_THEN
     `!h y:B^2^2.
        h IN IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0}) /\
        y IN yy
        ==> group_mul gl h y IN yy`
    (LABEL_TAC "y2") THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`h:B^2^2`; `y:B^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h1:B^2^2` (X_CHOOSE_THEN `c:B^2^2`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
      MAP_EVERY EXISTS_TAC [`group_mul gl h h1:B^2^2`; `c:B^2^2`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_MUL_ASSOC THEN CBDA_ASM_SIMP_TAC[]];
      ALL_TAC];
    SUBGOAL_THEN
     `!x:B^2^2.
        x IN yy
        ==> measure_real_integral et
              (\h. (al:B^2^2->real)(group_mul gl (group_inv gl h) x)) = &1`
    (LABEL_TAC "y3") THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "alint" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    (* the function q on the centralizer *)
    SUBGOAL_THEN
     `continuous_map
       (subtopology tk (group_centralizer gk {c0:A^2^2}),
        subtopology tl (IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0})))
       jm`
    (LABEL_TAC "jmr") THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                    IN_INTER] THEN
        SIMP_TAC[FUN_IN_IMAGE]];
      ALL_TAC];
    ABBREV_TAC
     `q = \u:A^2^2.
            Cx(measure_value et
                 (IMAGE (jm:A^2^2->B^2^2)
                        (group_centralizer gk {c0} INTER uu)) /
               measure_value muk uu) *
            (psi:B^2^2->complex)(jm u)`;
    SUBGOAL_THEN
     `!u:A^2^2.
        u IN group_centralizer gk {c0}
        ==> ?v. open_in (subtopology tk (group_centralizer gk {c0})) v /\
                u IN v /\ !u'. u' IN v ==> (q:A^2^2->complex) u' = q u`
    (LABEL_TAC "qlc") THENL
     [X_GEN_TAC `u:A^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`subtopology tk (group_centralizer gk {c0:A^2^2})`;
        `subtopology tl
          (IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0}))`;
        `jm:A^2^2->B^2^2`; `psi:B^2^2->complex`; `u:A^2^2`]
       CBDA_LOCALLY_CONSTANT_PREIMAGE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          CBDA_ASM_SIMP_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER];
          USE_THEN "psit"
           (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[is_test_fn_on])];
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:A^2^2->bool` THEN
        EXPAND_TAC "q" THEN REWRITE_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vc"))) THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `u':A^2^2` THEN DISCH_TAC THEN
        AP_TERM_TAC THEN USE_THEN "vc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC];
    SUBGOAL_THEN
     `!u:A^2^2. u IN wt /\ ~((q:A^2^2->complex) u = Cx(&0)) ==> u IN k0`
    (LABEL_TAC "qsupp") THENL
     [X_GEN_TAC `u:A^2^2` THEN EXPAND_TAC "q" THEN
      REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
      EXPAND_TAC "psi" THEN REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN
      MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_ZERO_ON; COMPLEX_VEC_0]
       `(!x. x IN measure_carrier m ==> (f:B^2^2->complex) x = vec 0)
        ==> measure_integral m f = Cx(&0)`) THEN
      X_GEN_TAC `x:B^2^2` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(ph:B^2^2->complex)
         (group_mul gl (group_inv gl x)
           (group_mul gl (group_mul gl ((jm:A^2^2->B^2^2) u) d1) (sm x))) =
        Cx(&0)`
       (fun th -> REWRITE_TAC[th; GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO]) THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      CBDA_USE "cov" [`x:B^2^2`; `u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    (* the function on the box *)
    MP_TAC(ISPECL
     (cbda_setting @
      [`c0:A^2^2`; `r:real`; `wt:A^2^2->bool`; `uu:A^2^2->bool`;
       `q:A^2^2->complex`; `k0:A^2^2->bool`]) CBDA_BOX_FUNCTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A^2^2` THEN DISCH_TAC THEN
      CBDA_USE "wt" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:A^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "ftest")
       (CONJUNCTS_THEN2 (LABEL_TAC "fV") (LABEL_TAC "fZ"))));
    EXISTS_TAC `f:A^2^2->complex` THEN ASM_REWRITE_TAC[];
    CONJ_TAC THENL
     [X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
      CBDA_USE "fZ" [`g:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:A^2^2` THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A^2^2` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "usub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    (* the equality at a base triple *)
    MAP_EVERY X_GEN_TAC
     [`u:A^2^2`; `nu1:(A^2^2)measure_space`; `nu2:(B^2^2)measure_space`;
      `v:complex`; `v':complex`] THEN
    INTRO_TAC "u hk hl coup to oi";
    CBDA_USE "wt" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "utube" (el 0 cs) THEN LABEL_TAC "ureg" (el 1 cs) THEN
      LABEL_TAC "ucent" (el 2 cs) THEN LABEL_TAC "utc" (el 3 cs));
    USE_THEN "utc" (fun th ->
      USE_THEN "hl" (LABEL_TAC "hl2" o REWRITE_RULE[th])) THEN
    USE_THEN "ucent" (fun th ->
      USE_THEN "hk" (LABEL_TAC "hk2" o REWRITE_RULE[th]));
    SUBGOAL_THEN
     `(u:A^2^2) IN group_centralizer gk {c0} /\ u IN group_carrier gk /\
      group_mul gk (group_pow gk u n) c0 IN group_carrier gk /\
      (jm:A^2^2->B^2^2) u IN IMAGE jm (group_centralizer gk {c0}) /\
      jm u IN group_carrier gl /\
      group_mul gl (jm u) d1 IN group_carrier gl`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `(u:A^2^2) IN group_centralizer gk {c0}` ASSUME_TAC THENL
       [USE_THEN "wtc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(u:A^2^2) IN group_carrier gk` ASSUME_TAC THENL
       [USE_THEN "ccar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_POW; FUN_IN_IMAGE];
      ALL_TAC];
    SUBGOAL_THEN
     `gl2_regular_semisimple rl
       (sigma_norm_pow gl sm n (group_mul gl ((jm:A^2^2->B^2^2) u) d1))`
    (LABEL_TAC "nreg") THENL
     [CBDA_USE "npow" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`rk:A ring`; `rl:B ring`; `j:A->B`;
        `group_mul gk (group_pow gk u n) c0:A^2^2`] CBDA_REGULAR_MAP) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    (* the twisted side: descent with the section function 1_V / nu2(V) *)
    MP_TAC(ISPECL
     [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `sm:B^2^2->B^2^2`;
      `mul:(B^2^2)measure_space`;
      `IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0})`;
      `et:(B^2^2)measure_space`; `d1:B^2^2`; `ph:B^2^2->complex`;
      `al:B^2^2->real`; `yy:B^2^2->bool`; `nu2:(B^2^2)measure_space`;
      `(jm:A^2^2->B^2^2) u`;
      `IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0} INTER uu)`]
     CBDA_DESCENT_COMMUTATIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_REFL] THEN
      X_GEN_TAC `x:B^2^2` THEN STRIP_TAC THEN
      CBDA_USE "cov" [`x:B^2^2`; `u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "to2");
    USE_THEN "to2" (fun th ->
      MP_TAC(ISPECL
       [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
        `s:B->B`; `n:num`; `mul:(B^2^2)measure_space`;
        `nu2:(B^2^2)measure_space`;
        `group_mul gl ((jm:A^2^2->B^2^2) u) d1`; `ph:B^2^2->complex`;
        `v':complex`; rand(concl th)]
       TWISTED_ORBITAL_INTEGRAL_UNIQUE_PAIR)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "v'eq")];
    (* the side of GL2(rk): the box *)
    SUBGOAL_THEN
     `(f:A^2^2->complex)(group_mul gk (group_pow gk u n) c0) = q u`
    (LABEL_TAC "fpu") THENL
     [CBDA_USE "fV" [`group_id gk:A^2^2`; `u:A^2^2`]
       (ASM_REWRITE_TAC[] THEN USE_THEN "usub" MP_TAC THEN
        SIMP_TAC[subgroup_of]) THEN
      CBDA_ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID];
      ALL_TAC];
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
      `nu1:(A^2^2)measure_space`;
      `group_mul gk (group_pow gk u n) c0:A^2^2`; `uu:A^2^2->bool`;
      `f:A^2^2->complex`; `v:complex`] ORBITAL_INTEGRAL_BOX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `h:A^2^2` THEN DISCH_TAC THEN
        CBDA_USE "fV" [`h:A^2^2`; `u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `x:A^2^2` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
        DISCH_TAC THEN
        CBDA_USE "fZ"
         [`group_mul gk (group_inv gk x)
             (group_mul gk (group_mul gk (group_pow gk u n) c0) x):A^2^2`]
         (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(X_CHOOSE_THEN `h:A^2^2`
         (X_CHOOSE_THEN `u':A^2^2` STRIP_ASSUME_TAC)) THEN
        SUBGOAL_THEN
         `(h:A^2^2) IN group_carrier gk /\
          group_mul gk (group_pow gk u' n) c0 IN group_carrier gk`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [USE_THEN "usub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
            REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[];
            MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC GROUP_POW THEN
            USE_THEN "ccar" MATCH_MP_TAC THEN
            USE_THEN "wtc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`gk:(A^2^2)group`; `group_mul gk (group_pow gk u n) c0:A^2^2`;
          `group_mul gk (group_pow gk u' n) c0:A^2^2`; `x:A^2^2`;
          `h:A^2^2`] CBDA_CONJ_EQ) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pe")] THEN
        SUBGOAL_THEN `u':A^2^2 = u` ASSUME_TAC THENL
         [SUBGOAL_THEN
           `group_mul gk x (group_inv gk h):A^2^2 IN group_carrier gk`
          ASSUME_TAC THENL
           [CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
          USE_THEN "inj" MATCH_MP_TAC THEN
          EXISTS_TAC
           `(jm:A^2^2->B^2^2)(group_mul gk x (group_inv gk h))` THEN
          ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [USE_THEN "jmcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            USE_THEN "jmconj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        REMOVE_THEN "pe" MP_TAC THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          is_eq(concl th) && is_var(lhand(concl th)) &&
          is_var(rand(concl th)))) THEN
        DISCH_THEN(fun pe ->
          MAP_EVERY EXISTS_TAC
           [`group_mul gk x (group_inv gk h):A^2^2`; `h:A^2^2`] THEN
          ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [USE_THEN "ucent" (fun th -> REWRITE_TAC[GSYM th]) THEN
            CBDA_ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING; GROUP_MUL;
                         GROUP_INV] THEN
            MP_TAC pe THEN
            UNDISCH_TAC
             `group_mul gk (group_pow gk u n) c0:A^2^2 IN
              group_carrier gk` THEN
            SPEC_TAC(`group_mul gk (group_pow gk u n) c0:A^2^2`,
                     `a:A^2^2`) THEN
            GEN_TAC THEN DISCH_TAC THEN GROUP_TAC;
            GROUP_TAC])];
      DISCH_THEN(LABEL_TAC "veq")];
    (* the coupling: nu2(V) = nu1(T meet uu) *)
    MP_TAC(ISPECL
     [`gl:(B^2^2)group`; `gk:(A^2^2)group`; `jm:A^2^2->B^2^2`;
      `nu1:(A^2^2)measure_space`; `nu2:(B^2^2)measure_space`;
      `group_centralizer gk {c0:A^2^2}`;
      `group_centralizer gk {c0:A^2^2} INTER uu`] CBDA_COUPLED_VALUE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INTER_SUBSET] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CBDOI_HAAR_SUBGROUP_CARRIER THEN
        MAP_EVERY EXISTS_TAC [`gk:(A^2^2)group`; `tk:(A^2^2)topology`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC CBDOI_HAAR_SUBGROUP_CARRIER THEN
        MAP_EVERY EXISTS_TAC [`gl:(B^2^2)group`; `tl:(B^2^2)topology`] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(LABEL_TAC "nueq")];
    USE_THEN "v'eq" SUBST1_TAC THEN USE_THEN "veq" SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "q" THEN EXPAND_TAC "psi" THEN REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC(REAL_FIELD
     `~(m = &0) ==> e * i = (m * i) * (e * inv m)`) THEN
    USE_THEN "muu" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Solving twisted conjugation equations.                                    *)
(* ------------------------------------------------------------------------- *)

let CBDA_TWIST_EQ = prove
 (`!(G:A group) (s:A->A) w d x a.
     group_homomorphism (G,G) s /\
     w IN group_carrier G /\ d IN group_carrier G /\
     x IN group_carrier G /\ a IN group_carrier G /\
     group_mul G (group_inv G w) (group_mul G d (s w)) =
     group_mul G (group_inv G x) (group_mul G a (s x))
     ==> d = group_mul G (group_inv G (group_mul G x (group_inv G w)))
               (group_mul G a (s(group_mul G x (group_inv G w))))`,
  EVERY
   [REPEAT STRIP_TAC;
    SUBGOAL_THEN
     `(s:A->A) x IN group_carrier G /\ s w IN group_carrier G /\
      s(group_mul G x (group_inv G w)) =
      group_mul G (s x) (group_inv G (s w))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      CBDA_ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC];
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_mul G (group_inv G w) (group_mul G d ((s:A->A) w)) =
      group_mul G (group_inv G x) (group_mul G a (s x))` THEN
    GROUP_TAC]);;

let CBDA_TWIST_SOLVE = prove
 (`!(G:A group) (s:A->A) z d b1 a.
     group_homomorphism (G,G) s /\
     z IN group_carrier G /\ d IN group_carrier G /\
     b1 IN group_carrier G /\ a IN group_carrier G /\
     group_mul G (group_inv G z) (group_mul G d (s z)) =
     group_mul G b1 (group_mul G a (group_inv G (s b1)))
     ==> d = group_mul G (group_inv G (group_inv G (group_mul G z b1)))
               (group_mul G a (s(group_inv G (group_mul G z b1))))`,
  EVERY
   [REPEAT STRIP_TAC;
    SUBGOAL_THEN
     `(s:A->A) z IN group_carrier G /\ s b1 IN group_carrier G /\
      s(group_inv G (group_mul G z b1)) =
      group_inv G (group_mul G (s z) (s b1))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      CBDA_ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC];
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_mul G (group_inv G z) (group_mul G d ((s:A->A) z)) =
      group_mul G b1 (group_mul G a (group_inv G (s b1)))` THEN
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* If the norm of d is conjugate in GL2(rl) to the norm of a, then d is a    *)
(* sigma-conjugate of a (TWISTED_NORM_SIGMA_CONJ, TWISTED_NORM_EQ_SIGMA_     *)
(* CONJ).                                                                    *)
(* ------------------------------------------------------------------------- *)

let CBDA_NORM_CONJ_SIGMA_CONJ = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2) (a:B^2^2)
    (k:B^2^2) (y':B^2^2) (d:B^2^2).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm /\
     a IN group_carrier gl /\ k IN group_carrier gl /\
     y' IN group_carrier gl /\ d IN group_carrier gl /\
     group_mul gl (group_inv gl y')
       (group_mul gl (sigma_norm_pow gl sm n d) y') =
     group_mul gl (group_inv gl k)
       (group_mul gl (sigma_norm_pow gl sm n a) k)
     ==> ?x. x IN group_carrier gl /\
             d = group_mul gl (group_inv gl x) (group_mul gl a (sm x))`,
  EVERY
   [REPEAT GEN_TAC THEN STRIP_TAC;
    CBDA_SETUP_TAC;
    SUBGOAL_THEN
     `(sm:B^2^2->B^2^2) k IN group_carrier gl /\
      sm y' IN group_carrier gl`
    STRIP_ASSUME_TAC THENL [CBDA_ASM_SIMP_TAC[]; ALL_TAC];
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `a:B^2^2`; `k:B^2^2`]
     TWISTED_NORM_SIGMA_CONJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2);
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `d:B^2^2`; `y':B^2^2`]
     TWISTED_NORM_SIGMA_CONJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2);
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`;
      `group_mul gl (group_inv gl k) (group_mul gl a (sm k)):B^2^2`;
      `group_mul gl (group_inv gl y') (group_mul gl d (sm y')):B^2^2`]
     TWISTED_NORM_EQ_SIGMA_CONJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC];
    MP_TAC(ISPECL
     [`rl:B ring`; `s:B->B`;
      `group_mul gl (group_inv gl k) (group_mul gl a (sm k)):B^2^2`;
      `group_mul gl (group_inv gl y') (group_mul gl d (sm y')):B^2^2`]
     CBDOI_IS_SIGMA_CONJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    CBDA_FOLD_TAC THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:B^2^2` STRIP_ASSUME_TAC);
    SUBGOAL_THEN `(sm:B^2^2->B^2^2) x0 IN group_carrier gl`
    ASSUME_TAC THENL [CBDA_ASM_SIMP_TAC[]; ALL_TAC];
    EXISTS_TAC
     `group_mul gl (group_mul gl k x0) (group_inv gl y'):B^2^2` THEN
    CONJ_TAC THENL [CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC];
    MATCH_MP_TAC CBDA_TWIST_EQ THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CBDA_ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC CBDA_TWIST_TWIST THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem A at a point d1 whose norm is jm c0, c0 regular in GL2(rk); the   *)
(* test function is read through the twisted conjugation by any y.           *)
(* ------------------------------------------------------------------------- *)

let CBDA_MATCH_REGULAR_BASE = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2) (d1:B^2^2)
    (c0:A^2^2).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm /\
     d1 IN group_carrier gl /\ c0 IN group_carrier gk /\
     gl2_regular_semisimple rk c0 /\
     sigma_norm_pow gl sm n d1 = jm c0
     ==> ?u1. open_in tl u1 /\ d1 IN u1 /\
              !y (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
                 (ph:B^2^2->complex).
                 y IN group_carrier gl /\
                 haar_measure gl tl mul /\ haar_measure gk tk muk /\
                 is_test_fn_on tl ph /\
                 (!g. g IN group_carrier gl /\
                      ~(group_mul gl (group_inv gl y)
                          (group_mul gl g (sm y)) IN u1)
                      ==> ph g = Cx(&0))
                 ==> ?f. is_test_fn_on tk f /\
                         are_matching_on rk
                           (mtopology(absolute_value_metric rk fk)) rl
                           (mtopology(absolute_value_metric rl fl))
                           j s n mul muk ph f`,
  EVERY
   [REPEAT GEN_TAC THEN
    INTRO_TAC "lcp deg egk egl etk etl ejm esm d1 c0 reg nd1";
    CBDA_SETUP_TAC;
    (* a radius; the chart; the separation *)
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`] CBDA_RADIUS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "deg" MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real`
     (CONJUNCTS_THEN2 (LABEL_TAC "rpos")
       (CONJUNCTS_THEN2 (LABEL_TAC "rlt") (LABEL_TAC "rval"))));
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `d1:B^2^2`; `c0:A^2^2`; `r:real`]
     REGULAR_SLICE_CHART) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `u1:B^2^2->bool`
     (X_CHOOSE_THEN `b:B^2^2->B^2^2`
       (X_CHOOSE_THEN `tt:B^2^2->A^2^2` (fun th ->
          let cs = CONJUNCTS th in
          LABEL_TAC "u1o" (el 0 cs) THEN LABEL_TAC "d1u1" (el 1 cs) THEN
          LABEL_TAC "bc" (el 2 cs) THEN LABEL_TAC "tc" (el 3 cs) THEN
          LABEL_TAC "bd1" (el 4 cs) THEN LABEL_TAC "td1" (el 5 cs) THEN
          LABEL_TAC "chart" (CBDA_FLIP_LAST_RULE(el 6 cs))))));
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `d1:B^2^2`; `c0:A^2^2`; `r:real`]
     REGULAR_SLICE_SEPARATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tceq")
     (CONJUNCTS_THEN2 (LABEL_TAC "npow")
       (X_CHOOSE_THEN `wt:A^2^2->bool` (fun th ->
          let cs = CONJUNCTS th in
          LABEL_TAC "wto" (el 0 cs) THEN LABEL_TAC "idwt" (el 1 cs) THEN
          LABEL_TAC "wt" (el 2 cs) THEN LABEL_TAC "inj" (el 3 cs) THEN
          LABEL_TAC "sep" (el 4 cs)))));
    (* basic facts *)
    SUBGOAL_THEN `!d:B^2^2. d IN u1 ==> d IN group_carrier gl`
    (LABEL_TAC "u1sub") THENL
     [USE_THEN "u1o" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!u:A^2^2. u IN group_centralizer gk {c0} ==> u IN group_carrier gk`
    (LABEL_TAC "ccar") THENL
     [REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!u:A^2^2. u IN wt ==> u IN group_centralizer gk {c0}`
    (LABEL_TAC "wtc") THENL
     [USE_THEN "wto" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; IN_INTER] THEN SIMP_TAC[];
      ALL_TAC];
    CBDA_USE "tcsub" [`d1:B^2^2`] (ASM_REWRITE_TAC[]) THEN
    USE_THEN "tceq" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hsub") (LABEL_TAC "hcl"));
    (* the neighbourhood *)
    SUBGOAL_THEN
     `?uu1:B^2^2->bool.
        !d. d IN uu1 <=> d IN u1 /\ (tt:B^2^2->A^2^2) d IN wt`
    (X_CHOOSE_THEN `uu1:B^2^2->bool` (LABEL_TAC "uu1")) THENL
     [EXISTS_TAC `{d:B^2^2 | d IN u1 /\ (tt:B^2^2->A^2^2) d IN wt}` THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC];
    SUBGOAL_THEN `open_in tl (uu1:B^2^2->bool)` (LABEL_TAC "uu1o") THENL
     [USE_THEN "wto" MP_TAC THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
      DISCH_THEN(X_CHOOSE_THEN `oo:A^2^2->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wteq"))) THEN
      MATCH_MP_TAC OPEN_IN_TRANS_FULL THEN EXISTS_TAC `u1:B^2^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `uu1 = {d:B^2^2 | d IN topspace(subtopology tl u1) /\
                         (tt:B^2^2->A^2^2) d IN oo}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY;
                    IN_INTER] THEN
        X_GEN_TAC `d:B^2^2` THEN ASM_REWRITE_TAC[IN_INTER] THEN
        ASM_CASES_TAC `(d:B^2^2) IN u1` THEN ASM_REWRITE_TAC[] THEN
        CBDA_USE "chart" [`d:B^2^2`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
        CBDA_USE "u1sub" [`d:B^2^2`] (ASM_REWRITE_TAC[]) THEN
        SIMP_TAC[];
        MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `tk:(A^2^2)topology` THEN ASM_REWRITE_TAC[]];
      ALL_TAC];
    SUBGOAL_THEN `(d1:B^2^2) IN uu1` (LABEL_TAC "d1uu") THENL
     [ASM_REWRITE_TAC[]; ALL_TAC];
    EXISTS_TAC `uu1:B^2^2->bool` THEN
    CONJ_TAC THENL [USE_THEN "uu1o" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "d1uu" ACCEPT_TAC; ALL_TAC];
    MAP_EVERY X_GEN_TAC
     [`y:B^2^2`; `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
      `ph:B^2^2->complex`] THEN
    INTRO_TAC "y hmul hmuk tph supp";
    (* the support, read through the twisted conjugation by y *)
    MP_TAC(ISPECL [`tl:(B^2^2)topology`; `ph:B^2^2->complex`]
      CBDA_TEST_FN_SUPPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "topl" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "scp");
    SUBGOAL_THEN
     `(sm:B^2^2->B^2^2) y IN group_carrier gl /\
      group_inv gl y IN group_carrier gl`
    STRIP_ASSUME_TAC THENL [CBDA_ASM_SIMP_TAC[GROUP_INV]; ALL_TAC];
    SUBGOAL_THEN
     `continuous_map (tl,tl)
       (\g:B^2^2. group_mul gl (group_inv gl y) (group_mul gl g (sm y)))`
    (LABEL_TAC "twc") THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      ALL_TAC];
    ABBREV_TAC
     `s1 = IMAGE (\g:B^2^2. group_mul gl (group_inv gl y)
                             (group_mul gl g (sm y)))
                 {x | x IN group_carrier gl /\
                      ~((ph:B^2^2->complex) x = Cx(&0))}`;
    SUBGOAL_THEN `compact_in tl (s1:B^2^2->bool)` (LABEL_TAC "s1cp") THENL
     [EXPAND_TAC "s1" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `tl:(B^2^2)topology` THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `(s1:B^2^2->bool) SUBSET uu1` (LABEL_TAC "s1sub") THENL
     [EXPAND_TAC "s1" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `g:B^2^2` THEN STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      CBDA_USE "supp" [`g:B^2^2`]
       (CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    (* compactness modulo the image of the centralizer *)
    SUBGOAL_THEN `IMAGE (jm:A^2^2->B^2^2) wt SUBSET group_carrier gl`
    (LABEL_TAC "wwcar") THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      USE_THEN "jmcar" MATCH_MP_TAC THEN USE_THEN "ccar" MATCH_MP_TAC THEN
      USE_THEN "wtc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `continuous_map (subtopology tl uu1,tl) (b:B^2^2->B^2^2)`
    (LABEL_TAC "bcu") THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY_MONO THEN
      EXISTS_TAC `u1:B^2^2->bool` THEN ASM_REWRITE_TAC[SUBSET] THEN
      SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!d:B^2^2.
        d IN uu1
        ==> (b:B^2^2->B^2^2) d IN group_carrier gl /\
            (jm:A^2^2->B^2^2)((tt:B^2^2->A^2^2) d) IN IMAGE jm wt /\
            group_mul gl (b d)
              (group_mul gl (group_mul gl (jm (tt d)) d1)
                            (group_inv gl (sm (b d)))) = d`
    (LABEL_TAC "chartL") THENL
     [X_GEN_TAC `d:B^2^2` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      CBDA_USE "chart" [`d:B^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[el 0 (CONJUNCTS th)] THEN CONJ_TAC THENL
         [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
          ACCEPT_TAC(el 3 (CONJUNCTS th))]);
      ALL_TAC];
    SUBGOAL_THEN
     `!h h' x x':B^2^2.
        h IN IMAGE (jm:A^2^2->B^2^2) wt /\ h' IN IMAGE jm wt /\
        x IN group_carrier gl /\ x' IN group_carrier gl /\
        group_mul gl (group_inv gl x)
          (group_mul gl (group_mul gl h d1) (sm x)) =
        group_mul gl (group_inv gl x')
          (group_mul gl (group_mul gl h' d1) (sm x'))
        ==> h' = h /\
            group_mul gl x' (group_inv gl x) IN
            IMAGE jm (group_centralizer gk {c0})`
    (LABEL_TAC "sepL") THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `u:A^2^2` THEN DISCH_TAC THEN
      X_GEN_TAC `u':A^2^2` THEN DISCH_TAC THEN
      X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
      X_GEN_TAC `x':B^2^2` THEN DISCH_TAC THEN DISCH_TAC THEN
      CBDA_USE "sep" [`u:A^2^2`; `u':A^2^2`; `x:B^2^2`; `x':B^2^2`]
        (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `t0:A^2^2` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    MP_TAC(ISPECL
     [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `sm:B^2^2->B^2^2`;
      `d1:B^2^2`; `uu1:B^2^2->bool`; `b:B^2^2->B^2^2`;
      `\d:B^2^2. (jm:A^2^2->B^2^2)((tt:B^2^2->A^2^2) d)`;
      `IMAGE (jm:A^2^2->B^2^2) wt`;
      `IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {c0})`;
      `y:B^2^2`; `s1:B^2^2->bool`] CBDA_SLICE_COMPACT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ck:B^2^2->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "ccp") (LABEL_TAC "cov0")));
    SUBGOAL_THEN
     `compact_in tk (IMAGE (tt:B^2^2->A^2^2) s1) /\ IMAGE tt s1 SUBSET wt`
    (CONJUNCTS_THEN2 (LABEL_TAC "k0cp") (LABEL_TAC "k0sub")) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
        EXISTS_TAC `subtopology tl (u1:B^2^2->bool)` THEN
        ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN
        USE_THEN "s1sub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        USE_THEN "s1sub" MP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      ALL_TAC];
    SUBGOAL_THEN
     `!x u. x IN group_carrier gl /\ u IN wt /\
            ~((ph:B^2^2->complex)
               (group_mul gl (group_inv gl x)
                 (group_mul gl (group_mul gl ((jm:A^2^2->B^2^2) u) d1)
                               (sm x))) = Cx(&0))
            ==> u IN IMAGE (tt:B^2^2->A^2^2) s1 /\
                ?h0 c. h0 IN IMAGE jm (group_centralizer gk {c0}) /\
                       c IN ck /\ x = group_mul gl h0 c`
    (LABEL_TAC "cov") THENL
     [MAP_EVERY X_GEN_TAC [`x:B^2^2`; `u:A^2^2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(u:A^2^2) IN group_carrier gk` ASSUME_TAC THENL
       [USE_THEN "ccar" MATCH_MP_TAC THEN USE_THEN "wtc" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul gl ((jm:A^2^2->B^2^2) u) d1 IN group_carrier gl`
      ASSUME_TAC THENL [CBDA_ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul gl (group_inv gl (group_mul gl x y))
          (group_mul gl (group_mul gl ((jm:A^2^2->B^2^2) u) d1)
                        (sm (group_mul gl x y))) IN s1`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`gl:(B^2^2)group`; `sm:B^2^2->B^2^2`; `x:B^2^2`; `y:B^2^2`;
          `group_mul gl ((jm:A^2^2->B^2^2) u) d1`] CBDA_TWIST_TWIST) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        EXPAND_TAC "s1" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
        EXISTS_TAC
         `group_mul gl (group_inv gl x)
            (group_mul gl (group_mul gl ((jm:A^2^2->B^2^2) u) d1)
                          (sm x))` THEN
        CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        ALL_TAC] THEN
      ABBREV_TAC
       `d:B^2^2 =
        group_mul gl (group_inv gl (group_mul gl x y))
          (group_mul gl (group_mul gl ((jm:A^2^2->B^2^2) u) d1)
                        (sm (group_mul gl x y)))` THEN
      SUBGOAL_THEN `(tt:B^2^2->A^2^2) d IN wt` ASSUME_TAC THENL
       [USE_THEN "s1sub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN(MP_TAC o SPEC `d:B^2^2`) THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      CBDA_USE "cov0" [`x:B^2^2`; `(jm:A^2^2->B^2^2) u`]
        (CBDA_ASM_SIMP_TAC[FUN_IN_IMAGE]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `d:B^2^2` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "jminj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ccar" MATCH_MP_TAC THEN USE_THEN "wtc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    (* the function *)
    MP_TAC(ISPECL
     (cbda_setting @
      [`d1:B^2^2`; `c0:A^2^2`; `r:real`; `wt:A^2^2->bool`;
       `IMAGE (tt:B^2^2->A^2^2) s1`; `ck:B^2^2->bool`;
       `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
       `ph:B^2^2->complex`]) CBDA_REGULAR_TRANSFER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:A^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "ftest")
       (CONJUNCTS_THEN2 (LABEL_TAC "fsupp") (LABEL_TAC "fmatch"))));
    (* conjugates of the support of f are norms of slice points *)
    SUBGOAL_THEN
     `!c g:A^2^2.
        c IN group_carrier gk /\ g IN group_carrier gk /\
        ~((f:A^2^2->complex)
           (group_mul gk (group_inv gk g) (group_mul gk c g)) = Cx(&0))
        ==> ?u k. u IN wt /\ k IN group_carrier gl /\
                  (jm:A^2^2->B^2^2) c =
                  group_mul gl (group_inv gl k)
                   (group_mul gl
                     (sigma_norm_pow gl sm n (group_mul gl (jm u) d1)) k)`
    (LABEL_TAC "fbox") THENL
     [MAP_EVERY X_GEN_TAC [`c:A^2^2`; `g:A^2^2`] THEN STRIP_TAC THEN
      CBDA_USE "fsupp"
       [`group_mul gk (group_inv gk g) (group_mul gk c g):A^2^2`]
       (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `h:A^2^2`
       (X_CHOOSE_THEN `u:A^2^2` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(u:A^2^2) IN group_centralizer gk {c0}`
      ASSUME_TAC THENL
       [USE_THEN "wtc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(u:A^2^2) IN group_carrier gk` ASSUME_TAC THENL
       [USE_THEN "ccar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul gk (group_pow gk u n) c0:A^2^2 IN group_carrier gk`
      ASSUME_TAC THENL [CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`gk:(A^2^2)group`; `group_mul gk (group_pow gk u n) c0:A^2^2`;
        `c:A^2^2`; `h:A^2^2`; `g:A^2^2`] CBDA_CONJ_EQ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`u:A^2^2`; `(jm:A^2^2->B^2^2)(group_mul gk h (group_inv gk g))`] THEN
      CBDA_USE "npow" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `group_mul gk h (group_inv gk g):A^2^2 IN group_carrier gk`
      ASSUME_TAC THENL
       [CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "jmcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "jmconj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC];
    EXISTS_TAC `f:A^2^2->complex` THEN
    CONJ_TAC THENL [USE_THEN "ftest" ACCEPT_TAC; ALL_TAC];
    (* matching by the representatives (jm u * d1, u^n c0, 1), u in wt *)
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `mul:(B^2^2)measure_space`;
      `muk:(A^2^2)measure_space`; `ph:B^2^2->complex`; `f:A^2^2->complex`;
      `\(d:B^2^2) (c:A^2^2) (y0:B^2^2).
          ?u:A^2^2. u IN wt /\
                    d = group_mul gl ((jm:A^2^2->B^2^2) u) d1 /\
                    c = group_mul gk (group_pow gk u n) c0 /\
                    y0 = group_id gl`]
     ARE_MATCHING_ON_REPRESENTATIVES) THEN
    REWRITE_TAC[] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    (* the base triples are admissible *)
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`dn:B^2^2`; `cx:A^2^2`; `yx:B^2^2`] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 SUBST1_TAC
           (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)))) THEN
      SUBGOAL_THEN
       `(u:A^2^2) IN group_centralizer gk {c0}` ASSUME_TAC THENL
       [USE_THEN "wtc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(u:A^2^2) IN group_carrier gk` ASSUME_TAC THENL
       [USE_THEN "ccar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CBDA_USE "wt" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
      CBDA_USE "npow" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `(jm:A^2^2->B^2^2) u IN group_carrier gl`
      ASSUME_TAC THENL [CBDA_ASM_SIMP_TAC[]; ALL_TAC] THEN
      CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_POW; GROUP_ID; GROUP_INV_ID;
                        GROUP_MUL_LID; GROUP_MUL_RID];
      ALL_TAC];
    (* equality at the base triples *)
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`dn:B^2^2`; `cx:A^2^2`; `yx:B^2^2`; `nu1:(A^2^2)measure_space`;
        `nu2:(B^2^2)measure_space`; `v:complex`; `v':complex`] THEN
      DISCH_THEN(fun th ->
        MP_TAC(CONJUNCT2 th) THEN
        X_CHOOSE_THEN `u:A^2^2`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 SUBST1_TAC
             (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))) (CONJUNCT1 th)) THEN
      STRIP_TAC THEN USE_THEN "fmatch" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`u:A^2^2`; `nu1:(A^2^2)measure_space`;
        `nu2:(B^2^2)measure_space`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    (* vanishing off the classes of the base points; non-norms *)
    CONJ_TAC THENL
     [ALL_TAC;
      MAP_EVERY X_GEN_TAC [`c:A^2^2`; `g:A^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN
      CBDA_USE "fbox" [`c:A^2^2`; `g:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A^2^2`
       (X_CHOOSE_THEN `k:B^2^2` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul gl ((jm:A^2^2->B^2^2) u) d1`; `k:B^2^2`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "jmcar" MATCH_MP_TAC THEN USE_THEN "ccar" MATCH_MP_TAC THEN
      USE_THEN "wtc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `d:B^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nob")));
    SUBGOAL_THEN
     `!u x. u IN wt /\ x IN group_carrier gl /\
            d = group_mul gl (group_inv gl x)
                  (group_mul gl (group_mul gl ((jm:A^2^2->B^2^2) u) d1)
                                (sm x))
            ==> F`
    (LABEL_TAC "nob2") THENL
     [MAP_EVERY X_GEN_TAC [`u:A^2^2`; `x:B^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "deq"))) THEN
      USE_THEN "nob" MP_TAC THEN REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul gl ((jm:A^2^2->B^2^2) u) d1`;
        `group_mul gk (group_pow gk u n) c0:A^2^2`;
        `group_id gl:B^2^2`] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `u:A^2^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`rl:B ring`; `s:B->B`; `group_mul gl ((jm:A^2^2->B^2^2) u) d1`;
        `d:B^2^2`] CBDOI_IS_SIGMA_CONJ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "jmcar" MATCH_MP_TAC THEN USE_THEN "ccar" MATCH_MP_TAC THEN
        USE_THEN "wtc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CBDA_FOLD_TAC THEN DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `x:B^2^2` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "deq" ACCEPT_TAC;
      ALL_TAC];
    CONJ_TAC THENL
     [ALL_TAC;
      MAP_EVERY X_GEN_TAC [`c:A^2^2`; `g:A^2^2`; `y':B^2^2`] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      CBDA_USE "fbox" [`c:A^2^2`; `g:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A^2^2`
       (X_CHOOSE_THEN `k:B^2^2` STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL
       (cbda_setting @
        [`group_mul gl ((jm:A^2^2->B^2^2) u) d1`; `k:B^2^2`; `y':B^2^2`;
         `d:B^2^2`]) CBDA_NORM_CONJ_SIGMA_CONJ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "jmcar" MATCH_MP_TAC THEN
          USE_THEN "ccar" MATCH_MP_TAC THEN
          USE_THEN "wtc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC EQ_TRANS THEN
          EXISTS_TAC `(jm:A^2^2->B^2^2) c` THEN CONJ_TAC THENL
           [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B^2^2` STRIP_ASSUME_TAC) THEN
      USE_THEN "nob2" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`u:A^2^2`; `x:B^2^2`] THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM ACCEPT_TAC];
    (* a regular d off the classes of the base points: ph vanishes on its
       sigma-class *)
    X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC;
    SUBGOAL_THEN
     `(sm:B^2^2->B^2^2) x IN group_carrier gl /\
      group_mul gl x y IN group_carrier gl /\
      group_mul gl (group_inv gl x) (group_mul gl d (sm x)) IN
      group_carrier gl`
    STRIP_ASSUME_TAC THENL [CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC];
    SUBGOAL_THEN
     `group_mul gl (group_inv gl (group_mul gl x y))
        (group_mul gl (d:B^2^2) (sm (group_mul gl x y))) IN uu1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`gl:(B^2^2)group`; `sm:B^2^2->B^2^2`; `x:B^2^2`; `y:B^2^2`;
        `d:B^2^2`] CBDA_TWIST_TWIST) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      CBDA_USE "supp"
       [`group_mul gl (group_inv gl x) (group_mul gl d (sm x)):B^2^2`]
       (CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    ABBREV_TAC
     `e:B^2^2 =
      group_mul gl (group_inv gl (group_mul gl x y))
        (group_mul gl d (sm (group_mul gl x y)))`;
    CBDA_USE "chartL" [`e:B^2^2`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "eeq")));
    SUBGOAL_THEN `(tt:B^2^2->A^2^2) e IN wt` ASSUME_TAC THENL
     [UNDISCH_TAC `(e:B^2^2) IN uu1` THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `group_mul gl ((jm:A^2^2->B^2^2)((tt:B^2^2->A^2^2) e)) d1 IN
      group_carrier gl`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "jmcar" MATCH_MP_TAC THEN USE_THEN "ccar" MATCH_MP_TAC THEN
      USE_THEN "wtc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    USE_THEN "nob2" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(tt:B^2^2->A^2^2) e`;
      `group_inv gl (group_mul gl (group_mul gl x y)
                                  ((b:B^2^2->B^2^2) e))`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    MATCH_MP_TAC CBDA_TWIST_SOLVE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem A.                                                                *)
(* ------------------------------------------------------------------------- *)

let MATCH_REGULAR = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (d0:B^2^2).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
     d0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
     gl2_regular_semisimple rl
      (sigma_norm_pow (general_linear_group rl:(B^2^2)group)
         (ring_matrix_map s:B^2^2->B^2^2) n d0)
     ==> ?u. open_in
              (general_linear_topology rl
                (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
              u /\
             d0 IN u /\
             !(mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
              (ph:B^2^2->complex).
                haar_measure (general_linear_group rl:(B^2^2)group)
                  (general_linear_topology rl
                    (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
                  mul /\
                haar_measure (general_linear_group rk:(A^2^2)group)
                  (general_linear_topology rk
                    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
                  muk /\
                is_test_fn_on
                  (general_linear_topology rl
                    (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
                  ph /\
                (!g. g IN
                     group_carrier(general_linear_group rl:(B^2^2)group) /\
                     ~(g IN u)
                     ==> ph g = Cx(&0))
                ==> ?f. is_test_fn_on
                          (general_linear_topology rk
                            (mtopology(absolute_value_metric rk fk)):
                           (A^2^2)topology) f /\
                        are_matching_on rk
                          (mtopology(absolute_value_metric rk fk)) rl
                          (mtopology(absolute_value_metric rl fl))
                          j s n mul muk ph f`,
  EVERY
   [REPEAT GEN_TAC THEN INTRO_TAC "lcp deg d0 reg";
    ABBREV_TAC `gk = general_linear_group (rk:A ring):(A^2^2)group`;
    ABBREV_TAC `gl = general_linear_group (rl:B ring):(B^2^2)group`;
    ABBREV_TAC
     `tk = general_linear_topology (rk:A ring)
             (mtopology(absolute_value_metric rk (fk:A->real))):
           (A^2^2)topology`;
    ABBREV_TAC
     `tl = general_linear_topology (rl:B ring)
             (mtopology(absolute_value_metric rl (fl:B->real))):
           (B^2^2)topology`;
    ABBREV_TAC `jm = ring_matrix_map (j:A->B):A^2^2->B^2^2`;
    ABBREV_TAC `sm = ring_matrix_map (s:B->B):B^2^2->B^2^2`;
    CBDA_SETUP_TAC;
    MP_TAC(ISPECL (cbda_setting @ [`d0:B^2^2`]) CBDA_NORM_BASE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B^2^2`
     (X_CHOOSE_THEN `c0:A^2^2` STRIP_ASSUME_TAC));
    SUBGOAL_THEN
     `(sm:B^2^2->B^2^2) y IN group_carrier gl /\
      group_inv gl y IN group_carrier gl /\
      group_mul gl (group_inv gl y) (group_mul gl d0 (sm y)) IN
      group_carrier gl`
    STRIP_ASSUME_TAC THENL [CBDA_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC];
    MP_TAC(ISPECL
     (cbda_setting @
      [`group_mul gl (group_inv gl y) (group_mul gl d0 (sm y)):B^2^2`;
       `c0:A^2^2`]) CBDA_MATCH_REGULAR_BASE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u1:B^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "base"))));
    SUBGOAL_THEN
     `continuous_map (tl,tl)
       (\g:B^2^2. group_mul gl (group_inv gl y) (group_mul gl g (sm y)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      ALL_TAC];
    EXISTS_TAC
     `{d:B^2^2 | d IN topspace tl /\
                 (\g. group_mul gl (group_inv gl y)
                        (group_mul gl g (sm y))) d IN u1}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `tl:(B^2^2)topology` THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];
    MAP_EVERY X_GEN_TAC
     [`mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
      `ph:B^2^2->complex`] THEN
    INTRO_TAC "hmul hmuk tph supp";
    CBDA_USE "base"
     [`y:B^2^2`; `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
      `ph:B^2^2->complex`]
     (ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B^2^2` THEN STRIP_TAC THEN
      USE_THEN "supp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    DISCH_THEN ACCEPT_TAC]);;

the_interface := cbd_bad_matchreg_saved_interface;;
type_invention_error := cbd_bad_matchreg_saved_tie;;
