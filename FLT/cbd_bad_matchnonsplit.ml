(* ========================================================================= *)
(* cbd_bad_matchnonsplit.ml -- the matching functions at the non-split bad   *)
(* places of GL2 (Langlands-Tunnell): the assembly. For a cyclic extension   *)
(* of prime degree 2 or 3 of local fields of characteristic 0, every test    *)
(* function on GL2 of the large field has a matching test function on GL2    *)
(* of the small field; hence the same at a finite place of a number field    *)
(* with one prime above it, ramified or not.                                 *)
(*                                                                           *)
(*   MATCH_LOCAL_CYCLIC_PAIR                                                 *)
(*       local_cyclic_pair (rk,fk) (rl,fl) j s n, n = 2 or 3, Haar measures  *)
(*       mul of GL2(rl) and muk of GL2(rk), ph a test function on GL2(rl)    *)
(*       (locally constant with compact support: is_test_fn_on):             *)
(*       there is a test function f on GL2(rk) with                          *)
(*       are_matching_on rk .. rl .. j s n mul muk ph f.                     *)
(*   ARE_MATCHING_LOCAL_EXISTS_NONSPLIT                                      *)
(*       k, l number fields, l Galois over k of degree 2 or 3, sg in the     *)
(*       Galois group other than the identity, v a nonzero prime of k with   *)
(*       exactly one prime w of l above it: every semilocal test function    *)
(*       ph at v has a local test function fv with                           *)
(*       are_matching_local (k,l) h v sg ph fv.                              *)
(*   ARE_MATCHING_LOCAL_EXISTS_NONSPLIT_GENERATOR                            *)
(*       the same with the hypotheses in the form "sg generates the Galois   *)
(*       group" and ~(v = {ring_0 k}).                                       *)
(*                                                                           *)
(* Proof of the first. Every d in                                            *)
(* GL2(rl) has an open and closed neighbourhood c such that every test       *)
(* function that vanishes off c has a matching function                      *)
(* (CBDASM_MATCH_NEIGHBOURHOOD): if the twisted norm N(d) is regular, a      *)
(* coset d h of a small open subgroup h inside the neighbourhood of theorem  *)
(* A (MATCH_REGULAR); if N(d) is not regular, d lies in the invariant tubes  *)
(* twisted_norm_tube .. (j z) e of one unit z of rk, for every e >= 0        *)
(* (TWISTED_NORM_SINGULAR_SCALAR), these are open and closed                 *)
(* (TWISTED_NORM_TUBE_CLOPEN), and the tube of the radius of theorem B       *)
(* (MATCH_CENTRAL) serves if z is a norm, the tube of the radius of theorem  *)
(* D (MATCH_QUATERNION) if z is not a norm and n = 2, while for n = 3 the    *)
(* unit z is always a norm (TWISTED_NORM_TUBE_CUBIC_NORM). The sets c with   *)
(* this property are closed under finite unions (CBDASM_MATCH_UNION): a test *)
(* function that vanishes off c UNION c' is the sum of its restrictions to   *)
(* c and to the complement of c, test functions with disjoint supports, and  *)
(* matching is additive for such sums (CBDASM_ARE_MATCHING_ON_ADD: both      *)
(* clauses of are_matching_on, by the additivity of twisted orbital          *)
(* integrals and of orbital integrals of cbd_bad_orbcalc.ml). The support of *)
(* ph is compact, so finitely many of the neighbourhoods cover it            *)
(* (CBDASM_COMPACT_IN_UNION_INDUCT). No minimum of radii and no monotonicity *)
(* of the tubes is needed, since a point with singular norm lies in the      *)
(* tubes of every radius.                                                    *)
(*                                                                           *)
(* The second theorem is the first at the pair of the completion and the     *)
(* completion fibre (LOCAL_CYCLIC_PAIR_COMPLETION_FIBRE), with the Haar      *)
(* measures local_haar and semilocal_haar of the tree (LOCAL_HAAR,           *)
(* SEMILOCAL_HAAR of FLT/localhaar.ml) and the congruence                    *)
(* ARE_MATCHING_ON_EQ_ON_CARRIER (sigma_tensor is the generator on the       *)
(* fibre only). The third follows: a generator of a group with 2 or 3        *)
(* elements is not the identity (GALOIS_EXTENSION_EQ_CARD).                  *)
(*                                                                           *)
(* Every use of a theorem of another file on the non-split bad places is     *)
(* MP_TAC(ISPECL [..] NAME). All other names begin with CBDASM_. The first   *)
(* section has two general lemmas.                                           *)
(* ========================================================================= *)

let cbd_bad_matchnonsplit_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_bad_defs.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_localpair.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_normclass.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_descent.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_orbcalc.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_slice.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_matchreg.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_matchcentral.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_matchquat.ml";;
type_invention_error := true;;

let cbd_bad_matchnonsplit_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A property of sets that holds for the empty set, is preserved by unions   *)
(* of two sets and holds for some open neighbourhood of each point of a      *)
(* compact set holds for an open set that contains the compact set. In a     *)
(* topological group with arbitrarily small open subgroups every             *)
(* neighbourhood of a point contains an open and closed one, a coset of an   *)
(* open subgroup.                                                            *)
(* ------------------------------------------------------------------------- *)

let CBDASM_COMPACT_IN_UNION_INDUCT = prove
 (`!(top:A topology) (P:(A->bool)->bool) (s:A->bool).
     compact_in top s /\ P {} /\
     (!c c'. P c /\ P c' ==> P(c UNION c')) /\
     (!x. x IN s ==> ?c. open_in top c /\ x IN c /\ P c)
     ==> ?c. open_in top c /\ s SUBSET c /\ P c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[compact_in] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{c:A->bool | open_in top c /\ (P:(A->bool)->bool) c}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `UNIONS V:A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!V:(A->bool)->bool.
        FINITE V
        ==> (!c. c IN V ==> open_in top c /\ (P:(A->bool)->bool) c)
            ==> open_in top (UNIONS V) /\ P(UNIONS V)`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_REWRITE_TAC[UNIONS_0; UNIONS_INSERT; FORALL_IN_INSERT;
                    NOT_IN_EMPTY; OPEN_IN_EMPTY] THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[OPEN_IN_UNION];
    DISCH_THEN(MP_TAC o SPEC `V:(A->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]]);;

let CBDASM_TOPOLOGICAL_GROUP_CLOPEN_NEIGHBOURHOOD = prove
 (`!(G:A group) (top:A topology) (u:A->bool) (a:A).
     topological_group G top /\
     (!v. open_in top v /\ group_id G IN v
          ==> ?h. h subgroup_of G /\ open_in top h /\ h SUBSET v) /\
     open_in top u /\ a IN u
     ==> ?c. open_in top c /\ closed_in top c /\ a IN c /\ c SUBSET u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group; OPEN_IN_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `left_coset G (group_inv G a) (u:A->bool)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; GROUP_INV;
                 IN_LEFT_COSET_INV; GROUP_ID; GROUP_MUL_RID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `left_coset G (a:A) h` THEN
  ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; IN_LEFT_COSET_SELF] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[CLOSED_IN_TOPOLOGICAL_GROUP_TRANSLATES;
                  CLOSED_IN_OPEN_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN left_coset G (group_inv G a) u` MP_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_LEFT_COSET_INV]);;

(* ------------------------------------------------------------------------- *)
(* Test functions: is_test_fn_on top f depends only on f on the space, and   *)
(* an open and closed set c splits a test function into two test functions,  *)
(* its restrictions to c and to the complement of c.                         *)
(* ------------------------------------------------------------------------- *)

let CBDASM_IS_TEST_FN_ON_EQ = prove
 (`!(top:A topology) (f:A->complex) (f':A->complex).
     is_test_fn_on top f /\ (!x. x IN topspace top ==> f' x = f x)
     ==> is_test_fn_on top f'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_test_fn_on] THEN STRIP_TAC THEN
  CONJ_TAC THEN ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]);;

let CBDASM_IS_TEST_FN_ON_SPLIT_CLOPEN = prove
 (`!(top:A topology) (f:A->complex) (c:A->bool).
     is_test_fn_on top f /\ open_in top c /\ closed_in top c
     ==> is_test_fn_on top (\x. if x IN c then f x else Cx(&0)) /\
         is_test_fn_on top (\x. if x IN c then Cx(&0) else f x)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `f:A->complex`; `c:A->bool`]
      IS_TEST_FN_ON_RESTRICT_CLOPEN) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CBDASM_IS_TEST_FN_ON_EQ THEN
    EXISTS_TAC
     `\x:A. if x IN topspace top DIFF c then (f:A->complex) x
            else Cx(&0)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`top:A topology`; `f:A->complex`;
                     `topspace top DIFF c:A->bool`]
        IS_TEST_FN_ON_RESTRICT_CLOPEN) THEN
      ASM_SIMP_TAC[OPEN_IN_DIFF; CLOSED_IN_DIFF; OPEN_IN_TOPSPACE;
                   CLOSED_IN_TOPSPACE];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[IN_DIFF] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Matching is additive for test functions with disjoint supports: both      *)
(* clauses of are_matching_on, from the additivity of twisted orbital        *)
(* integrals and of orbital integrals at regular elements.                   *)
(* ------------------------------------------------------------------------- *)

let CBDASM_ARE_MATCHING_ON_ADD = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
    (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (ph1:B^2^2->complex) (ph2:B^2^2->complex)
    (f1:A^2^2->complex) (f2:A^2^2->complex).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\
     haar_measure (general_linear_group rl)
       (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
       mul /\
     haar_measure (general_linear_group rk)
       (general_linear_topology rk (mtopology(absolute_value_metric rk fk)))
       muk /\
     is_test_fn_on
       (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
       ph1 /\
     is_test_fn_on
       (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
       ph2 /\
     (!g. g IN group_carrier(general_linear_group rl)
          ==> ph1 g = Cx(&0) \/ ph2 g = Cx(&0)) /\
     is_test_fn_on
       (general_linear_topology rk (mtopology(absolute_value_metric rk fk)))
       f1 /\
     is_test_fn_on
       (general_linear_topology rk (mtopology(absolute_value_metric rk fk)))
       f2 /\
     are_matching_on
       rk (mtopology(absolute_value_metric rk fk))
       rl (mtopology(absolute_value_metric rl fl)) j s n
       mul muk ph1 f1 /\
     are_matching_on
       rk (mtopology(absolute_value_metric rk fk))
       rl (mtopology(absolute_value_metric rl fl)) j s n
       mul muk ph2 f2
     ==> are_matching_on
           rk (mtopology(absolute_value_metric rk fk))
           rl (mtopology(absolute_value_metric rl fl)) j s n
           mul muk (\g. ph1 g + ph2 g) (\g. f1 g + f2 g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[are_matching_on; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m11") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m12") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m21") (LABEL_TAC "m22")) THEN
  SUBGOAL_THEN `local_field_absolute_value (rk:A ring) (fk:A->real)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`]
     LOCAL_CYCLIC_PAIR_FIELDS) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`; `v:complex`; `v':complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`;
      `mul:(B^2^2)measure_space`; `nu2:(B^2^2)measure_space`; `d:B^2^2`;
      `ph1:B^2^2->complex`; `ph2:B^2^2->complex`; `v':complex`]
     TWISTED_ORBITAL_INTEGRAL_ADD_DISJOINT) THEN
    REWRITE_TAC[twisted_centralizer] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:complex`
     (X_CHOOSE_THEN `w2:complex` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
      `nu1:(A^2^2)measure_space`; `c:A^2^2`;
      `f1:A^2^2->complex`; `f2:A^2^2->complex`; `v:complex`]
     ORBITAL_INTEGRAL_ADD_LOCAL_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v1:complex`
     (X_CHOOSE_THEN `v2:complex` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "m11" (MP_TAC o SPECL
     [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`; `v1:complex`; `w1:complex`]) THEN
    REMOVE_THEN "m21" (MP_TAC o SPECL
     [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`; `v2:complex`; `w2:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    MAP_EVERY X_GEN_TAC
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v:complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
      `nu1:(A^2^2)measure_space`; `c:A^2^2`;
      `f1:A^2^2->complex`; `f2:A^2^2->complex`; `v:complex`]
     ORBITAL_INTEGRAL_ADD_LOCAL_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v1:complex`
     (X_CHOOSE_THEN `v2:complex` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "m12" (MP_TAC o SPECL
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v1:complex`]) THEN
    REMOVE_THEN "m22" (MP_TAC o SPECL
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v2:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The sets off which every vanishing test function has a matching function  *)
(* are closed under unions with an open and closed set of this kind.         *)
(* ------------------------------------------------------------------------- *)

let CBDASM_MATCH_UNION = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
    (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (c:B^2^2->bool) (c':B^2^2->bool).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\
     haar_measure (general_linear_group rl)
       (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
       mul /\
     haar_measure (general_linear_group rk)
       (general_linear_topology rk (mtopology(absolute_value_metric rk fk)))
       muk /\
     open_in
       (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
       c /\
     closed_in
       (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
       c /\
     (!ph. is_test_fn_on
             (general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)))
             ph /\
           (!g. g IN group_carrier(general_linear_group rl) /\ ~(g IN c)
                ==> ph g = Cx(&0))
           ==> ?f. is_test_fn_on
                     (general_linear_topology rk
                       (mtopology(absolute_value_metric rk fk)))
                     f /\
                   are_matching_on
                     rk (mtopology(absolute_value_metric rk fk))
                     rl (mtopology(absolute_value_metric rl fl)) j s n
                     mul muk ph f) /\
     (!ph. is_test_fn_on
             (general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)))
             ph /\
           (!g. g IN group_carrier(general_linear_group rl) /\ ~(g IN c')
                ==> ph g = Cx(&0))
           ==> ?f. is_test_fn_on
                     (general_linear_topology rk
                       (mtopology(absolute_value_metric rk fk)))
                     f /\
                   are_matching_on
                     rk (mtopology(absolute_value_metric rk fk))
                     rl (mtopology(absolute_value_metric rl fl)) j s n
                     mul muk ph f)
     ==> !ph. is_test_fn_on
                (general_linear_topology rl
                  (mtopology(absolute_value_metric rl fl)))
                ph /\
              (!g. g IN group_carrier(general_linear_group rl) /\
                   ~(g IN c UNION c')
                   ==> ph g = Cx(&0))
              ==> ?f. is_test_fn_on
                        (general_linear_topology rk
                          (mtopology(absolute_value_metric rk fk)))
                        f /\
                      are_matching_on
                        rk (mtopology(absolute_value_metric rk fk))
                        rl (mtopology(absolute_value_metric rl fl)) j s n
                        mul muk ph f`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "g2")) THEN
  X_GEN_TAC `ph:B^2^2->complex` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_topology rl
      (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
    `ph:B^2^2->complex`; `c:B^2^2->bool`]
   CBDASM_IS_TEST_FN_ON_SPLIT_CLOPEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REMOVE_THEN "g1" (MP_TAC o SPEC
   `\x:B^2^2. if x IN c then (ph:B^2^2->complex) x else Cx(&0)`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN X_GEN_TAC `g:B^2^2` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:A^2^2->complex` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "g2" (MP_TAC o SPEC
   `\x:B^2^2. if x IN c then Cx(&0) else (ph:B^2^2->complex) x`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN X_GEN_TAC `g:B^2^2` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:A^2^2->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x:A^2^2. (f1:A^2^2->complex) x + f2 x` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_topology rk
        (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)`;
      `f1:A^2^2->complex`; `f2:A^2^2->complex`]
     IS_TEST_FN_ON_ADD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`;
    `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
    `\x:B^2^2. if x IN c then (ph:B^2^2->complex) x else Cx(&0)`;
    `\x:B^2^2. if x IN c then Cx(&0) else (ph:B^2^2->complex) x`;
    `f1:A^2^2->complex`; `f2:A^2^2->complex`]
   CBDASM_ARE_MATCHING_ON_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\g:B^2^2. (if g IN c then (ph:B^2^2->complex) g else Cx(&0)) +
               (if g IN c then Cx(&0) else ph g)) = ph`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:B^2^2` THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `g:B^2^2` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Every point of GL2(rl) has an open and closed neighbourhood off which     *)
(* every vanishing test function has a matching function: theorem A at the   *)
(* points with regular norm, theorems B and D on the tubes at the others.    *)
(* ------------------------------------------------------------------------- *)

let CBDASM_MATCH_NEIGHBOURHOOD = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
    (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space) (d:B^2^2).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
     haar_measure (general_linear_group rl)
       (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
       mul /\
     haar_measure (general_linear_group rk)
       (general_linear_topology rk (mtopology(absolute_value_metric rk fk)))
       muk /\
     d IN group_carrier(general_linear_group rl)
     ==> ?c. open_in
               (general_linear_topology rl
                 (mtopology(absolute_value_metric rl fl)))
               c /\
             closed_in
               (general_linear_topology rl
                 (mtopology(absolute_value_metric rl fl)))
               c /\
             d IN c /\
             !ph. is_test_fn_on
                    (general_linear_topology rl
                      (mtopology(absolute_value_metric rl fl)))
                    ph /\
                  (!g. g IN group_carrier(general_linear_group rl) /\ ~(g IN c)
                       ==> ph g = Cx(&0))
                  ==> ?f. is_test_fn_on
                            (general_linear_topology rk
                              (mtopology(absolute_value_metric rk fk)))
                            f /\
                          are_matching_on
                            rk (mtopology(absolute_value_metric rk fk))
                            rl (mtopology(absolute_value_metric rl fl)) j s n
                            mul muk ph f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC
   `gl2_regular_semisimple rl
     (sigma_norm_pow (general_linear_group rl:(B^2^2)group)
        (ring_matrix_map s:B^2^2->B^2^2) (n:num) (d:B^2^2))` THENL
   [(* regular norm: a coset of a small open subgroup in the neighbourhood   *)
    (* of theorem A                                                          *)
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `d:B^2^2`]
     MATCH_REGULAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "reg")))) THEN
    SUBGOAL_THEN `local_field_absolute_value (rl:B ring) (fl:B->real)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
        `s:B->B`; `n:num`]
       LOCAL_CYCLIC_PAIR_FIELDS) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(last(CONJUNCTS th))) THEN
    MP_TAC(ISPECL
     [`(general_linear_group rl:(B^2^2)group)`;
      `(general_linear_topology rl
        (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
      `u:B^2^2->bool`; `d:B^2^2`]
     CBDASM_TOPOLOGICAL_GROUP_CLOPEN_NEIGHBOURHOOD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:B^2^2->bool` THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B^2^2->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `ph:B^2^2->complex` THEN STRIP_TAC THEN
    REMOVE_THEN "reg" (MP_TAC o SPECL
     [`mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
       `ph:B^2^2->complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `g:B^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((g:B^2^2) IN u)` THEN
    UNDISCH_TAC `(c:B^2^2->bool) SUBSET u` THEN SET_TAC[];
    ALL_TAC] THEN
  (* singular norm: d lies in every tube of one unit z of rk *)
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`; `d:B^2^2`]
   TWISTED_NORM_SINGULAR_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tube" o last o CONJUNCTS))) THEN
  SUBGOAL_THEN `ring_unit (rl:B ring) ((j:A->B) z)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `rk:A ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`]
     LOCAL_CYCLIC_PAIR_FIELDS) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o el 6 o CONJUNCTS)];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?e:B. ring_unit (rl:B ring) e /\
          algebra_norm (rk:A ring,rl) (j:A->B) e = (z:A)` THENL
   [(* z is a norm: the tube of the radius of theorem B *)
    FIRST_X_ASSUM(X_CHOOSE_THEN `e0:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`]
     MATCH_CENTRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tub"))) THEN
    EXISTS_TAC `twisted_norm_tube (rl:B ring,fl:B->real) (s:B->B) (n:num)
                  ((j:A->B) z) (r:real)` THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `(j:A->B) z`; `r:real`]
     TWISTED_NORM_TUBE_CLOPEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REMOVE_THEN "tube" MATCH_MP_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `ph:B^2^2->complex` THEN STRIP_TAC THEN
    REMOVE_THEN "tub" (MP_TAC o SPECL
     [`z:A`; `e0:B`; `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
       `ph:B^2^2->complex`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* z is not a norm: the tube of the radius of theorem D if n = 2; if       *)
  (* n = 3 a unit with a nonempty tube of small radius is a norm             *)
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`]
   MATCH_QUATERNION) THEN
  GEN_REWRITE_TAC LAND_CONV [IMP_CONJ] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "quat")] THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`]
   TWISTED_NORM_TUBE_CUBIC_NORM) THEN
  GEN_REWRITE_TAC LAND_CONV [IMP_CONJ] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "cub")] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2
    (fun th -> REMOVE_THEN "quat" (MP_TAC o C MP th))
    (fun th -> REMOVE_THEN "cub" (MP_TAC o C MP th))) THENL
   [DISCH_THEN(X_CHOOSE_THEN `r:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tub"))) THEN
    EXISTS_TAC `twisted_norm_tube (rl:B ring,fl:B->real) (s:B->B) (n:num)
                  ((j:A->B) z) (r:real)` THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `(j:A->B) z`; `r:real`]
     TWISTED_NORM_TUBE_CLOPEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REMOVE_THEN "tube" MATCH_MP_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `ph:B^2^2->complex` THEN STRIP_TAC THEN
    REMOVE_THEN "tub" (MP_TAC o SPECL
     [`z:A`; `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
       `ph:B^2^2->complex`]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `r:real`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (MP_TAC o SPECL [`z:A`; `d:B^2^2`]))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REMOVE_THEN "tube" MATCH_MP_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The abstract main theorem: finitely many of the neighbourhoods cover the  *)
(* support.                                                                  *)
(* ------------------------------------------------------------------------- *)

let MATCH_LOCAL_CYCLIC_PAIR = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
    (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (ph:B^2^2->complex).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
     haar_measure (general_linear_group rl)
       (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
       mul /\
     haar_measure (general_linear_group rk)
       (general_linear_topology rk (mtopology(absolute_value_metric rk fk)))
       muk /\
     is_test_fn_on
       (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
       ph
     ==> ?f. is_test_fn_on
               (general_linear_topology rk
                 (mtopology(absolute_value_metric rk fk)))
               f /\
             are_matching_on
               rk (mtopology(absolute_value_metric rk fk))
               rl (mtopology(absolute_value_metric rl fl)) j s n
               mul muk ph f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* the space of the topology of GL2(rl) is the group *)
  SUBGOAL_THEN
   `topspace (general_linear_topology rl
              (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) =
    group_carrier(general_linear_group rl:(B^2^2)group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`]
     LOCAL_CYCLIC_PAIR_FIELDS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[topological_group] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  (* a compact set c0 off which ph vanishes *)
  FIRST_ASSUM(X_CHOOSE_THEN `c0:B^2^2->bool` STRIP_ASSUME_TAC o
    CONJUNCT2 o GEN_REWRITE_RULE I [is_test_fn_on]) THEN
  SUBGOAL_THEN
   `(c0:B^2^2->bool) SUBSET
     group_carrier(general_linear_group rl:(B^2^2)group)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_topology rl
      (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)`;
    `\c:B^2^2->bool.
        open_in
          (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
          c /\
        closed_in
          (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
          c /\
        !ph. is_test_fn_on
               (general_linear_topology rl
                 (mtopology(absolute_value_metric rl fl)))
               ph /\
             (!g. g IN group_carrier(general_linear_group rl) /\ ~(g IN c)
                  ==> ph g = Cx(&0))
             ==> ?f:A^2^2->complex.
                     is_test_fn_on
                       (general_linear_topology rk
                         (mtopology(absolute_value_metric rk fk)))
                       f /\
                     are_matching_on
                       rk (mtopology(absolute_value_metric rk fk))
                       rl (mtopology(absolute_value_metric rl fl)) j s n
                       mul muk ph f`;
    `c0:B^2^2->bool`] CBDASM_COMPACT_IN_UNION_INDUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_IN_EMPTY; CLOSED_IN_EMPTY; NOT_IN_EMPTY] THEN
    REPEAT CONJ_TAC THENL
     [(* the empty set: a function that vanishes on the group *)
      X_GEN_TAC `ph1:B^2^2->complex` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
        `s:B->B`; `n:num`;
        `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
        `group_id (general_linear_group rl:(B^2^2)group)`]
       CBDASM_MATCH_NEIGHBOURHOOD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c1:B^2^2->bool`
       (MP_TAC o SPEC `ph1:B^2^2->complex` o CONJUNCT2 o CONJUNCT2 o
        CONJUNCT2)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `g:B^2^2` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      (* unions *)
      MAP_EVERY X_GEN_TAC [`c1:B^2^2->bool`; `c2:B^2^2->bool`] THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_UNION THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CLOSED_IN_UNION THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
          `s:B->B`; `n:num`;
          `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
          `c1:B^2^2->bool`; `c2:B^2^2->bool`]
         CBDASM_MATCH_UNION) THEN
        ASM_REWRITE_TAC[]];
      (* neighbourhoods *)
      X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
        `s:B->B`; `n:num`;
        `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
        `x:B^2^2`]
       CBDASM_MATCH_NEIGHBOURHOOD) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B^2^2->bool` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `ph:B^2^2->complex` o CONJUNCT2 o CONJUNCT2))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `g:B^2^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~((g:B^2^2) IN c)` THEN
  UNDISCH_TAC `(c0:B^2^2->bool) SUBSET c` THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The instance at a finite place of a number field with one prime above it. *)
(* ------------------------------------------------------------------------- *)

let ARE_MATCHING_LOCAL_EXISTS_NONSPLIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool) (sg:B->B) ph.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\
     (extension_degree(k,l) h = 2 \/ extension_degree(k,l) h = 3) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\
     prime_fibre (k,l) h v = {w} /\
     is_semilocal_test_fn (k,l) h v ph
     ==> ?fv. is_local_test_fn k v fv /\
              are_matching_local (k,l) h v sg ph fv`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `prime(extension_degree(k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[PRIME_2] THEN
    CONV_TAC PRIME_CONV;
    ALL_TAC] THEN
  (* the pair of the completion and the completion fibre *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`;
                 `sg:B->B`] LOCAL_CYCLIC_PAIR_COMPLETION_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `fk:((num->A->bool)#(num->A->bool)->bool)->real`
   (X_CHOOSE_THEN
    `fl:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
    `fk:((num->A->bool)#(num->A->bool)->bool)->real`;
    `completion_fibre (k:A ring,l:B ring) h v`;
    `fl:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->real`;
    `completion_fibre_hom (k:A ring,l:B ring) h v`;
    `\x. if x IN ring_carrier(completion_fibre (k:A ring,l:B ring) h v)
         then sigma_tensor (k,l) h v sg x else x`;
    `extension_degree(k:A ring,l:B ring) h`;
    `semilocal_haar (k:A ring,l:B ring) h v`;
    `local_haar (k:A ring) v`;
    `ph:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`]
   MATCH_LOCAL_CYCLIC_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SEMILOCAL_HAAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `is_semilocal_test_fn (k:A ring,l:B ring) h v ph` THEN
    REWRITE_TAC[is_semilocal_test_fn; is_test_fn_on] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `fv:((num->A->bool)#(num->A->bool)->bool)^2^2->complex` THEN
  REWRITE_TAC[is_local_test_fn; is_test_fn_on; are_matching_local] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[] THEN
  (* sigma_tensor and the generator of the pair agree on the fibre *)
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
    `adic_completion_field_topology (ring_of_integers (k:A ring)) v`;
    `completion_fibre (k:A ring,l:B ring) h v`;
    `product_topology {w:B->bool}
       (\P. adic_completion_field_topology (ring_of_integers (l:B ring)) P)`;
    `completion_fibre_hom (k:A ring,l:B ring) h v`;
    `sigma_tensor (k:A ring,l:B ring) h v sg`;
    `\x. if x IN ring_carrier(completion_fibre (k:A ring,l:B ring) h v)
         then sigma_tensor (k,l) h v sg x else x`;
    `extension_degree(k:A ring,l:B ring) h`;
    `semilocal_haar (k:A ring,l:B ring) h v`;
    `local_haar (k:A ring) v`;
    `ph:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
    `fv:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
   ARE_MATCHING_ON_EQ_ON_CARRIER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC SIGMA_TENSOR_RING_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* The form with the hypotheses: sg generates the Galois group, and the      *)
(* zero ideal is written with the zero of k.                                 *)

let ARE_MATCHING_LOCAL_EXISTS_NONSPLIT_GENERATOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool) (sg:B->B) ph.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\
     (extension_degree(k,l) h = 2 \/ extension_degree(k,l) h = 3) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     prime_fibre (k,l) h v = {w} /\
     is_semilocal_test_fn (k,l) h v ph
     ==> ?fv. is_local_test_fn k v fv /\
              are_matching_local (k,l) h v sg ph fv`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`; `sg:B->B`;
    `ph:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`]
   ARE_MATCHING_LOCAL_EXISTS_NONSPLIT) THEN
  ASM_REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  (* a generator of a group with 2 or 3 elements is not the identity *)
  SUBGOAL_THEN `finite_extension (k:A ring,l:B ring) (h:A->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL
   [`galois_group (k:A ring,l:B ring) (h:A->B)`;
    `{group_id (galois_group (k:A ring,l:B ring) (h:A->B))}`]
   TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; trivial_group] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[CARD_SING] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN ARITH_TAC);;


the_interface := cbd_bad_matchnonsplit_saved_interface;;
type_invention_error := cbd_bad_matchnonsplit_saved_tie;;
