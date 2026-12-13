(* ========================================================================= *)
(* cbd_bad_matchcentral.ml -- the matching functions at the non-split bad    *)
(* places of GL2 (Langlands-Tunnell): theorem B, a matching function for     *)
(* the test functions supported on the tube of a sigma-central class whose   *)
(* norm is a norm.                                                           *)
(*                                                                           *)
(* Main theorem:                                                             *)
(*                                                                           *)
(*   MATCH_CENTRAL   for a cyclic pair of local fields of degree 2 or 3      *)
(*                   there is r > 0 such that for every unit e0 of rl with   *)
(*                   norm z every test function ph on GL2(rl) that vanishes  *)
(*                   off twisted_norm_tube (rl,fl) s n (j z) r has a         *)
(*                   matching test function f on GL2(rk).                    *)
(*                                                                           *)
(* Method. The radius is r = r0 |n| with r0 in                               *)
(* the value group below |n|^2 (CBDA_RADIUS). The translation by the scalar  *)
(* e0 (ARE_MATCHING_ON_CENTRAL_SHIFT, CBDB_TUBE_SHIFT) reduces to z = 1      *)
(* (CBDB_MATCH_CENTRAL_ONE). There the base point is the identity, its       *)
(* twisted centralizer is H = jm(GL2(rk)), with the Haar measure eta = the   *)
(* image of muk, and the slice of cbd_bad_slice.ml (CENTRAL_SLICE_COMPACT,   *)
(* _CENTRALIZER, _SATURATION) writes the tube as the sigma-conjugates x^-1   *)
(* (jm u) s(x), jm u in the unipotent tube of radius                         *)
(* r0. The descent of cbd_bad_descent.ml gives the test functions psi (the   *)
(* fibre integral of ph) and psi+ (of |ph|) on H, and f = psi o rt o jm on   *)
(* the set {jm c in the tube of radius r0 |n|}, 0 elsewhere, with rt the     *)
(* n-th root of cbd_bad_root.ml (CBDB_ROOT_PULLBACK). At the base triples    *)
(* (jm u, u^n, 1) a section function for the function built in the same way  *)
(* from |psi| + |psi+| (ORBITAL_INTEGRAL_SECTION_EXISTS_LOCAL_FIELD) serves  *)
(* f and, carried to H by jm, is the section function for psi+ that the      *)
(* descent (DESCENT_TWISTED_ORBITAL_INTEGRAL) asks for; the two integrals    *)
(* are then equal by uniqueness on both sides.                               *)
(* ARE_MATCHING_ON_REPRESENTATIVES finishes.                                 *)
(*                                                                           *)
(* The file needs cbd_bad_matchreg.ml (its general lemmas, the setting       *)
(* CBDA_SETUP and the tactics CBDA_SETUP_TAC, CBDA_USE, CBDA_FOLD_TAC) and   *)
(* cbd_bad_localpair.ml, cbd_bad_root.ml, cbd_bad_normclass.ml,              *)
(* cbd_bad_descent.ml, cbd_bad_orbcalc.ml and cbd_bad_slice.ml.              *)
(*                                                                           *)
(* The first section holds general lemmas.                                   *)
(* ========================================================================= *)

let cbd_bad_matchcentral_saved_tie = !type_invention_error;;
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
type_invention_error := false;;
needs "FLT/cbd_bad_matchreg.ml";;
type_invention_error := true;;
let cbd_bad_matchcentral_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* A left translate of a test function on a topological group is a test      *)
(* function.                                                                 *)

let CBDB_TEST_FN_TRANSLATE = prove
 (`!(G:A group) (top:A topology) (a:A) (ph:A->complex).
     topological_group G top /\ a IN group_carrier G /\ is_test_fn_on top ph
     ==> is_test_fn_on top (\g. ph(group_mul G a g))`,
  EVERY
   [REPEAT STRIP_TAC;
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC];
    SUBGOAL_THEN `continuous_map (top,top) (\g:A. group_mul G a g)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      ALL_TAC];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_test_fn_on]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lc")
     (X_CHOOSE_THEN `c:A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "van"))));
    REWRITE_TAC[is_test_fn_on] THEN CONJ_TAC THENL
     [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`top:A topology`; `top:A topology`; `\g:A. group_mul G a g`;
        `ph:A->complex`; `g:A`] CBDA_LOCALLY_CONSTANT_PREIMAGE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    EXISTS_TAC `IMAGE (\g:A. group_mul G (group_inv G a) g) c` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; GROUP_INV];
      ALL_TAC];
    X_GEN_TAC `g:A` THEN ASM_REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    USE_THEN "van" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[] THEN EXISTS_TAC `group_mul G a g:A` THEN
    ASM_REWRITE_TAC[] THEN GROUP_TAC]);;

(* The twisted norm of the identity.                                         *)

let CBDB_SIGMA_NORM_POW_ID = prove
 (`!(G:A group) (s:A->A) m.
     s(group_id G) = group_id G
     ==> sigma_norm_pow G s m (group_id G) = group_id G`,
  EVERY
   [GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC;
    INDUCT_TAC THEN ASM_SIMP_TAC[sigma_norm_pow; GROUP_MUL_LID; GROUP_ID]]);;

(* Regular semisimple is invariant under conjugation.                        *)

let CBDB_REGULAR_CONJ = prove
 (`!(r:A ring) (y:A^2^2) (g:A^2^2).
     y IN group_carrier(general_linear_group r) /\
     g IN group_carrier(general_linear_group r)
     ==> (gl2_regular_semisimple r
           (group_mul (general_linear_group r)
             (group_inv (general_linear_group r) y)
             (group_mul (general_linear_group r) g y)) <=>
          gl2_regular_semisimple r g)`,
  EVERY
   [REPEAT STRIP_TAC;
    ASM_SIMP_TAC[gl2_regular_semisimple; CBDOI_GL_CONJ_TRACE_DET]]);;

(* Integrals against coupled measures at the conjugator 1.                   *)

let CBDB_COUPLED_INTEGRAL = prove
 (`!(gl:B group) (jm:A->B) (nu1:A measure_space) (nu2:B measure_space)
    (h:B->real).
     (!c. c IN measure_carrier nu1 ==> jm c IN group_carrier gl) /\
     measure_carrier nu2 SUBSET group_carrier gl /\
     twisted_coupled gl jm (group_id gl) nu1 nu2
     ==> measure_real_integral nu2 h = measure_real_integral nu1 (h o jm)`,
  EVERY
   [REPEAT GEN_TAC THEN REWRITE_TAC[twisted_coupled] THEN STRIP_TAC;
    MP_TAC(ISPECL
     [`jm:A->B`; `group_carrier (gl:B group)`; `nu1:A measure_space`;
      `h:B->real`] MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)];
    FIRST_X_ASSUM(SUBST1_TAC o SYM);
    MP_TAC(ISPECL
     [`\t:B. group_mul gl (group_inv gl (group_id gl))
               (group_mul gl t (group_id gl))`;
      `group_carrier (gl:B group)`; `nu2:B measure_space`; `h:B->real`]
     MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier gl` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBSET];
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID]];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)];
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> (f:B->real) x = g x)
      ==> measure_real_integral m f = measure_real_integral m g`) THEN
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `(t:B) IN group_carrier gl` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET];
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID]]]);;

(* Transport of a weight along a homeomorphism: measurability and compact    *)
(* support (the corresponding step of IS_ORBITAL_INTEGRAL_ON_ISOMORPHISM_    *)
(* PUSHFORWARD of FLT/twistedorbital.ml, for a given weight).                *)

let CBDB_WEIGHT_TRANSPORT = prove
 (`!(top:A topology) (top':B topology) (f:A->B) (g:B->A) (w:A->real).
     homeomorphic_maps (top,top') (f,g) /\
     borel_measurable_map (top,euclideanreal) w /\
     compact_in top (top closure_of {x | ~(w x = &0)})
     ==> borel_measurable_map (top',euclideanreal) (w o g) /\
         compact_in top' (top' closure_of {y | ~((w o g) y = &0)})`,
  EVERY
   [REPEAT GEN_TAC THEN STRIP_TAC;
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_MAP]);
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]);
    CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `(!x. x IN topspace top ==> (f:A->B) x IN topspace top') /\
      (!y. y IN topspace top' ==> (g:B->A) y IN topspace top)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[continuous_map]; ALL_TAC];
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `top' closure_of {y | ~((w:A->real) ((g:B->A) y) = &0)} =
      IMAGE (f:A->B) (top closure_of {x | ~(w x = &0)})`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[CLOSURE_OF_RESTRICT] THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `top' closure_of
        (IMAGE (f:A->B) (topspace top INTER {x | ~((w:A->real) x = &0)}))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        MATCH_MP_TAC HOMEOMORPHIC_MAP_CLOSURE_OF THEN
        ASM_REWRITE_TAC[INTER_SUBSET]];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[]]]);;

(* An orbital integral depends only on the values of the function on the     *)
(* group; so does matching.                                                  *)

let CBDB_ORBITAL_INTEGRAL_EQ_ON_CARRIER = prove
 (`!(G:A group) (top:A topology) (c:A) (mu:A measure_space)
    (nu:A measure_space) (f:A->complex) (f':A->complex) (v:complex).
     c IN group_carrier G /\ measure_carrier mu SUBSET group_carrier G /\
     (!g. g IN group_carrier G ==> f' g = f g) /\
     is_orbital_integral_on G top c mu nu f v
     ==> is_orbital_integral_on G top c mu nu f' v`,
  EVERY
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[is_orbital_integral_on; section_fn_on] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "eq")
         (X_CHOOSE_THEN `w:A->real` STRIP_ASSUME_TAC))));
    SUBGOAL_THEN
     `!x:A. x IN group_carrier G
            ==> (f':A->complex)
                  (group_mul G (group_inv G x) (group_mul G c x)) =
                f(group_mul G (group_inv G x) (group_mul G c x))`
    (LABEL_TAC "eq2") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC];
    EXISTS_TAC `w:A->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `(!x. x IN measure_carrier m ==> (f:A->complex) x = g x)
        ==> measure_integral m f = measure_integral m g`) THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ASM_SIMP_TAC[]]]]);;

let CBDB_MATCHING_EQ_ON_CARRIER = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (ph:B^2^2->complex) (f:A^2^2->complex) (f':A^2^2->complex).
     haar_measure (general_linear_group rk)
       (general_linear_topology rk (mtopology(absolute_value_metric rk fk)))
       muk /\
     (!g. g IN group_carrier(general_linear_group rk) ==> f' g = f g) /\
     are_matching_on rk (mtopology(absolute_value_metric rk fk)) rl
       (mtopology(absolute_value_metric rl fl)) j s n mul muk ph f
     ==> are_matching_on rk (mtopology(absolute_value_metric rk fk)) rl
           (mtopology(absolute_value_metric rl fl)) j s n mul muk ph f'`,
  EVERY
   [REPEAT GEN_TAC THEN REWRITE_TAC[CBDOI_ARE_MATCHING_ON] THEN
    ABBREV_TAC `gk = general_linear_group (rk:A ring):(A^2^2)group` THEN
    ABBREV_TAC
     `tk = general_linear_topology (rk:A ring)
             (mtopology(absolute_value_metric rk (fk:A->real))):
           (A^2^2)topology` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "eq")
       (CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "m2"))));
    SUBGOAL_THEN
     `measure_carrier muk SUBSET group_carrier (gk:(A^2^2)group)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CBDOI_HAAR_MEASURE_FACTS) THEN
      SIMP_TAC[SUBSET_REFL];
      ALL_TAC];
    SUBGOAL_THEN
     `!(c:A^2^2) (nu1:(A^2^2)measure_space) (v:complex).
        c IN group_carrier gk /\
        is_orbital_integral_on gk tk c muk nu1 (f':A^2^2->complex) v
        ==> is_orbital_integral_on gk tk c muk nu1 (f:A^2^2->complex) v`
    (LABEL_TAC "oi") THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CBDB_ORBITAL_INTEGRAL_EQ_ON_CARRIER THEN
      EXISTS_TAC `f':A^2^2->complex` THEN ASM_SIMP_TAC[];
      ALL_TAC];
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "m1" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
        `nu2:(B^2^2)measure_space`] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "oi" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "m2" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`c:A^2^2`; `nu1:(A^2^2)measure_space`] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "oi" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The tube of the scalar class of e0 and the tube of 1: if e0 g lies in     *)
(* the tube at j(norm e0) then g lies in the tube at j 1.                    *)
(* ------------------------------------------------------------------------- *)

let CBDB_TUBE_SHIFT = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2) (e0:B)
    (e:real) (g:B^2^2).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm /\
     ring_unit rl e0 /\ g IN group_carrier gl /\
     group_mul gl (ring_matrix_scalar rl e0) g IN
     twisted_norm_tube (rl,fl) s n (j(algebra_norm (rk,rl) j e0)) e
     ==> g IN twisted_norm_tube (rl,fl) s n (j(ring_1 rk)) e`,
  EVERY
   [REPEAT GEN_TAC THEN
    INTRO_TAC "lcp egk egl etk etl ejm esm e0 g tube";
    CBDA_SETUP_TAC;
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 7 cs; el 8 cs; el 9 cs; el 11 cs; el 12 cs]);
    SUBGOAL_THEN `ring_homomorphism (rl,rl) (s:B->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism];
      ALL_TAC];
    SUBGOAL_THEN `ring_unit rk (algebra_norm (rk,rl) (j:A->B) e0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ALGEBRA_NORM_UNIT_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC];
    SUBGOAL_THEN `ring_unit rl ((j:A->B)(algebra_norm (rk,rl) j e0))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `rk:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `sigma_norm_pow gl sm n (group_mul gl (ring_matrix_scalar rl e0) g) =
      group_mul gl
        (ring_matrix_scalar rl ((j:A->B)(algebra_norm (rk,rl) j e0)))
        (sigma_norm_pow gl sm n (g:B^2^2))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rl:B ring`; `s:B->B`; `e0:B`; `g:B^2^2`; `n:num`]
        CBDOI_SIGMA_NORM_POW_SCALAR_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
      DISCH_THEN SUBST1_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`j:A->B`; `rk:A ring`; `rl:B ring`; `s:B->B`; `e0:B`]
        CBDOI_GALOIS_NORM_PRODUCT) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC];
    SUBGOAL_THEN `sigma_norm_pow gl sm n (g:B^2^2) IN group_carrier gl`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!(c:B) (m:B^2^2).
        ring_unit rl c /\ m IN group_carrier gl
        ==> ring_matrix_mul rl (ring_matrix_scalar rl (ring_inv rl c))
              (group_mul gl (ring_matrix_scalar rl c) m) = m`
    (LABEL_TAC "al") THENL
     [EXPAND_TAC "gl" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(c:B) IN ring_carrier rl /\ ring_inv rl c IN ring_carrier rl`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
                   RING_MATRIX_SCALAR_MUL; RING_MUL_LINV;
                   RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID];
      ALL_TAC];
    SUBGOAL_THEN
     `!m:B^2^2.
        m IN group_carrier gl
        ==> ring_matrix_mul rl
              (ring_matrix_scalar rl (ring_inv rl ((j:A->B)(ring_1 rk)))) m =
            m`
    (LABEL_TAC "be") THENL
     [EXPAND_TAC "gl" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
      USE_THEN "jhom" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      ASM_SIMP_TAC[RING_INV_1; RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID];
      ALL_TAC];
    USE_THEN "tube" MP_TAC THEN
    REWRITE_TAC[twisted_norm_tube; IN_ELIM_THM] THEN CBDA_FOLD_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The root for the pair (CBDA_PAIR_ROOT) and the pull-back of test          *)
(* functions: for a test function p on the image hh of GL2(rk) the function  *)
(* c |-> p(rt(jm c)) on the open and closed set {jm c in the tube of radius  *)
(* r |n|}, extended by 0, is a test function on GL2(rk).                     *)
(* ------------------------------------------------------------------------- *)

let CBDB_ROOT_PULLBACK = prove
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
                             ==> group_mul gk x p = group_mul gk p x)) /\
           (!p:B^2^2->complex.
                is_test_fn_on
                  (subtopology tl (IMAGE jm (group_carrier gk))) p
                ==> is_test_fn_on tk
                      (\c. if jm c IN
                              gl2_unipotent_tube (rl,fl)
                                (r * fl(ring_of_num rl n))
                           then p(rt(jm c)) else Cx(&0)))`,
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
    EXISTS_TAC `rt:B^2^2->B^2^2` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:B^2^2->complex` THEN DISCH_THEN(LABEL_TAC "pt");
    (* the tubes: open, closed, inside the group *)
    SUBGOAL_THEN `&0 < r * (fl:B->real)(ring_of_num rl n)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`]
        CBDROOT_LAMBDA) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC];
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`;
                   `r * (fl:B->real)(ring_of_num rl n)`]
      GL2_UNIPOTENT_TUBE_CLOPEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eo") (K ALL_TAC));
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `r:real`]
      GL2_UNIPOTENT_TUBE_CLOPEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "rcl"));
    (* the inverse of jm on its image *)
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
     `(!c:A^2^2. c IN group_carrier gk
                 ==> (jm:A^2^2->B^2^2) c IN IMAGE jm (group_carrier gk)) /\
      (!h:B^2^2. h IN IMAGE (jm:A^2^2->B^2^2) (group_carrier gk)
                 ==> h IN group_carrier gl) /\
      (!h:B^2^2. h IN IMAGE (jm:A^2^2->B^2^2) (group_carrier gk)
                 ==> ?c. c IN group_carrier gk /\ h = jm c)`
    (CONJUNCTS_THEN2 (LABEL_TAC "hhg")
      (CONJUNCTS_THEN2 (LABEL_TAC "hhcar") (LABEL_TAC "hhex"))) THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC];
    (* the support of p *)
    USE_THEN "pt" (MP_TAC o MATCH_MP CBDA_TEST_FN_SUPPORT) THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; COMPACT_IN_SUBTOPOLOGY] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `sp = {x:B^2^2 | (x IN group_carrier gl /\
                       x IN IMAGE (jm:A^2^2->B^2^2) (group_carrier gk)) /\
                      ~((p:B^2^2->complex) x = Cx(&0))}` THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "spc") (LABEL_TAC "spsub"));
    SUBGOAL_THEN
     `!x:B^2^2. x IN sp <=>
                (x IN group_carrier gl /\
                 x IN IMAGE (jm:A^2^2->B^2^2) (group_carrier gk)) /\
                ~((p:B^2^2->complex) x = Cx(&0))`
    (LABEL_TAC "spin") THENL
     [EXPAND_TAC "sp" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC];
    ABBREV_TAC
     `oe = gl2_unipotent_tube (rl:B ring,fl:B->real)
             (r * fl(ring_of_num rl n))`;
    ABBREV_TAC `orr = gl2_unipotent_tube (rl:B ring,fl:B->real) r`;
    ABBREV_TAC `hh = IMAGE (jm:A^2^2->B^2^2) (group_carrier gk)`;
    (* the compact set: the n-th powers of the support inside the tube *)
    SUBGOAL_THEN
     `continuous_map (subtopology tl hh,tk)
       (\g:B^2^2. (jmi:B^2^2->A^2^2)(group_pow gl g n))`
    (LABEL_TAC "pc") THENL
     [MP_TAC(ISPECL
       [`subtopology tl (hh:B^2^2->bool)`;
        `subtopology tl (hh:B^2^2->bool)`; `tk:(A^2^2)topology`;
        `\g:B^2^2. group_pow gl g n`; `jmi:B^2^2->A^2^2`]
       CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        MATCH_MP_TAC CBDROOT_CONTINUOUS_MAP_GROUP_POW THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                    IN_INTER] THEN
        X_GEN_TAC `g:B^2^2` THEN STRIP_TAC THEN
        CBDA_USE "hhex" [`g:B^2^2`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A^2^2`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        CBDA_USE "jmpow" [`c:A^2^2`; `n:num`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "hhg" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW]];
      ALL_TAC];
    SUBGOAL_THEN
     `compact_in tk
       (IMAGE (\g:B^2^2. (jmi:B^2^2->A^2^2)(group_pow gl g n))
              (orr INTER sp))`
    (LABEL_TAC "kc") THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `subtopology tl (hh:B^2^2->bool)` THEN
      ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[];
        USE_THEN "spsub" MP_TAC THEN SET_TAC[]];
      ALL_TAC];
    (* the open set where the function is p o rt o jm *)
    SUBGOAL_THEN
     `open_in tk {c:A^2^2 | c IN topspace tk /\ (jm:A^2^2->B^2^2) c IN oe}`
    MP_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `tl:(B^2^2)topology` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `dn = {c:A^2^2 | c IN topspace tk /\ (jm:A^2^2->B^2^2) c IN oe}` THEN
    DISCH_THEN(LABEL_TAC "do");
    SUBGOAL_THEN
     `!c:A^2^2. c IN dn <=>
                c IN group_carrier gk /\ (jm:A^2^2->B^2^2) c IN oe`
    (LABEL_TAC "ddin") THENL
     [EXPAND_TAC "dn" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `continuous_map (subtopology tk dn,subtopology tl hh)
       (\c:A^2^2. (rt:B^2^2->B^2^2)((jm:A^2^2->B^2^2) c))`
    (LABEL_TAC "rho") THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`subtopology tk (dn:A^2^2->bool)`;
          `subtopology tl (oe:B^2^2->bool)`; `tl:(B^2^2)topology`;
          `jm:A^2^2->B^2^2`; `rt:B^2^2->B^2^2`] CONTINUOUS_MAP_COMPOSE) THEN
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
        X_GEN_TAC `c:A^2^2` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        CBDA_USE "rtp" [`c:A^2^2`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "hhg" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC];
    MATCH_MP_TAC CBDA_TEST_FN_COMPACT_LOCAL THEN
    EXISTS_TAC
     `IMAGE (\g:B^2^2. (jmi:B^2^2->A^2^2)(group_pow gl g n))
            (orr INTER sp)` THEN
    ASM_REWRITE_TAC[];
    (* the function vanishes off the compact set *)
    CONJ_TAC THENL
     [X_GEN_TAC `c:A^2^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      CBDA_USE "rtp" [`c:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC
       `~((p:B^2^2->complex)((rt:B^2^2->B^2^2)((jm:A^2^2->B^2^2) c)) =
          Cx(&0))` THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE; IN_INTER] THEN
      EXISTS_TAC `(jm:A^2^2->B^2^2) q` THEN
      CBDA_USE "jmpow" [`q:A^2^2`; `n:num`] (ASM_REWRITE_TAC[]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[];
      ALL_TAC];
    (* local constancy at the points of the compact set *)
    REWRITE_TAC[FORALL_IN_IMAGE; IN_INTER] THEN
    X_GEN_TAC `g:B^2^2` THEN STRIP_TAC;
    CBDA_USE "hhex" [`g:B^2^2`]
     (USE_THEN "spsub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC));
    SUBGOAL_THEN
     `(jmi:B^2^2->A^2^2)(group_pow gl ((jm:A^2^2->B^2^2) q) n) =
      group_pow gk q n`
    SUBST1_TAC THENL
     [CBDA_USE "jmpow" [`q:A^2^2`; `n:num`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC];
    SUBGOAL_THEN
     `group_pow gk (q:A^2^2) n IN group_carrier gk /\
      (jm:A^2^2->B^2^2)(group_pow gk q n) IN oe`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW] THEN
      CBDA_USE "rt3" [`(jm:A^2^2->B^2^2) q`] (ASM_REWRITE_TAC[]) THEN
      SIMP_TAC[];
      ALL_TAC];
    ABBREV_TAC `c0:A^2^2 = group_pow gk q n`;
    MP_TAC(ISPECL
     [`subtopology tk (dn:A^2^2->bool)`; `subtopology tl (hh:B^2^2->bool)`;
      `\c:A^2^2. (rt:B^2^2->B^2^2)((jm:A^2^2->B^2^2) c)`;
      `p:B^2^2->complex`; `c0:A^2^2`] CBDA_LOCALLY_CONSTANT_PREIMAGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN ASM_REWRITE_TAC[];
        USE_THEN "pt"
         (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[is_test_fn_on])];
      REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A^2^2->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "vo")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vval"))));
    EXISTS_TAC `v:A^2^2->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_TRANS_FULL THEN EXISTS_TAC `dn:A^2^2->bool` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(jm:A^2^2->B^2^2) y IN oe` ASSUME_TAC THENL
       [USE_THEN "vo" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
        REWRITE_TAC[SUBSET; TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
        DISCH_THEN(MP_TAC o SPEC `y:A^2^2`) THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN USE_THEN "vval" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem B for the class of 1 (z = 1, e0 = 1): a test function supported   *)
(* on the tube of the sigma-central class of the identity has a matching     *)
(* function. Base point the identity; twisted centralizer hh = jm(GL2(rk));  *)
(* the measure of hh is the image et of muk; psi the fibre integral of ph;   *)
(* f = psi o rt o jm on {jm c in the tube}, 0 elsewhere.                     *)
(* ------------------------------------------------------------------------- *)

let CBDB_MATCH_CENTRAL_ONE = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (gk:(A^2^2)group) (gl:(B^2^2)group) (tk:(A^2^2)topology)
    (tl:(B^2^2)topology) (jm:A^2^2->B^2^2) (sm:B^2^2->B^2^2) (r:real)
    (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (ph:B^2^2->complex).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
     general_linear_group rk = gk /\ general_linear_group rl = gl /\
     general_linear_topology rk (mtopology(absolute_value_metric rk fk)) =
     tk /\
     general_linear_topology rl (mtopology(absolute_value_metric rl fl)) =
     tl /\
     ring_matrix_map j = jm /\ ring_matrix_map s = sm /\
     &0 < r /\ r < fl(ring_of_num rl n) pow 2 /\
     (?c. c IN ring_carrier rl /\ fl c = r) /\
     haar_measure gl tl mul /\ haar_measure gk tk muk /\
     is_test_fn_on tl ph /\
     (!g. g IN group_carrier gl /\
          ~(g IN twisted_norm_tube (rl,fl) s n (j(ring_1 rk))
                   (r * fl(ring_of_num rl n)))
          ==> ph g = Cx(&0))
     ==> ?f. is_test_fn_on tk f /\
             are_matching_on rk (mtopology(absolute_value_metric rk fk)) rl
               (mtopology(absolute_value_metric rl fl)) j s n mul muk ph f`,
  EVERY
   [REPEAT GEN_TAC THEN
    INTRO_TAC "lcp deg egk egl etk etl ejm esm rpos rlt rval hmul hmuk tph \
               supp";
    CBDA_SETUP_TAC;
    (* the root and the pull-back of test functions *)
    MP_TAC(ISPECL (cbda_setting @ [`r:real`]) CBDB_ROOT_PULLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `rt:B^2^2->B^2^2` (fun th ->
      LABEL_TAC "rt2" (el 0 (CONJUNCTS th)) THEN
      LABEL_TAC "rt3" (el 1 (CONJUNCTS th)) THEN
      LABEL_TAC "rtp" (el 2 (CONJUNCTS th)) THEN
      LABEL_TAC "pull" (el 3 (CONJUNCTS th))));
    (* the identity as base point *)
    SUBGOAL_THEN
     `ring_matrix_scalar rl ((j:A->B)(ring_1 rk)):B^2^2 = group_id gl`
    (LABEL_TAC "sc1") THENL
     [USE_THEN "jhom" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th;
                    RING_MATRIX_SCALAR_1]) THEN
      EXPAND_TAC "gl" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC];
    SUBGOAL_THEN `sigma_norm_pow gl sm n (group_id gl:B^2^2) = group_id gl`
    (LABEL_TAC "nid") THENL
     [MATCH_MP_TAC CBDB_SIGMA_NORM_POW_ID THEN ASM_REWRITE_TAC[]; ALL_TAC];
    SUBGOAL_THEN
     `!x y:B^2^2. ring_matrix_mul rl x y = group_mul gl x y`
    (LABEL_TAC "rmm") THENL
     [EXPAND_TAC "gl" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC];
    ABBREV_TAC `hh = IMAGE (jm:A^2^2->B^2^2) (group_carrier gk)`;
    SUBGOAL_THEN
     `(!c:A^2^2. c IN group_carrier gk ==> (jm:A^2^2->B^2^2) c IN hh) /\
      (!h:B^2^2. h IN hh ==> h IN group_carrier gl) /\
      (!h:B^2^2. h IN hh ==> ?c. c IN group_carrier gk /\ h = jm c)`
    (CONJUNCTS_THEN2 (LABEL_TAC "hhg")
      (CONJUNCTS_THEN2 (LABEL_TAC "hhcar") (LABEL_TAC "hhex"))) THENL
     [EXPAND_TAC "hh" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE] THEN REWRITE_TAC[IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `twisted_centralizer gl sm (group_id gl:B^2^2) = hh`
    (LABEL_TAC "tc0") THENL
     [REWRITE_TAC[EXTENSION; twisted_centralizer; IN_ELIM_THM] THEN
      X_GEN_TAC `t:B^2^2` THEN EQ_TAC THENL
       [STRIP_TAC THEN
        SUBGOAL_THEN `(sm:B^2^2->B^2^2) t IN group_carrier gl`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(sm:B^2^2->B^2^2) t = t` ASSUME_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN GROUP_TAC;
          ALL_TAC] THEN
        CBDA_USE "smfix" [`t:B^2^2`] (ASM_REWRITE_TAC[]) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A^2^2`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        USE_THEN "hhg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        CBDA_USE "hhex" [`t:B^2^2`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A^2^2`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
        SUBGOAL_THEN `(jm:A^2^2->B^2^2) c IN group_carrier gl`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(sm:B^2^2->B^2^2)((jm:A^2^2->B^2^2) c) = jm c`
        SUBST1_TAC THENL
         [CBDA_USE "smfix" [`(jm:A^2^2->B^2^2) c`] (ASM_REWRITE_TAC[]) THEN
          DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `c:A^2^2` THEN
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN GROUP_TAC]];
      ALL_TAC];
    CBDA_USE "tcsub" [`group_id gl:B^2^2`] (ASM_SIMP_TAC[GROUP_ID]) THEN
    USE_THEN "tc0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hsub") (LABEL_TAC "hcl"));
    ABBREV_TAC
     `oe = gl2_unipotent_tube (rl:B ring,fl:B->real)
             (r * fl(ring_of_num rl n))`;
    ABBREV_TAC `orr = gl2_unipotent_tube (rl:B ring,fl:B->real) r`;
    ABBREV_TAC
     `xz = twisted_norm_tube (rl:B ring,fl:B->real) (s:B->B) n
             ((j:A->B)(ring_1 rk)) (r * fl(ring_of_num rl n))`;
    SUBGOAL_THEN `!h:B^2^2. h IN orr ==> h IN group_carrier gl`
    (LABEL_TAC "orsub") THENL
     [EXPAND_TAC "orr" THEN REWRITE_TAC[CBDROOT_IN_TUBE] THEN
      CBDA_FOLD_TAC THEN SIMP_TAC[];
      ALL_TAC];
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `r:real`]
      GL2_UNIPOTENT_TUBE_INVARIANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN(LABEL_TAC "conjtube" o CONJUNCT1);
    (* the support of ph and compactness modulo hh *)
    MP_TAC(ISPECL [`tl:(B^2^2)topology`; `ph:B^2^2->complex`]
      CBDA_TEST_FN_SUPPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "topl" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "scp");
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `ring_1 rk:A`; `group_id gl:B^2^2`; `r:real`;
      `{x:B^2^2 | x IN group_carrier gl /\
                  ~((ph:B^2^2->complex) x = Cx(&0))}`]
     CENTRAL_SLICE_COMPACT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1; GROUP_ID]; ALL_TAC] THEN
    CBDA_FOLD_TAC THEN
    USE_THEN "tc0" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `ck:B^2^2->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "ccp") (LABEL_TAC "cov1")));
    (* the measure of hh: the image of muk *)
    SUBGOAL_THEN
     `haar_measure (subgroup_generated gl hh) (subtopology tl hh)
        (pushforward_measure (jm:A^2^2->B^2^2) hh muk)`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`gk:(A^2^2)group`; `subgroup_generated gl (hh:B^2^2->bool)`;
        `tk:(A^2^2)topology`; `subtopology tl (hh:B^2^2->bool)`;
        `jm:A^2^2->B^2^2`; `muk:(A^2^2)measure_space`]
       HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`jm:A^2^2->B^2^2`; `gk:(A^2^2)group`;
                       `gl:(B^2^2)group`] GROUP_ISOMORPHISM_ONTO_IMAGE) THEN
        ASM_REWRITE_TAC[group_image];
        USE_THEN "jmemb" MP_TAC THEN REWRITE_TAC[embedding_map] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC `et = pushforward_measure (jm:A^2^2->B^2^2) hh muk` THEN
    DISCH_THEN(LABEL_TAC "het");
    SUBGOAL_THEN `measure_carrier muk = group_carrier (gk:(A^2^2)group)`
    (LABEL_TAC "mukcar") THENL
     [MP_TAC(ISPECL [`gk:(A^2^2)group`; `tk:(A^2^2)topology`;
                     `muk:(A^2^2)measure_space`] CBDOI_HAAR_MEASURE_FACTS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC];
    (* the weight, the fibre integrals and the set hh ck *)
    MP_TAC(ISPECL
     [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `hh:B^2^2->bool`;
      `et:(B^2^2)measure_space`; `ck:B^2^2->bool`] DESCENT_WEIGHT_EXISTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `al:B^2^2->real`
     (CONJUNCTS_THEN2 (LABEL_TAC "alpos")
       (CONJUNCTS_THEN2 (LABEL_TAC "altest") (LABEL_TAC "alint"))));
    MP_TAC(ISPECL
     [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `sm:B^2^2->B^2^2`;
      `mul:(B^2^2)measure_space`; `hh:B^2^2->bool`; `group_id gl:B^2^2`;
      `ph:B^2^2->complex`; `al:B^2^2->real`] DESCENT_TEST_FN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
    ABBREV_TAC
     `psi = \u:B^2^2.
              measure_integral mul
               (\x:B^2^2. (al:B^2^2->real) x %
                          (ph:B^2^2->complex)
                           (group_mul gl (group_inv gl x)
                             (group_mul gl (group_mul gl u (group_id gl))
                                           (sm x))))` THEN
    ABBREV_TAC
     `psip = \u:B^2^2.
               measure_integral mul
                (\x:B^2^2. (al:B^2^2->real) x %
                           Cx(norm((ph:B^2^2->complex)
                            (group_mul gl (group_inv gl x)
                              (group_mul gl (group_mul gl u (group_id gl))
                                            (sm x))))))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "psit") (LABEL_TAC "psipt"));
    ABBREV_TAC
     `p2 = \h:B^2^2. Cx(norm((psi:B^2^2->complex) h)) +
                     Cx(norm((psip:B^2^2->complex) h))`;
    SUBGOAL_THEN `is_test_fn_on (subtopology tl hh) (p2:B^2^2->complex)`
    (LABEL_TAC "p2t") THENL
     [EXPAND_TAC "p2" THEN MATCH_MP_TAC IS_TEST_FN_ON_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC CBDOI_IS_TEST_FN_ON_NORM THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC];
    SUBGOAL_THEN
     `?yy:B^2^2->bool.
        !x. x IN yy <=> ?h c. h IN hh /\ c IN ck /\ x = group_mul gl h c`
    (X_CHOOSE_THEN `yy:B^2^2->bool` (LABEL_TAC "yy")) THENL
     [EXISTS_TAC
       `{x:B^2^2 | ?h c. h IN hh /\ c IN ck /\ x = group_mul gl h c}` THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC];
    SUBGOAL_THEN `!c:B^2^2. c IN ck ==> c IN group_carrier gl`
    (LABEL_TAC "cccar") THENL
     [USE_THEN "ccp" (MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[SUBSET] THEN SIMP_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `(yy:B^2^2->bool) SUBSET group_carrier gl`
    (LABEL_TAC "y1") THENL
     [REWRITE_TAC[SUBSET] THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC];
    SUBGOAL_THEN
     `!h y:B^2^2. h IN hh /\ y IN yy ==> group_mul gl h y IN yy`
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
        MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[]];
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
    (* the functions on GL2(rk) *)
    CBDA_USE "pull" [`psi:B^2^2->complex`] (ASM_REWRITE_TAC[]) THEN
    ABBREV_TAC
     `f = \c:A^2^2. if (jm:A^2^2->B^2^2) c IN oe
                    then (psi:B^2^2->complex)((rt:B^2^2->B^2^2)(jm c))
                    else Cx(&0)` THEN
    DISCH_THEN(LABEL_TAC "ftest");
    CBDA_USE "pull" [`p2:B^2^2->complex`] (ASM_REWRITE_TAC[]) THEN
    ABBREV_TAC
     `f2 = \c:A^2^2. if (jm:A^2^2->B^2^2) c IN oe
                     then (p2:B^2^2->complex)((rt:B^2^2->B^2^2)(jm c))
                     else Cx(&0)` THEN
    DISCH_THEN(LABEL_TAC "f2test");
    SUBGOAL_THEN
     `(!w:A^2^2. w IN group_carrier gk /\ (jm:A^2^2->B^2^2) w IN orr
                 ==> (f:A^2^2->complex)(group_pow gk w n) = psi(jm w)) /\
      (!w:A^2^2. w IN group_carrier gk /\ (jm:A^2^2->B^2^2) w IN orr
                 ==> (f2:A^2^2->complex)(group_pow gk w n) = p2(jm w))`
    (CONJUNCTS_THEN2 (LABEL_TAC "fpw") (LABEL_TAC "f2pw")) THENL
     [EXPAND_TAC "f" THEN EXPAND_TAC "f2" THEN REWRITE_TAC[] THEN
      CONJ_TAC THEN X_GEN_TAC `w:A^2^2` THEN STRIP_TAC THEN
      CBDA_USE "jmpow" [`w:A^2^2`; `n:num`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN SUBST1_TAC THEN
      CBDA_USE "rt3" [`(jm:A^2^2->B^2^2) w`] (ASM_REWRITE_TAC[]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!u x:A^2^2.
        u IN group_carrier gk /\ (jm:A^2^2->B^2^2) u IN orr /\
        x IN group_carrier gk
        ==> group_mul gk (group_inv gk x) (group_mul gk u x) IN
            group_carrier gk /\
            jm(group_mul gk (group_inv gk x) (group_mul gk u x)) =
            group_mul gl (group_inv gl (jm x)) (group_mul gl (jm u) (jm x)) /\
            jm(group_mul gk (group_inv gk x) (group_mul gk u x)) IN orr /\
            group_mul gk (group_inv gk x)
              (group_mul gk (group_pow gk u n) x) =
            group_pow gk
              (group_mul gk (group_inv gk x) (group_mul gk u x)) n`
    (LABEL_TAC "conj") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; CBDROOT_GROUP_POW_CONJ] THEN
      USE_THEN "conjtube" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC];
    (* norms and twisted centralizers of the slice points *)
    SUBGOAL_THEN
     `!u:A^2^2.
        u IN group_carrier gk /\ (jm:A^2^2->B^2^2) u IN orr
        ==> sigma_norm_pow gl sm n (jm u) = jm(group_pow gk u n) /\
            twisted_centralizer gl sm (jm u) =
            {t | t IN hh /\ group_mul gl t (jm u) = group_mul gl (jm u) t}`
    (LABEL_TAC "nptc") THENL
     [X_GEN_TAC `u:A^2^2` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
        `s:B->B`; `n:num`; `ring_1 rk:A`; `group_id gl:B^2^2`; `r:real`;
        `(jm:A^2^2->B^2^2) u`] CENTRAL_SLICE_CENTRALIZER) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_UNIT_1; GROUP_ID]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_LID; GROUP_POW];
      ALL_TAC];
    SUBGOAL_THEN
     `!u:A^2^2.
        u IN group_carrier gk /\ (jm:A^2^2->B^2^2) u IN orr
        ==> twisted_centralizer gl sm (jm u) =
            IMAGE jm (group_centralizer gk {u})`
    (LABEL_TAC "tcu") THENL
     [X_GEN_TAC `u:A^2^2` THEN STRIP_TAC THEN
      CBDA_USE "nptc" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `t:B^2^2` THEN
      ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING] THEN EQ_TAC THENL
       [STRIP_TAC THEN CBDA_USE "hhex" [`t:B^2^2`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A^2^2`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
        EXISTS_TAC `c:A^2^2` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "jminj" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
        DISCH_THEN(X_CHOOSE_THEN `c:A^2^2`
          (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
        ASM_SIMP_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM `jm:A^2^2->B^2^2` o
          check (is_eq o concl)) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC];
    SUBGOAL_THEN
     `!u:A^2^2.
        u IN group_carrier gk /\ (jm:A^2^2->B^2^2) u IN orr
        ==> group_centralizer gk {group_pow gk u n} =
            group_centralizer gk {u}`
    (LABEL_TAC "centeq") THENL
     [X_GEN_TAC `u:A^2^2` THEN STRIP_TAC THEN REWRITE_TAC[EXTENSION] THEN
      X_GEN_TAC `x:A^2^2` THEN
      ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING; GROUP_POW] THEN
      ASM_CASES_TAC `(x:A^2^2) IN group_carrier gk` THEN
      ASM_REWRITE_TAC[] THEN EQ_TAC THEN DISCH_TAC THENL
       [CBDA_USE "rt3" [`(jm:A^2^2->B^2^2) u`] (ASM_REWRITE_TAC[]) THEN
        STRIP_TAC THEN
        CBDA_USE "rtp" [`group_pow gk (u:A^2^2) n`]
          (ASM_SIMP_TAC[GROUP_POW]) THEN
        DISCH_THEN(X_CHOOSE_THEN `p:A^2^2` (fun th ->
          let cs = CONJUNCTS th in
          MAP_EVERY ASSUME_TAC (butlast cs) THEN
          LABEL_TAC "pcom" (last cs))) THEN
        SUBGOAL_THEN `p:A^2^2 = u` SUBST_ALL_TAC THENL
         [USE_THEN "jminj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC
           `(rt:B^2^2->B^2^2)((jm:A^2^2->B^2^2)(group_pow gk u n)) =
            jm(p:A^2^2)` THEN
          ASM_SIMP_TAC[];
          USE_THEN "pcom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_COMMUTES_POW THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC];
    (* conjugates of the support of f are norms of slice points *)
    SUBGOAL_THEN
     `!c g:A^2^2.
        c IN group_carrier gk /\ g IN group_carrier gk /\
        ~((f:A^2^2->complex)
           (group_mul gk (group_inv gk g) (group_mul gk c g)) = Cx(&0))
        ==> ?q k. q IN group_carrier gk /\ (jm:A^2^2->B^2^2) q IN orr /\
                  k IN group_carrier gl /\
                  jm c =
                  group_mul gl (group_inv gl k)
                    (group_mul gl (sigma_norm_pow gl sm n (jm q)) k)`
    (LABEL_TAC "fbox") THENL
     [MAP_EVERY X_GEN_TAC [`c:A^2^2`; `g:A^2^2`] THEN
      EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `group_mul gk (group_inv gk g) (group_mul gk c g):A^2^2 IN
        group_carrier gk /\ group_inv gk g IN group_carrier gk`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      CBDA_USE "rtp"
       [`group_mul gk (group_inv gk g) (group_mul gk c g):A^2^2`]
       (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC
       [`q:A^2^2`; `(jm:A^2^2->B^2^2)(group_inv gk g)`] THEN
      CBDA_USE "nptc" [`q:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "jmcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `c:A^2^2 =
        group_mul gk (group_inv gk (group_inv gk g))
          (group_mul gk
            (group_mul gk (group_inv gk g) (group_mul gk c g))
            (group_inv gk g))`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [GROUP_TAC; USE_THEN "jmconj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC];
    (* a regular d whose class meets the support: a sigma-conjugate of a
       regular slice point *)
    SUBGOAL_THEN
     `!q x d. q IN group_carrier gk /\ (jm:A^2^2->B^2^2) q IN orr /\
              x IN group_carrier gl /\ d IN group_carrier gl /\
              d = group_mul gl (group_inv gl x)
                    (group_mul gl (jm q) (sm x)) /\
              gl2_regular_semisimple rl (sigma_norm_pow gl sm n d)
              ==> gl2_regular_semisimple rk (group_pow gk q n)`
    (LABEL_TAC "regq") THENL
     [MAP_EVERY X_GEN_TAC [`q:A^2^2`; `x:B^2^2`; `d:B^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "deq") MP_TAC))))) THEN
      USE_THEN "deq" SUBST1_TAC THEN
      SUBGOAL_THEN `(jm:A^2^2->B^2^2) q IN group_carrier gl`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
        `s:B->B`; `n:num`; `(jm:A^2^2->B^2^2) q`; `x:B^2^2`]
       TWISTED_NORM_SIGMA_CONJ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o CONJUNCT1)) THEN
      MP_TAC(ISPECL
       [`rl:B ring`; `x:B^2^2`; `sigma_norm_pow gl sm n ((jm:A^2^2->B^2^2) q)`]
       CBDB_REGULAR_CONJ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
      DISCH_THEN SUBST1_TAC THEN
      CBDA_USE "nptc" [`q:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL
       [`rk:A ring`; `rl:B ring`; `j:A->B`; `group_pow gk (q:A^2^2) n`]
       CBDA_REGULAR_MAP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC];
    EXISTS_TAC `f:A^2^2->complex` THEN
    CONJ_TAC THENL [USE_THEN "ftest" ACCEPT_TAC; ALL_TAC];
    (* matching by the representatives (jm u, u^n, 1) *)
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `mul:(B^2^2)measure_space`;
      `muk:(A^2^2)measure_space`; `ph:B^2^2->complex`; `f:A^2^2->complex`;
      `\(d:B^2^2) (c:A^2^2) (y0:B^2^2).
          ?u:A^2^2. u IN group_carrier gk /\ (jm:A^2^2->B^2^2) u IN orr /\
                    gl2_regular_semisimple rk (group_pow gk u n) /\
                    d = jm u /\ c = group_pow gk u n /\ y0 = group_id gl`]
     ARE_MATCHING_ON_REPRESENTATIVES) THEN
    REWRITE_TAC[] THEN CBDA_FOLD_TAC THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    (* the base triples are admissible *)
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`dx:B^2^2`; `cx:A^2^2`; `yx:B^2^2`] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 SUBST1_TAC
             (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)))))) THEN
      CBDA_USE "nptc" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[GROUP_POW; GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID;
                   GROUP_MUL_RID];
      ALL_TAC];
    MATCH_MP_TAC(TAUT `(c /\ d) /\ b ==> b /\ c /\ d`) THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [(* a regular d off the classes of the base points *)
        X_GEN_TAC `d:B^2^2` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nob"))) THEN
        SUBGOAL_THEN
         `!q x. q IN group_carrier gk /\ (jm:A^2^2->B^2^2) q IN orr /\
                x IN group_carrier gl /\
                d = group_mul gl (group_inv gl x)
                      (group_mul gl (jm q) (sm x))
                ==> F`
        (LABEL_TAC "nob2") THENL
         [MAP_EVERY X_GEN_TAC [`q:A^2^2`; `x:B^2^2`] THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "deq")))) THEN
          USE_THEN "nob" MP_TAC THEN REWRITE_TAC[] THEN
          MAP_EVERY EXISTS_TAC
           [`(jm:A^2^2->B^2^2) q`; `group_pow gk (q:A^2^2) n`;
            `group_id gl:B^2^2`] THEN
          CONJ_TAC THENL
           [EXISTS_TAC `q:A^2^2` THEN ASM_REWRITE_TAC[] THEN
            USE_THEN "regq" MATCH_MP_TAC THEN
            MAP_EVERY EXISTS_TAC [`x:B^2^2`; `d:B^2^2`] THEN
            ASM_REWRITE_TAC[] THEN USE_THEN "deq" ACCEPT_TAC;
            ALL_TAC] THEN
          MP_TAC(ISPECL
           [`rl:B ring`; `s:B->B`; `(jm:A^2^2->B^2^2) q`; `d:B^2^2`]
           CBDOI_IS_SIGMA_CONJ) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          CBDA_FOLD_TAC THEN DISCH_THEN SUBST1_TAC THEN
          EXISTS_TAC `x:B^2^2` THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "deq" ACCEPT_TAC;
          ALL_TAC] THEN
        CONJ_TAC THENL
         [X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
          MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
          SUBGOAL_THEN
           `(sm:B^2^2->B^2^2) x IN group_carrier gl /\
            group_mul gl (group_inv gl x) (group_mul gl d (sm x)) IN
            group_carrier gl`
          STRIP_ASSUME_TAC THENL
           [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
          SUBGOAL_THEN
           `group_mul gl (group_inv gl x) (group_mul gl (d:B^2^2) (sm x))
            IN xz`
          MP_TAC THENL
           [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
            CBDA_USE "supp"
             [`group_mul gl (group_inv gl x) (group_mul gl d (sm x)):B^2^2`]
             (ASM_REWRITE_TAC[]) THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          MP_TAC(ISPECL
           [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
            `s:B->B`; `n:num`; `ring_1 rk:A`; `group_id gl:B^2^2`; `r:real`;
            `group_mul gl (group_inv gl x) (group_mul gl d (sm x)):B^2^2`]
           CENTRAL_SLICE_SATURATION) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1; GROUP_ID]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          DISCH_THEN(X_CHOOSE_THEN `x0:B^2^2`
           (X_CHOOSE_THEN `h:B^2^2` STRIP_ASSUME_TAC)) THEN
          CBDA_USE "hhex" [`h:B^2^2`] (ASM_REWRITE_TAC[]) THEN
          DISCH_THEN(X_CHOOSE_THEN `q:A^2^2`
            (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
          SUBGOAL_THEN
           `(jm:A^2^2->B^2^2) q IN group_carrier gl /\
            (sm:B^2^2->B^2^2) x0 IN group_carrier gl`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          USE_THEN "nob2" MATCH_MP_TAC THEN
          MAP_EVERY EXISTS_TAC
           [`q:A^2^2`; `group_mul gl x0 (group_inv gl x):B^2^2`] THEN
          ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
          MATCH_MP_TAC CBDA_TWIST_EQ THEN ASM_REWRITE_TAC[] THEN
          ASM_SIMP_TAC[GROUP_MUL_RID];
          MAP_EVERY X_GEN_TAC [`c:A^2^2`; `g:A^2^2`; `y':B^2^2`] THEN
          STRIP_TAC THEN
          MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
          CBDA_USE "fbox" [`c:A^2^2`; `g:A^2^2`] (ASM_REWRITE_TAC[]) THEN
          DISCH_THEN(X_CHOOSE_THEN `q:A^2^2`
           (X_CHOOSE_THEN `k:B^2^2` STRIP_ASSUME_TAC)) THEN
          MP_TAC(ISPECL
           (cbda_setting @
            [`(jm:A^2^2->B^2^2) q`; `k:B^2^2`; `y':B^2^2`; `d:B^2^2`])
           CBDA_NORM_CONJ_SIGMA_CONJ) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
             [USE_THEN "jmcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            MATCH_MP_TAC EQ_TRANS THEN
            EXISTS_TAC `(jm:A^2^2->B^2^2) c` THEN CONJ_TAC THENL
             [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC];
            ALL_TAC] THEN
          DISCH_THEN(X_CHOOSE_THEN `x:B^2^2` STRIP_ASSUME_TAC) THEN
          USE_THEN "nob2" MATCH_MP_TAC THEN
          MAP_EVERY EXISTS_TAC [`q:A^2^2`; `x:B^2^2`] THEN
          ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM ACCEPT_TAC];
        (* a regular c that is no norm *)
        MAP_EVERY X_GEN_TAC [`c:A^2^2`; `g:A^2^2`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
        ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
        DISCH_TAC THEN
        CBDA_USE "fbox" [`c:A^2^2`; `g:A^2^2`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(X_CHOOSE_THEN `q:A^2^2`
         (X_CHOOSE_THEN `k:B^2^2` STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC [`(jm:A^2^2->B^2^2) q`; `k:B^2^2`] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC];
    (* equality at a base triple *)
    MAP_EVERY X_GEN_TAC
     [`dx:B^2^2`; `cx:A^2^2`; `yx:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`; `v:complex`; `v':complex`] THEN
    DISCH_THEN(fun th ->
      MP_TAC(CONJUNCT2 th) THEN
      X_CHOOSE_THEN `u:A^2^2`
       (CONJUNCTS_THEN2 (LABEL_TAC "u") (CONJUNCTS_THEN2 (LABEL_TAC "utube")
         (CONJUNCTS_THEN2 (LABEL_TAC "ureg")
           (CONJUNCTS_THEN2 SUBST1_TAC
             (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))))) (CONJUNCT1 th)) THEN
    INTRO_TAC "hk hl coup to oi";
    CBDA_USE "nptc" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(LABEL_TAC "unp" o CONJUNCT1);
    CBDA_USE "tcu" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(LABEL_TAC "utc");
    CBDA_USE "centeq" [`u:A^2^2`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(LABEL_TAC "ucent");
    USE_THEN "utc" (fun th ->
      USE_THEN "hl" (LABEL_TAC "hl2" o REWRITE_RULE[th])) THEN
    USE_THEN "ucent" (fun th ->
      USE_THEN "hk" (LABEL_TAC "hk2" o REWRITE_RULE[th]));
    CBDA_USE "tcsub" [`(jm:A^2^2->B^2^2) u`]
     (USE_THEN "jmcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    USE_THEN "utc" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tsub") (LABEL_TAC "tcl"));
    SUBGOAL_THEN
     `group_pow gk (u:A^2^2) n IN group_carrier gk /\
      (jm:A^2^2->B^2^2) u IN group_carrier gl /\ jm u IN hh /\
      group_centralizer gk {u:A^2^2} subgroup_of gk /\
      (!x:A^2^2. x IN group_centralizer gk {u} ==> x IN group_carrier gk) /\
      IMAGE jm (group_centralizer gk {u:A^2^2}) SUBSET hh`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW; SUBGROUP_GROUP_CENTRALIZER] THEN CONJ_TAC THENL
       [REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN USE_THEN "hhg" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC];
    SUBGOAL_THEN
     `gl2_regular_semisimple rl
       (sigma_norm_pow gl sm n ((jm:A^2^2->B^2^2) u))`
    (LABEL_TAC "nreg") THENL
     [USE_THEN "unp" SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`rk:A ring`; `rl:B ring`; `j:A->B`; `group_pow gk (u:A^2^2) n`]
       CBDA_REGULAR_MAP) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    (* a section function w on GL2(rk) for f2 at u^n: it serves f *)
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `nu1:(A^2^2)measure_space`;
      `group_pow gk (u:A^2^2) n`; `f2:A^2^2->complex`]
     ORBITAL_INTEGRAL_SECTION_EXISTS_LOCAL_FIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CBDA_FOLD_TAC THEN
    REWRITE_TAC[section_fn_on] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A^2^2->real`
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (LABEL_TAC "w1")
         (CONJUNCTS_THEN2 (LABEL_TAC "w2")
           (CONJUNCTS_THEN2 (LABEL_TAC "w3") (LABEL_TAC "w4"))))
       (K ALL_TAC)));
    SUBGOAL_THEN
     `(!x:A^2^2.
         x IN group_carrier gk
         ==> (f:A^2^2->complex)
              (group_mul gk (group_inv gk x)
                (group_mul gk (group_pow gk u n) x)) =
             psi((jm:A^2^2->B^2^2)
                  (group_mul gk (group_inv gk x) (group_mul gk u x)))) /\
      (!x:A^2^2.
         x IN group_carrier gk
         ==> (f2:A^2^2->complex)
              (group_mul gk (group_inv gk x)
                (group_mul gk (group_pow gk u n) x)) =
             p2((jm:A^2^2->B^2^2)
                  (group_mul gk (group_inv gk x) (group_mul gk u x))))`
    (CONJUNCTS_THEN2 (LABEL_TAC "fx") (LABEL_TAC "f2x")) THENL
     [CONJ_TAC THEN X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
      CBDA_USE "conj" [`u:A^2^2`; `x:A^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(fun th ->
        let cs = CONJUNCTS th in
        SUBST1_TAC(el 3 cs) THEN
        MAP_EVERY ASSUME_TAC [el 0 cs; el 2 cs]) THENL
       [USE_THEN "fpw" MATCH_MP_TAC; USE_THEN "f2pw" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    (* v is the integral of w against f along the orbit of u^n *)
    SUBGOAL_THEN
     `v = measure_integral muk
           (\x:A^2^2. (w:A^2^2->real) x %
                      (f:A^2^2->complex)
                       (group_mul gk (group_inv gk x)
                         (group_mul gk (group_pow gk u n) x)))`
    (LABEL_TAC "veq") THENL
     [MP_TAC(ISPECL
       [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
        `nu1:(A^2^2)measure_space`; `group_pow gk (u:A^2^2) n`;
        `f:A^2^2->complex`; `v:complex`;
        `measure_integral muk
          (\x:A^2^2. (w:A^2^2->real) x %
                     (f:A^2^2->complex)
                      (group_mul gk (group_inv gk x)
                        (group_mul gk (group_pow gk u n) x)))`]
       ORBITAL_INTEGRAL_UNIQUE_LOCAL_FIELD) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[is_orbital_integral_on; section_fn_on] THEN
      EXISTS_TAC `w:A^2^2->real` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
      USE_THEN "w4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `~((f:A^2^2->complex)
           (group_mul gk (group_inv gk x)
             (group_mul gk (group_pow gk u n) x)) = vec 0)` THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "p2" THEN
      REWRITE_TAC[CBDOI_NORM_SUM_EQ_0] THEN SIMP_TAC[];
      ALL_TAC];
    (* the inverse of jm on hh and the weight on hh *)
    SUBGOAL_THEN
     `?jmi:B^2^2->A^2^2.
        homeomorphic_maps (tk,subtopology tl hh) (jm:A^2^2->B^2^2,jmi) /\
        (!x. x IN group_carrier gk ==> jmi(jm x) = x)`
    (X_CHOOSE_THEN `jmi:B^2^2->A^2^2`
      (CONJUNCTS_THEN2 (LABEL_TAC "jmh") (LABEL_TAC "jmi"))) THENL
     [USE_THEN "jmemb" MP_TAC THEN
      REWRITE_TAC[embedding_map; HOMEOMORPHIC_MAP_MAPS] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `jmi:B^2^2->A^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC];
    MP_TAC(ISPECL
     [`tk:(A^2^2)topology`; `subtopology tl (hh:B^2^2->bool)`;
      `jm:A^2^2->B^2^2`; `jmi:B^2^2->A^2^2`; `w:A^2^2->real`]
     CBDB_WEIGHT_TRANSPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `wh:B^2^2->real = (w:A^2^2->real) o (jmi:B^2^2->A^2^2)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wh2") (LABEL_TAC "wh3"));
    SUBGOAL_THEN `!x:B^2^2. &0 <= (wh:B^2^2->real) x`
    (LABEL_TAC "wh1") THENL
     [EXPAND_TAC "wh" THEN REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!c:A^2^2. c IN group_carrier gk
                ==> (wh:B^2^2->real)((jm:A^2^2->B^2^2) c) = w c`
    (LABEL_TAC "whjm") THENL
     [EXPAND_TAC "wh" THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC];
    (* wh is a section function on hh for psip at jm u, for nu2 *)
    SUBGOAL_THEN
     `measure_carrier nu1 = group_centralizer gk {u:A^2^2} /\
      measure_carrier nu2 = IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {u})`
    (CONJUNCTS_THEN2 (LABEL_TAC "nu1car") (LABEL_TAC "nu2car")) THENL
     [CONJ_TAC THEN MATCH_MP_TAC CBDOI_HAAR_SUBGROUP_CARRIER THENL
       [MAP_EVERY EXISTS_TAC [`gk:(A^2^2)group`; `tk:(A^2^2)topology`];
        MAP_EVERY EXISTS_TAC [`gl:(B^2^2)group`; `tl:(B^2^2)topology`]] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `!x:B^2^2.
        x IN hh /\
        ~((psip:B^2^2->complex)
           (group_mul gl (group_inv gl x)
             (group_mul gl ((jm:A^2^2->B^2^2) u) x)) = vec 0)
        ==> measure_real_integral nu2
              (\t. (wh:B^2^2->real)(group_mul gl t x)) = &1`
    (LABEL_TAC "wh4") THENL
     [X_GEN_TAC `x:B^2^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      CBDA_USE "hhex" [`x:B^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `x':A^2^2`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`gl:(B^2^2)group`; `jm:A^2^2->B^2^2`; `nu1:(A^2^2)measure_space`;
        `nu2:(B^2^2)measure_space`;
        `\t:B^2^2. (wh:B^2^2->real)(group_mul gl t (jm (x':A^2^2)))`]
       CBDB_COUPLED_INTEGRAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN USE_THEN "jmcar" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
          USE_THEN "jmcar" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
        DISCH_THEN SUBST1_TAC] THEN
      TRANS_TAC EQ_TRANS
       `measure_real_integral nu1
         (\t:A^2^2. (w:A^2^2->real)(group_mul gk t x'))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
         `(!x. x IN measure_carrier m ==> (f:A^2^2->real) x = g x)
          ==> measure_real_integral m f = measure_real_integral m g`) THEN
        X_GEN_TAC `t:A^2^2` THEN ASM_REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(t:A^2^2) IN group_carrier gk` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        CBDA_USE "jmmul" [`t:A^2^2`; `x':A^2^2`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "whjm" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
        USE_THEN "w4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        CBDA_USE "f2x" [`x':A^2^2`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "p2" THEN
        REWRITE_TAC[CBDOI_NORM_SUM_EQ_0; DE_MORGAN_THM] THEN DISJ2_TAC THEN
        CBDA_USE "conj" [`u:A^2^2`; `x':A^2^2`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC];
    SUBGOAL_THEN
     `section_fn_on (subgroup_generated gl hh) (subtopology tl hh)
        ((jm:A^2^2->B^2^2) u) nu2 (psip:B^2^2->complex) wh`
    (LABEL_TAC "secp") THENL
     [REWRITE_TAC[section_fn_on; CONJUNCT2 SUBGROUP_GENERATED] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC];
    (* the descent: a twisted orbital integral of ph at jm u *)
    MP_TAC(ISPECL
     [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `sm:B^2^2->B^2^2`;
      `mul:(B^2^2)measure_space`; `hh:B^2^2->bool`;
      `et:(B^2^2)measure_space`; `group_id gl:B^2^2`; `ph:B^2^2->complex`;
      `al:B^2^2->real`; `yy:B^2^2->bool`;
      `IMAGE (jm:A^2^2->B^2^2) (group_centralizer gk {u})`;
      `nu2:(B^2^2)measure_space`; `(jm:A^2^2->B^2^2) u`; `wh:B^2^2->real`]
     DESCENT_TWISTED_ORBITAL_INTEGRAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_ID; SUBSET_REFL] THEN
      X_GEN_TAC `x:B^2^2` THEN STRIP_TAC THEN
      CBDA_USE "cov1" [`x:B^2^2`; `(jm:A^2^2->B^2^2) u`]
       (ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID]) THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN DISCH_THEN(LABEL_TAC "to2");
    USE_THEN "to2" (fun th ->
      MP_TAC(ISPECL
       [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
        `s:B->B`; `n:num`; `mul:(B^2^2)measure_space`;
        `nu2:(B^2^2)measure_space`; `(jm:A^2^2->B^2^2) u`;
        `ph:B^2^2->complex`; `v':complex`; rand(concl th)]
       TWISTED_ORBITAL_INTEGRAL_UNIQUE_PAIR)) THEN
    ANTS_TAC THENL
     [CBDA_FOLD_TAC THEN ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC];
    (* the value is v *)
    USE_THEN "veq" SUBST1_TAC THEN EXPAND_TAC "et" THEN
    W(fun (asl,w) ->
      MP_TAC(ISPECL
       [`jm:A^2^2->B^2^2`; `hh:B^2^2->bool`; `muk:(A^2^2)measure_space`;
        rand(lhand w)] MEASURE_INTEGRAL_PUSHFORWARD)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)];
    MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> (f:A^2^2->complex) x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
    X_GEN_TAC `x:A^2^2` THEN ASM_REWRITE_TAC[o_THM] THEN DISCH_TAC;
    CBDA_USE "fx" [`x:A^2^2`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN SUBST1_TAC THEN
    CBDA_USE "conj" [`u:A^2^2`; `x:A^2^2`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "psi" THEN REWRITE_TAC[] THEN
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Theorem B: the radius is r0 |n| with r0 from CBDA_RADIUS; the class of    *)
(* the scalar e0 is moved to the class of 1 by the translation by e0         *)
(* (ARE_MATCHING_ON_CENTRAL_SHIFT).                                          *)
(* ------------------------------------------------------------------------- *)

let MATCH_CENTRAL = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num).
     local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3)
     ==> ?r. &0 < r /\
             !z e0 (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
              (ph:B^2^2->complex).
                ring_unit rl e0 /\ algebra_norm (rk,rl) j e0 = z /\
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
                     ~(g IN twisted_norm_tube (rl,fl) s n (j z) r)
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
   [REPEAT GEN_TAC THEN INTRO_TAC "lcp deg";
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
    (* the radius *)
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`] CBDA_RADIUS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "deg" MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r0:real`
     (CONJUNCTS_THEN2 (LABEL_TAC "rpos")
       (CONJUNCTS_THEN2 (LABEL_TAC "rlt") (LABEL_TAC "rval"))));
    SUBGOAL_THEN `&0 < r0 * (fl:B->real)(ring_of_num rl n)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r0:real`]
        CBDROOT_LAMBDA) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC];
    EXISTS_TAC `r0 * (fl:B->real)(ring_of_num rl n)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC];
    MAP_EVERY X_GEN_TAC
     [`z:A`; `e0:B`; `mul:(B^2^2)measure_space`;
      `muk:(A^2^2)measure_space`; `ph:B^2^2->complex`] THEN
    INTRO_TAC "e0 nz hmul hmuk tph supp";
    (* the scalars *)
    SUBGOAL_THEN `ring_unit rk (z:A)` (LABEL_TAC "zu") THENL
     [USE_THEN "nz" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC ALGEBRA_NORM_UNIT_IMP THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `ring_matrix_scalar rl (e0:B):B^2^2 IN group_carrier gl /\
      ring_matrix_scalar rk (z:A):A^2^2 IN group_carrier gk`
    (CONJUNCTS_THEN2 (LABEL_TAC "sl") (LABEL_TAC "sk")) THENL
     [EXPAND_TAC "gl" THEN EXPAND_TAC "gk" THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN
     `(!x y:B^2^2. ring_matrix_mul rl x y = group_mul gl x y) /\
      (!x y:A^2^2. ring_matrix_mul rk x y = group_mul gk x y)`
    (CONJUNCTS_THEN2 (LABEL_TAC "rmml") (LABEL_TAC "rmmk")) THENL
     [EXPAND_TAC "gl" THEN EXPAND_TAC "gk" THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC];
    (* theorem B for the class of 1 and the translate of ph *)
    MP_TAC(ISPECL
     (cbda_setting @
      [`r0:real`; `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
       `\g:B^2^2. (ph:B^2^2->complex)
                   (group_mul gl (ring_matrix_scalar rl e0) g)`])
     CBDB_MATCH_CENTRAL_ONE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CBDB_TEST_FN_TRANSLATE THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `g:B^2^2` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ng")) THEN
        USE_THEN "supp" MATCH_MP_TAC THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
        DISCH_TAC THEN USE_THEN "ng" MP_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         (cbda_setting @
          [`e0:B`; `r0 * (fl:B->real)(ring_of_num rl n)`; `g:B^2^2`])
         CBDB_TUBE_SHIFT) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f1:A^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "f1t") (LABEL_TAC "f1m")));
    EXISTS_TAC
     `\g:A^2^2. (f1:A^2^2->complex)
                 (group_mul gk (group_inv gk (ring_matrix_scalar rk z)) g)`
    THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CBDB_TEST_FN_TRANSLATE THEN ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC];
    (* the shift *)
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `mul:(B^2^2)measure_space`;
      `muk:(A^2^2)measure_space`; `ph:B^2^2->complex`;
      `\g:A^2^2. (f1:A^2^2->complex)
                  (group_mul gk (group_inv gk (ring_matrix_scalar rk z)) g)`;
      `e0:B`; `z:A`] ARE_MATCHING_ON_CENTRAL_SHIFT) THEN
    CBDA_FOLD_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `mul:(B^2^2)measure_space`;
      `muk:(A^2^2)measure_space`;
      `\g:B^2^2. (ph:B^2^2->complex)
                  (group_mul gl (ring_matrix_scalar rl e0) g)`;
      `f1:A^2^2->complex`;
      `\g:A^2^2. (f1:A^2^2->complex)
                  (group_mul gk (group_inv gk (ring_matrix_scalar rk z))
                    (group_mul gk (ring_matrix_scalar rk z) g))`]
     CBDB_MATCHING_EQ_ON_CARRIER) THEN
    CBDA_FOLD_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN AP_TERM_TAC THEN GROUP_TAC]);;

the_interface := cbd_bad_matchcentral_saved_interface;;
type_invention_error := cbd_bad_matchcentral_saved_tie;;
