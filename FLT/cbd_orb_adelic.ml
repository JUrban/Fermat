(* ========================================================================= *)
(* cbd_orb_adelic.ml: Langlands-Tunnell, adelic matching of orbital          *)
(* integrals for a cyclic extension l of prime degree of a number field k.   *)
(*                                                                           *)
(* Statements proved here:                                                   *)
(*   ORB_ADELIC_COUPLED_EXISTS   the Haar measure of the twisted centralizer *)
(*                               coupled to one of the centralizer           *)
(*   ORB_ADELIC_EXISTS           the two orbital integrals of a norm pair    *)
(*                               exist                                       *)
(*   ORB_ADELIC_VANISH           the orbital integral at a non-norm vanishes *)
(*   ORB_ADELIC_MATCHING         the twisted orbital integral is r times     *)
(*                               the orbital integral at the norm            *)
(*                                                                           *)
(* The file uses the product formulas of the Haar measures                   *)
(* (FLT/cbd_orb_measure.ml), the good primes (FLT/cbd_orb_good.ml), the      *)
(* twisted centralizers (FLT/cbd_orb_normclass.ml), the local norm classes   *)
(* (FLT/cbd_orb_localglobal.ml), the matching of the unit elements at a      *)
(* prime with one prime above (FLT/cbd_inert_matching.ml), the compactness   *)
(* statement ORB_TWISTED_COMPACT (FLT/cbd_orb_twisted_compact.ml) and        *)
(* LS_SPLIT_UNIT (FLT/cbd_split_corollaries.ml).                             *)
(*                                                                           *)
(* Contents. I: general lemmas. II: GL2 of the adeles by                     *)
(* components (compact boxes, gluing). III: section functions and integrals  *)
(* of products. IV-V: the elements, norms, components and their twists.      *)
(* VI: transport of Haar measures, ORB_ADELIC_COUPLED_EXISTS. VII: ORB_      *)
(* ADELIC_EXISTS. VIII: the abstract theorem ORBA_PRODUCT_ORBITAL (an        *)
(* orbital integral of a factorized function is a product of local ones or   *)
(* vanishes with a local factor). IX: the lower side. X: ORB_ADELIC_VANISH.  *)
(* XI: the upper side (semilocal components over l). XII: ORB_ADELIC_        *)
(* MATCHING.                                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 176 of 179 theorems of this file are kept.    *)

let cbd_orb_adelic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/spectralcusp.ml";;
type_invention_error := false;;
needs "FLT/cuttrace.ml";;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishing.ml";;
type_invention_error := false;;
needs "FLT/casimirshift.ml";;
type_invention_error := false;;
needs "FLT/archoccurs.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspops.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspfd.ml";;
type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archabel.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := false;;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/gl2conjcells.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "Library/mat2_algebra.ml";;
(* ADELE_GL2_HAAR_INTEGRAL_LOCAL_PRODUCT,                                    *)
(* ADELE_GL2_HAAR_INTEGRAL_SEMILOCAL_PRODUCT,                                *)
(* ADELE_GL2_CENTRALIZER_HAAR_LOCAL_PRODUCT and the lemmas                   *)
(* ORBM_MEASURE_INTEGRABLE_CX, ORBM_ADELE_FIBRE_MAP.                         *)
type_invention_error := false;;
needs "FLT/cbd_orb_measure.ml";;
(* ORB_GOOD_LOCAL, ORB_GOOD_TWISTED_LOCAL, ORB_RATIONAL_GOOD_PRIMES.         *)
type_invention_error := false;;
needs "FLT/cbd_orb_good.ml";;
(* ORB_TWISTED_CENTRALIZER_ADELE, ORB_TWISTED_CENTRALIZER_ARCH,              *)
(* ORB_TWISTED_CENTRALIZER_FIBRE and four general lemmas.                    *)
type_invention_error := false;;
needs "FLT/cbd_orb_normclass.ml";;
(* ORB_NORM_CLASS_IMAGE_LOCAL.                                               *)
type_invention_error := false;;
needs "FLT/cbd_orb_localglobal.ml";;
(* INERT_UNIT_MATCHING.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_inert_matching.ml";;
(* LS_SPLIT_UNIT.                                                            *)
type_invention_error := false;;
needs "FLT/cbd_split_corollaries.ml";;
(* ORB_TWISTED_COMPACT.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_orb_twisted_compact.ml";;
type_invention_error := true;;

let cbd_orb_adelic_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Part I. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The two forms of the twisted centralizer: t d s(t)^-1 = d (the form of    *)
(* are_matching_on and of sigma_centralizer) and x^-1 d s(x) = d (the form   *)
(* of IS_TWISTED_ORBITAL_INTEGRAL_ON_UNIQUE).                                *)
(* ------------------------------------------------------------------------- *)

let TWISTED_CENTRALIZER_INV_FORM = prove
 (`!(G:A group) (s:A->A) (d:A).
     group_homomorphism(G,G) s /\ d IN group_carrier G
     ==> {t | t IN group_carrier G /\
              group_mul G (group_mul G t d) (group_inv G (s t)) = d} =
         {x | x IN group_carrier G /\
              group_mul G (group_mul G (group_inv G x) d) (s x) = d}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (s:A->A) x IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,G) (s:A->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* A Haar measure of an abelian subgroup is right invariant, and real        *)
(* integrals against it are invariant under right translation.               *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_ABELIAN_SUBGROUP_RIGHT_INVARIANT =
  let pf_cong = prove
   (`!(f:A->A) f2 u (m:A measure_space).
       (!x. x IN measure_carrier m ==> f x = f2 x)
       ==> pushforward_measure f u m = pushforward_measure f2 u m`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[pushforward_measure] THEN
    SUBGOAL_THEN `!t. {x | x IN measure_carrier m /\ (f:A->A) x IN t} =
                      {x | x IN measure_carrier m /\ f2 x IN t}`
     (fun th -> REWRITE_TAC[th]) THEN
    GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]) in
  prove
   (`!(G:A group) (top:A topology) (nu:A measure_space) (H:A->bool).
       H subgroup_of G /\
       (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
       haar_measure (subgroup_generated G H) (subtopology top H) nu
       ==> right_invariant_measure (subgroup_generated G H) nu`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure;
                right_invariant_measure] THEN
    DISCH_THEN(fun th -> MP_TAC th THEN ASSUME_TAC
      (MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP (CONJUNCT1 th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `pushforward_measure (group_mul (subgroup_generated G H) a) H
        (nu:A measure_space)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC pf_cong THEN ASM_REWRITE_TAC[SUBGROUP_GENERATED] THEN
      ASM_MESON_TAC[];
      ASM_MESON_TAC[]]);;

let HAAR_MEASURE_ABELIAN_SUBGROUP_REAL_INTEGRAL_RIGHT_TRANSLATE = prove
 (`!(G:A group) (top:A topology) (H:A->bool) (nu:A measure_space)
    (fn:A->real) (a:A).
     H subgroup_of G /\
     (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated G H) (subtopology top H) nu /\
     a IN H
     ==> measure_real_integral nu (\t. fn(group_mul G t a)) =
         measure_real_integral nu fn`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `left_invariant_measure (subgroup_generated G (H:A->bool))
      (nu:A measure_space)`
  ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (nu:A measure_space) = H` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`; `nu:A measure_space`;
                 `a:A`; `fn:A->real`] LEFT_INVARIANT_MEASURE_REAL_INTEGRAL)
                     THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
   `!m (f:A->real) fn. (!x. x IN measure_carrier m ==> f x = fn x)
                      ==> measure_real_integral m f =
                          measure_real_integral m fn`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN
  UNDISCH_TAC
   `!x y. x IN H /\ y IN H ==> group_mul G x y:A = group_mul G y x` THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Twisted section functions: existence from a compact set of                *)
(* representatives (the twisted twin of SECTION_FN_ON_EXISTS_LOCALLY_COMPACT *)
(* of FLT/twistedorbital.ml), the zero function when the test function       *)
(* vanishes on the twisted orbit, and the converse of the first: the support *)
(* of a twisted section function is a compact set of representatives.        *)
(* ------------------------------------------------------------------------- *)

let TWISTED_SECTION_FN_ON_EXISTS_LOCALLY_COMPACT = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (nu:A measure_space)
    (psi:A->real^N) (H:A->bool) (D:A->bool).
     topological_group G top /\ hausdorff_space top /\
     locally_compact_space top /\ second_countable top /\
     H subgroup_of G /\ closed_in top H /\
     (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated G H) (subtopology top H) nu /\
     compact_in top D /\
     (!x. x IN group_carrier G /\
          ~(psi(group_mul G (group_inv G x) (group_mul G d (s x))) = vec 0)
          ==> ?t y. t IN H /\ y IN D /\ x = group_mul G t y)
     ==> ?w. twisted_section_fn_on G top s d nu psi w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:A->bool`;
                 `nu:A measure_space`; `D:A->bool`;
                 `group_setmul G H (D:A->bool)`]
   EXISTS_HAS_COMPACT_SUPPORT_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE_OF_SUBSET_MUL)
  THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN
    MATCH_MP_TAC HAAR_MEASURE_ABELIAN_SUBGROUP_RIGHT_INVARIANT THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC)
       ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[twisted_section_fn_on] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `top closure_of {x | ~((w:A->real) x = &0)} SUBSET k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
      ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `top closure_of {x | ~((w:A->real) x = &0)} =
                  k INTER top closure_of {x | ~(w x = &0)}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_setmul G H D` (fun th -> ASM_SMT_TAC[th])
    THEN REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

let TWISTED_SECTION_FN_ON_VANISHING_ORBIT = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (nu:A measure_space)
    (psi:A->real^N).
     (!x. x IN group_carrier G
          ==> psi(group_mul G (group_inv G x) (group_mul G d (s x))) = vec 0)
     ==> twisted_section_fn_on G top s d nu psi (\x. &0)`,
  REWRITE_TAC[twisted_section_fn_on; REAL_LE_REFL; BOREL_MEASURABLE_MAP_CONST;
              TOPSPACE_EUCLIDEANREAL; IN_UNIV; EMPTY_GSPEC;
              CLOSURE_OF_EMPTY; COMPACT_IN_EMPTY] THEN
  MESON_TAC[]);;

let TWISTED_SECTION_FN_ON_IMP_SETMUL_SUPPORT = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (nu:A measure_space)
    (psi:A->real^N) (w:A->real) (H:A->bool) (x:A).
     H subgroup_of G /\ measure_carrier nu = H /\
     topspace top = group_carrier G /\
     twisted_section_fn_on G top s d nu psi w /\
     x IN group_carrier G /\
     ~(psi(group_mul G (group_inv G x) (group_mul G d (s x))) = vec 0)
     ==> ?t y. t IN H /\ y IN top closure_of {z | ~(w z = &0)} /\
               x = group_mul G t y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[twisted_section_fn_on] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `!t:A. t IN H ==> (w:A->real)(group_mul G t x) = &0` THENL
   [MP_TAC(ISPECL [`nu:A measure_space`;
                   `\t:A. (w:A->real)(group_mul G t x)`]
      MEASURE_REAL_INTEGRAL_ZERO_ON) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`group_inv G t:A`; `group_mul G t x:A`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
    ASM_SIMP_TAC[IN_INTER; IN_ELIM_THM; GROUP_MUL];
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of a twisted orbital integral is Borel measurable and       *)
(* integrable (the hypotheses are those of IS_TWISTED_ORBITAL_INTEGRAL_ON_   *)
(* UNIQUE, and the proof is the first half of its proof, with                *)
(* INTEGRABLE_MUL_OF_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE).                    *)
(* ------------------------------------------------------------------------- *)

let TWISTED_SECTION_FN_ON_INTEGRABLE = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (mg:A measure_space)
    (nu:A measure_space) (psi:A->real^2) (w:A->real).
    topological_group G top /\ hausdorff_space top /\
    locally_compact_space top /\ second_countable top /\
    group_homomorphism(G,G) s /\ continuous_map (top,top) s /\
    d IN group_carrier G /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G /\
           group_mul G (group_mul G (group_inv G x) d) (s x) = d /\
           group_mul G (group_mul G (group_inv G y) d) (s y) = d
           ==> group_mul G x y = group_mul G y x) /\
    haar_measure G top mg /\
    haar_measure
     (subgroup_generated G
       {x | x IN group_carrier G /\
            group_mul G (group_mul G (group_inv G x) d) (s x) = d})
     (subtopology top
       {x | x IN group_carrier G /\
            group_mul G (group_mul G (group_inv G x) d) (s x) = d})
     nu /\
    borel_measurable_map (top,euclidean) psi /\
    (?bd. !x. x IN group_carrier G ==> norm(psi x) <= bd) /\
    twisted_section_fn_on G top s d nu psi w
    ==> borel_measurable_map (top,euclidean)
          (\x. w x %
               psi(group_mul G (group_inv G x) (group_mul G d (s x)))) /\
        measure_integrable mg
          (\x. w x %
               psi(group_mul G (group_inv G x) (group_mul G d (s x))))`,
  let u1_sub = prove
   (`!(G:A group) (s:A->A) (d:A).
       group_homomorphism(G,G) s /\ d IN group_carrier G
       ==> {x | x IN group_carrier G /\
                group_mul G (group_mul G (group_inv G x) d) (s x) = d}
           subgroup_of G`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism])
    THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[GROUP_ID];
      ASM_REWRITE_TAC[] THEN GROUP_TAC;
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      UNDISCH_TAC
       `group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x) = d` THEN
      GROUP_TAC;
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(s:A->A) x IN group_carrier G /\ s y IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      TRANS_TAC EQ_TRANS
       `group_mul G (group_mul G (group_inv G y)
          (group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x))) (s y)`
      THEN CONJ_TAC THENL [GROUP_TAC; ASM_REWRITE_TAC[]]]) in
  let u1_supp = prove
   (`!(G:A group) (top:A topology) (w:A->real).
       topspace top = group_carrier G /\
       compact_in top (top closure_of {x | ~(w x = &0)})
       ==> ?k. compact_in top k /\
               !x. x IN group_carrier G /\ ~(x IN k) ==> w x = &0`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `top closure_of {x:A | ~((w:A->real) x = &0)}` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
    MP_TAC(ISPECL [`top:A topology`; `{x:A | ~((w:A->real) x = &0)}`]
      CLOSURE_OF_SUBSET_INTER) THEN
    ASM_REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[]) in
  let u1_sgen = CONJUNCT2 SUBGROUP_GENERATED in
  let u1_ctac =
    REPEAT(FIRST [CONJ_TAC; MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL;
                  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV]) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; ETA_AX] in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `tz = {x | x IN group_carrier G /\
              group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x) = d}`
  THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (s:A->A) x IN group_carrier G) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> s(group_mul G x y) = group_mul G (s x) (s y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,G) (s:A->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(tz:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "tz" THEN MATCH_MP_TAC u1_sub THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `!x:A. x IN tz <=>
     x IN group_carrier G /\
     group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x) = d`
  (LABEL_TAC "intz") THENL
   [EXPAND_TAC "tz" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `closed_in top (tz:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `continuous_map (top,top)
        (\x. group_mul G (group_mul G (group_inv G x) d) ((s:A->A) x))`
    MP_TAC THENL [u1_ctac; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `{d:A}` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] CLOSED_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
    ASM_SIMP_TAC[IN_SING] THEN
    MATCH_MP_TAC(TAUT `p ==> (p ==> q) ==> q`) THEN
    ASM_SMT_TAC[T1_SPACE_CLOSED_IN_SING; HAUSDORFF_IMP_T1_SPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN `pushforward_measure (group_inv G) (tz:A->bool) nu = nu`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (tz:A->bool)`;
                   `subtopology top (tz:A->bool)`; `nu:A measure_space`]
      HAAR_MEASURE_PUSHFORWARD_INV) THEN
    ASM_SIMP_TAC[u1_sgen; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SECOND_COUNTABLE_SUBTOPOLOGY] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_RIGHT_INVARIANT_CENTRAL_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`subtopology top (tz:A->bool)`; `tz:A->bool`;
                          `{group_id G:A}`] THEN
    ASM_SIMP_TAC[u1_sgen; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SECOND_COUNTABLE_SUBTOPOLOGY; SUBSET_REFL; COMPACT_IN_SING;
                 TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_SING; GROUP_ID] THEN
    REPEAT CONJ_TAC THEN REMOVE_THEN "intz" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `borel_measurable_map (top,euclidean)
     (\x. (psi:A->real^2)
            (group_mul G (group_inv G x) (group_mul G d ((s:A->A) x))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\x. (psi:A->real^2)
            (group_mul G (group_inv G x) (group_mul G d ((s:A->A) x)))) =
      psi o (\x. group_mul G (group_inv G x) (group_mul G d (s x)))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN u1_ctac;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?bd. !x. x IN group_carrier G
            ==> norm((psi:A->real^2)
                  (group_mul G (group_inv G x)
                    (group_mul G d ((s:A->A) x)))) <= bd`
  ASSUME_TAC THENL
   [EXISTS_TAC `bd:real` THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN tz /\ x IN group_carrier G
          ==> (psi:A->real^2)
                (group_mul G (group_inv G (group_mul G t x))
                  (group_mul G d ((s:A->A) (group_mul G t x)))) =
              psi(group_mul G (group_inv G x) (group_mul G d (s x)))`
  ASSUME_TAC THENL
   [REMOVE_THEN "intz" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(s:A->A) t IN group_carrier G /\ s x IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `group_mul G (group_mul G (group_inv G t) d) ((s:A->A) t) = d` THEN
    GROUP_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `twisted_section_fn_on G top (s:A->A) d nu (psi:A->real^2) w` THEN
  REWRITE_TAC[twisted_section_fn_on] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?k. compact_in top k /\
        !x. x IN group_carrier G /\ ~(x IN k) ==> (w:A->real) x = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC u1_supp THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BOREL_MEASURABLE_MAP_VECTOR_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_CMUL] THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  MATCH_MP_TAC INTEGRABLE_MUL_OF_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE THEN
  MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`; `tz:A->bool`;
                        `nu:A measure_space`] THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* Borel measurable real functions: indicators, finite products, right       *)
(* translates.                                                               *)
(* ------------------------------------------------------------------------- *)

let BOREL_MEASURABLE_MAP_REAL_COND_CONST = prove
 (`!(top:A topology) (s:A->bool) (a:real) (b:real).
     borel_in top s
     ==> borel_measurable_map (top,euclideanreal)
           (\x. if x IN s then a else b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `s:A->bool`; `lift a`; `lift b`]
    BOREL_MEASURABLE_MAP_COND_CONST) THEN
  ASM_REWRITE_TAC[BOREL_MEASURABLE_MAP_EUCLIDEAN_COMPONENTWISE;
                  DIMINDEX_1; FORALL_1] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THEN REWRITE_TAC[GSYM drop; LIFT_DROP]);;

let BOREL_MEASURABLE_MAP_REAL_PRODUCT = prove
 (`!(top:A topology) (f:K->A->real) (s:K->bool).
     FINITE s /\
     (!i. i IN s ==> borel_measurable_map (top,euclideanreal) (f i))
     ==> borel_measurable_map (top,euclideanreal)
           (\x. product s (\i. f i x))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[PRODUCT_CLAUSES; FORALL_IN_INSERT] THEN
  REWRITE_TAC[BOREL_MEASURABLE_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_MUL THEN
  ASM_SIMP_TAC[ETA_AX]);;

let BOREL_MEASURABLE_MAP_RIGHT_TRANSLATE_CX = prove
 (`!(G:A group) (top:A topology) (w:A->real) (a:A).
     topological_group G top /\
     borel_measurable_map (top,euclideanreal) w /\
     a IN group_carrier G
     ==> borel_measurable_map (top,euclidean)
           (\t. Cx(w(group_mul G t a)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BOREL_MEASURABLE_MAP_EUCLIDEAN_COMPONENTWISE; DIMINDEX_2;
              FORALL_2; GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX;
              BOREL_MEASURABLE_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
  SUBGOAL_THEN
   `(\t:A. (w:A->real)(group_mul G t a)) = w o (\t. group_mul G t a)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN EXISTS_TAC `top:A
      topology` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
  ASM_MESON_TAC[topological_group]);;

(* ========================================================================= *)
(* Part II. GL2 of the adeles of a number field by its components (the       *)
(* matrix of the infinite parts, ring_matrix_map FST, and the matrices       *)
(* local_at k p at the primes).                                              *)
(* ========================================================================= *)

(* A tool: the clauses of a group homomorphism.                              *)

let ORBA_HOM = prove
 (`!(G:A group) (G':B group) (f:A->B).
     group_homomorphism (G,G') f
     ==> (!x. x IN group_carrier G ==> f x IN group_carrier G') /\
         f(group_id G) = group_id G' /\
         (!x. x IN group_carrier G
              ==> f(group_inv G x) = group_inv G' (f x)) /\
         (!x y. x IN group_carrier G /\ y IN group_carrier G
                ==> f(group_mul G x y) = group_mul G' (f x) (f y))`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The component at a prime.                                                 *)
(* ------------------------------------------------------------------------- *)

let ORBA_LOCAL_AT = prove
 (`!(k:A ring) p x. local_at k p x = ring_matrix_map (\a. SND a p) x`,
  REWRITE_TAC[local_at; ring_matrix_map]);;

let ORBA_LOCAL_AT_EVAL = prove
 (`!(k:A ring) p x.
     local_at k p x = ring_matrix_map (\y. y p) (ring_matrix_map SND x)`,
  REWRITE_TAC[local_at; ring_matrix_map] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

let ORBA_LOCAL_AT_COMPONENT = prove
 (`!(k:A ring) p x i j.
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
     ==> (local_at k p x)$i$j = SND(x$i$j) p`,
  SIMP_TAC[local_at; LAMBDA_BETA; DIMINDEX_2]);;

let ORBA_LOCAL_AT_HOMOMORPHISM = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})
     ==> group_homomorphism ((general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group), (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)) (local_at k
         p) /\
         continuous_map ((general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology),
             (general_linear_topology (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) (adic_completion_field_topology
             (ring_of_integers (k:A ring)) p):(((num->A->bool) #
             (num->A->bool)->bool)^2^2)topology)) (local_at k p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `local_at (k:A ring) p = ring_matrix_map (\a. SND a p)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ORBA_LOCAL_AT]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GL2_ADELE_LOCAL;
               CONTINUOUS_MAP_GL2_ADELE_LOCAL]);;

(* ------------------------------------------------------------------------- *)
(* The topological groups.                                                   *)
(* ------------------------------------------------------------------------- *)

let ORBA_ADELE_GL_TOPOLOGY = prove
 (`!(k:A ring).
     number_field k
     ==> topological_group (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) (general_linear_topology (adele_ring
         (k:A ring)) (adele_topology (k:A ring)):((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology) /\
         hausdorff_space (general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
             /\
         locally_compact_space (general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
             /\
         second_countable (general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
             /\
         topspace (general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
             = group_carrier (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
  MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
  ASM_REWRITE_TAC[topological_ring]);;

let ORBA_ARCH_GL_TOPOLOGY = prove
 (`!(k:A ring).
     topological_group (general_linear_group(infinite_adele_ring (k:A
         ring)):(((A->complex)->complex)^2^2)group) (general_linear_topology
         (infinite_adele_ring (k:A ring)) (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology) /\
     hausdorff_space (general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology) /\
     topspace (general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology) = group_carrier
         (general_linear_group(infinite_adele_ring (k:A
         ring)):(((A->complex)->complex)^2^2)group)`,
  GEN_TAC THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
  REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY]]);;

let ORBA_LOCAL_GL_TOPOLOGY = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})
     ==> topological_ring (fraction_ring(adic_completion_ring (ring_of_integers
         (k:A ring)) p))
           (adic_completion_field_topology (ring_of_integers k) p) /\
         hausdorff_space
           (adic_completion_field_topology (ring_of_integers k) p) /\
         topological_group (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
             (general_linear_topology (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) (adic_completion_field_topology
             (ring_of_integers (k:A ring)) p):(((num->A->bool) #
             (num->A->bool)->bool)^2^2)topology) /\
         hausdorff_space (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
             p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology) /\
         locally_compact_space (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
             p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology) /\
         second_countable (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
             p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology) /\
         topspace (general_linear_topology (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) (adic_completion_field_topology
             (ring_of_integers (k:A ring)) p):(((num->A->bool) #
             (num->A->bool)->bool)^2^2)topology) = group_carrier
             (general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
             (num->A->bool)->bool)^2^2)group)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FINITE_QUOTIENT;
               PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS;
                 RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* The integral points at a prime.                                           *)
(* ------------------------------------------------------------------------- *)

let ORBA_LOCAL_INTEGRAL_SET = prove
 (`!(k:A ring) p (m:((num->A->bool) # (num->A->bool)->bool)^2^2).
     m IN local_integral_set k p <=>
     m IN group_carrier (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) /\
     !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
           ==> m$i$j IN (IMAGE (ring_fractionate (adic_completion_ring
               (ring_of_integers (k:A ring)) p) {a | ring_regular
               (adic_completion_ring (ring_of_integers (k:A ring)) p) a})
               (ring_carrier(adic_completion_ring (ring_of_integers (k:A ring))
               p))) /\
               (ring_matrix_inv (fraction_ring(adic_completion_ring
                   (ring_of_integers (k:A ring)) p)) m)$i$j IN (IMAGE
                   (ring_fractionate (adic_completion_ring (ring_of_integers
                   (k:A ring)) p) {a | ring_regular (adic_completion_ring
                   (ring_of_integers (k:A ring)) p) a})
                   (ring_carrier(adic_completion_ring (ring_of_integers (k:A
                   ring)) p)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[local_integral_set; integral_units_set; integral_matrix_set;
              IN_ELIM_THM] THEN
  SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
           SUBRING_ADIC_COMPLETION_INTEGERS] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN MESON_TAC[]);;

let ORBA_LOCAL_INTEGRAL_SET_SUBGROUP = prove
 (`!(k:A ring) p. local_integral_set k p subgroup_of (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_integral_set] THEN
  MATCH_MP_TAC INTEGRAL_UNITS_SET_SUBGROUP THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  SMT_TAC[SUBRING_GENERATED; RING_0; RING_1; RING_ADD; RING_MUL]);;

let ORBA_LOCAL_AT_INTEGRAL = prove
 (`!(k:A ring) p (x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2).
     number_field k /\ prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)}) /\ x IN group_carrier
         (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group)
     ==> (local_at k p x IN local_integral_set k p <=>
          !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                ==> SND(x$i$j) p IN (IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers (k:A ring)) p) {a |
                    ring_regular (adic_completion_ring (ring_of_integers (k:A
                    ring)) p) a}) (ring_carrier(adic_completion_ring
                    (ring_of_integers (k:A ring)) p))) /\
                    SND((ring_matrix_inv (adele_ring k) x)$i$j) p IN
                    (IMAGE (ring_fractionate (adic_completion_ring
                        (ring_of_integers (k:A ring)) p) {a | ring_regular
                        (adic_completion_ring (ring_of_integers (k:A ring)) p)
                        a}) (ring_carrier(adic_completion_ring
                        (ring_of_integers (k:A ring)) p))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ORBA_LOCAL_INTEGRAL_SET] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_AT_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM o CONJUNCT1) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_inv (fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) p)) (local_at k p (x:(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)) =
    local_at k p (ring_matrix_inv (adele_ring k) x)`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `!x. x IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group)
          ==> local_at k p (group_inv (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) x) =
              group_inv (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) (local_at k p x)` THEN
    DISCH_THEN(MP_TAC o SPEC `x:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN MESON_TAC[];
    SIMP_TAC[ORBA_LOCAL_AT_COMPONENT]]);;

(* An adelic matrix is integral at almost all primes.                        *)

let ORBA_LOCAL_AT_INTEGRAL_COFINITE = prove
 (`!(k:A ring) (x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2).
     number_field k /\ x IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group)
     ==> FINITE {p | prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)}) /\
                     ~(local_at k p x IN local_integral_set k p)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_inv (adele_ring k) (x:(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
       group_carrier (general_linear_group(adele_ring (k:A
       ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2)group)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
   THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{p | prime_ideal (ring_of_integers k) p /\
         ~(p = {ring_0 (ring_of_integers k)}) /\
         ~(!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (ring_matrix_map (\y. y p)
                        (ring_matrix_map SND (x:(((A->complex)->complex) #
                            ((A->bool)->(num->A->bool) #
                            (num->A->bool)->bool))^2^2)))$i$j IN
                     (IMAGE (ring_fractionate (adic_completion_ring
                         (ring_of_integers (k:A ring)) p) {a | ring_regular
                         (adic_completion_ring (ring_of_integers (k:A ring)) p)
                         a}) (ring_carrier(adic_completion_ring
                         (ring_of_integers (k:A ring)) p))))} UNION
    {p | prime_ideal (ring_of_integers k) p /\
         ~(p = {ring_0 (ring_of_integers k)}) /\
         ~(!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (ring_matrix_map (\y. y p)
                        (ring_matrix_map SND
                          (ring_matrix_inv (adele_ring k)
                             (x:(((A->complex)->complex) #
                                 ((A->bool)->(num->A->bool) #
                                 (num->A->bool)->bool))^2^2))))$i$j IN
                     (IMAGE (ring_fractionate (adic_completion_ring
                         (ring_of_integers (k:A ring)) p) {a | ring_regular
                         (adic_completion_ring (ring_of_integers (k:A ring)) p)
                         a}) (ring_carrier(adic_completion_ring
                         (ring_of_integers (k:A ring)) p))))}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
    MATCH_MP_TAC FINITE_ADELE_RING_MATRIX_NONINTEGRAL_PLACES THEN
    MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC ADELICGL2_SND_GL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(local_at k p (x:(((A->complex)->complex) #
      ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
      local_integral_set k p)` THEN
  ASM_SIMP_TAC[ORBA_LOCAL_AT_INTEGRAL] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Adelic matrices with prescribed components, and equality by components.   *)
(* ------------------------------------------------------------------------- *)

let ORBA_ADELE_GLUE = prove
 (`!(k:A ring) (ya:((A->complex)->complex)^2^2) (yf:((A->bool)->(num->A->bool)
     # (num->A->bool)->bool)^2^2).
     ya IN group_carrier (general_linear_group(infinite_adele_ring (k:A
         ring)):(((A->complex)->complex)^2^2)group) /\
     yf IN group_carrier(general_linear_group
            (finite_adele_ring(ring_of_integers k)))
     ==> ?b. b IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
             ring_matrix_map FST b = ya /\ ring_matrix_map SND b = yf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  EXISTS_TAC
   `(lambda i j.
       (ya:((A->complex)->complex)^2^2)$i$j,(yf:((A->bool)->(num->A->bool) #
       (num->A->bool)->bool)^2^2)$i$j):(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2` THEN
  REWRITE_TAC[RING_MATRIX_MAP_FST_SND_LAMBDA] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [UNDISCH_TAC `ring_matrix (infinite_adele_ring k)
       (ya:((A->complex)->complex)^2^2)` THEN
    UNDISCH_TAC
     `ring_matrix (finite_adele_ring(ring_of_integers k))
        (yf:((A->bool)->(num->A->bool) # (num->A->bool)->bool)^2^2)` THEN
    REWRITE_TAC[ring_matrix; adele_ring; PROD_RING] THEN
    SIMP_TAC[LAMBDA_BETA; IN_CROSS];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC ADELICGL2_RING_UNIT_DET_RINV THEN
  EXISTS_TAC
   `(lambda i j.
       (ring_matrix_inv (infinite_adele_ring k)
           (ya:((A->complex)->complex)^2^2))$i$j,
       (ring_matrix_inv (finite_adele_ring(ring_of_integers k))
          (yf:((A->bool)->(num->A->bool) #
              (num->A->bool)->bool)^2^2))$i$j):(((A->complex)->complex) #
              ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`infinite_adele_ring (k:A
       ring)`; `ya:((A->complex)->complex)^2^2`]
      RING_MATRIX_INV) THEN
    MP_TAC(ISPECL [`finite_adele_ring(ring_of_integers (k:A ring))`;
                   `yf:((A->bool)->(num->A->bool) #
                       (num->A->bool)->bool)^2^2`] RING_MATRIX_INV) THEN
    REWRITE_TAC[ring_matrix; adele_ring; PROD_RING] THEN
    SIMP_TAC[LAMBDA_BETA; IN_CROSS];
    DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_FST_SND_EQ; ADELICGL2_FST_SND_MATRIX;
                 RING_MATRIX_MAP_FST_SND_LAMBDA; RING_MATRIX_MUL_RINV]]);;

let ORBA_FINITE_GLUE = prove
 (`!(r:A ring) (t:(A->bool)->((num->A->bool) # (num->A->bool)->bool)^2^2)
     (f:(A->bool)->bool).
     FINITE f
     ==> (!p. p IN f
              ==> prime_ideal r p /\ ~(p = {ring_0 r}) /\
                  t p IN group_carrier(general_linear_group
                          (fraction_ring(adic_completion_ring r p))))
         ==> ?y:((A->bool)->(num->A->bool) # (num->A->bool)->bool)^2^2.
               y IN group_carrier(general_linear_group(finite_adele_ring r)) /\
               !q. prime_ideal r q /\ ~(q = {ring_0 r})
                   ==> ring_matrix_map (\x. x q) y =
                       if q IN f then t q
                       else ring_matrix_1
                             (fraction_ring(adic_completion_ring r q))`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    EXISTS_TAC `ring_matrix_1 (finite_adele_ring (r:A
        ring)):((A->bool)->(num->A->bool) # (num->A->bool)->bool)^2^2` THEN
    SIMP_TAC[ADELICGL2_EVAL_MATRIX] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)); GROUP_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `f:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((A->bool)->(num->A->bool) #
      (num->A->bool)->bool)^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `local_gl_embedding r p ((t:(A->bool)->((num->A->bool) #
       (num->A->bool)->bool)^2^2) p) IN
    group_carrier(general_linear_group(finite_adele_ring r))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `p:A->bool`]
      (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (general_linear_group(finite_adele_ring r))
      (local_gl_embedding r p ((t:(A->bool)->((num->A->bool) #
          (num->A->bool)->bool)^2^2) p))
      (y:((A->bool)->(num->A->bool) # (num->A->bool)->bool)^2^2)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[ADELICGL2_EVAL_MATRIX; RING_MATRIX_GENERAL_LINEAR_GROUP;
               LOCAL_GL_EMBEDDING_COMPONENT] THEN
  REWRITE_TAC[IN_INSERT] THEN
  ASM_CASES_TAC `q:A->bool = p` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
    MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_MATRIX_1] THEN
    MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_SIMP_TAC[]]);;

let ORBA_ADELE_GLUE_LOCAL = prove
 (`!(k:A ring) (ya:((A->complex)->complex)^2^2) (t:(A->bool)->((num->A->bool) #
     (num->A->bool)->bool)^2^2)
    (f:(A->bool)->bool).
     number_field k /\ ya IN group_carrier
         (general_linear_group(infinite_adele_ring (k:A
         ring)):(((A->complex)->complex)^2^2)group) /\ FINITE f /\
     (!p. p IN f ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)}) /\ t p IN group_carrier (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group))
     ==> ?b. b IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
             ring_matrix_map FST b = ya /\
             !q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0
                 (k:A ring)})
                 ==> local_at k q b =
                     if q IN f then t q else group_id (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) q)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
                 `t:(A->bool)->((num->A->bool) #
                     (num->A->bool)->bool)^2^2`; `f:(A->bool)->bool`]
    ORBA_FINITE_GLUE) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `yf:((A->bool)->(num->A->bool) #
      (num->A->bool)->bool)^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A
      ring`; `ya:((A->complex)->complex)^2^2`; `yf:((A->bool)->(num->A->bool) #
      (num->A->bool)->bool)^2^2`]
    ORBA_ADELE_GLUE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `b:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool))^2^2` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ORBA_LOCAL_AT_EVAL;
                  CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)]);;

let ORBA_ADELE_GL_EQ = prove
 (`!(k:A ring) (x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2) (y:(((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2).
     x IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\ y IN group_carrier
         (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group) /\
     ring_matrix_map FST x = ring_matrix_map FST y /\
     (!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 (k:A
         ring)}) ==> local_at k q x = local_at k q y)
     ==> x = y`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ORBA_LOCAL_AT_EVAL]) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  MATCH_MP_TAC ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP THEN
  EXISTS_TAC `ring_of_integers (k:A ring)` THEN
  ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP; ADELICGL2_SND_GL;
               RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The matrices that are integral outside a set s of primes form an open     *)
(* subgroup.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ORBA_INTEGRAL_OUTSIDE_SUBGROUP = prove
 (`!(k:A ring) (s:(A->bool)->bool).
     number_field k
     ==> (group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) INTER {x:(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN s) ==> local_at (k:A ring) p x IN local_integral_set
         k p}) subgroup_of (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
         open_in (general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
             (group_carrier (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) INTER
             {x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers
             (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN s) ==>
             local_at (k:A ring) p x IN local_integral_set k p})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
       ring)})
        ==> (!x. x IN group_carrier (general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
            (num->A->bool)->bool))^2^2)group)
                 ==> local_at k p x IN group_carrier (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) p)):(((num->A->bool) #
                     (num->A->bool)->bool)^2^2)group)) /\
            local_at k p (group_id (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                (num->A->bool)->bool))^2^2)group)) = group_id
                (general_linear_group (fraction_ring(adic_completion_ring
                (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                (num->A->bool)->bool)^2^2)group) /\
            (!x. x IN group_carrier (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                (num->A->bool)->bool))^2^2)group)
                 ==> local_at k p (group_inv (general_linear_group(adele_ring
                     (k:A ring)):((((A->complex)->complex) #
                     ((A->bool)->(num->A->bool) #
                     (num->A->bool)->bool))^2^2)group) x) =
                     group_inv (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) (local_at k p x)) /\
            (!x y. x IN group_carrier (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                (num->A->bool)->bool))^2^2)group) /\ y IN group_carrier
                (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                (num->A->bool)->bool))^2^2)group)
                   ==> local_at k p (group_mul (general_linear_group(adele_ring
                       (k:A ring)):((((A->complex)->complex) #
                       ((A->bool)->(num->A->bool) #
                       (num->A->bool)->bool))^2^2)group) x y) =
                       group_mul (general_linear_group
                           (fraction_ring(adic_completion_ring
                           (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                           (num->A->bool)->bool)^2^2)group) (local_at k p x)
                           (local_at k p y))`
  (LABEL_TAC "hom") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ORBA_HOM THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[ORBA_LOCAL_AT_HOMOMORPHISM];
    ALL_TAC] THEN
  LABEL_TAC "kp" (REWRITE_RULE[subgroup_of; SUBSET] (GEN `p:A->bool`
   (ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_INTEGRAL_SET_SUBGROUP))) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; INTER_SUBSET; IN_INTER; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  MAP_EVERY EXISTS_TAC
   [`(general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group)`;
    `adelic_level_zero (k:A ring) (ring_carrier(ring_of_integers k))`] THEN
  ASM_SIMP_TAC[ORBA_ADELE_GL_TOPOLOGY; OPEN_IN_ADELIC_LEVEL_ZERO_CARRIER] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers (k:A ring))`]
      ADELIC_LEVEL_ZERO_SUBGROUP) THEN
    SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADELIC_LEVEL_ZERO_CARRIER_ENTRIES] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool))^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ORBA_LOCAL_AT_INTEGRAL] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM;
                  RING_OF_INTEGERS] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Compact boxes. Two general lemmas first.                                  *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_GENERAL_LINEAR_ENTRIES_EXISTS = prove
 (`!(r:A ring) (top:A topology) (c:(A^N^N)->bool).
     topspace top = ring_carrier r /\
     compact_in (general_linear_topology r top) c
     ==> ?e. compact_in top e /\
             !m i j. m IN c /\ 1 <= i /\ i <= dimindex(:N) /\
                     1 <= j /\ j <= dimindex(:N)
                     ==> m$i$j IN e /\ (ring_matrix_inv r m)$i$j IN e`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\(i,j). IMAGE (\m:A^N^N. m$i$j) c UNION
                           IMAGE (\m:A^N^N. (ring_matrix_inv r m)$i$j) c)
                  ((1..dimindex(:N)) CROSS (1..dimindex(:N))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC COMPACT_IN_UNION THEN CONJ_TAC THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology (r:A ring) top:(A^N^N)topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
                IN_NUMSEG] THEN
    CONJ_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN
    ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN ASM_MESON_TAC[]]);;

let CLOSED_IN_FORALL_FINITE = prove
 (`!(top:A topology) (c:K->A->bool) (s:K->bool).
     FINITE s /\ (!i. i IN s ==> closed_in top (c i))
     ==> closed_in top {x | x IN topspace top /\ !i. i IN s ==> x IN c i}`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [REWRITE_TAC[SET_RULE `{x:A | x IN s} = s`; CLOSED_IN_TOPSPACE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN topspace top /\ x IN c (a:K) /\ !i. i IN s ==> x IN c i} =
    c a INTER {x | x IN topspace top /\ !i. i IN s ==> x IN c i}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTER THEN ASM_SIMP_TAC[]);;

(* A box of adeles: a compact set at infinity, compact sets at the primes of *)
(* s, the integers at the other primes.                                      *)

let ORBA_COMPACT_ADELE_BOX = prove
 (`!(k:A ring) (s:(A->bool)->bool) (ea:((A->complex)->complex)->bool)
    (ep:(A->bool)->((num->A->bool) # (num->A->bool)->bool)->bool).
     number_field k /\ FINITE s /\
     compact_in (infinite_adele_topology k) ea /\
     (!p. p IN s
          ==> compact_in
               (adic_completion_field_topology (ring_of_integers k) p) (ep p))
     ==> compact_in (adele_topology k)
          (ea CROSS
           cartesian_product
            {p | prime_ideal (ring_of_integers k) p /\
                 ~(p = {ring_0 (ring_of_integers k)})}
            (\p. if p IN s then ep p else (IMAGE (ring_fractionate
                (adic_completion_ring (ring_of_integers (k:A ring)) p) {a |
                ring_regular (adic_completion_ring (ring_of_integers (k:A
                ring)) p) a}) (ring_carrier(adic_completion_ring
                (ring_of_integers (k:A ring)) p)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[finite_adele_topology] THEN
  MATCH_MP_TAC COMPACT_IN_RESTRICTED_PRODUCT_TOPOLOGY THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                 RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL]]);;

(* The entries of a matrix of a box, and of its inverse, lie in a box of     *)
(* adeles.                                                                   *)

let ORBA_BOX_ENTRIES = prove
 (`!(k:A ring) (s:(A->bool)->bool) (ea:((A->complex)->complex)->bool)
    (ep:(A->bool)->((num->A->bool) # (num->A->bool)->bool)->bool)
        (x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2).
     number_field k /\
     x IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\ x IN {x:(((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN s) ==> local_at (k:A ring) p x IN local_integral_set
         k p} /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> FST(x$i$j) IN ea /\
                FST((ring_matrix_inv (adele_ring k) x)$i$j) IN ea) /\
     (!p i j. p IN s /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> SND(x$i$j) p IN ep p /\
                  SND((ring_matrix_inv (adele_ring k) x)$i$j) p IN ep p)
     ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> x$i$j IN
                   ea CROSS
                   cartesian_product
                    {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 (ring_of_integers k)})}
                    (\p. if p IN s then ep p else (IMAGE (ring_fractionate
                        (adic_completion_ring (ring_of_integers (k:A ring)) p)
                        {a | ring_regular (adic_completion_ring
                        (ring_of_integers (k:A ring)) p) a})
                        (ring_carrier(adic_completion_ring (ring_of_integers
                        (k:A ring)) p)))) /\
                   (ring_matrix_inv (adele_ring k) x)$i$j IN
                   ea CROSS
                   cartesian_product
                    {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 (ring_of_integers k)})}
                    (\p. if p IN s then ep p else (IMAGE (ring_fractionate
                        (adic_completion_ring (ring_of_integers (k:A ring)) p)
                        {a | ring_regular (adic_completion_ring
                        (ring_of_integers (k:A ring)) p) a})
                        (ring_carrier(adic_completion_ring (ring_of_integers
                        (k:A ring)) p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_inv (adele_ring k) (x:(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
       group_carrier (general_linear_group(adele_ring (k:A
       ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2)group)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
    THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(y:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2) i j.
       y IN group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2)group) /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> EXTENSIONAL
            {p | prime_ideal (ring_of_integers k) p /\
                 ~(p = {ring_0 (ring_of_integers k)})}
            (SND(y$i$j))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
                   `SND((y:(((A->complex)->complex) #
                       ((A->bool)->(num->A->bool) #
                       (num->A->bool)->bool))^2^2)$i$j)`]
      ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(y:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2) IN group_carrier
         (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group)` THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix; adele_ring;
                  PROD_RING; IN_CROSS_FST_SND; DIMINDEX_2] THEN
      ASM_SIMP_TAC[];
      SIMP_TAC[IN_CARTESIAN_PRODUCT]];
    ALL_TAC] THEN
  let ptac =
    X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    STRIP_TAC THEN COND_CASES_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `x:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2`]
      ORBA_LOCAL_AT_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `local_at k p (x:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
        local_integral_set k p`
     (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `(x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2) IN {x:(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN s) ==> local_at (k:A ring) p x IN local_integral_set
         k p}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]] in
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_CROSS_FST_SND; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ptac;
    ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ptac]);;

(* A box of GL2 of the adeles is compact.                                    *)

let ORBA_COMPACT_BOX = prove
 (`!(k:A ring) (s:(A->bool)->bool) (ka:(((A->complex)->complex)^2^2)->bool)
    (kp:(A->bool)->(((num->A->bool) # (num->A->bool)->bool)^2^2)->bool).
     number_field k /\ FINITE s /\ (!p. p IN s ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     compact_in (general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology) ka /\
     (!p. p IN s ==> compact_in (general_linear_topology
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
         (adic_completion_field_topology (ring_of_integers (k:A ring))
         p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology) (kp p))
     ==> compact_in (general_linear_topology (adele_ring (k:A ring))
         (adele_topology (k:A ring)):((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
          {x | x IN group_carrier (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) /\ x IN
              {x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers
              (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN s) ==>
              local_at (k:A ring) p x IN local_integral_set k p} /\
               ring_matrix_map FST x IN ka /\
               !p. p IN s ==> local_at k p x IN kp p}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                 `infinite_adele_topology (k:A ring)`;
                 `ka:(((A->complex)->complex)^2^2)->bool`]
    COMPACT_IN_GENERAL_LINEAR_ENTRIES_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    SIMP_TAC[topological_ring];
    REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `ea:((A->complex)->complex)->bool`
        STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> ?e. compact_in
                 (adic_completion_field_topology (ring_of_integers k) p) e /\
                !(m:((num->A->bool) # (num->A->bool)->bool)^2^2) i j.
                   m IN kp p /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> m$i$j IN e /\ (ring_matrix_inv
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)) m)$i$j IN e`
  MP_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))`;
      `adic_completion_field_topology (ring_of_integers (k:A ring)) p`;
      `(kp:(A->bool)->(((num->A->bool) # (num->A->bool)->bool)^2^2)->bool) p`]
     COMPACT_IN_GENERAL_LINEAR_ENTRIES_EXISTS) THEN
    REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_GL_TOPOLOGY) THEN
    ASM_SIMP_TAC[topological_ring];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `ep:(A->bool)->((num->A->bool) #
        (num->A->bool)->bool)->bool`
      (LABEL_TAC "ep"))] THEN
  MP_TAC(ISPECL [`k:A
      ring`; `s:(A->bool)->bool`; `ea:((A->complex)->complex)->bool`;
                 `ep:(A->bool)->((num->A->bool) #
                     (num->A->bool)->bool)->bool`] ORBA_COMPACT_ADELE_BOX) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `{m:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2 |
       m IN group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2)group) /\
       !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
             ==> m$i$j IN
                 (ea:((A->complex)->complex)->bool) CROSS
                 cartesian_product
                  {p | prime_ideal (ring_of_integers k) p /\
                       ~(p = {ring_0 (ring_of_integers k)})}
                  (\p. if p IN s then (ep:(A->bool)->((num->A->bool) #
                      (num->A->bool)->bool)->bool) p
                       else (IMAGE (ring_fractionate (adic_completion_ring
                           (ring_of_integers (k:A ring)) p) {a | ring_regular
                           (adic_completion_ring (ring_of_integers (k:A ring))
                           p) a}) (ring_carrier(adic_completion_ring
                           (ring_of_integers (k:A ring)) p)))) /\
                 (ring_matrix_inv (adele_ring k) m)$i$j IN
                 ea CROSS
                 cartesian_product
                  {p | prime_ideal (ring_of_integers k) p /\
                       ~(p = {ring_0 (ring_of_integers k)})}
                  (\p. if p IN s then ep p else (IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers (k:A ring)) p) {a
                      | ring_regular (adic_completion_ring (ring_of_integers
                      (k:A ring)) p) a}) (ring_carrier(adic_completion_ring
                      (ring_of_integers (k:A ring)) p))))}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; HAUSDORFF_SPACE_ADELE_TOPOLOGY];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; DIMINDEX_2] THEN
    X_GEN_TAC `x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ORBA_BOX_ENTRIES THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `ring_matrix_map FST (ring_matrix_inv (adele_ring k)
         (x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)) =
      ring_matrix_inv (infinite_adele_ring k) (ring_matrix_map FST x)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_INV THEN
      ASM_REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`ring_matrix_map FST (x:(((A->complex)->complex) #
           ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2):((A->complex)->complex)^2^2`; `i:num`;
           `j:num`] o
       check (fun th -> free_in `ea:((A->complex)->complex)->bool` (concl th)
           &&
                        is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:A->bool`; `i:num`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_AT_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2` o el 2 o CONJUNCTS o
               MATCH_MP ORBA_HOM o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_TAC THEN
    REMOVE_THEN "ep" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`local_at k p (x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)`; `i:num`; `j:num`] o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ORBA_LOCAL_AT_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier (general_linear_group(adele_ring (k:A
       ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2)group) /\ x IN {x:(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 | !p.
       prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
       ring)}) /\ ~(p IN s) ==> local_at (k:A ring) p x IN local_integral_set k
       p} /\
         ring_matrix_map FST x IN (ka:(((A->complex)->complex)^2^2)->bool) /\
         !p. p IN s
             ==> local_at k p x IN (kp:(A->bool)->(((num->A->bool) #
                 (num->A->bool)->bool)^2^2)->bool) p} =
    (group_carrier (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2)group) INTER {x:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 | !p.
        prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
        ring)}) /\ ~(p IN s) ==> local_at (k:A ring) p x IN local_integral_set
        k p}) INTER
    {x | x IN topspace (general_linear_topology (adele_ring (k:A ring))
        (adele_topology (k:A ring)):((((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology) /\
        ring_matrix_map FST x IN ka} INTER
    {x | x IN topspace (general_linear_topology (adele_ring (k:A ring))
        (adele_topology (k:A ring)):((((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology) /\
         !p. p IN s
             ==> x IN {x | x IN topspace (general_linear_topology (adele_ring
                 (k:A ring)) (adele_topology (k:A
                 ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool)
                 # (num->A->bool)->bool))^2^2)topology) /\
                           local_at k p x IN kp p}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN EXISTS_TAC
       `(general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)
       # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group)` THEN
    ASM_SIMP_TAC[ORBA_ADELE_GL_TOPOLOGY; ORBA_INTEGRAL_OUTSIDE_SUBGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `(general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology (k:A
        ring)):(((A->complex)->complex)^2^2)topology)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GL2_ADELE_ARCH; ETA_AX] THEN
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
    ASM_REWRITE_TAC[ORBA_ARCH_GL_TOPOLOGY];
    MATCH_MP_TAC CLOSED_IN_FORALL_FINITE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `(general_linear_topology (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) p)) (adic_completion_field_topology
        (ring_of_integers (k:A ring)) p):(((num->A->bool) #
        (num->A->bool)->bool)^2^2)topology)` THEN
    ASM_SIMP_TAC[ORBA_LOCAL_AT_HOMOMORPHISM; ETA_AX] THEN
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
    ASM_SIMP_TAC[ORBA_LOCAL_GL_TOPOLOGY]]);;

(* ========================================================================= *)
(* Part III. The product theorem. A group G with a twist s, a closed abelian *)
(* subgroup H with a Haar measure nu, homomorphisms pa, pl p (p in a finite  *)
(* set sx) to groups Ga, Gl p with twists, and a set U such that the measure *)
(* nu is the product of measures nua, nul p on the functions "product of     *)
(* functions of the components, cut off outside U" (the form of the          *)
(* statements of FLT/cbd_orb_measure.ml). Then the product of twisted        *)
(* section functions of the components, cut off outside U, is a twisted      *)
(* section function of G, if every x on which the test function does not     *)
(* vanish is t0 x1 with t0 in H and x1 in U (the good primes); and the       *)
(* integral against a measure of G that is c times the product factorizes.   *)
(* ========================================================================= *)

let ORBA_PRODUCT_SECTION_FN =
  let labels =
   ["fin";"tg";"hd";"hsub";"comm";"haar";"tga";"tgl";"homa";"conta";"homl";
    "usub";"uopen";"box";"p2";"wa0";"wa1";"wa2";"wa3";"wl";"good"] in
  let setup_tac =
    REPEAT GEN_TAC THEN REWRITE_TAC[twisted_section_fn_on] THEN
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th) (zip labels (CONJUNCTS th)))
      THEN
    USE_THEN "tg" (ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_group]) THEN
    USE_THEN "tga" (ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_group]) THEN
    USE_THEN "homa" (STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM) THEN
    USE_THEN "hsub" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN
     `!p:P. p IN sx
            ==> (!x:X. x IN group_carrier G
                       ==> (pl:P->X->Z) p x IN group_carrier (Gl p)) /\
                pl p (group_id G) = group_id (Gl p) /\
                (!x. x IN group_carrier G
                     ==> pl p (group_inv G x) = group_inv (Gl p) (pl p x)) /\
                (!x y. x IN group_carrier G /\ y IN group_carrier G
                       ==> pl p (group_mul G x y) =
                           group_mul (Gl p) (pl p x) (pl p y))`
    (LABEL_TAC "hl") THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ORBA_HOM THEN
      REWRITE_TAC[ETA_AX] THEN USE_THEN "homl" (MP_TAC o SPEC `p:P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p:P. p IN sx
            ==> topspace ((topl:P->Z topology) p) = group_carrier (Gl p)`
    (LABEL_TAC "tsl") THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "tgl" (MP_TAC o SPEC `p:P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[topological_group]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (nu:X measure_space) = H` ASSUME_TAC THENL
     [USE_THEN "haar" (MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      REWRITE_TAC[left_invariant_measure] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      TRY(MESON_TAC[]);
      ALL_TAC] in
  let nonneg_tac =
    X_GEN_TAC `x:X` THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:P` THEN DISCH_TAC THEN
    USE_THEN "wl" (MP_TAC o SPEC `p:P`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[] in
  let borel_tac =
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_EQ THEN
    EXISTS_TAC
     `\x:X. (if x IN group_carrier G INTER U then &1 else &0) *
            ((wa:Y->real)((pa:X->Y) x) *
             product sx (\p:P. (wl:P->Z->real) p ((pl:P->X->Z) p x)))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:X` THEN ASM_REWRITE_TAC[IN_INTER] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_COND_CONST THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_MUL THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\x:X. (wa:Y->real)((pa:X->Y) x)) = wa o pa`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `topa:Y topology` THEN
      ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_PRODUCT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:P` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\x:X. (wl:P->Z->real) p ((pl:P->X->Z) p x)) = wl p o pl p`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `(topl:P->Z topology) p` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN ASM_SIMP_TAC[];
      USE_THEN "wl" (MP_TAC o SPEC `p:P`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SIMP_TAC[]] in
  let compact_tac =
    ABBREV_TAC
     `bx = {x:X | x IN group_carrier G /\ x IN U /\
                  (pa:X->Y) x IN
                  topa closure_of {y | ~((wa:Y->real) y = &0)} /\
                  !p:P. p IN sx
                        ==> (pl:P->X->Z) p x IN
                            (topl p) closure_of
                            {y | ~((wl:P->Z->real) p y = &0)}}` THEN
    SUBGOAL_THEN `compact_in top (bx:X->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "bx" THEN
      USE_THEN "box" (MP_TAC o SPECL
       [`topa closure_of {y:Y | ~((wa:Y->real) y = &0)}`;
        `\p:P. (topl p) closure_of {y:Z | ~((wl:P->Z->real) p y = &0)}`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:P` THEN DISCH_TAC THEN
      USE_THEN "wl" (MP_TAC o SPEC `p:P`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `bx:X->bool` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    ONCE_REWRITE_TAC[CLOSURE_OF_RESTRICT] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    EXPAND_TAC "bx" THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:X` THEN ASM_CASES_TAC `(x:X) IN U` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN
    ASM_SIMP_TAC[PRODUCT_EQ_0] THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
      ASM_SIMP_TAC[IN_INTER; IN_ELIM_THM];
      X_GEN_TAC `p:P` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
      USE_THEN "tsl" (MP_TAC o SPEC `p:P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "hl" (MP_TAC o SPEC `p:P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_SIMP_TAC[]] in
  let integral_tac =
    X_GEN_TAC `x:X` THEN STRIP_TAC THEN
    USE_THEN "good" (MP_TAC o SPEC `x:X`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:X` (X_CHOOSE_THEN `x1:X`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `!t:X. t IN H ==> t IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integral nua
        (\t:Y. (wa:Y->real)(group_mul Ga t ((pa:X->Y) x1))) = &1`
    ASSUME_TAC THENL
     [USE_THEN "wa3" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p:P. p IN sx
            ==> measure_real_integral (nul p)
                  (\t:Z. (wl:P->Z->real) p
                           (group_mul (Gl p) t ((pl:P->X->Z) p x1))) = &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `p:P` THEN DISCH_TAC THEN
      USE_THEN "wl" (MP_TAC o SPEC `p:P`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
      USE_THEN "hl" (MP_TAC o SPEC `p:P`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `hf = \u:X. if group_mul G u x1 IN U
                 then (wa:Y->real)((pa:X->Y)(group_mul G u x1)) *
                      product sx
                       (\p:P. (wl:P->Z->real) p
                                ((pl:P->X->Z) p (group_mul G u x1)))
                 else &0` THEN
    TRANS_TAC EQ_TRANS
     `measure_real_integral nu (\t:X. (hf:X->real)(group_mul G t t0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
       `!m (f:X->real) f2. (!x. x IN measure_carrier m ==> f x = f2 x)
                           ==> measure_real_integral m f =
                               measure_real_integral m f2`) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:X` THEN DISCH_TAC THEN
      EXPAND_TAC "hf" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `group_mul G t (group_mul G t0 x1):X =
        group_mul G (group_mul G t t0) x1`
      SUBST1_TAC THENL
       [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[]; REFL_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:X group`; `top:X topology`; `H:X->bool`;
                   `nu:X measure_space`; `hf:X->real`; `t0:X`]
      HAAR_MEASURE_ABELIAN_SUBGROUP_REAL_INTEGRAL_RIGHT_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM CX_INJ; GSYM MEASURE_INTEGRAL_CX] THEN
    USE_THEN "p2" (MP_TAC o SPECL
     [`\y:Y. Cx((wa:Y->real)(group_mul Ga y ((pa:X->Y) x1)))`;
      `\(p:P) (y:Z). Cx((wl:P->Z->real) p
                         (group_mul (Gl p) y ((pl:P->X->Z) p x1)))`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC BOREL_MEASURABLE_MAP_RIGHT_TRANSLATE_CX THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_CX] THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_NONZERO_IMP_INTEGRABLE THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
        X_GEN_TAC `p:P` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC BOREL_MEASURABLE_MAP_RIGHT_TRANSLATE_CX THEN
          USE_THEN "wl" (MP_TAC o SPEC `p:P`) THEN
          USE_THEN "hl" (MP_TAC o SPEC `p:P`) THEN
          ASM_SIMP_TAC[];
          REWRITE_TAC[ORBM_MEASURE_INTEGRABLE_CX] THEN
          MATCH_MP_TAC MEASURE_REAL_INTEGRAL_NONZERO_IMP_INTEGRABLE THEN
          ASM_SIMP_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV]];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      TRANS_TAC EQ_TRANS (lhand(concl th)) THEN CONJ_TAC THENL
       [ALL_TAC;
        SUBST1_TAC th THEN ASM_REWRITE_TAC[MEASURE_INTEGRAL_CX] THEN
        SUBGOAL_THEN
         `cproduct sx
           (\p:P. Cx(measure_real_integral (nul p)
                      (\y:Z. (wl:P->Z->real) p
                               (group_mul (Gl p) y ((pl:P->X->Z) p x1))))) =
          cproduct sx (\p. Cx(&1))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[];
          REWRITE_TAC[CPRODUCT_1; COMPLEX_MUL_LID]]]) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:X->complex) f2. (!x. x IN measure_carrier m ==> f x = f2 x)
                            ==> measure_integral m f =
                                measure_integral m f2`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:X) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "hf" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_mul G u x1 IN U <=> (u:X) IN U` SUBST1_TAC THENL
     [USE_THEN "usub" (MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN
         `u:X = group_mul G (group_mul G u x1) (group_inv G x1)`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                       GROUP_MUL_RID];
          ASM_SMT_TAC[GROUP_MUL; GROUP_INV]];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CX_MUL; CX_PRODUCT] THEN BINOP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "hl" (MP_TAC o SPEC `p:P`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] in
  prove
 (`!(G:X group) (top:X topology) (s:X->X) (d:X) (nu:X measure_space)
    (psi:X->real^N) (H:X->bool)
    (Ga:Y group) (topa:Y topology) (sa:Y->Y) (da:Y) (nua:Y measure_space)
    (psia:Y->real^M) (wa:Y->real)
    (Gl:P->Z group) (topl:P->Z topology) (sl:P->Z->Z) (dl:P->Z)
    (nul:P->Z measure_space) (psil:P->Z->real^L) (wl:P->Z->real)
    (sx:P->bool) (pa:X->Y) (pl:P->X->Z) (U:X->bool).
     FINITE sx /\
     topological_group G top /\ hausdorff_space top /\
     H subgroup_of G /\
     (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated G H) (subtopology top H) nu /\
     topological_group Ga topa /\
     (!p. p IN sx ==> topological_group (Gl p) (topl p)) /\
     group_homomorphism (G,Ga) pa /\ continuous_map (top,topa) pa /\
     (!p. p IN sx ==> group_homomorphism (G,Gl p) (pl p) /\
                      continuous_map (top,topl p) (pl p)) /\
     (group_carrier G INTER U) subgroup_of G /\
     open_in top (group_carrier G INTER U) /\
     (!ka kl. compact_in topa ka /\
              (!p. p IN sx ==> compact_in (topl p) (kl p))
              ==> compact_in top
                   {x | x IN group_carrier G /\ x IN U /\ pa x IN ka /\
                        !p. p IN sx ==> pl p x IN kl p}) /\
     (!fa fl. borel_measurable_map (topa,euclidean) fa /\
              measure_integrable nua fa /\
              (!p. p IN sx
                   ==> borel_measurable_map (topl p,euclidean) (fl p) /\
                       measure_integrable (nul p) (fl p))
              ==> measure_integral nu
                    (\x. if x IN U
                         then fa(pa x) * cproduct sx (\p. fl p (pl p x))
                         else Cx(&0)) =
                  measure_integral nua fa *
                  cproduct sx (\p. measure_integral (nul p) (fl p))) /\
     twisted_section_fn_on Ga topa sa da nua psia wa /\
     (!p. p IN sx
          ==> twisted_section_fn_on (Gl p) (topl p) (sl p) (dl p) (nul p)
                (psil p) (wl p)) /\
     (!x. x IN group_carrier G /\
          ~(psi(group_mul G (group_inv G x) (group_mul G d (s x))) = vec 0)
          ==> ?t0 x1. t0 IN H /\ x1 IN group_carrier G /\ x1 IN U /\
                      x = group_mul G t0 x1 /\
                      ~(psia(group_mul Ga (group_inv Ga (pa x1))
                               (group_mul Ga da (sa (pa x1)))) = vec 0) /\
                      !p. p IN sx
                          ==> ~(psil p
                                 (group_mul (Gl p) (group_inv (Gl p) (pl p x1))
                                   (group_mul (Gl p) (dl p)
                                      (sl p (pl p x1)))) = vec 0))
     ==> twisted_section_fn_on G top s d nu psi
           (\x. if x IN U then wa(pa x) * product sx (\p. wl p (pl p x))
                else &0)`,
  setup_tac THEN REPEAT CONJ_TAC THENL
   [nonneg_tac; borel_tac; compact_tac; integral_tac]);;

let ORBA_PRODUCT_INTEGRAL = prove
 (`!(G:X group) (s:X->X) (d:X) (mg:X measure_space) (psi:X->complex)
    (Ga:Y group) (topa:Y topology) (sa:Y->Y) (da:Y) (mga:Y measure_space)
    (psia:Y->complex) (wa:Y->real)
    (Gl:P->Z group) (topl:P->Z topology) (sl:P->Z->Z) (dl:P->Z)
    (mgl:P->Z measure_space) (psil:P->Z->complex) (wl:P->Z->real)
    (sx:P->bool) (pa:X->Y) (pl:P->X->Z) (U:X->bool) (c:real).
     FINITE sx /\
     measure_carrier mg = group_carrier G /\
     (!fa fl. borel_measurable_map (topa,euclidean) fa /\
              measure_integrable mga fa /\
              (!p. p IN sx
                   ==> borel_measurable_map (topl p,euclidean) (fl p) /\
                       measure_integrable (mgl p) (fl p))
              ==> measure_integral mg
                    (\x. if x IN U
                         then fa(pa x) * cproduct sx (\p. fl p (pl p x))
                         else Cx(&0)) =
                  Cx c * measure_integral mga fa *
                  cproduct sx (\p. measure_integral (mgl p) (fl p))) /\
     borel_measurable_map (topa,euclidean)
       (\y. wa y % psia (group_mul Ga (group_inv Ga y) (group_mul Ga da (sa
           y)))) /\
     measure_integrable mga (\y. wa y % psia (group_mul Ga (group_inv Ga y)
         (group_mul Ga da (sa y)))) /\
     (!p. p IN sx
          ==> borel_measurable_map (topl p,euclidean)
                (\y. wl p y % psil p (group_mul (Gl p) (group_inv (Gl p) y)
                    (group_mul (Gl p) (dl p) ((sl p) y)))) /\
              measure_integrable (mgl p)
                (\y. wl p y % psil p (group_mul (Gl p) (group_inv (Gl p) y)
                    (group_mul (Gl p) (dl p) ((sl p) y))))) /\
     (!x. x IN group_carrier G /\ x IN U
          ==> psi (group_mul G (group_inv G x) (group_mul G d (s x))) =
              psia (group_mul Ga (group_inv Ga (pa x)) (group_mul Ga da (sa (pa
                  x)))) *
              cproduct sx
               (\p. psil p (group_mul (Gl p) (group_inv (Gl p) (pl p x))
                   (group_mul (Gl p) (dl p) ((sl p) (pl p x))))))
     ==> measure_integral mg
          (\x. (if x IN U then wa(pa x) * product sx (\p. wl p (pl p x))
                else &0) % psi (group_mul G (group_inv G x) (group_mul G d (s
                    x)))) =
         Cx c * measure_integral mga (\y. wa y % psia (group_mul Ga (group_inv
             Ga y) (group_mul Ga da (sa y)))) *
         cproduct sx
          (\p. measure_integral (mgl p)
                (\y. wl p y % psil p (group_mul (Gl p) (group_inv (Gl p) y)
                    (group_mul (Gl p) (dl p) ((sl p) y)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["fin";"car";"p1";"ba";"ia";"bl";"fact"] (CONJUNCTS th))) THEN
  USE_THEN "p1" (MP_TAC o SPECL
   [`\y:Y. (wa:Y->real) y % (psia:Y->complex) (group_mul Ga (group_inv Ga y)
       (group_mul Ga da (sa y)))`;
    `\(p:P) (y:Z). (wl:P->Z->real) p y %
                   (psil:P->Z->complex) p
                     (group_mul (Gl p) (group_inv (Gl p) y) (group_mul (Gl p)
                         (dl p) ((sl p) y)))`]) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:X->complex) f2. (!x. x IN measure_carrier m ==> f x = f2 x)
                          ==> measure_integral m f = measure_integral m f2`)
  THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_LZERO; COMPLEX_VEC_0] THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_MUL] THEN
  SUBGOAL_THEN
   `Cx(product sx (\p:P. (wl:P->Z->real) p ((pl:P->X->Z) p x))) =
    cproduct sx (\p. Cx(wl p (pl p x)))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[CX_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct sx
     (\p:P. Cx((wl:P->Z->real) p ((pl:P->X->Z) p x)) *
            (psil:P->Z->complex) p
              (group_mul (Gl p) (group_inv (Gl p) (pl p x)) (group_mul (Gl p)
                  (dl p) ((sl p) (pl p x))))) =
    cproduct sx (\p. Cx(wl p (pl p x))) *
    cproduct sx (\p. psil p (group_mul (Gl p) (group_inv (Gl p) (pl p x))
        (group_mul (Gl p) (dl p) ((sl p) (pl p x)))))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[CPRODUCT_MUL]; ALL_TAC] THEN
  USE_THEN "fact" (MP_TAC o SPEC `x:X`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* Part IV. The elements: z c in GL2 of the adeles of k, w d and y in GL2 of *)
(* the adeles of l; regular semisimplicity; the norm equation over the       *)
(* adeles and at each place.                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Regular semisimple matrices (discriminant a unit): conjugates, multiples  *)
(* by scalar units; elliptic matrices over a number field. (Images under     *)
(* ring homomorphisms: GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP of             *)
(* FLT/cbd_orb_normclass.ml.)                                                *)
(* ------------------------------------------------------------------------- *)

let ORBA_REGULAR_SEMISIMPLE_CONJUGATE = prove
 (`!(r:A ring) (y:A^2^2) (x:A^2^2).
     y IN group_carrier(general_linear_group r) /\ ring_matrix r x /\
     gl2_regular_semisimple r x
     ==> gl2_regular_semisimple r
           (ring_matrix_mul r y (ring_matrix_mul r x (ring_matrix_inv r y)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[gl2_regular_semisimple; IN_GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE; RING_MATRIX_DET_CONJUGATE]);;

let ORBA_REGULAR_SEMISIMPLE_SCALAR = prove
 (`!(r:A ring) a (x:A^2^2).
     ring_unit r a /\ ring_matrix r x /\ gl2_regular_semisimple r x
     ==> gl2_regular_semisimple r
           (ring_matrix_mul r (ring_matrix_scalar r a) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_SCALAR_MUL;
               DIMINDEX_2] THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^2^2`] RING_MATRIX_TRACE_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^2^2`] RING_MATRIX_DET) THEN
  UNDISCH_TAC
   `ring_unit r
     (ring_sub r (ring_pow r (ring_matrix_trace r (x:A^2^2)) 2)
       (ring_mul r (ring_of_num r 4) (ring_matrix_det r x)))` THEN
  SPEC_TAC(`ring_matrix_det r (x:A^2^2)`,`dt:A`) THEN
  SPEC_TAC(`ring_matrix_trace r (x:A^2^2)`,`t:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub r (ring_pow r (ring_mul r a t) 2)
      (ring_mul r (ring_of_num r 4) (ring_mul r (ring_pow r a 2) dt)) =
    ring_mul r (ring_pow r (a:A) 2)
      (ring_sub r (ring_pow r t 2) (ring_mul r (ring_of_num r 4) dt))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(a:A) IN ring_carrier r` THEN
    UNDISCH_TAC `(t:A) IN ring_carrier r` THEN
    UNDISCH_TAC `(dt:A) IN ring_carrier r` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
    MATCH_MP_TAC RING_UNIT_MUL THEN ASM_SIMP_TAC[RING_UNIT_POW]]);;

let ORBA_ELLIPTIC_REGULAR_SEMISIMPLE = prove
 (`!(k:A ring) (c:A^2^2).
     number_field k /\ c IN gl2_elliptic_cell k
     ==> c IN group_carrier(general_linear_group k) /\
         gl2_regular_semisimple k c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[gl2_regular_semisimple] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_POW; RING_MUL; RING_OF_NUM;
               RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit k (ring_of_num (k:A ring) 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM] THEN
    SUBGOAL_THEN `ring_char (k:A ring) = 0` MP_TAC THENL
     [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num (k:A ring) 2`] RING_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] RING_MATRIX_TRACE_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] RING_MATRIX_DET) THEN
  UNDISCH_TAC
   `ring_sub k (ring_pow k (ring_matrix_trace k (c:A^2^2)) 2)
      (ring_mul k (ring_of_num k 4) (ring_matrix_det k c)) = ring_0 k` THEN
  SPEC_TAC(`ring_inv k (ring_of_num (k:A ring) 2)`,`u:A`) THEN
  SPEC_TAC(`ring_matrix_det k (c:A^2^2)`,`dt:A`) THEN
  SPEC_TAC(`ring_matrix_trace k (c:A^2^2)`,`t:A`) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_OF_NUM] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`ring_mul k t (u:A)`; `ring_mul k t (u:A)`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL [RING_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL(RING_RULE
   `ring_mul k (ring_of_num k 2) u = ring_1 k
    ==> ring_mul k (ring_mul k t u) (ring_mul k t (u:A)) =
        ring_mul k (ring_mul k u u) (ring_pow k t 2) /\
        ring_mul k (ring_mul k u u) (ring_mul k (ring_of_num k 4) dt) =
        dt`)) THEN
  MP_TAC(SPEC_ALL(RING_RULE
   `ring_sub k (ring_pow k t 2) (ring_mul k (ring_of_num k 4) dt) =
    ring_0 k
    ==> ring_pow k t 2 = ring_mul k (ring_of_num k 4) (dt:A)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (fun th -> REWRITE_TAC[th])));;

(* ------------------------------------------------------------------------- *)
(* The twisted norm of a scalar multiple, over any ring with an endomorphism *)
(* s: N(a d) = N(a) N(d), N(a) the twisted norm in the unit group.           *)
(* (SIGMA_NORM_POW_SCALAR_MUL of FLT/cbd_orb_normclass.ml is the same fact   *)
(* in another form. The product of two scalar multiples is                   *)
(* RING_MATRIX_MUL_SCALAR_SCALAR of that file.)                              *)
(* ------------------------------------------------------------------------- *)

let ORBA_SIGMA_NORM_POW_SCALAR = prove
 (`!(r:A ring) (s:A->A) n a (d:A^N^N).
     ring_homomorphism (r,r) s /\ ring_unit r a /\
     d IN group_carrier(general_linear_group r)
     ==> sigma_norm_pow (general_linear_group r) (ring_matrix_map s) n
           (ring_matrix_mul r (ring_matrix_scalar r a) d) =
         ring_matrix_mul r
           (ring_matrix_scalar r (sigma_norm_pow (unit_group r) s n a))
           (sigma_norm_pow (general_linear_group r) (ring_matrix_map s) n d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group r:(A^N^N)group,general_linear_group r)
     (ring_matrix_map (s:A->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. sigma_norm_pow (general_linear_group r) (ring_matrix_map (s:A->A)) m
          (d:A^N^N) IN group_carrier(general_linear_group r)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ring_unit r (sigma_norm_pow (unit_group r) (s:A->A) m a)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group (r:A ring)`; `s:A->A`; `m:num`; `a:A`]
      SIGMA_NORM_POW_IN_CARRIER) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix r (d:A^N^N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[sigma_norm_pow; UNIT_GROUP;
                CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN
    SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[sigma_norm_pow] THEN
  REWRITE_TAC[UNIT_GROUP;
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ABBREV_TAC
   `x = sigma_norm_pow (general_linear_group r) (ring_matrix_map (s:A->A)) n
          (d:A^N^N)` THEN
  ABBREV_TAC `u = sigma_norm_pow (unit_group r) (s:A->A) n a` THEN
  SUBGOAL_THEN
   `ring_matrix r (x:A^N^N) /\ (u:A) IN ring_carrier r /\
    (s:A->A) u IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP; RING_UNIT_IN_CARRIER;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISPECL [`r:A ring`; `r:A ring`; `s:A->A`] RING_MATRIX_MAP_MUL;
               ISPECL [`r:A ring`; `r:A ring`; `s:A->A`]
                 RING_MATRIX_MAP_SCALAR;
               RING_MATRIX_SCALAR] THEN
  MATCH_MP_TAC RING_MATRIX_MUL_SCALAR_SCALAR THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_MATRIX_MAP]);;

(* ------------------------------------------------------------------------- *)
(* The twisted norm in the unit group of a ring is the product of the        *)
(* iterates (with RING_PRODUCT_NUMSEG_LT_SUC_LEFT of                         *)
(* FLT/cbd_orb_normclass.ml); for the ideles of a cyclic extension l/k with  *)
(* generator sg and n = [l:k] it is the idele norm, seen in the ideles of l. *)
(* ------------------------------------------------------------------------- *)

let ORBA_UNIT_SIGMA_NORM_PRODUCT = prove
 (`!(r:A ring) (s:A->A) n a.
     ring_homomorphism (r,r) s /\ ring_unit r a
     ==> sigma_norm_pow (unit_group r) s n a =
         ring_product r {i | i < n} (\i. ITER i s a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `!i. ITER i (s:A->A) a IN ring_carrier r` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[sigma_norm_pow; UNIT_GROUP; LT; EMPTY_GSPEC;
                RING_PRODUCT_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[sigma_norm_pow; UNIT_GROUP] THEN
  MP_TAC(ISPECL [`r:A ring`; `\i. ITER i (s:A->A) a`; `n:num`]
    RING_PRODUCT_NUMSEG_LT_SUC_LEFT) THEN
  ASM_REWRITE_TAC[ITER] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(ISPECL [`\i. ITER i (s:A->A) a`; `{i:num | i < n}`]
      (MATCH_MP RING_HOMOMORPHISM_PRODUCT th))) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; o_DEF]);;

let ORBA_IDELE_NORM_SIGMA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) w.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     ring_unit (adele_ring l) w
     ==> ring_homomorphism (adele_ring l,adele_ring l)
           (adele_transport (l,l) sg) /\
         sigma_norm_pow (unit_group (adele_ring l)) (adele_transport (l,l) sg)
           (extension_degree (k:A ring,l:B ring) h) w =
         adele_transport (k,l) h (idelic_norm (k,l) h w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "aut")) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group (k:A ring,l:B ring) h)
        ==> ring_homomorphism (adele_ring l,adele_ring l)
              (adele_transport (l,l) f)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    USE_THEN "aut" (MP_TAC o SPEC `f:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (adele_ring l,adele_ring l)
      (adele_transport (l:B ring,l) sg)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `finite_extension (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] IDELE_GALOIS_NORM) THEN
  DISCH_THEN(MP_TAC o SPEC `w:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool))`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[group_module_norm; FST] THEN
  ASM_SIMP_TAC[ORBA_UNIT_SIGMA_NORM_PRODUCT] THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) UNIT_GROUP_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN X_GEN_TAC `f:B->B` THEN
    DISCH_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (k:A ring,l:B ring) h`; `sg:B->B`; `adele_ring (l:B ring)`;
    `\f:B->B. adele_transport (l:B ring,l) f w`]
    RING_PRODUCT_CYCLIC_GROUP) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ACTION_ITER THEN
  EXISTS_TAC `ring_carrier(adele_ring (l:B ring))` THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Two tools on matrices over a ring: entrywise maps that commute on the     *)
(* carrier, and a scalar factor moved inside a conjugation.                  *)
(* ------------------------------------------------------------------------- *)

let ORBA_MATRIX_MAP_COMMUTE = prove
 (`!(r:A ring) (f:A->B) (f2:C->D) (g1:B->D) (g2:A->C) (m:A^N^M).
     ring_matrix r m /\ (!x. x IN ring_carrier r ==> g1(f x) = f2(g2 x))
     ==> ring_matrix_map g1 (ring_matrix_map f m) =
         ring_matrix_map f2 (ring_matrix_map g2 m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let ORBA_SCALAR_CONJ = prove
 (`!(r:A ring) u (p:A^N^N) (n:A^N^N) (q:A^N^N).
     u IN ring_carrier r /\ ring_matrix r p /\ ring_matrix r n /\
     ring_matrix r q
     ==> ring_matrix_mul r (ring_matrix_scalar r u)
           (ring_matrix_mul r p (ring_matrix_mul r n q)) =
         ring_matrix_mul r p
           (ring_matrix_mul r
              (ring_matrix_mul r (ring_matrix_scalar r u) n) q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix r (ring_matrix_scalar r u:A^N^N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The element of the lower side: z c for an elliptic c of GL2(k) and an     *)
(* idele z of k is a regular semisimple element of GL2 of the adeles.        *)
(* ------------------------------------------------------------------------- *)

let ORBA_LOWER_ELEMENT = prove
 (`!(k:A ring) (c:A^2^2) z.
     number_field k /\ c IN gl2_elliptic_cell k /\
     ring_unit (adele_ring k) z
     ==> (ring_matrix_map (adele_map (k:A ring)) c:(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
         group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
         (ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
             (adele_ring (k:A ring)) z) (ring_matrix_map (adele_map (k:A ring))
             c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)) IN group_carrier
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) /\
         gl2_regular_semisimple (adele_ring k) (ring_matrix_mul (adele_ring
             (k:A ring)) (ring_matrix_scalar (adele_ring (k:A ring)) z)
             (ring_matrix_map (adele_map (k:A ring)) c:(((A->complex)->complex)
             # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBA_ELLIPTIC_REGULAR_SEMISIMPLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix k (c:A^2^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_matrix_map (adele_map (k:A ring))
      c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex) #
      ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool))^2^2)group)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (adele_ring k) (ring_matrix_map (adele_map (k:A
      ring)) c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool))^2^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group)`; `ring_matrix_scalar (adele_ring k)
         z:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2`;
      `(ring_matrix_map (adele_map (k:A ring)) c:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)`] GROUP_MUL) THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))];
    MATCH_MP_TAC ORBA_REGULAR_SEMISIMPLE_SCALAR THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The norm equation over the adeles: from h(c) = y^-1 N(d) y over l and an  *)
(* idele w of l, the base change of N(w) c is Y^-1 N(w d) Y in GL2 of the    *)
(* adeles of l (Y the adelic matrix of y; N the twisted norm).               *)
(* ------------------------------------------------------------------------- *)

let ORBA_ADELIC_NCONJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    w.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     c IN group_carrier(general_linear_group k) /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
             (extension_degree (k:A ring,l:B ring) h) d) y) /\
     ring_unit (adele_ring l) w
     ==> ring_unit (adele_ring k) (idelic_norm (k,l) h w) /\
         (ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_scalar
             (adele_ring (l:B ring)) w) (ring_matrix_map (adele_map (l:B ring))
             d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)) IN group_carrier
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) /\
         (ring_matrix_map (adele_map (l:B ring)) y:(((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) IN
             group_carrier (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) /\
         (ring_matrix_map (adele_transport (k:A ring,l:B ring)
             h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
             (ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
             (adele_ring (k:A ring)) (idelic_norm (k,l) h w)) (ring_matrix_map
             (adele_map (k:A ring)) c:(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)) =
         group_mul (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) (group_inv
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) (ring_matrix_map (adele_map (l:B
             ring)) y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2))
           (group_mul (general_linear_group(adele_ring (l:B
               ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool))^2^2)group)
              (sigma_norm_pow (general_linear_group(adele_ring (l:B
                  ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool))^2^2)group) (ring_matrix_map
                  (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
                  ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
                  (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2) (extension_degree (k:A ring,l:B
                  ring) h) (ring_matrix_mul (adele_ring (l:B ring))
                  (ring_matrix_scalar (adele_ring (l:B ring)) w)
                  (ring_matrix_map (adele_map (l:B ring))
                  d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2)))
              (ring_matrix_map (adele_map (l:B ring))
                  y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,adele_ring k) (adele_map (k:A ring)) /\
    ring_homomorphism (l,adele_ring l) (adele_map (l:B ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
   (CONJUNCTS_THEN2 (LABEL_TAC "bc") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `sg:B->B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "gal" o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B
      ring`; `h:A->B`; `sg:B->B`; `w:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool))`]
    ORBA_IDELE_NORM_SIGMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `z = idelic_norm (k:A ring,l:B ring) h w` THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (z:(((A->complex)->complex) #
      ((A->bool)->(num->A->bool) # (num->A->bool)->bool)))` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `w:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))` o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `u = adele_transport (k:A ring,l:B ring) h z` THEN
  SUBGOAL_THEN `ring_unit (adele_ring l) (u:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool)))` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `adele_ring (l:B ring)`; `adele_map (l:B ring)`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(MATCH_MP ORBA_HOM th)) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["rc";"r1";"ri";"rm"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l) (sg:B->B) /\
    group_homomorphism
      (general_linear_group l:(B^2^2)group,general_linear_group l)
      (ring_matrix_map sg)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      REWRITE_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  ABBREV_TAC
   `nd = sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
           (extension_degree (k:A ring,l:B ring) h) (d:B^2^2)` THEN
  SUBGOAL_THEN `(nd:B^2^2) IN group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "nd" THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_map (adele_map (l:B ring)) d:(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) IN
       group_carrier (general_linear_group(adele_ring (l:B
       ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)group) /\
    (ring_matrix_map (adele_map (l:B ring)) y:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) IN
        group_carrier (general_linear_group(adele_ring (l:B
        ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)group) /\
    (ring_matrix_map (adele_map (l:B ring)) nd:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) IN
        group_carrier (general_linear_group(adele_ring (l:B
        ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)group)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group(adele_ring (l:B
       ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)group) (ring_matrix_map (adele_transport (l:B
       ring,l) sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
       (extension_degree (k:A ring,l:B ring) h) (ring_matrix_map (adele_map
       (l:B ring)) d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2) = (ring_matrix_map (adele_map (l:B ring))
       nd:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "nd" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SIGMA_NORM_POW_HOM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM); ALL_TAC] THEN
    X_GEN_TAC `m:B^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBA_MATRIX_MAP_COMMUTE THEN EXISTS_TAC `l:B ring` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "gal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group(adele_ring (l:B
       ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)group) (ring_matrix_map (adele_transport (l:B
       ring,l) sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
       (extension_degree (k:A ring,l:B ring) h) (ring_matrix_mul (adele_ring
       (l:B ring)) (ring_matrix_scalar (adele_ring (l:B ring)) w)
       (ring_matrix_map (adele_map (l:B ring)) d:(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)) =
    (ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_scalar (adele_ring
        (l:B ring)) u) (ring_matrix_map (adele_map (l:B ring))
        nd:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`adele_ring (l:B ring)`; `adele_transport (l:B ring,l)
         sg`; `(extension_degree (k:A ring,l:B ring) h)`;
      `w:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))`; `(ring_matrix_map (adele_map (l:B ring))
          d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)`] ORBA_SIGMA_NORM_POW_SCALAR) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring l) (ring_matrix_map (adele_map (l:B ring))
       d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2) /\
    ring_matrix (adele_ring l) (ring_matrix_map (adele_map (l:B ring))
        y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2) /\
    ring_matrix (adele_ring l) (ring_matrix_map (adele_map (l:B ring))
        nd:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2) /\
    ring_matrix (adele_ring l)
      (ring_matrix_inv (adele_ring l) (ring_matrix_map (adele_map (l:B ring))
          y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)) /\
    ring_matrix k (c:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
    THEN
    MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)`; `ring_matrix_scalar (adele_ring l)
         w:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2`;
      `(ring_matrix_map (adele_map (l:B ring)) d:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)`] GROUP_MUL) THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_map (adele_transport (k:A ring,l:B ring)
       h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
       (ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar (adele_ring
       (k:A ring)) z) (ring_matrix_map (adele_map (k:A ring))
       c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2)) =
    (ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_scalar (adele_ring
        (l:B ring)) u) ((ring_matrix_map (adele_transport (k:A ring,l:B ring)
        h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
        (ring_matrix_map (adele_map (k:A ring)) c:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `adele_ring (l:B ring)`;
      `adele_transport (k:A ring,l:B ring) h`;
      `ring_matrix_scalar (adele_ring k) z:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2`; `(ring_matrix_map (adele_map (k:A ring))
          c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)`]
     RING_MATRIX_MAP_MUL) THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_UNIT_IN_CARRIER] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "u" THEN
    MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_map (adele_transport (k:A ring,l:B ring)
       h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
       (ring_matrix_map (adele_map (k:A ring)) c:(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) =
    ring_matrix_mul (adele_ring l)
      (ring_matrix_inv (adele_ring l) (ring_matrix_map (adele_map (l:B ring))
          y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2))
      (ring_matrix_mul (adele_ring l) (ring_matrix_map (adele_map (l:B ring))
          nd:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2) (ring_matrix_map (adele_map (l:B ring))
          y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(ring_matrix_map (adele_map (l:B ring))
       (ring_matrix_map (h:A->B) c):(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ORBA_MATRIX_MAP_COMMUTE THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "bc" ACCEPT_TAC;
      ALL_TAC] THEN
    UNDISCH_THEN
     `ring_matrix_map (h:A->B) c =
      group_mul (general_linear_group l)
        (group_inv (general_linear_group l) y)
        (group_mul (general_linear_group l) (nd:B^2^2) y)`
     SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC ORBA_SCALAR_CONJ THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

(* ========================================================================= *)
(* Part V. The components of GL2 of the adeles of l over the places of k:    *)
(* the infinite part and, at a prime p of k, the semilocal component in GL2  *)
(* of the completion fibre (the product of the completions of l at the       *)
(* primes above p). Base change and the twist by sg in these components.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The infinite part of the transport of adeles along f is the transport of  *)
(* the infinite part. (The maps of are_matching_arch are these transports:   *)
(* INFINITE_ADELE_TRANSPORT_LAMBDA of FLT/cbd_orb_normclass.ml.)             *)
(* ------------------------------------------------------------------------- *)

let ORBA_ARCH_TRANSPORT = prove
 (`!(k:A ring) (l:B ring) (f:A->B) (x:(((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^N^M).
     ring_matrix_map FST (ring_matrix_map (adele_transport (k,l) f) x) =
     ring_matrix_map (infinite_adele_transport (k,l) f)
       (ring_matrix_map FST x)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; adele_transport]);;

(* ------------------------------------------------------------------------- *)
(* The semilocal component at p is the entrywise map of a continuous ring    *)
(* homomorphism of the adeles of l to the completion fibre at p              *)
(* (ORBM_ADELE_FIBRE_MAP of FLT/cbd_orb_measure.ml); so it is a continuous   *)
(* homomorphism of the groups GL2.                                           *)
(* ------------------------------------------------------------------------- *)

let ORBA_SEMILOCAL_COMPONENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
     (\x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2. (semilocal_component (k:A ring,l:B ring) h
         p (ring_matrix_map SND x))) =
     ring_matrix_map (\a. RESTRICTION (prime_fibre (k,l) h p) (SND a))`,
  REWRITE_TAC[FUN_EQ_THM; semilocal_component] THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; semilocal_eval]);;

let ORBA_SEMILOCAL_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
     ==> group_homomorphism ((general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group), (general_linear_group
         (completion_fibre (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool)
         # (num->B->bool)->bool)^2^2)group)) (\x. (semilocal_component (k:A
         ring,l:B ring) h p (ring_matrix_map SND x))) /\
         continuous_map ((general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology),
             (general_linear_topology (completion_fibre (k:A ring,l:B ring) h
             p) (product_topology (prime_fibre (k:A ring,l:B ring) h p) (\P.
             adic_completion_field_topology (ring_of_integers (l:B ring))
             P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology)) (\x. (semilocal_component
             (k:A ring,l:B ring) h p (ring_matrix_map SND x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBM_ADELE_FIBRE_MAP) THEN
  POP_ASSUM_LIST(fun ths -> MAP_EVERY ASSUME_TAC (rev ths)) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC o check (is_conj o concl))
  THEN STRIP_TAC THEN REWRITE_TAC[ORBA_SEMILOCAL_COMPONENT] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      SEMILOCAL_TOPOLOGY) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; topological_ring] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Base change and the twist in the semilocal components: the component at p *)
(* of the base change of x is the image of the component of x at p under the *)
(* map of the completion of k at p to the fibre; the component of the twist  *)
(* of x is the twist sigma_gl of the component of x.                         *)
(* ------------------------------------------------------------------------- *)

let ORBA_SEMILOCAL_BASECHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p (x:(((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
     ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
         ((ring_matrix_map (adele_transport (k:A ring,l:B ring)
         h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) x))) =
         (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
         p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) (local_at k p
         x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[semilocal_component; ORBA_LOCAL_AT] THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[semilocal_eval; adele_transport; completion_fibre_hom;
              finite_adele_transport; prime_fibre] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:B->bool` THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `prime_ideal (ring_of_integers l) (q:B->bool) /\
    IMAGE (h:A->B) p SUBSET q` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[]);;

let ORBA_SEMILOCAL_TWIST = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) p (x:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\ prime_ideal (ring_of_integers
         (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
     ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
         ((ring_matrix_map (adele_transport (l:B ring,l)
         sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) x))) =
         (sigma_gl (k:A ring,l:B ring) h p sg) (semilocal_component (k:A
         ring,l:B ring) h p (ring_matrix_map SND x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[semilocal_component; sigma_gl] THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[semilocal_eval; sigma_tensor; adele_transport;
              finite_adele_transport] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:B->bool` THEN
  REWRITE_TAC[RESTRICTION] THEN
  ASM_CASES_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p` THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
                 `q:B->bool`] GALOIS_PRIME_FIBRE_PREIMAGE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local homomorphisms: the twists are continuous endomorphisms of the   *)
(* local groups, the base change maps homomorphisms.                         *)
(* ------------------------------------------------------------------------- *)

let ORBA_SIGMA_GL_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\ prime_ideal (ring_of_integers
         (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
     ==> ring_homomorphism ((completion_fibre (k:A ring,l:B ring) h p),
         (completion_fibre (k:A ring,l:B ring) h p)) (sigma_tensor (k,l) h p
         sg) /\
         group_homomorphism ((general_linear_group (completion_fibre (k:A
             ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)group), (general_linear_group
             (completion_fibre (k:A ring,l:B ring) h
             p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group))
             (sigma_gl (k:A ring,l:B ring) h p sg) /\
         continuous_map ((general_linear_topology (completion_fibre (k:A
             ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
             ring) h p) (\P. adic_completion_field_topology (ring_of_integers
             (l:B ring)) P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology), (general_linear_topology
             (completion_fibre (k:A ring,l:B ring) h p) (product_topology
             (prime_fibre (k:A ring,l:B ring) h p) (\P.
             adic_completion_field_topology (ring_of_integers (l:B ring))
             P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology)) (sigma_gl (k:A ring,l:B ring)
             h p sg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    SIGMA_TENSOR_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ORBG_SIGMA_GL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `sg:B->B`] SIGMA_TENSOR_CONTINUOUS) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      SEMILOCAL_TOPOLOGY) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; topological_ring] THEN
    SIMP_TAC[]]);;

let ORBA_ARCH_TWIST_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (f:A->B).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) f
     ==> ring_homomorphism (infinite_adele_ring k,infinite_adele_ring l)
           (infinite_adele_transport (k,l) f) /\
         group_homomorphism ((general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group),
             (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group))
           (ring_matrix_map (infinite_adele_transport (k,l) f)) /\
         continuous_map ((general_linear_topology (infinite_adele_ring (k:A
             ring)) (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology),
             (general_linear_topology (infinite_adele_ring (l:B ring))
             (infinite_adele_topology (l:B
             ring)):(((B->complex)->complex)^2^2)topology))
           (ring_matrix_map (infinite_adele_transport (k,l) f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT)
  THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
    ASM_SIMP_TAC[REWRITE_RULE[topological_ring]
      TOPOLOGICAL_RING_INFINITE_ADELE_RING] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Part VI. Haar measures of twisted centralizers by transport, and ORB_     *)
(* ADELIC_COUPLED_EXISTS.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Transport of a Haar measure: G1, G2 topological groups, j a continuous    *)
(* homomorphism, H1 and H2 closed subgroups such that y^-1 H2 y = j(H1) and  *)
(* j is injective on H1. Then t -> y j(t) y^-1 is an isomorphism of          *)
(* topological groups from H1 onto H2 (open mapping theorem), the image of a *)
(* Haar measure of H1 is a Haar measure of H2, and the two are coupled in    *)
(* the sense of twisted_coupled.                                             *)
(* ------------------------------------------------------------------------- *)

let ORBA_HAAR_TRANSPORT = prove
 (`!(G1:A group) (tpa:A topology) (G2:B group) (tpb:B topology)
    (H1:A->bool) (H2:B->bool) (j:A->B) (y:B) (nu1:A measure_space).
     topological_group G2 tpb /\ hausdorff_space tpb /\
     locally_compact_space tpb /\ second_countable tpa /\
     group_homomorphism (G1,G2) j /\ continuous_map (tpa,tpb) j /\
     (!a b. a IN H1 /\ b IN H1 /\ j a = j b ==> a = b) /\
     H1 subgroup_of G1 /\ H2 subgroup_of G2 /\ closed_in tpb H2 /\
     y IN group_carrier G2 /\
     IMAGE (\t. group_mul G2 (group_inv G2 y) (group_mul G2 t y)) H2 =
     IMAGE j H1 /\
     haar_measure (subgroup_generated G1 H1) (subtopology tpa H1) nu1
     ==> (!t. t IN H1 ==> group_conjugation G2 y (j t) IN H2) /\
         haar_measure (subgroup_generated G2 H2) (subtopology tpb H2)
           (pushforward_measure (group_conjugation G2 y o j) H2 nu1) /\
         twisted_coupled G2 j y nu1
           (pushforward_measure (group_conjugation G2 y o j) H2 nu1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["tg";"hd";"lc";"sc";"hom";"cont";"inj";"s1";"s2";"cl";"y";"im";
           "haar"] (CONJUNCTS th))) THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM) THEN
  SUBGOAL_THEN
   `(!t:A. t IN H1 ==> t IN group_carrier G1) /\
    (!u:B. u IN H2 ==> u IN group_carrier G2)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "s1" MP_TAC THEN USE_THEN "s2" MP_TAC THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G1 (H1:A->bool)) = H1 /\
    group_carrier(subgroup_generated G2 (H2:B->bool)) = H2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:B. u IN group_carrier G2
          ==> group_conjugation G2 y
                (group_mul G2 (group_inv G2 y) (group_mul G2 u y)) = u /\
              group_mul G2 (group_inv G2 y)
                (group_mul G2 (group_conjugation G2 y u) y) = u /\
              group_conjugation G2 y u IN group_carrier G2`
  (LABEL_TAC "cc") THENL
   [X_GEN_TAC `u:B` THEN DISCH_TAC THEN REWRITE_TAC[group_conjugation] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN CONJ_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:A. t IN H1
          ==> ?u:B. u IN H2 /\
                    j t = group_mul G2 (group_inv G2 y) (group_mul G2 u y)`
  (LABEL_TAC "a1") THENL
   [X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    USE_THEN "im" (MP_TAC o SPEC `(j:A->B) t` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE] THEN DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:B. u IN H2
          ==> ?t:A. t IN H1 /\
                    group_mul G2 (group_inv G2 y) (group_mul G2 u y) = j t`
  (LABEL_TAC "a2") THENL
   [X_GEN_TAC `u:B` THEN DISCH_TAC THEN
    USE_THEN "im" (MP_TAC o
      SPEC `group_mul G2 (group_inv G2 y) (group_mul G2 (u:B) y)` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:A. t IN H1 ==> group_conjugation G2 y ((j:A->B) t) IN H2`
  (LABEL_TAC "into") THENL
   [X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    USE_THEN "a1" (MP_TAC o SPEC `t:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
    THEN USE_THEN "cc" (MP_TAC o SPEC `u:B`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:B. u IN H2 ==> ?t:A. t IN H1 /\ group_conjugation G2 y (j t) = u`
  (LABEL_TAC "onto") THENL
   [X_GEN_TAC `u:B` THEN DISCH_TAC THEN
    USE_THEN "a2" (MP_TAC o SPEC `u:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "cc" (MP_TAC o SPEC `u:B`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. a IN H1 /\ b IN H1 /\
            group_conjugation G2 y ((j:A->B) a) = group_conjugation G2 y (j b)
            ==> a = b`
  (LABEL_TAC "inj2") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(j:A->B) a IN group_carrier G2 /\ (j:A->B) b IN group_carrier G2`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G2 (group_inv G2 y)
        (group_mul G2 (group_conjugation G2 y ((j:A->B) a)) y)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `measure_carrier (nu1:A measure_space) = H1` ASSUME_TAC THENL
   [USE_THEN "haar" (MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    ASM_REWRITE_TAC[left_invariant_measure] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[twisted_coupled] THEN
    MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
    ASM_REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]] THEN
  MP_TAC(ISPECL
   [`subgroup_generated G1 (H1:A->bool)`;
    `subgroup_generated G2 (H2:B->bool)`;
    `subtopology tpa (H1:A->bool)`; `subtopology tpb (H2:B->bool)`;
    `group_conjugation G2 y o (j:A->B)`; `nu1:A measure_space`]
   HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
      (subgroup_generated G1 (H1:A->bool),subgroup_generated G2 (H2:B->bool))
      (group_conjugation G2 y o (j:A->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE;
                    o_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[group_conjugation] THEN
    SUBGOAL_THEN
     `(j:A->B) a IN group_carrier G2 /\ (j:A->B) b IN group_carrier G2`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    GROUP_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN
      USE_THEN "into" MP_TAC THEN USE_THEN "onto" MP_TAC THEN MESON_TAC[];
      REWRITE_TAC[o_THM] THEN USE_THEN "inj2" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group (subgroup_generated G2 (H2:B->bool))
      (subtopology tpb H2) /\
    topological_group (subgroup_generated G1 (H1:A->bool))
      (subtopology tpa H1) /\
    locally_compact_space (subtopology tpa (H1:A->bool)) /\
    hausdorff_space (subtopology tpa (H1:A->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_SUBGROUP THEN ASM_REWRITE_TAC[];
      USE_THEN "haar" (MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace (subtopology tpa (H1:A->bool)) = H1 /\
    topspace (subtopology tpb (H2:B->bool)) = H2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `topological_group (subgroup_generated G1 (H1:A->bool))
        (subtopology tpa H1)` THEN
    UNDISCH_TAC
     `topological_group (subgroup_generated G2 (H2:B->bool))
        (subtopology tpb H2)` THEN
    ASM_REWRITE_TAC[topological_group] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology tpa (H1:A->bool),subtopology tpb (H2:B->bool))
      (group_conjugation G2 y o (j:A->B))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                    o_THM] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `tpb:B topology` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
    MATCH_MP_TAC HOMEOMORPHIC_MAP_GROUP_CONJUGATION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated G1 (H1:A->bool)`;
    `subgroup_generated G2 (H2:B->bool)`;
    `subtopology tpa (H1:A->bool)`; `subtopology tpb (H2:B->bool)`;
    `group_conjugation G2 y o (j:A->B)`]
   GROUP_HOMOMORPHISM_OPEN_MAP_ONTO_OPEN_IMAGE) THEN
  SUBGOAL_THEN
   `IMAGE (group_conjugation G2 y o (j:A->B)) H1 = H2`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN
    USE_THEN "into" MP_TAC THEN USE_THEN "onto" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; HAUSDORFF_SPACE_SUBTOPOLOGY;
               LOCALLY_COMPACT_SPACE_CLOSED_SUBSET;
               SUBTOPOLOGY_SUBTOPOLOGY; INTER_IDEMPOT] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY_REFL] THEN
    USE_THEN "tg" (SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_group]) THEN
    ASM_REWRITE_TAC[SUBSET];
    STRIP_TAC] THEN
  MATCH_MP_TAC BIJECTIVE_OPEN_IMP_HOMEOMORPHIC_MAP THEN
  ASM_REWRITE_TAC[o_THM] THEN USE_THEN "inj2" MP_TAC THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The base change and the twist on GL2 of the adeles: continuous            *)
(* homomorphisms; the base change is injective.                              *)
(* ------------------------------------------------------------------------- *)

let ORBA_ADELIC_MAPS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h)
     ==> group_homomorphism ((general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group), (general_linear_group(adele_ring
         (l:B ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)) (ring_matrix_map (adele_transport
         (k:A ring,l:B ring) h):(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 ->
         (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2) /\
         continuous_map ((general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology),
             (general_linear_topology (adele_ring (l:B ring)) (adele_topology
             (l:B ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
             # (num->B->bool)->bool))^2^2)topology)) (ring_matrix_map
             (adele_transport (k:A ring,l:B ring) h):(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) /\
         group_homomorphism ((general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group),
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group)) (ring_matrix_map
             (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) /\
         continuous_map ((general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology),
             (general_linear_topology (adele_ring (l:B ring)) (adele_topology
             (l:B ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
             # (num->B->bool)->bool))^2^2)topology)) (ring_matrix_map
             (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) /\
         (!a b. a IN group_carrier (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) /\ b IN group_carrier
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) /\
                (ring_matrix_map (adele_transport (k:A ring,l:B ring)
                    h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
                    ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) a
                    = (ring_matrix_map (adele_transport (k:A ring,l:B ring)
                    h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
                    ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) b
                ==> a = b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `sg:B->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ring_automorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM)
   (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
               CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP;
               TOPSPACE_ADELE_TOPOLOGY; CONTINUOUS_MAP_ADELE_BASECHANGE] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_ring (l:B ring)`;
    `adele_transport (k:A ring,l:B ring) h`; `a:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2`;
    `b:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2`] RING_MATRIX_MAP_INJECTIVE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* ORB_ADELIC_COUPLED_EXISTS: the Haar measure of the twisted centralizer of *)
(* w d coupled to a given Haar measure of the centralizer of N(w) c is its   *)
(* image under t -> Y (base change of t) Y^-1.                               *)
(* ------------------------------------------------------------------------- *)

let ORB_ADELIC_COUPLED_EXISTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2) w
     nu1.
   cbd_cyclic_extension (k,l) h sg /\
   c IN gl2_elliptic_cell k /\ d IN group_carrier(general_linear_group
       l:(B^2^2)group) /\ y IN group_carrier(general_linear_group
       l:(B^2^2)group) /\
   (ring_matrix_map h:A^2^2->B^2^2) (c) =
     group_mul (general_linear_group l:(B^2^2)group) (group_inv
         (general_linear_group l:(B^2^2)group) (y))
       (group_mul (general_linear_group l:(B^2^2)group) (sigma_norm_pow
           (general_linear_group l:(B^2^2)group) (ring_matrix_map
           sg:B^2^2->B^2^2) (extension_degree(k,l) h) (d)) (y)) /\
   ring_unit (adele_ring l) w /\
   haar_measure
     (subgroup_generated (general_linear_group(adele_ring
         k):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group)
        (group_centralizer (general_linear_group(adele_ring
            k):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
            (num->A->bool)->bool))^2^2)group) {ring_matrix_mul (adele_ring k)
            (ring_matrix_scalar (adele_ring k) (idelic_norm (k,l) h w))
            ((ring_matrix_map (adele_map k) (c):((((A->complex)->complex) #
            ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)))}))
     (subtopology (general_linear_topology (adele_ring k) (adele_topology
         k):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)topology)
        (group_centralizer (general_linear_group(adele_ring
            k):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
            (num->A->bool)->bool))^2^2)group) {ring_matrix_mul (adele_ring k)
            (ring_matrix_scalar (adele_ring k) (idelic_norm (k,l) h w))
            ((ring_matrix_map (adele_map k) (c):((((A->complex)->complex) #
            ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)))})) nu1
   ==> ?nu2. haar_measure
               (subgroup_generated (general_linear_group(adele_ring
                   l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool))^2^2)group) {t | t IN group_carrier
                   (general_linear_group(adele_ring
                   l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool))^2^2)group) /\
          group_mul (general_linear_group(adele_ring
              l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) (group_mul
              (general_linear_group(adele_ring l):((((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group) t
              (ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring
              l) (w)) ((ring_matrix_map (adele_map l)
              (d):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2))))) (group_inv
              (general_linear_group(adele_ring l):((((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)
              ((ring_matrix_map (adele_transport (l,l) sg)) t)) =
              ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring l)
              (w)) ((ring_matrix_map (adele_map l)
              (d):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)))})
               (subtopology (general_linear_topology (adele_ring l)
                   (adele_topology l):((((B->complex)->complex) #
                   ((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool))^2^2)topology) {t | t IN group_carrier
                   (general_linear_group(adele_ring
                   l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool))^2^2)group) /\
          group_mul (general_linear_group(adele_ring
              l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) (group_mul
              (general_linear_group(adele_ring l):((((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group) t
              (ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring
              l) (w)) ((ring_matrix_map (adele_map l)
              (d):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2))))) (group_inv
              (general_linear_group(adele_ring l):((((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)
              ((ring_matrix_map (adele_transport (l,l) sg)) t)) =
              ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring l)
              (w)) ((ring_matrix_map (adele_map l)
              (d):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)))}) nu2 /\
             twisted_coupled (general_linear_group(adele_ring
                 l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                 (num->B->bool)->bool))^2^2)group) (ring_matrix_map
                 (adele_transport (k,l) h)) (ring_matrix_map (adele_map l)
                 (y):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                 (num->B->bool)->bool))^2^2)) nu1 nu2`,
  REWRITE_TAC[cbd_cyclic_extension] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBA_ELLIPTIC_REGULAR_SEMISIMPLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`; `w:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))`] ORBA_ADELIC_NCONJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:A^2^2`; `idelic_norm (k:A ring,l:B ring) h w`]
   ORBA_LOWER_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBA_ADELIC_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. a IN group_centralizer (general_linear_group(adele_ring (k:A
       ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2)group)
            {(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
                (adele_ring (k:A ring)) (idelic_norm (k:A ring,l:B ring) h w))
                (ring_matrix_map (adele_map (k:A ring))
                c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                (num->A->bool)->bool))^2^2))} /\
          b IN group_centralizer (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group)
            {(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
                (adele_ring (k:A ring)) (idelic_norm (k:A ring,l:B ring) h w))
                (ring_matrix_map (adele_map (k:A ring))
                c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                (num->A->bool)->bool))^2^2))} /\
          (ring_matrix_map (adele_transport (k:A ring,l:B ring)
              h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) a =
              (ring_matrix_map (adele_transport (k:A ring,l:B ring)
              h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) b
          ==> a = b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_centralizer; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` ORBA_ADELE_GL_TOPOLOGY) THEN
  MP_TAC(ISPEC `l:B ring` ORBA_ADELE_GL_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
       ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)group)`; `(general_linear_topology
       (adele_ring (l:B ring)) (adele_topology (l:B
       ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)topology)`; `(ring_matrix_map
       (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
       (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)`; `(ring_matrix_mul (adele_ring (l:B ring))
       (ring_matrix_scalar (adele_ring (l:B ring)) w) (ring_matrix_map
       (adele_map (l:B ring)) d:(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))`]
   TWISTED_CENTRALIZER_SUBGROUP_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar (adele_ring
        (k:A ring)) (idelic_norm (k:A ring,l:B ring) h w)) (ring_matrix_map
        (adele_map (k:A ring)) c:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))`;
    `(ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_scalar (adele_ring
        (l:B ring)) w) (ring_matrix_map (adele_map (l:B ring))
        d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2))`; `(ring_matrix_map (adele_map (l:B ring))
        y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)`]
   ORB_TWISTED_CENTRALIZER_ADELE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex) #
       ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2)group)`; `(general_linear_topology
       (adele_ring (k:A ring)) (adele_topology (k:A
       ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2)topology)`; `(general_linear_group(adele_ring
       (l:B ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)group)`; `(general_linear_topology
       (adele_ring (l:B ring)) (adele_topology (l:B
       ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)topology)`;
    `group_centralizer (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2)group)
       {(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
           (adele_ring (k:A ring)) (idelic_norm (k:A ring,l:B ring) h w))
           (ring_matrix_map (adele_map (k:A ring)) c:(((A->complex)->complex) #
           ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))}`;
    `{t | t IN group_carrier (general_linear_group(adele_ring (l:B
        ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)group) /\
          group_mul (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) (group_mul
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) t (ring_matrix_mul (adele_ring
              (l:B ring)) (ring_matrix_scalar (adele_ring (l:B ring)) w)
              (ring_matrix_map (adele_map (l:B ring))
              d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)))
            (group_inv (general_linear_group(adele_ring (l:B
                ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2)group) ((ring_matrix_map
                (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
                ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
                (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2) t)) = (ring_matrix_mul (adele_ring
                (l:B ring)) (ring_matrix_scalar (adele_ring (l:B ring)) w)
                (ring_matrix_map (adele_map (l:B ring))
                d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2))}`;
    `(ring_matrix_map (adele_transport (k:A ring,l:B ring)
        h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
        ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)`; `(ring_matrix_map (adele_map (l:B ring))
        y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)`; `nu1:((((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)measure_space`]
   ORBA_HAAR_TRANSPORT) THEN
  ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC (rand(concl(CONJUNCT1(CONJUNCT2 th)))) THEN
    REWRITE_TAC[CONJUNCT2 th]));;

(* ========================================================================= *)
(* Part VII. ORB_ADELIC_EXISTS.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Tools: commutativity passes from H1 to H2 when y^-1 H2 y = j(H1); the     *)
(* support of a function that vanishes outside a compact set has compact     *)
(* closure; a norm representative gives a conjugator in the form of nconj.   *)
(* ------------------------------------------------------------------------- *)

let ORBA_ABELIAN_TRANSFER = prove
 (`!(G1:A group) (G2:B group) (j:A->B) (H1:A->bool) (H2:B->bool) (y:B).
     group_homomorphism (G1,G2) j /\
     H1 SUBSET group_carrier G1 /\ H2 SUBSET group_carrier G2 /\
     y IN group_carrier G2 /\
     (!a b. a IN H1 /\ b IN H1 ==> group_mul G1 a b = group_mul G1 b a) /\
     IMAGE (\t. group_mul G2 (group_inv G2 y) (group_mul G2 t y)) H2 =
     IMAGE j H1
     ==> !u v. u IN H2 /\ v IN H2 ==> group_mul G2 u v = group_mul G2 v u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["hom";"s1";"s2";"y";"comm";"im"] (CONJUNCTS th))) THEN
  USE_THEN "hom" (LABEL_TAC "hm" o last o CONJUNCTS o MATCH_MP ORBA_HOM) THEN
  SUBGOAL_THEN
   `!u:B. u IN H2
          ==> u IN group_carrier G2 /\
              ?a:A. a IN H1 /\ a IN group_carrier G1 /\
                    group_mul G2 (group_inv G2 y) (group_mul G2 u y) = j a`
  (LABEL_TAC "rep") THENL
   [X_GEN_TAC `u:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "s2" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "im" (MP_TAC o
      SPEC `group_mul G2 (group_inv G2 y) (group_mul G2 (u:B) y)` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "s1" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:B`; `v:B`] THEN STRIP_TAC THEN
  USE_THEN "rep" (MP_TAC o SPEC `v:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  USE_THEN "rep" (MP_TAC o SPEC `u:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `group_mul G1 (a:A) b = group_mul G1 b a` ASSUME_TAC THENL
   [USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G2 ((j:A->B) a) (j b) = group_mul G2 (j b) (j a)`
  MP_TAC THENL
   [REMOVE_THEN "hm" (fun th ->
      MP_TAC(SPECL [`a:A`; `b:A`] th) THEN
      MP_TAC(SPECL [`b:A`; `a:A`] th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN
   `group_mul G2 (group_inv G2 y) (group_mul G2 (u:B) y) = (j:A->B) a`
   (SUBST1_TAC o SYM) THEN
  UNDISCH_THEN
   `group_mul G2 (group_inv G2 y) (group_mul G2 (v:B) y) = (j:A->B) b`
   (SUBST1_TAC o SYM) THEN
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The adelic setting of a norm pair: the elements, the maps, the two        *)
(* centralizers (closed, abelian, conjugate under the base change).          *)
(* ------------------------------------------------------------------------- *)

let ORBA_ADELIC_SETUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) (y:B^2^2)
    w.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_matrix_map h c =
     group_mul (general_linear_group l) (group_inv (general_linear_group l) y)
       (group_mul (general_linear_group l)
          (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
             (extension_degree (k:A ring,l:B ring) h) d) y) /\
     ring_unit (adele_ring l) w
     ==> ring_unit (adele_ring k) (idelic_norm (k,l) h w) /\
         (ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
             (adele_ring (k:A ring)) (idelic_norm (k,l) h w)) (ring_matrix_map
             (adele_map (k:A ring)) c:(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)) IN
             group_carrier (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) /\
         gl2_regular_semisimple (adele_ring k)
           (ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
               (adele_ring (k:A ring)) (idelic_norm (k,l) h w))
               (ring_matrix_map (adele_map (k:A ring))
               c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2)) /\
         (ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_scalar
             (adele_ring (l:B ring)) w) (ring_matrix_map (adele_map (l:B ring))
             d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)) IN group_carrier
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) /\
         (ring_matrix_map (adele_map (l:B ring)) y:(((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) IN
             group_carrier (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) /\
         (ring_matrix_map (adele_transport (k:A ring,l:B ring)
             h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
             (ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
             (adele_ring (k:A ring)) (idelic_norm (k,l) h w)) (ring_matrix_map
             (adele_map (k:A ring)) c:(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)) =
         group_mul (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) (group_inv
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) (ring_matrix_map (adele_map (l:B
             ring)) y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2))
           (group_mul (general_linear_group(adele_ring (l:B
               ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool))^2^2)group)
              (sigma_norm_pow (general_linear_group(adele_ring (l:B
                  ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool))^2^2)group) (ring_matrix_map
                  (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
                  ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
                  (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2) (extension_degree (k:A ring,l:B
                  ring) h) (ring_matrix_mul (adele_ring (l:B ring))
                  (ring_matrix_scalar (adele_ring (l:B ring)) w)
                  (ring_matrix_map (adele_map (l:B ring))
                  d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2)))
              (ring_matrix_map (adele_map (l:B ring))
                  y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2)) /\
         group_homomorphism ((general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group),
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group)) (ring_matrix_map
             (adele_transport (k:A ring,l:B ring) h):(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) /\
         continuous_map ((general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology),
             (general_linear_topology (adele_ring (l:B ring)) (adele_topology
             (l:B ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
             # (num->B->bool)->bool))^2^2)topology)) (ring_matrix_map
             (adele_transport (k:A ring,l:B ring) h):(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) /\
         group_homomorphism ((general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group),
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group)) (ring_matrix_map
             (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) /\
         continuous_map ((general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology),
             (general_linear_topology (adele_ring (l:B ring)) (adele_topology
             (l:B ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
             # (num->B->bool)->bool))^2^2)topology)) (ring_matrix_map
             (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) /\
         {t | t IN group_carrier (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) /\
              group_mul (general_linear_group(adele_ring (l:B
                  ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool))^2^2)group) (group_mul
                  (general_linear_group(adele_ring (l:B
                  ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool))^2^2)group) t (ring_matrix_mul
                  (adele_ring (l:B ring)) (ring_matrix_scalar (adele_ring (l:B
                  ring)) w) (ring_matrix_map (adele_map (l:B ring))
                  d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2)))
                (group_inv (general_linear_group(adele_ring (l:B
                    ring)):((((B->complex)->complex) #
                    ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2)group) ((ring_matrix_map
                    (adele_transport (l:B ring,l) sg):(((B->complex)->complex)
                    # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2
                    -> (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2) t)) = (ring_matrix_mul
                    (adele_ring (l:B ring)) (ring_matrix_scalar (adele_ring
                    (l:B ring)) w) (ring_matrix_map (adele_map (l:B ring))
                    d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2))}
         subgroup_of (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) /\
         closed_in (general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology)
          {t | t IN group_carrier (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) /\
               group_mul (general_linear_group(adele_ring (l:B
                   ring)):((((B->complex)->complex) #
                   ((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool))^2^2)group) (group_mul
                   (general_linear_group(adele_ring (l:B
                   ring)):((((B->complex)->complex) #
                   ((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool))^2^2)group) t (ring_matrix_mul
                   (adele_ring (l:B ring)) (ring_matrix_scalar (adele_ring (l:B
                   ring)) w) (ring_matrix_map (adele_map (l:B ring))
                   d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool))^2^2)))
                 (group_inv (general_linear_group(adele_ring (l:B
                     ring)):((((B->complex)->complex) #
                     ((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool))^2^2)group) ((ring_matrix_map
                     (adele_transport (l:B ring,l) sg):(((B->complex)->complex)
                     # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2
                     -> (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool))^2^2) t)) = (ring_matrix_mul
                     (adele_ring (l:B ring)) (ring_matrix_scalar (adele_ring
                     (l:B ring)) w) (ring_matrix_map (adele_map (l:B ring))
                     d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool))^2^2))} /\
         IMAGE (\t. group_mul (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) (group_inv
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) (ring_matrix_map (adele_map (l:B
             ring)) y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2))
                      (group_mul (general_linear_group(adele_ring (l:B
                          ring)):((((B->complex)->complex) #
                          ((B->bool)->(num->B->bool) #
                          (num->B->bool)->bool))^2^2)group) t (ring_matrix_map
                          (adele_map (l:B ring)) y:(((B->complex)->complex) #
                          ((B->bool)->(num->B->bool) #
                          (num->B->bool)->bool))^2^2)))
          {t | t IN group_carrier (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) /\
               group_mul (general_linear_group(adele_ring (l:B
                   ring)):((((B->complex)->complex) #
                   ((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool))^2^2)group) (group_mul
                   (general_linear_group(adele_ring (l:B
                   ring)):((((B->complex)->complex) #
                   ((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool))^2^2)group) t (ring_matrix_mul
                   (adele_ring (l:B ring)) (ring_matrix_scalar (adele_ring (l:B
                   ring)) w) (ring_matrix_map (adele_map (l:B ring))
                   d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool))^2^2)))
                 (group_inv (general_linear_group(adele_ring (l:B
                     ring)):((((B->complex)->complex) #
                     ((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool))^2^2)group) ((ring_matrix_map
                     (adele_transport (l:B ring,l) sg):(((B->complex)->complex)
                     # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2
                     -> (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool))^2^2) t)) = (ring_matrix_mul
                     (adele_ring (l:B ring)) (ring_matrix_scalar (adele_ring
                     (l:B ring)) w) (ring_matrix_map (adele_map (l:B ring))
                     d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool))^2^2))} =
         IMAGE (ring_matrix_map (adele_transport (k:A ring,l:B ring)
             h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
          (group_centralizer (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group)
             {(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
                 (adele_ring (k:A ring)) (idelic_norm (k,l) h w))
                 (ring_matrix_map (adele_map (k:A ring))
                 c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                 (num->A->bool)->bool))^2^2))}) /\
         (!a b. a IN group_centralizer (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group)
                  {(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
                      (adele_ring (k:A ring)) (idelic_norm (k,l) h w))
                      (ring_matrix_map (adele_map (k:A ring))
                      c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                      (num->A->bool)->bool))^2^2))} /\
                b IN group_centralizer (general_linear_group(adele_ring (k:A
                    ring)):((((A->complex)->complex) #
                    ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2)group)
                  {(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
                      (adele_ring (k:A ring)) (idelic_norm (k,l) h w))
                      (ring_matrix_map (adele_map (k:A ring))
                      c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                      (num->A->bool)->bool))^2^2))}
                ==> group_mul (general_linear_group(adele_ring (k:A
                    ring)):((((A->complex)->complex) #
                    ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2)group) a b = group_mul
                    (general_linear_group(adele_ring (k:A
                    ring)):((((A->complex)->complex) #
                    ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2)group) b a) /\
         (!u v. u IN {t | t IN group_carrier (general_linear_group(adele_ring
             (l:B ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
             # (num->B->bool)->bool))^2^2)group) /\
                          group_mul (general_linear_group(adele_ring (l:B
                              ring)):((((B->complex)->complex) #
                              ((B->bool)->(num->B->bool) #
                              (num->B->bool)->bool))^2^2)group)
                            (group_mul (general_linear_group(adele_ring (l:B
                                ring)):((((B->complex)->complex) #
                                ((B->bool)->(num->B->bool) #
                                (num->B->bool)->bool))^2^2)group) t
                                (ring_matrix_mul (adele_ring (l:B ring))
                                (ring_matrix_scalar (adele_ring (l:B ring)) w)
                                (ring_matrix_map (adele_map (l:B ring))
                                d:(((B->complex)->complex) #
                                ((B->bool)->(num->B->bool) #
                                (num->B->bool)->bool))^2^2)))
                            (group_inv (general_linear_group(adele_ring (l:B
                                ring)):((((B->complex)->complex) #
                                ((B->bool)->(num->B->bool) #
                                (num->B->bool)->bool))^2^2)group)
                                ((ring_matrix_map (adele_transport (l:B ring,l)
                                sg):(((B->complex)->complex) #
                                ((B->bool)->(num->B->bool) #
                                (num->B->bool)->bool))^2^2 ->
                                (((B->complex)->complex) #
                                ((B->bool)->(num->B->bool) #
                                (num->B->bool)->bool))^2^2) t)) =
                          (ring_matrix_mul (adele_ring (l:B ring))
                              (ring_matrix_scalar (adele_ring (l:B ring)) w)
                              (ring_matrix_map (adele_map (l:B ring))
                              d:(((B->complex)->complex) #
                              ((B->bool)->(num->B->bool) #
                              (num->B->bool)->bool))^2^2))} /\
                v IN {t | t IN group_carrier (general_linear_group(adele_ring
                    (l:B ring)):((((B->complex)->complex) #
                    ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2)group) /\
                          group_mul (general_linear_group(adele_ring (l:B
                              ring)):((((B->complex)->complex) #
                              ((B->bool)->(num->B->bool) #
                              (num->B->bool)->bool))^2^2)group)
                            (group_mul (general_linear_group(adele_ring (l:B
                                ring)):((((B->complex)->complex) #
                                ((B->bool)->(num->B->bool) #
                                (num->B->bool)->bool))^2^2)group) t
                                (ring_matrix_mul (adele_ring (l:B ring))
                                (ring_matrix_scalar (adele_ring (l:B ring)) w)
                                (ring_matrix_map (adele_map (l:B ring))
                                d:(((B->complex)->complex) #
                                ((B->bool)->(num->B->bool) #
                                (num->B->bool)->bool))^2^2)))
                            (group_inv (general_linear_group(adele_ring (l:B
                                ring)):((((B->complex)->complex) #
                                ((B->bool)->(num->B->bool) #
                                (num->B->bool)->bool))^2^2)group)
                                ((ring_matrix_map (adele_transport (l:B ring,l)
                                sg):(((B->complex)->complex) #
                                ((B->bool)->(num->B->bool) #
                                (num->B->bool)->bool))^2^2 ->
                                (((B->complex)->complex) #
                                ((B->bool)->(num->B->bool) #
                                (num->B->bool)->bool))^2^2) t)) =
                          (ring_matrix_mul (adele_ring (l:B ring))
                              (ring_matrix_scalar (adele_ring (l:B ring)) w)
                              (ring_matrix_map (adele_map (l:B ring))
                              d:(((B->complex)->complex) #
                              ((B->bool)->(num->B->bool) #
                              (num->B->bool)->bool))^2^2))}
                ==> group_mul (general_linear_group(adele_ring (l:B
                    ring)):((((B->complex)->complex) #
                    ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2)group) u v = group_mul
                    (general_linear_group(adele_ring (l:B
                    ring)):((((B->complex)->complex) #
                    ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2)group) v u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBA_ELLIPTIC_REGULAR_SEMISIMPLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`; `w:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))`] ORBA_ADELIC_NCONJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:A^2^2`; `idelic_norm (k:A ring,l:B ring) h w`]
   ORBA_LOWER_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBA_ADELIC_MAPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(funpow 4 CONJUNCT2 th) THEN
    MAP_EVERY ASSUME_TAC (map (fun i -> el i (CONJUNCTS th)) [0;1;2;3])) THEN
  MP_TAC(ISPEC `l:B ring` ORBA_ADELE_GL_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
       ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)group)`; `(general_linear_topology
       (adele_ring (l:B ring)) (adele_topology (l:B
       ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)topology)`; `(ring_matrix_map
       (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
       (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)`; `(ring_matrix_mul (adele_ring (l:B ring))
       (ring_matrix_scalar (adele_ring (l:B ring)) w) (ring_matrix_map
       (adele_map (l:B ring)) d:(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))`]
   TWISTED_CENTRALIZER_SUBGROUP_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar (adele_ring
        (k:A ring)) (idelic_norm (k:A ring,l:B ring) h w)) (ring_matrix_map
        (adele_map (k:A ring)) c:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))`;
    `(ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_scalar (adele_ring
        (l:B ring)) w) (ring_matrix_map (adele_map (l:B ring))
        d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2))`; `(ring_matrix_map (adele_map (l:B ring))
        y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)`]
   ORB_TWISTED_CENTRALIZER_ADELE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
        (adele_ring (k:A ring)) (idelic_norm (k:A ring,l:B ring) h w))
        (ring_matrix_map (adele_map (k:A ring)) c:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))` THEN
    ASM_REWRITE_TAC[GSYM gl2_regular_semisimple];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex) #
       ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2)group)`; `(general_linear_group(adele_ring
       (l:B ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)group)`; `(ring_matrix_map (adele_transport
       (k:A ring,l:B ring) h):(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 ->
       (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)`;
    `group_centralizer (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2)group)
       {(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
           (adele_ring (k:A ring)) (idelic_norm (k:A ring,l:B ring) h w))
           (ring_matrix_map (adele_map (k:A ring)) c:(((A->complex)->complex) #
           ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))}`;
    `{t | t IN group_carrier (general_linear_group(adele_ring (l:B
        ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)group) /\
          group_mul (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) (group_mul
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) t (ring_matrix_mul (adele_ring
              (l:B ring)) (ring_matrix_scalar (adele_ring (l:B ring)) w)
              (ring_matrix_map (adele_map (l:B ring))
              d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)))
            (group_inv (general_linear_group(adele_ring (l:B
                ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2)group) ((ring_matrix_map
                (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
                ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
                (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2) t)) = (ring_matrix_mul (adele_ring
                (l:B ring)) (ring_matrix_scalar (adele_ring (l:B ring)) w)
                (ring_matrix_map (adele_map (l:B ring))
                d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2))}`;
    `(ring_matrix_map (adele_map (l:B ring)) y:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)`] ORBA_ABELIAN_TRANSFER) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER] THEN
  SIMP_TAC[SUBSET; IN_ELIM_THM]);;

(* ========================================================================= *)
(* Part VIII. The abstract theorem on a (twisted) orbital integral over a    *)
(* group with components: either one local factor vanishes on its whole      *)
(* twisted orbit and the integral is 0, or local twisted section functions   *)
(* exist at all places and the integral is c times the product of the local  *)
(* integrals. Twisted centralizers in the form t d s(t)^-1 = d.              *)
(* ========================================================================= *)

(* The twisted orbit map is invariant under the twisted centralizer.         *)

let ORBA_ORBIT_TRANSLATE = prove
 (`!(G:A group) (s:A->A) (d:A) t x.
     group_homomorphism (G,G) s /\ d IN group_carrier G /\
     t IN group_carrier G /\
     group_mul G (group_mul G t d) (group_inv G (s t)) = d /\
     x IN group_carrier G
     ==> group_mul G (group_inv G (group_mul G t x))
           (group_mul G d (s (group_mul G t x))) =
         group_mul G (group_inv G x) (group_mul G d (s x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM) THEN
  SUBGOAL_THEN `(s:A->A) t IN group_carrier G /\ s x IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->A) (group_mul G t x) = group_mul G (s t) (s x)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `group_mul G (group_mul G t d) (group_inv G ((s:A->A) t)) = d` THEN
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* Extraction: a twisted section function of G gives one of a component Ga,  *)
(* if every point of Ga with nonvanishing local test function lifts to a     *)
(* point of G with nonvanishing test function (the image of the support of   *)
(* the given section function is a compact set of representatives).          *)
(* ------------------------------------------------------------------------- *)

let ORBA_LOCAL_SECTION_EXISTS = prove
 (`!(G:X group) (top:X topology) (s:X->X) (d:X) (nu:X measure_space)
    (psi:X->real^N) (wg:X->real) (H:X->bool)
    (Ga:Y group) (topa:Y topology) (sa:Y->Y) (da:Y) (nua:Y measure_space)
    (psia:Y->real^M) (Ha:Y->bool) (pa:X->Y).
     H subgroup_of G /\ measure_carrier nu = H /\
     topspace top = group_carrier G /\
     twisted_section_fn_on G top s d nu psi wg /\
     topological_group Ga topa /\ hausdorff_space topa /\
     locally_compact_space topa /\ second_countable topa /\
     Ha subgroup_of Ga /\ closed_in topa Ha /\
     (!x y. x IN Ha /\ y IN Ha ==> group_mul Ga x y = group_mul Ga y x) /\
     haar_measure (subgroup_generated Ga Ha) (subtopology topa Ha) nua /\
     group_homomorphism (G,Ga) pa /\ continuous_map (top,topa) pa /\
     (!t. t IN H ==> pa t IN Ha) /\
     (!y. y IN group_carrier Ga /\
          ~(psia (group_mul Ga (group_inv Ga y) (group_mul Ga da (sa y))) = vec
              0)
          ==> ?x. x IN group_carrier G /\ pa x = y /\
                  ~(psi (group_mul G (group_inv G x) (group_mul G d (s x))) =
                      vec 0))
     ==> ?wa. twisted_section_fn_on Ga topa sa da nua psia wa`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["hs";"mc";"ts";"wg";"tga";"hda";"lca";"sca";"has";"hac";"hab";
           "haar";"hom";"cont";"ph";"lift"] (CONJUNCTS th))) THEN
  MATCH_MP_TAC TWISTED_SECTION_FN_ON_EXISTS_LOCALLY_COMPACT THEN
  MAP_EVERY EXISTS_TAC
   [`Ha:Y->bool`;
    `IMAGE (pa:X->Y) (top closure_of {z | ~((wg:X->real) z = &0)})`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:X topology` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "wg" (MP_TAC o GEN_REWRITE_RULE I [twisted_section_fn_on]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:Y` THEN STRIP_TAC THEN
  USE_THEN "lift" (MP_TAC o SPEC `y:Y`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:X` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`G:X group`; `top:X topology`; `s:X->X`; `d:X`; `nu:X measure_space`;
    `psi:X->real^N`; `wg:X->real`; `H:X->bool`; `x:X`]
   TWISTED_SECTION_FN_ON_IMP_SETMUL_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:X` (X_CHOOSE_THEN `x1:X` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`(pa:X->Y) t`; `(pa:X->Y) x1`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ph" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x1:X` THEN ASM_REWRITE_TAC[];
    UNDISCH_THEN `(pa:X->Y) x = y` (SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `x:X = group_mul G t x1` SUBST1_TAC THEN
    USE_THEN "hom" (MATCH_MP_TAC o last o CONJUNCTS o MATCH_MP ORBA_HOM) THEN
    CONJ_TAC THENL
     [USE_THEN "hs" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of])
      THEN REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "ts" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_TOPSPACE) THEN
      EXISTS_TAC `{z | ~((wg:X->real) z = &0)}` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Where the test function does not vanish, the point can be moved by the    *)
(* twisted centralizer into the set U on which the test function is the      *)
(* product of the local ones; there no local factor vanishes.                *)
(* ------------------------------------------------------------------------- *)

let ORBA_GOOD_NONVANISHING = prove
 (`!(G:X group) (s:X->X) (d:X) (psi:X->complex) (H:X->bool)
    (Ga:Y group) (sa:Y->Y) (da:Y) (psia:Y->complex)
    (Gl:P->Z group) (sl:P->Z->Z) (dl:P->Z) (psil:P->Z->complex)
    (sx:P->bool) (pa:X->Y) (pl:P->X->Z) (U:X->bool) (x:X).
     FINITE sx /\ group_homomorphism (G,G) s /\ d IN group_carrier G /\
     H = {t | t IN group_carrier G /\ group_mul G (group_mul G t d) (group_inv
         G (s t)) = d} /\
     (!x. x IN group_carrier G /\ x IN U
          ==> psi (group_mul G (group_inv G x) (group_mul G d (s x))) =
              psia (group_mul Ga (group_inv Ga (pa x)) (group_mul Ga da (sa (pa
                  x)))) *
              cproduct sx
               (\p. psil p (group_mul (Gl p) (group_inv (Gl p) (pl p x))
                   (group_mul (Gl p) (dl p) ((sl p) (pl p x)))))) /\
     (!x. x IN group_carrier G /\ ~(psi (group_mul G (group_inv G x) (group_mul
         G d (s x))) = vec 0)
          ==> ?t0 x1. t0 IN H /\ x1 IN group_carrier G /\ x1 IN U /\
                      x = group_mul G t0 x1) /\
     x IN group_carrier G /\ ~(psi (group_mul G (group_inv G x) (group_mul G d
         (s x))) = vec 0)
     ==> ?t0 x1. t0 IN H /\ x1 IN group_carrier G /\ x1 IN U /\
                 x = group_mul G t0 x1 /\
                 ~(psia (group_mul Ga (group_inv Ga (pa x1)) (group_mul Ga da
                     (sa (pa x1)))) = vec 0) /\
                 !p. p IN sx
                     ==> ~(psil p (group_mul (Gl p) (group_inv (Gl p) (pl p
                         x1)) (group_mul (Gl p) (dl p) ((sl p) (pl p x1)))) =
                           vec 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["fin";"hom";"d";"heq";"fact";"good";"x";"nz"] (CONJUNCTS th))) THEN
  REMOVE_THEN "heq" SUBST_ALL_TAC THEN
  USE_THEN "good" (MP_TAC o SPEC `x:X`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t0:X` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x1:X` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_THEN `x:X = group_mul G t0 x1` SUBST_ALL_TAC THEN
  REMOVE_THEN "nz" MP_TAC THEN
  MP_TAC(ISPECL [`G:X group`; `s:X->X`; `d:X`; `t0:X`; `x1:X`]
    ORBA_ORBIT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "fact" (MP_TAC o SPEC `x1:X`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE; CPRODUCT_EQ_0; DE_MORGAN_THM;
               NOT_EXISTS_THM] THEN
  MESON_TAC[]);;

(* A component map that commutes with the twists sends the twisted           *)
(* centralizer of d into the twisted centralizer of the image of d.          *)

let ORBA_CENTRALIZER_IMAGE = prove
 (`!(G:X group) (s:X->X) (d:X) (Ga:Y group) (sa:Y->Y) (da:Y) (pa:X->Y) t.
     group_homomorphism (G,G) s /\ d IN group_carrier G /\
     group_homomorphism (G,Ga) pa /\ pa d = da /\
     (!x. x IN group_carrier G ==> pa (s x) = sa (pa x)) /\
     t IN {t | t IN group_carrier G /\ group_mul G (group_mul G t d) (group_inv
         G (s t)) = d}
     ==> pa t IN {t | t IN group_carrier Ga /\ group_mul Ga (group_mul Ga t da)
         (group_inv Ga (sa t)) = da}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["hs";"d";"hp";"pd";"comm";"t";"teq"] (CONJUNCTS th))) THEN
  REMOVE_THEN "pd" (SUBST_ALL_TAC o SYM) THEN
  USE_THEN "hp" (STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM) THEN
  USE_THEN "hs" (ASSUME_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
  SUBGOAL_THEN `(s:X->X) t IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(sa:Y->Y) ((pa:X->Y) t) = pa ((s:X->X) t)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "comm" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "teq" (fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The integrability of the integrand of a twisted orbital integral and the  *)
(* uniqueness of the integral, with the twisted centralizer in the form      *)
(* t d s(t)^-1 = d (the theorems of the tree and of Part I have the form     *)
(* x^-1 d s(x) = d). The hypotheses are in the order of the local            *)
(* hypotheses of the theorem below.                                          *)
(* ------------------------------------------------------------------------- *)

let ORBA_SECTION_INTEGRABLE = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (mg:A measure_space)
    (nu:A measure_space) (psi:A->complex) (w:A->real).
     topological_group G top /\ hausdorff_space top /\
     locally_compact_space top /\ second_countable top /\
     group_homomorphism (G,G) s /\ continuous_map (top,top) s /\
     d IN group_carrier G /\ haar_measure G top mg /\
     (!x y. x IN {t | t IN group_carrier G /\ group_mul G (group_mul G t d)
         (group_inv G (s t)) = d} /\ y IN {t | t IN group_carrier G /\
         group_mul G (group_mul G t d) (group_inv G (s t)) = d}
            ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated G {t | t IN group_carrier G /\ group_mul
         G (group_mul G t d) (group_inv G (s t)) = d})
       (subtopology top {t | t IN group_carrier G /\ group_mul G (group_mul G t
           d) (group_inv G (s t)) = d}) nu /\
     borel_measurable_map (top,euclidean) psi /\
     (?bd. !x. x IN group_carrier G ==> norm(psi x) <= bd) /\
     twisted_section_fn_on G top s d nu psi w
     ==> borel_measurable_map (top,euclidean)
           (\x. w x % psi (group_mul G (group_inv G x) (group_mul G d (s x))))
               /\
         measure_integrable mg (\x. w x % psi (group_mul G (group_inv G x)
             (group_mul G d (s x))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`]
    TWISTED_CENTRALIZER_INV_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  MATCH_MP_TAC TWISTED_SECTION_FN_ON_INTEGRABLE THEN
  EXISTS_TAC `nu:A measure_space` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let ORBA_ORBITAL_UNIQUE = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (mg:A measure_space)
    (nu:A measure_space) (psi:A->complex) v1 v2.
     topological_group G top /\ hausdorff_space top /\
     locally_compact_space top /\ second_countable top /\
     group_homomorphism (G,G) s /\ continuous_map (top,top) s /\
     d IN group_carrier G /\ haar_measure G top mg /\
     (!x y. x IN {t | t IN group_carrier G /\ group_mul G (group_mul G t d)
         (group_inv G (s t)) = d} /\ y IN {t | t IN group_carrier G /\
         group_mul G (group_mul G t d) (group_inv G (s t)) = d}
            ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated G {t | t IN group_carrier G /\ group_mul
         G (group_mul G t d) (group_inv G (s t)) = d})
       (subtopology top {t | t IN group_carrier G /\ group_mul G (group_mul G t
           d) (group_inv G (s t)) = d}) nu /\
     borel_measurable_map (top,euclidean) psi /\
     (?bd. !x. x IN group_carrier G ==> norm(psi x) <= bd) /\
     is_twisted_orbital_integral_on G top s d mg nu psi v1 /\
     is_twisted_orbital_integral_on G top s d mg nu psi v2
     ==> v1 = v2`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`]
    TWISTED_CENTRALIZER_INV_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `s:A->A`; `d:A`; `mg:A measure_space`;
    `nu:A measure_space`; `psi:A->complex`; `v1:complex`; `v2:complex`]
   IS_TWISTED_ORBITAL_INTEGRAL_ON_UNIQUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The theorem. Its hypotheses, in this order (labels of the proof): the     *)
(* group G with its twist, measures and test function, and the orbital       *)
(* integral v; the same data for the component Ga; for the components Gl p,  *)
(* p in the finite set sx; the component maps pa, pl p, the set U; compact   *)
(* boxes, gluing, the two product formulas, the factorization of the test    *)
(* function on U, and the reduction to U modulo the twisted centralizer.     *)
(* ------------------------------------------------------------------------- *)

let ORBA_PRODUCT_ORBITAL =
  let labels =
   ["fin";"tg";"hd";"lc";"sc";"hs";"cs";"d";"hmg";"hab";"hnu";"bpsi";"bd";
    "orb";"tga";"hda";"lca";"sca";"hsa";"csa";"da";"hmga";"haba";"hnua";
    "bpsia";"bda";"loc";"hpa";"cpa";"pad";"pas";"ploc";"usub";"uopen";"box";
    "glue";"p1";"p2";"fact";"good"] in
  let setup_tac =
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th) (zip labels (CONJUNCTS th)))
    THEN
    USE_THEN "tg" (LABEL_TAC "ts" o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_group]) THEN
    MP_TAC(ISPECL [`G:X group`; `top:X topology`; `s:X->X`; `d:X`]
      TWISTED_CENTRALIZER_SUBGROUP_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hsub") (LABEL_TAC "hcl")) THEN
    SUBGOAL_THEN
     `measure_carrier (nu:X measure_space) = {t | t IN group_carrier G /\
         group_mul G (group_mul G t d) (group_inv G (s t)) = d} /\
      measure_carrier (mg:X measure_space) = group_carrier G`
    (CONJUNCTS_THEN2 (LABEL_TAC "mc") (LABEL_TAC "mcg")) THENL
     [CONJ_TAC THENL
       [USE_THEN "hnu" (MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
        REWRITE_TAC[left_invariant_measure] THEN
        USE_THEN "hsub" (fun th ->
          REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
        SIMP_TAC[];
        USE_THEN "hmg" (MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
        REWRITE_TAC[left_invariant_measure] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "hpa" (LABEL_TAC "pac" o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
    SUBGOAL_THEN
     `!p:P. p IN sx
            ==> !x:X. x IN group_carrier G
                      ==> (pl:P->X->Z) p x IN group_carrier (Gl p)`
    (LABEL_TAC "plc") THENL
     [X_GEN_TAC `p:P` THEN DISCH_TAC THEN
      USE_THEN "ploc" (MP_TAC o SPEC `p:P`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM o CONJUNCT1);
      ALL_TAC] in
  (* Case B: a local factor vanishes on its orbit: psi vanishes on the       *)
  (* orbit of d, and v = 0.                                                  *)
  let caseb_tac =
    SUBGOAL_THEN
     `!x:X. x IN group_carrier G
            ==> (psi:X->complex) (group_mul G (group_inv G x) (group_mul G d (s
                x))) = vec 0`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`G:X group`; `s:X->X`; `d:X`; `psi:X->complex`; `{t | t IN
           group_carrier (G:X group) /\ group_mul (G:X group) (group_mul (G:X
           group) t d) (group_inv (G:X group) (s t)) = d}`;
        `Ga:Y group`; `sa:Y->Y`; `da:Y`; `psia:Y->complex`;
        `Gl:P->Z group`; `sl:P->Z->Z`; `dl:P->Z`; `psil:P->Z->complex`;
        `sx:P->bool`; `pa:X->Y`; `pl:P->X->Z`; `U:X->bool`; `x:X`]
       ORBA_GOOD_NONVANISHING) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t0:X` (X_CHOOSE_THEN `x1:X`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(pa:X->Y) x1 IN group_carrier Ga` ASSUME_TAC THENL
       [USE_THEN "pac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "cb" (DISJ_CASES_THEN2
       (MP_TAC o SPEC `(pa:X->Y) x1`)
       (X_CHOOSE_THEN `p:P` (CONJUNCTS_THEN2 ASSUME_TAC
         (MP_TAC o SPEC `(pl:P->X->Z) p x1`)))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "orb" (MP_TAC o GEN_REWRITE_RULE I
      [is_twisted_orbital_integral_on]) THEN
    DISCH_THEN(X_CHOOSE_THEN `wg:X->real`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MP_TAC(ISPECL
     [`mg:X measure_space`;
      `\x:X. (wg:X->real) x % (psi:X->complex) (group_mul G (group_inv G x)
          (group_mul G d (s x)))`]
     MEASURE_INTEGRAL_ZERO_ON) THEN
    ANTS_TAC THENL
     [USE_THEN "mcg" SUBST1_TAC THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[VECTOR_MUL_RZERO];
      SIMP_TAC[]] in
  (* Case A, part 1: witnesses of nonvanishing at every place; a family of   *)
  (* local points at which no local factor vanishes is the family of         *)
  (* components of a point of G at which psi does not vanish.                *)
  let casea1_tac =
    USE_THEN "ca" (MP_TAC o REWRITE_RULE
     [TAUT `~(a \/ b) <=> ~a /\ ~b`; NOT_FORALL_THM; NOT_EXISTS_THM;
      NOT_IMP; TAUT `~(a /\ b) <=> a ==> ~b`]) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `ya0:Y` STRIP_ASSUME_TAC) MP_TAC) THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `yl0:P->Z` (LABEL_TAC "w0")) THEN
    SUBGOAL_THEN
     `!(ya:Y) (yl:P->Z).
        ya IN group_carrier Ga /\
        ~((psia:Y->complex) (group_mul Ga (group_inv Ga ya) (group_mul Ga da
            (sa ya))) = vec 0) /\
        (!p. p IN sx
             ==> yl p IN group_carrier (Gl p) /\
                 ~((psil:P->Z->complex) p
                     (group_mul (Gl p) (group_inv (Gl p) (yl p)) (group_mul (Gl
                         p) (dl p) ((sl p) (yl p)))) = vec 0))
        ==> ?x:X. x IN group_carrier G /\ pa x = ya /\
                  (!p. p IN sx ==> (pl:P->X->Z) p x = yl p) /\
                  ~((psi:X->complex) (group_mul G (group_inv G x) (group_mul G
                      d (s x))) = vec 0)`
    (LABEL_TAC "lift") THENL
     [MAP_EVERY X_GEN_TAC [`ya:Y`; `yl:P->Z`] THEN STRIP_TAC THEN
      USE_THEN "glue" (MP_TAC o SPECL [`ya:Y`; `yl:P->Z`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:X` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "fact" (MP_TAC o SPEC `x:X`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `cproduct sx
         (\p:P. (psil:P->Z->complex) p
                  (group_mul (Gl p) (group_inv (Gl p) ((pl:P->X->Z) p x))
                      (group_mul (Gl p) (dl p) ((sl p) ((pl:P->X->Z) p x))))) =
        cproduct sx
         (\p. psil p (group_mul (Gl p) (group_inv (Gl p) ((yl:P->Z) p))
             (group_mul (Gl p) (dl p) ((sl p) ((yl:P->Z) p)))))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REWRITE_RULE[GSYM COMPLEX_VEC_0] COMPLEX_ENTIRE;
                   REWRITE_RULE[GSYM COMPLEX_VEC_0] CPRODUCT_EQ_0;
                   DE_MORGAN_THM; NOT_EXISTS_THM] THEN
      X_GEN_TAC `p:P` THEN ASM_CASES_TAC `(p:P) IN sx` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] in
  (* Case A, part 2: the given section function wg of G; a twisted section   *)
  (* function wa of the component Ga, by extraction.                         *)
  let casea2_tac =
    USE_THEN "orb" (MP_TAC o GEN_REWRITE_RULE I
      [is_twisted_orbital_integral_on]) THEN
    DISCH_THEN(X_CHOOSE_THEN `wg:X->real`
      (CONJUNCTS_THEN2 (LABEL_TAC "wg") (K ALL_TAC))) THEN
    MP_TAC(ISPECL [`Ga:Y group`; `topa:Y topology`; `sa:Y->Y`; `da:Y`]
      TWISTED_CENTRALIZER_SUBGROUP_CLOSED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hasub") (LABEL_TAC "hacl")) THEN
    SUBGOAL_THEN
     `?wa:Y->real.
        twisted_section_fn_on Ga topa sa da nua (psia:Y->complex) wa`
    (X_CHOOSE_THEN `wa:Y->real` (LABEL_TAC "wa")) THENL
     [MP_TAC(ISPECL
       [`G:X group`; `top:X topology`; `s:X->X`; `d:X`;
        `nu:X measure_space`; `psi:X->complex`; `wg:X->real`;
        `{t | t IN group_carrier (G:X group) /\ group_mul (G:X group)
            (group_mul (G:X group) t d) (group_inv (G:X group) (s t)) = d}`;
        `Ga:Y group`; `topa:Y topology`; `sa:Y->Y`; `da:Y`;
        `nua:Y measure_space`; `psia:Y->complex`;
        `{t | t IN group_carrier (Ga:Y group) /\ group_mul (Ga:Y group)
            (group_mul (Ga:Y group) t da) (group_inv (Ga:Y group) (sa t)) =
            da}`; `pa:X->Y`]
       ORBA_LOCAL_SECTION_EXISTS) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `t:X` THEN DISCH_TAC THEN
        MATCH_MP_TAC ORBA_CENTRALIZER_IMAGE THEN
        MAP_EVERY EXISTS_TAC [`G:X group`; `s:X->X`; `d:X`] THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `y:Y` THEN STRIP_TAC THEN
        USE_THEN "lift" (MP_TAC o SPECL [`y:Y`; `yl0:P->Z`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]];
      ALL_TAC] in
  (* Case A, part 3: twisted section functions wl p of the components Gl p.  *)
  let casea3_tac =
    SUBGOAL_THEN
     `!p:P. p IN sx
            ==> ?w:Z->real.
                  twisted_section_fn_on (Gl p) (topl p) (sl p) (dl p) (nul p)
                    ((psil:P->Z->complex) p) w`
    MP_TAC THENL
     [X_GEN_TAC `q:P` THEN DISCH_TAC THEN
      USE_THEN "loc" (MP_TAC o SPEC `q:P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "ploc" (MP_TAC o SPEC `q:P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL
       [`(Gl:P->Z group) q`; `(topl:P->Z topology) q`; `(sl:P->Z->Z) q`;
        `(dl:P->Z) q`] TWISTED_CENTRALIZER_SUBGROUP_CLOSED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL
       [`G:X group`; `top:X topology`; `s:X->X`; `d:X`;
        `nu:X measure_space`; `psi:X->complex`; `wg:X->real`;
        `{t | t IN group_carrier (G:X group) /\ group_mul (G:X group)
            (group_mul (G:X group) t d) (group_inv (G:X group) (s t)) = d}`;
        `(Gl:P->Z group) q`; `(topl:P->Z topology) q`; `(sl:P->Z->Z) q`;
        `(dl:P->Z) q`; `(nul:P->Z measure_space) q`;
        `(psil:P->Z->complex) q`;
        `{t | t IN group_carrier ((Gl:P->Z group) q) /\ group_mul ((Gl:P->Z
            group) q) (group_mul ((Gl:P->Z group) q) t ((dl:P->Z) q))
            (group_inv ((Gl:P->Z group) q) (((sl:P->Z->Z) q) t)) = ((dl:P->Z)
            q)}`;
        `(pl:P->X->Z) q`]
       ORBA_LOCAL_SECTION_EXISTS) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `t:X` THEN DISCH_TAC THEN
        MATCH_MP_TAC ORBA_CENTRALIZER_IMAGE THEN
        MAP_EVERY EXISTS_TAC [`G:X group`; `s:X->X`; `d:X`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `y:Z` THEN STRIP_TAC THEN
      USE_THEN "lift" (MP_TAC o SPECL
       [`ya0:Y`; `\p:P. if p = q then (y:Z) else (yl0:P->Z) p`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:P` THEN DISCH_TAC THEN
        COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:X` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `x:X` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:P`) THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM]
      THEN GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `wl:P->Z->real` (LABEL_TAC "wl"))] in
  (* Case A, part 4: the product of the local section functions, cut off     *)
  (* outside U, is a twisted section function of G.                          *)
  let casea4_tac =
    SUBGOAL_THEN
     `twisted_section_fn_on G top s d nu (psi:X->complex)
        (\x:X. if x IN U
               then (wa:Y->real) ((pa:X->Y) x) *
                    product sx (\p:P. (wl:P->Z->real) p ((pl:P->X->Z) p x))
               else &0)`
    (LABEL_TAC "wp") THENL
     [MP_TAC(ISPECL
       [`G:X group`; `top:X topology`; `s:X->X`; `d:X`;
        `nu:X measure_space`; `psi:X->complex`; `{t | t IN group_carrier (G:X
            group) /\ group_mul (G:X group) (group_mul (G:X group) t d)
            (group_inv (G:X group) (s t)) = d}`;
        `Ga:Y group`; `topa:Y topology`; `sa:Y->Y`; `da:Y`;
        `nua:Y measure_space`; `psia:Y->complex`; `wa:Y->real`;
        `Gl:P->Z group`; `topl:P->Z topology`; `sl:P->Z->Z`; `dl:P->Z`;
        `nul:P->Z measure_space`; `psil:P->Z->complex`; `wl:P->Z->real`;
        `sx:P->bool`; `pa:X->Y`; `pl:P->X->Z`; `U:X->bool`]
       ORBA_PRODUCT_SECTION_FN) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `p:P` THEN DISCH_TAC THEN
        USE_THEN "loc" (MP_TAC o SPEC `p:P`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `p:P` THEN DISCH_TAC THEN
        USE_THEN "ploc" (MP_TAC o SPEC `p:P`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        ALL_TAC] THEN
      X_GEN_TAC `x:X` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`G:X group`; `s:X->X`; `d:X`; `psi:X->complex`;
        `{t | t IN group_carrier (G:X group) /\ group_mul (G:X group)
            (group_mul (G:X group) t d) (group_inv (G:X group) (s t)) = d}`;
        `Ga:Y group`; `sa:Y->Y`; `da:Y`; `psia:Y->complex`;
        `Gl:P->Z group`; `sl:P->Z->Z`; `dl:P->Z`; `psil:P->Z->complex`;
        `sx:P->bool`; `pa:X->Y`; `pl:P->X->Z`; `U:X->bool`; `x:X`]
       ORBA_GOOD_NONVANISHING) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] in
  (* Case A, part 5: v is the integral for the product section function      *)
  (* (uniqueness), and that integral is c times the product of the local     *)
  (* integrals.                                                              *)
  let casea5_tac =
    MP_TAC(ISPECL
     [`G:X group`; `top:X topology`; `s:X->X`; `d:X`; `mg:X measure_space`;
      `nu:X measure_space`; `psi:X->complex`; `v:complex`;
      `measure_integral mg
        (\x:X. (if x IN U
                then (wa:Y->real) ((pa:X->Y) x) *
                     product sx (\p:P. (wl:P->Z->real) p ((pl:P->X->Z) p x))
                else &0) % (psi:X->complex) (group_mul G (group_inv G x)
                    (group_mul G d (s x))))`]
     ORBA_ORBITAL_UNIQUE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[is_twisted_orbital_integral_on] THEN
      EXISTS_TAC
       `\x:X. if x IN U
              then (wa:Y->real) ((pa:X->Y) x) *
                   product sx (\p:P. (wl:P->Z->real) p ((pl:P->X->Z) p x))
              else &0` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MAP_EVERY EXISTS_TAC [`wa:Y->real`; `wl:P->Z->real`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:X group`; `s:X->X`; `d:X`; `mg:X measure_space`; `psi:X->complex`;
      `Ga:Y group`; `topa:Y topology`; `sa:Y->Y`; `da:Y`;
      `mga:Y measure_space`; `psia:Y->complex`; `wa:Y->real`;
      `Gl:P->Z group`; `topl:P->Z topology`; `sl:P->Z->Z`; `dl:P->Z`;
      `mgl:P->Z measure_space`; `psil:P->Z->complex`; `wl:P->Z->real`;
      `sx:P->bool`; `pa:X->Y`; `pl:P->X->Z`; `U:X->bool`; `c:real`]
     ORBA_PRODUCT_INTEGRAL) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ORBA_SECTION_INTEGRABLE THEN
      EXISTS_TAC `nua:Y measure_space` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:P` THEN DISCH_TAC THEN
      MATCH_MP_TAC ORBA_SECTION_INTEGRABLE THEN
      EXISTS_TAC `(nul:P->Z measure_space) p` THEN
      USE_THEN "loc" (MP_TAC o SPEC `p:P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "wl" (MP_TAC o SPEC `p:P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SIMP_TAC[]] in
  prove
 (`!(G:X group) (top:X topology) (s:X->X) (d:X) (mg:X measure_space)
    (nu:X measure_space) (psi:X->complex) (v:complex)
    (Ga:Y group) (topa:Y topology) (sa:Y->Y) (da:Y) (mga:Y measure_space)
    (nua:Y measure_space) (psia:Y->complex)
    (Gl:P->Z group) (topl:P->Z topology) (sl:P->Z->Z) (dl:P->Z)
    (mgl:P->Z measure_space) (nul:P->Z measure_space) (psil:P->Z->complex)
    (sx:P->bool) (pa:X->Y) (pl:P->X->Z) (U:X->bool) (c:real).
     FINITE sx /\
     topological_group G top /\ hausdorff_space top /\
     locally_compact_space top /\ second_countable top /\
     group_homomorphism (G,G) s /\ continuous_map (top,top) s /\
     d IN group_carrier G /\ haar_measure G top mg /\
     (!x y. x IN {t | t IN group_carrier G /\ group_mul G (group_mul G t d)
         (group_inv G (s t)) = d} /\ y IN {t | t IN group_carrier G /\
         group_mul G (group_mul G t d) (group_inv G (s t)) = d}
            ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated G {t | t IN group_carrier G /\ group_mul
         G (group_mul G t d) (group_inv G (s t)) = d})
       (subtopology top {t | t IN group_carrier G /\ group_mul G (group_mul G t
           d) (group_inv G (s t)) = d}) nu /\
     borel_measurable_map (top,euclidean) psi /\
     (?bd. !x. x IN group_carrier G ==> norm(psi x) <= bd) /\
     is_twisted_orbital_integral_on G top s d mg nu psi v /\
     topological_group Ga topa /\ hausdorff_space topa /\
     locally_compact_space topa /\ second_countable topa /\
     group_homomorphism (Ga,Ga) sa /\ continuous_map (topa,topa) sa /\
     da IN group_carrier Ga /\ haar_measure Ga topa mga /\
     (!x y. x IN {t | t IN group_carrier Ga /\ group_mul Ga (group_mul Ga t da)
         (group_inv Ga (sa t)) = da} /\ y IN {t | t IN group_carrier Ga /\
         group_mul Ga (group_mul Ga t da) (group_inv Ga (sa t)) = da}
            ==> group_mul Ga x y = group_mul Ga y x) /\
     haar_measure (subgroup_generated Ga {t | t IN group_carrier Ga /\
         group_mul Ga (group_mul Ga t da) (group_inv Ga (sa t)) = da})
       (subtopology topa {t | t IN group_carrier Ga /\ group_mul Ga (group_mul
           Ga t da) (group_inv Ga (sa t)) = da}) nua /\
     borel_measurable_map (topa,euclidean) psia /\
     (?bd. !x. x IN group_carrier Ga ==> norm(psia x) <= bd) /\
     (!p. p IN sx
          ==> topological_group (Gl p) (topl p) /\
              hausdorff_space (topl p) /\
              locally_compact_space (topl p) /\ second_countable (topl p) /\
              group_homomorphism (Gl p,Gl p) (sl p) /\
              continuous_map (topl p,topl p) (sl p) /\
              dl p IN group_carrier (Gl p) /\
              haar_measure (Gl p) (topl p) (mgl p) /\
              (!x y. x IN {t | t IN group_carrier (Gl p) /\ group_mul (Gl p)
                  (group_mul (Gl p) t (dl p)) (group_inv (Gl p) ((sl p) t)) =
                  (dl p)} /\
                     y IN {t | t IN group_carrier (Gl p) /\ group_mul (Gl p)
                         (group_mul (Gl p) t (dl p)) (group_inv (Gl p) ((sl p)
                         t)) = (dl p)}
                     ==> group_mul (Gl p) x y = group_mul (Gl p) y x) /\
              haar_measure
                (subgroup_generated (Gl p) {t | t IN group_carrier (Gl p) /\
                    group_mul (Gl p) (group_mul (Gl p) t (dl p)) (group_inv (Gl
                    p) ((sl p) t)) = (dl p)})
                (subtopology (topl p) {t | t IN group_carrier (Gl p) /\
                    group_mul (Gl p) (group_mul (Gl p) t (dl p)) (group_inv (Gl
                    p) ((sl p) t)) = (dl p)}) (nul p) /\
              borel_measurable_map (topl p,euclidean) (psil p) /\
              (?bd. !x. x IN group_carrier (Gl p)
                        ==> norm(psil p x) <= bd)) /\
     group_homomorphism (G,Ga) pa /\ continuous_map (top,topa) pa /\
     pa d = da /\
     (!x. x IN group_carrier G ==> pa (s x) = sa (pa x)) /\
     (!p. p IN sx
          ==> group_homomorphism (G,Gl p) (pl p) /\
              continuous_map (top,topl p) (pl p) /\
              pl p d = dl p /\
              (!x. x IN group_carrier G ==> pl p (s x) = sl p (pl p x))) /\
     (group_carrier G INTER U) subgroup_of G /\
     open_in top (group_carrier G INTER U) /\
     (!ka kl. compact_in topa ka /\
              (!p. p IN sx ==> compact_in (topl p) (kl p))
              ==> compact_in top
                   {x | x IN group_carrier G /\ x IN U /\ pa x IN ka /\
                        !p. p IN sx ==> pl p x IN kl p}) /\
     (!ya yl. ya IN group_carrier Ga /\
              (!p. p IN sx ==> yl p IN group_carrier (Gl p))
              ==> ?x. x IN group_carrier G /\ x IN U /\ pa x = ya /\
                      !p. p IN sx ==> pl p x = yl p) /\
     (!fa fl. borel_measurable_map (topa,euclidean) fa /\
              measure_integrable mga fa /\
              (!p. p IN sx
                   ==> borel_measurable_map (topl p,euclidean) (fl p) /\
                       measure_integrable (mgl p) (fl p))
              ==> measure_integral mg
                    (\x. if x IN U
                         then fa(pa x) * cproduct sx (\p. fl p (pl p x))
                         else Cx(&0)) =
                  Cx c * measure_integral mga fa *
                  cproduct sx (\p. measure_integral (mgl p) (fl p))) /\
     (!fa fl. borel_measurable_map (topa,euclidean) fa /\
              measure_integrable nua fa /\
              (!p. p IN sx
                   ==> borel_measurable_map (topl p,euclidean) (fl p) /\
                       measure_integrable (nul p) (fl p))
              ==> measure_integral nu
                    (\x. if x IN U
                         then fa(pa x) * cproduct sx (\p. fl p (pl p x))
                         else Cx(&0)) =
                  measure_integral nua fa *
                  cproduct sx (\p. measure_integral (nul p) (fl p))) /\
     (!x. x IN group_carrier G /\ x IN U
          ==> psi (group_mul G (group_inv G x) (group_mul G d (s x))) =
              psia (group_mul Ga (group_inv Ga (pa x)) (group_mul Ga da (sa (pa
                  x)))) *
              cproduct sx
               (\p. psil p (group_mul (Gl p) (group_inv (Gl p) (pl p x))
                   (group_mul (Gl p) (dl p) ((sl p) (pl p x)))))) /\
     (!x. x IN group_carrier G /\ ~(psi (group_mul G (group_inv G x) (group_mul
         G d (s x))) = vec 0)
          ==> ?t0 x1. t0 IN {t | t IN group_carrier G /\ group_mul G (group_mul
              G t d) (group_inv G (s t)) = d} /\ x1 IN group_carrier G /\
                      x1 IN U /\ x = group_mul G t0 x1)
     ==> v = Cx(&0) /\
         ((!y. y IN group_carrier Ga ==> psia (group_mul Ga (group_inv Ga y)
             (group_mul Ga da (sa y))) = vec 0) \/
          (?p. p IN sx /\
               !y. y IN group_carrier (Gl p)
                   ==> psil p (group_mul (Gl p) (group_inv (Gl p) y) (group_mul
                       (Gl p) (dl p) ((sl p) y))) = vec 0)) \/
         (?wa wl.
            twisted_section_fn_on Ga topa sa da nua psia wa /\
            (!p. p IN sx
                 ==> twisted_section_fn_on (Gl p) (topl p) (sl p) (dl p)
                       (nul p) (psil p) (wl p)) /\
            v = Cx c *
                measure_integral mga (\y. wa y % psia (group_mul Ga (group_inv
                    Ga y) (group_mul Ga da (sa y)))) *
                cproduct sx
                 (\p. measure_integral (mgl p)
                       (\y. wl p y %
                            psil p (group_mul (Gl p) (group_inv (Gl p) y)
                                (group_mul (Gl p) (dl p) ((sl p) y))))))`,
  setup_tac THEN
  DISJ_CASES_THEN2 (LABEL_TAC "cb") (LABEL_TAC "ca") (SPEC
   `(!y:Y. y IN group_carrier Ga
           ==> (psia:Y->complex) (group_mul Ga (group_inv Ga y) (group_mul Ga
               da (sa y))) = vec 0) \/
    (?p:P. p IN sx /\
           !y:Z. y IN group_carrier (Gl p)
                 ==> (psil:P->Z->complex) p
                       (group_mul (Gl p) (group_inv (Gl p) y) (group_mul (Gl p)
                           (dl p) ((sl p) y))) = vec 0)`
   EXCLUDED_MIDDLE) THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN caseb_tac;
    DISJ2_TAC THEN casea1_tac THEN casea2_tac THEN casea3_tac THEN
    casea4_tac THEN casea5_tac]);;

(* ========================================================================= *)
(* Part IX. The lower side: the orbital integral of a unit factorized test   *)
(* function at a regular semisimple element of GL2 of the adeles of k as a   *)
(* product over infinity and a finite set of primes.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The plain notions are the twisted ones for the identity twist.            *)
(* ------------------------------------------------------------------------- *)

let ORBA_CENTRALIZER_TWISTED_FORM = prove
 (`!(G:A group) d.
     d IN group_carrier G
     ==> group_centralizer G {d} =
         {t | t IN group_carrier G /\
              group_mul G (group_mul G t d) (group_inv G t) = d}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_centralizer; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`; FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[] THEN GROUP_TAC);;

let ORBA_SECTION_AS_TWISTED = prove
 (`!(G:A group) top d nu (psi:A->real^N) w.
     section_fn_on G top d nu psi w <=>
     twisted_section_fn_on G top (\x. x) d nu psi w`,
  REWRITE_TAC[section_fn_on; twisted_section_fn_on]);;

let ORBA_ORBITAL_AS_TWISTED = prove
 (`!(G:A group) top d mg nu (psi:A->real^N) v.
     is_orbital_integral_on G top d mg nu psi v <=>
     is_twisted_orbital_integral_on G top (\x. x) d mg nu psi v`,
  REWRITE_TAC[is_orbital_integral_on; is_twisted_orbital_integral_on;
              ORBA_SECTION_AS_TWISTED]);;

(* ------------------------------------------------------------------------- *)
(* A continuous function that vanishes outside a compact set is Borel and    *)
(* bounded (CONTINUOUS_MAP_COMPACT_SUPPORT_BOUNDED of                        *)
(* FLT/cbd_real_twistedorb.ml, in another form). The Haar measures of        *)
(* the adelic and of the archimedean group.                                  *)
(* ------------------------------------------------------------------------- *)

let ORBA_TEST_FN_BOUNDED = prove
 (`!(top:A topology) (f:A->complex).
     continuous_map (top,euclidean) f /\
     (?c0. compact_in top c0 /\
           !x. x IN topspace top /\ ~(x IN c0) ==> f x = Cx(&0))
     ==> borel_measurable_map (top,euclidean) f /\
         ?bd. !x. x IN topspace top ==> norm(f x) <= bd`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `compact(IMAGE (f:A->complex) c0)` MP_TAC THENL
   [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b0:real` THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:A) IN c0` THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LT_IMP_LE]]);;

let ORBA_ARCH_GL_FULL = prove
 (`!(k:A ring).
     number_field k
     ==> locally_compact_space (general_linear_topology (infinite_adele_ring
         (k:A ring)) (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology) /\
         second_countable (general_linear_topology (infinite_adele_ring (k:A
             ring)) (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology) /\
         haar_measure (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group)
             (general_linear_topology (infinite_adele_ring (k:A ring))
             (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology) (arch_haar_gl2 k)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING;
                 HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
                 LOCALLY_COMPACT_SPACE_INFINITE_ADELE_TOPOLOGY];
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 REWRITE_RULE[topological_ring]
                   TOPOLOGICAL_RING_INFINITE_ADELE_RING];
    REWRITE_TAC[arch_haar_gl2] THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD THEN
    ASM_REWRITE_TAC[]]);;

let ORBA_ADELE_HAAR = prove
 (`!(k:A ring). number_field k ==> haar_measure
     (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group)
     (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
     ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2)topology) (@m:((((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)measure_space.
     haar_measure (general_linear_group(adele_ring (k:A ring)))
     (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
     ring))) m)`,
  GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
  ASM_REWRITE_TAC[]);;

(* The factors of a factorized test function are continuous, Borel and       *)
(* bounded: locally constant with compact support at the finite places,      *)
(* continuous with compact support at infinity.                              *)

let ORBA_LOCALLY_CONSTANT_TEST = prove
 (`!(top:A topology) (f:A->complex).
     (!xg. xg IN topspace top
          ==> ?v. open_in top v /\ xg IN v /\ !xg'. xg' IN v ==> f xg' = f xg)
              /\
     (?c0. compact_in top c0 /\
           !xg. xg IN topspace top /\ ~(xg IN c0) ==> f xg = Cx(&0))
     ==> continuous_map (top,euclidean) f /\
         borel_measurable_map (top,euclidean) f /\
         ?bd. !x. x IN topspace top ==> norm(f x) <= bd`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV];
    DISCH_TAC THEN MATCH_MP_TAC ORBA_TEST_FN_BOUNDED THEN
    ASM_REWRITE_TAC[]]);;

let ORBA_ARCH_TEST_FACTOR = prove
 (`!(k:A ring) fa.
     is_arch_test_factor k fa
     ==> continuous_map ((general_linear_topology (infinite_adele_ring (k:A
         ring)) (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology),euclidean) fa /\
         borel_measurable_map ((general_linear_topology (infinite_adele_ring
             (k:A ring)) (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology),euclidean) fa /\
         ?bd. !x. x IN group_carrier (general_linear_group(infinite_adele_ring
             (k:A ring)):(((A->complex)->complex)^2^2)group) ==> norm(fa x) <=
             bd`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_test_factor; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `fa:((A->complex)->complex)^2^2->complex`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(general_linear_topology (infinite_adele_ring (k:A ring))
      (infinite_adele_topology (k:A
      ring)):(((A->complex)->complex)^2^2)topology)`;
      `fa:((A->complex)->complex)^2^2->complex`]
    ORBA_TEST_FN_BOUNDED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]]);;

let ORBA_LOCAL_TEST_FN = prove
 (`!(k:A ring) p fv.
     is_local_test_fn k p fv
     ==> continuous_map ((general_linear_topology
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
         (adic_completion_field_topology (ring_of_integers (k:A ring))
         p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology),euclidean)
         fv /\
         borel_measurable_map ((general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
             p):(((num->A->bool) #
             (num->A->bool)->bool)^2^2)topology),euclidean) fv /\
         ?bd. !x. x IN group_carrier (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) ==>
             norm(fv x) <= bd`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ORBA_LOCALLY_CONSTANT_TEST) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

let ORBA_FIN_TEST_FACTOR = prove
 (`!(k:A ring) ffin.
     is_fin_test_factor k ffin
     ==> continuous_map
           (general_linear_topology (finite_adele_ring (ring_of_integers k))
              (finite_adele_topology (ring_of_integers k)),euclidean) ffin /\
         ?bd. !x:((A->bool)->(num->A->bool) # (num->A->bool)->bool)^2^2.
                x IN group_carrier
                      (general_linear_group
                         (finite_adele_ring (ring_of_integers k)))
                ==> norm(ffin x) <= bd`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_fin_test_factor; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ORBA_LOCALLY_CONSTANT_TEST) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN SIMP_TAC[]);;

(* The indicator of the integral points at p is a local test function.       *)

let ORBA_UNIT_INDICATOR_TEST_FN = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})
     ==> is_local_test_fn k p
           (\x. if x IN local_integral_set k p then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_GL_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS) THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN CONJ_TAC THENL
   [X_GEN_TAC `m:((num->A->bool) #
       (num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(m:((num->A->bool) # (num->A->bool)->bool)^2^2) IN
        local_integral_set (k:A ring) p` THENL
     [EXISTS_TAC `local_integral_set (k:A ring) p` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      EXISTS_TAC
       `topspace (general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers (k:A ring)) p)) (adic_completion_field_topology
           (ring_of_integers (k:A ring)) p):(((num->A->bool) #
           (num->A->bool)->bool)^2^2)topology) DIFF local_integral_set (k:A
           ring) p` THEN
      ASM_SIMP_TAC[OPEN_IN_DIFF; OPEN_IN_TOPSPACE; COMPACT_IN_IMP_CLOSED_IN;
                   IN_DIFF]];
    EXISTS_TAC `local_integral_set (k:A ring) p` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* The finite part of GL2 of the adeles; a function that factorizes into an  *)
(* archimedean and a finite test factor is Borel and bounded.                *)

let ORBA_FINITE_PART_MAP = prove
 (`!(k:A ring).
     number_field k
     ==> group_homomorphism
           ((general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2)group),
            general_linear_group (finite_adele_ring (ring_of_integers k)))
           (ring_matrix_map SND) /\
         continuous_map
           ((general_linear_topology (adele_ring (k:A ring)) (adele_topology
               (k:A ring)):((((A->complex)->complex) #
               ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2)topology),
            general_linear_topology (finite_adele_ring (ring_of_integers k))
              (finite_adele_topology (ring_of_integers k)))
           (ring_matrix_map SND)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
    MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; TOPSPACE_FINITE_ADELE_TOPOLOGY;
                 DEDEKIND_RING_OF_INTEGERS] THEN
    REWRITE_TAC[adele_ring; adele_topology; RING_HOMOMORPHISM_SND;
                CONTINUOUS_MAP_SND]]);;

let ORBA_FACTORIZED_BOREL_BOUNDED = prove
 (`!(k:A ring) f fa ffin.
     number_field k /\ is_arch_test_factor k fa /\
     is_fin_test_factor k ffin /\
     (!xg. xg IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group)
          ==> f xg = fa(ring_matrix_map FST xg) * ffin(ring_matrix_map SND xg))
     ==> borel_measurable_map ((general_linear_topology (adele_ring (k:A ring))
         (adele_topology (k:A ring)):((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)topology),euclidean) f /\
         ?bd. !x. x IN group_carrier (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) ==> norm(f x) <= bd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ORBA_ARCH_TEST_FACTOR) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_TAC `ba:real`))) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ORBA_FIN_TEST_FACTOR) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `bf:real`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBA_FINITE_PART_MAP) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BOREL_MEASURABLE_MAP_EQ THEN
    EXISTS_TAC
     `\xg:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2. (fa:((A->complex)->complex)^2^2->complex)
         (ring_matrix_map FST xg) *
                      (ffin:((A->bool)->(num->A->bool) #
                          (num->A->bool)->bool)^2^2->complex) (ring_matrix_map
                          SND xg)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THENL
     [EXISTS_TAC `(general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology)` THEN
         REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_GL2_ADELE_ARCH];
      EXISTS_TAC
       `general_linear_topology (finite_adele_ring (ring_of_integers k))
          (finite_adele_topology (ring_of_integers
              k)):(((A->bool)->(num->A->bool) #
              (num->A->bool)->bool)^2^2)topology`
      THEN REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `ba * bf:real` THEN X_GEN_TAC `x:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
      ASM_SIMP_TAC[];
      UNDISCH_TAC
       `group_homomorphism
          ((general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group),
           general_linear_group (finite_adele_ring (ring_of_integers k)))
          (ring_matrix_map SND)` THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The finite factor of a unit factorization over s1 at a point that is      *)
(* integral outside a finite set sx containing s1: the product over sx of    *)
(* the local factors, with the indicator of the integral points at the       *)
(* primes of sx outside s1.                                                  *)
(* ------------------------------------------------------------------------- *)

let ORBA_LAMBDA_FST_SND = prove
 (`!(xg:(A#B)^N^M).
     (lambda i j. FST(xg$i$j)) = ring_matrix_map FST xg /\
     (lambda i j. SND(xg$i$j)) = ring_matrix_map SND xg`,
  REWRITE_TAC[ring_matrix_map]);;

let ORBA_UNIT_FACTOR_ON_INTEGRAL =
  let case1_tac =
    USE_THEN "c4" (MP_TAC o SPEC `gf:((A->bool)->(num->A->bool) #
        (num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN X_GEN_TAC `p:A->bool` THEN
      STRIP_TAC THEN ASM_CASES_TAC `(p:A->bool) IN sx` THENL
       [USE_THEN "all" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `cproduct s1
       (\p:A->bool.
          (if p IN s1 then (fs:(A->bool)->((num->A->bool) #
              (num->A->bool)->bool)^2^2->complex) p
           else (\x. if x IN local_integral_set (k:A ring) p
                     then Cx(&1) else Cx(&0)))
          (local_at k p (xg:(((A->complex)->complex) #
              ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_SUPERSET THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[]] in
  let case2_tac =
    USE_THEN "some" (MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "c5" (MP_TAC o SPEC `gf:((A->bool)->(num->A->bool) #
        (num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN EXISTS_TAC `p0:A->bool` THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN
    EXISTS_TAC `p0:A->bool` THEN ASM_REWRITE_TAC[] in
  prove
 (`!(k:A ring) s1 f fa ffin fs sx (xg:(((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2).
     number_field k /\ is_unit_factorization k s1 f fa ffin fs /\
     FINITE sx /\ s1 SUBSET sx /\ (!p. p IN sx ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     xg IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\ xg IN {x:(((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> local_at (k:A ring) p x IN
         local_integral_set k p}
     ==> ffin(ring_matrix_map SND xg) =
         cproduct sx
          (\p. (if p IN s1 then fs p
                else (\x. if x IN local_integral_set k p
                          then Cx(&1) else Cx(&0)))
               (local_at k p xg))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization; IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf";"fa";"ffin";"fs";"c4";"c5";"c6";"fin";"sub";"pr";"xg";"int"]
          (CONJUNCTS th))) THEN
  ABBREV_TAC `gf:((A->bool)->(num->A->bool) # (num->A->bool)->bool)^2^2 =
      ring_matrix_map SND (xg:(((A->complex)->complex) #
      ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)` THEN
  SUBGOAL_THEN
   `(gf:((A->bool)->(num->A->bool) # (num->A->bool)->bool)^2^2) IN
    group_carrier
     (general_linear_group (finite_adele_ring (ring_of_integers (k:A ring))))`
  (LABEL_TAC "gf") THENL
   [EXPAND_TAC "gf" THEN MATCH_MP_TAC ADELICGL2_SND_GL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:A->bool.
      ((lambda i j. ((gf:((A->bool)->(num->A->bool) #
          (num->A->bool)->bool)^2^2)$i$j) p):((num->A->bool) #
          (num->A->bool)->bool)^2^2) =
      local_at (k:A ring) p xg`
  (LABEL_TAC "loc") THENL
   [GEN_TAC THEN EXPAND_TAC "gf" THEN REWRITE_TAC[local_at] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT];
    ALL_TAC] THEN
  DISJ_CASES_THEN2 (LABEL_TAC "all") (LABEL_TAC "some") (SPEC
   `!p. p IN sx /\ ~(p IN s1)
        ==> local_at (k:A ring) p (xg:(((A->complex)->complex) #
            ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
            local_integral_set k p`
   EXCLUDED_MIDDLE) THENL [case1_tac; case2_tac]);;

(* ------------------------------------------------------------------------- *)
(* The test function along the orbit of gam at a point x, both integral      *)
(* outside sx: the product of the local test functions along the local       *)
(* orbits.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ORBA_HOM_ORBIT = prove
 (`!(G:A group) (G':B group) (fn:A->B) d x.
     group_homomorphism (G,G') fn /\ d IN group_carrier G /\
     x IN group_carrier G
     ==> fn(group_mul G (group_inv G x) (group_mul G d x)) =
         group_mul G' (group_inv G' (fn x)) (group_mul G' (fn d) (fn x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let ORBA_HOM_INV_MUL = prove
 (`!(G:A group) (G':B group) (fn:A->B) a x.
     group_homomorphism (G,G') fn /\ a IN group_carrier G /\
     x IN group_carrier G
     ==> fn(group_mul G (group_inv G a) x) =
         group_mul G' (group_inv G' (fn a)) (fn x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

let ORBA_LOWER_FACT = prove
 (`!(k:A ring) s1 f fa ffin fs sx (gam:(((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)
     (x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2).
     number_field k /\ is_unit_factorization k s1 f fa ffin fs /\
     FINITE sx /\ s1 SUBSET sx /\ (!p. p IN sx ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     gam IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\ gam IN
         {x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers (k:A
         ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==> local_at (k:A
         ring) p x IN local_integral_set k p} /\
     x IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\ x IN {x:(((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> local_at (k:A ring) p x IN
         local_integral_set k p}
     ==> f(group_mul (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) (group_inv
         (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group) x)
            (group_mul (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                (num->A->bool)->bool))^2^2)group) gam x)) =
         fa(group_mul (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group) (group_inv
             (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group) (ring_matrix_map FST
             x))
             (group_mul (general_linear_group(infinite_adele_ring (k:A
                 ring)):(((A->complex)->complex)^2^2)group) (ring_matrix_map
                 FST gam)
                (ring_matrix_map FST x))) *
         cproduct sx
          (\p. (if p IN s1 then fs p
                else (\y. if y IN local_integral_set k p
                          then Cx(&1) else Cx(&0)))
               (group_mul (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) p)):(((num->A->bool) #
                   (num->A->bool)->bool)^2^2)group) (group_inv
                   (general_linear_group (fraction_ring(adic_completion_ring
                   (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                   (num->A->bool)->bool)^2^2)group) (local_at k p x))
                 (group_mul (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) p)):(((num->A->bool) #
                     (num->A->bool)->bool)^2^2)group) (local_at k p gam)
                    (local_at k p x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `y:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2 =
    group_mul (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2)group) (group_inv
        (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)
        # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group) x)
        (group_mul (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2)group) gam x)` THEN
  SUBGOAL_THEN
   `(y:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2) IN group_carrier
       (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group) /\ y IN
       {x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers (k:A
       ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==> local_at (k:A
       ring) p x IN local_integral_set k p}`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `sx:(A->bool)->bool`]
      ORBA_INTEGRAL_OUTSIDE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[subgroup_of; IN_INTER] THEN STRIP_TAC THEN
    EXPAND_TAC "y" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:(((A->complex)->complex) #
      ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool))^2^2` o last o CONJUNCTS o
    GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ORBA_LAMBDA_FST_SND] THEN DISCH_THEN SUBST1_TAC THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN EXPAND_TAC "y" THEN MATCH_MP_TAC ORBA_HOM_ORBIT THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_GL2_ADELE_ARCH];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `f:(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`; `ffin:((A->bool)->(num->A->bool)
        # (num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool) #
        (num->A->bool)->bool)^2^2->complex`; `sx:(A->bool)->bool`;
    `y:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2`] ORBA_UNIT_FACTOR_ON_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN EXPAND_TAC "y" THEN
  MATCH_MP_TAC ORBA_HOM_ORBIT THEN
  ASM_SIMP_TAC[ORBA_LOCAL_AT_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Where a unit factorized function does not vanish, the point is integral   *)
(* at every prime outside s1.                                                *)
(* ------------------------------------------------------------------------- *)

let ORBA_UNIT_FACTOR_NONZERO_INTEGRAL = prove
 (`!(k:A ring) s1 f fa ffin fs (y:(((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2).
     number_field k /\ is_unit_factorization k s1 f fa ffin fs /\
     y IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\ ~(f y = vec 0)
     ==> !p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN s1)
             ==> local_at k p y IN local_integral_set k p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf";"fa";"ffin";"fs";"c4";"c5";"c6";"y";"nz"] (CONJUNCTS th)))
  THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "nz" MP_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "c6" (MP_TAC o SPEC `y:(((A->complex)->complex) #
      ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "c5" (MP_TAC o SPEC
   `(lambda i j. SND((y:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2)$i$j)):((A->bool)->(num->A->bool) #
       (num->A->bool)->bool)^2^2`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ORBA_LAMBDA_FST_SND] THEN
      MATCH_MP_TAC ADELICGL2_SND_GL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    SUBGOAL_THEN
     `((lambda i j.
          (((lambda i j. SND((y:(((A->complex)->complex) #
              ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)$i$j)):((A->bool)->(num->A->bool) #
              (num->A->bool)->bool)^2^2)$i$j) p)
       :((num->A->bool) # (num->A->bool)->bool)^2^2) = local_at (k:A ring) p y`
    SUBST1_TAC THENL
     [REWRITE_TAC[local_at] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA];
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction to the points integral outside sx on the lower side: where  *)
(* the test function does not vanish on the orbit of gam at x, x = t0 x1     *)
(* with t0 in the centralizer of gam and x1 integral outside sx. (At a prime *)
(* p outside sx where x is not integral, ORB_GOOD_LOCAL gives x_p = t_p y_p; *)
(* the t_p are glued to t0.)                                                 *)
(* ------------------------------------------------------------------------- *)

let ORBA_LOWER_GOOD =
  let dec_tac =
    MP_TAC(ISPECL
     [`k:A ring`; `s1:(A->bool)->bool`; `f:(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
          `ffin:((A->bool)->(num->A->bool) #
          (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool) # (num->A->bool)->bool)^2^2->complex`;
      `group_mul (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)group) (group_inv
          (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)group) x) (group_mul
          (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)group) gam x)`]
     ORBA_UNIT_FACTOR_NONZERO_INTEGRAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN(LABEL_TAC "oi")] THEN
    SUBGOAL_THEN
     `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx)
          ==> ?t y. t IN group_centralizer (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
                           {local_at k p (gam:(((A->complex)->complex) #
                               ((A->bool)->(num->A->bool) #
                               (num->A->bool)->bool))^2^2)} /\
                    y IN local_integral_set k p /\
                    local_at k p (x:(((A->complex)->complex) #
                        ((A->bool)->(num->A->bool) #
                        (num->A->bool)->bool))^2^2) = group_mul
                        (general_linear_group
                        (fraction_ring(adic_completion_ring (ring_of_integers
                        (k:A ring)) p)):(((num->A->bool) #
                        (num->A->bool)->bool)^2^2)group) t y`
    (LABEL_TAC "dec") THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_AT_HOMOMORPHISM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
      MATCH_MP_TAC ORB_GOOD_LOCAL THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "gp" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`(general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)
           # ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2)group)`; `(general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)`; `local_at
           (k:A ring) p`;
        `gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
            (num->A->bool)->bool))^2^2`; `x:(((A->complex)->complex) #
            ((A->bool)->(num->A->bool) #
            (num->A->bool)->bool))^2^2`] ORBA_HOM_ORBIT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "oi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "dec" (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
    THEN DISCH_THEN(X_CHOOSE_THEN `tl:(A->bool)->((num->A->bool) #
        (num->A->bool)->bool)^2^2`
      (X_CHOOSE_THEN `yl:(A->bool)->((num->A->bool) #
          (num->A->bool)->bool)^2^2` (LABEL_TAC "tl"))) in
  let glue_tac =
    ABBREV_TAC
     `fx = {p | prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
         (k:A ring)}) /\ ~(p IN sx) /\
                ~(local_at (k:A ring) p (x:(((A->complex)->complex) #
                    ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
                  local_integral_set k p)}` THEN
    SUBGOAL_THEN `FINITE (fx:(A->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{p | prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
           ring)}) /\
             ~(local_at (k:A ring) p (x:(((A->complex)->complex) #
                 ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
               local_integral_set k p)}` THEN
      ASM_SIMP_TAC[ORBA_LOCAL_AT_INTEGRAL_COFINITE] THEN
      EXPAND_TAC "fx" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN fx
          ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
              ring)}) /\ ~(p IN sx) /\
              ~(local_at (k:A ring) p (x:(((A->complex)->complex) #
                  ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
                local_integral_set k p)`
    (LABEL_TAC "fx") THENL
     [EXPAND_TAC "fx" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) /\ ~(p IN fx)
          ==> local_at (k:A ring) p (x:(((A->complex)->complex) #
              ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
              local_integral_set k p`
    (LABEL_TAC "fxc") THENL
     [EXPAND_TAC "fx" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `group_id (general_linear_group(infinite_adele_ring (k:A
         ring)):(((A->complex)->complex)^2^2)group)`;
         `tl:(A->bool)->((num->A->bool) # (num->A->bool)->bool)^2^2`;
      `fx:(A->bool)->bool`] ORBA_ADELE_GLUE_LOCAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      USE_THEN "fx" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "tl" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `t0:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "t0a") (LABEL_TAC "t0p"))))] in
  let cent_tac =
    SUBGOAL_THEN
     `group_mul (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) (t0:(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) gam =
         group_mul (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) gam t0`
    (LABEL_TAC "comm") THENL
     [MATCH_MP_TAC ORBA_ADELE_GL_EQ THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN CONJ_TAC THENL
       [MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
        DISCH_THEN(MP_TAC o MATCH_MP ORBA_HOM) THEN STRIP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
        ALL_TAC] THEN
      X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `q:A->bool`] ORBA_LOCAL_AT_HOMOMORPHISM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o MATCH_MP ORBA_HOM o CONJUNCT1)] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      USE_THEN "t0p" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THENL
       [USE_THEN "fx" (MP_TAC o SPEC `q:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        USE_THEN "tl" (MP_TAC o SPEC `q:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
        DISCH_THEN(MP_TAC o
          SPEC `local_at (k:A ring) q (gam:(((A->complex)->complex) #
              ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)` o CONJUNCT2) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID]];
      ALL_TAC] in
  let final_tac =
    MAP_EVERY EXISTS_TAC
     [`t0:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2`; `group_mul
         (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group)
         (group_inv (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) t0) x`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "comm" (fun th -> REWRITE_TAC[th]) THEN GROUP_TAC;
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_AT_HOMOMORPHISM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
      MP_TAC(ISPECL
       [`(general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)
           # ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2)group)`; `(general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)`; `local_at
           (k:A ring) p`; `t0:(((A->complex)->complex) #
           ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2`;
        `x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
            (num->A->bool)->bool))^2^2`] ORBA_HOM_INV_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `local_at (k:A ring) p (x:(((A->complex)->complex) #
           ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
           group_carrier (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)`
      (LABEL_TAC "xp") THENL
       [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "t0p" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THENL
       [USE_THEN "tl" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN
        DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
        SUBGOAL_THEN
         `(yl:(A->bool)->((num->A->bool) # (num->A->bool)->bool)^2^2) p IN
             group_carrier (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)`
        ASSUME_TAC THENL
         [UNDISCH_TAC
           `(yl:(A->bool)->((num->A->bool) # (num->A->bool)->bool)^2^2) p IN
               local_integral_set (k:A ring) p`
          THEN REWRITE_TAC[ORBA_LOCAL_INTEGRAL_SET] THEN SIMP_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_LID];
        USE_THEN "xp" (fun th ->
          REWRITE_TAC[GROUP_INV_ID; MATCH_MP GROUP_MUL_LID th]) THEN
        USE_THEN "fxc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      GROUP_TAC] in
  prove
 (`!(k:A ring) s1 f fa ffin fs sx (gam:(((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)
     (x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2).
     number_field k /\ is_unit_factorization k s1 f fa ffin fs /\
     FINITE sx /\ s1 SUBSET sx /\ (!p. p IN sx ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     gam IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
     (!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx)
          ==> local_at k p gam IN local_integral_set k p /\
              ring_matrix_scalar (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_sub
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_pow (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_matrix_trace
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (local_at k p gam)) 2) (ring_mul
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_of_num (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) 4) (ring_matrix_det
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (local_at k p gam)))) IN
              local_integral_set k p) /\
     x IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
     ~(f(group_mul (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) (group_inv
         (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group) x)
         (group_mul (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) gam x)) =
       vec 0)
     ==> ?t0 x1.
           t0 IN {t | t IN group_carrier (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2)group) /\
                      group_mul (general_linear_group(adele_ring (k:A
                          ring)):((((A->complex)->complex) #
                          ((A->bool)->(num->A->bool) #
                          (num->A->bool)->bool))^2^2)group) (group_mul
                          (general_linear_group(adele_ring (k:A
                          ring)):((((A->complex)->complex) #
                          ((A->bool)->(num->A->bool) #
                          (num->A->bool)->bool))^2^2)group) t gam)
                        (group_inv (general_linear_group(adele_ring (k:A
                            ring)):((((A->complex)->complex) #
                            ((A->bool)->(num->A->bool) #
                            (num->A->bool)->bool))^2^2)group) t) = gam} /\
           x1 IN group_carrier (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2)group) /\ x1 IN
               {x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers
               (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
               local_at (k:A ring) p x IN local_integral_set k p} /\
           x = group_mul (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2)group) t0 x1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf";"uf";"fin";"sub";"pr";"gam";"gp";"x";"nz"] (CONJUNCTS th)))
  THEN dec_tac THEN glue_tac THEN cent_tac THEN final_tac);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the abstract theorem for the lower side, in the forms   *)
(* in which they occur there (identity twist; the centralizer as the set of  *)
(* t with t gam t^-1 = gam). First the group GL2 of the adeles.              *)
(* ------------------------------------------------------------------------- *)

let ORBA_LOWER_GLOBAL = prove
 (`!(k:A ring) s1 f fa ffin fs (gam:(((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) nu1.
     number_field k /\ is_unit_factorization k s1 f fa ffin fs /\
     gam IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
     gl2_regular_semisimple (adele_ring k) gam /\
     haar_measure
       (subgroup_generated (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2)group) (group_centralizer
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2)group) {gam}))
       (subtopology (general_linear_topology (adele_ring (k:A ring))
           (adele_topology (k:A ring)):((((A->complex)->complex) #
           ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
           (group_centralizer (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2)group) {gam})) nu1
     ==> topological_group (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) (general_linear_topology (adele_ring
         (k:A ring)) (adele_topology (k:A ring)):((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology) /\
         hausdorff_space (general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
             /\
         locally_compact_space (general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
             /\
         second_countable (general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
             /\
         group_homomorphism ((general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group),
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group)) (\x. x) /\
         continuous_map ((general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology),
             (general_linear_topology (adele_ring (k:A ring)) (adele_topology
             (k:A ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool)
             # (num->A->bool)->bool))^2^2)topology)) (\x. x) /\
         haar_measure (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) (general_linear_topology
             (adele_ring (k:A ring)) (adele_topology (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)topology) (@m:((((A->complex)->complex)
             # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)measure_space. haar_measure
             (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring (k:A ring)) (adele_topology
             (k:A ring))) m) /\
         (!x y. x IN {t | t IN group_carrier (general_linear_group(adele_ring
             (k:A ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool)
             # (num->A->bool)->bool))^2^2)group) /\ group_mul
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) (group_mul
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) t gam) (group_inv
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) t) = gam} /\ y IN {t | t IN
             group_carrier (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) /\ group_mul
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) (group_mul
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) t gam) (group_inv
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) t) = gam}
                ==> group_mul (general_linear_group(adele_ring (k:A
                    ring)):((((A->complex)->complex) #
                    ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2)group) x y = group_mul
                    (general_linear_group(adele_ring (k:A
                    ring)):((((A->complex)->complex) #
                    ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2)group) y x) /\
         haar_measure (subgroup_generated (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) {t | t IN group_carrier
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) /\ group_mul
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) (group_mul
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) t gam) (group_inv
             (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) t) = gam})
           (subtopology (general_linear_topology (adele_ring (k:A ring))
               (adele_topology (k:A ring)):((((A->complex)->complex) #
               ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2)topology) {t | t IN group_carrier
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2)group) /\ group_mul
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2)group) (group_mul
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2)group) t gam) (group_inv
               (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))^2^2)group) t) = gam}) nu1 /\
         borel_measurable_map ((general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)topology),euclidean) f /\
         (?bd. !x. x IN group_carrier (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group) ==> norm(f x) <= bd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ORBA_ADELE_GL_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
  ASM_SIMP_TAC[ORBA_ADELE_HAAR] THEN
  MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
      ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool))^2^2)group)`; `gam:(((A->complex)->complex) #
      ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2`]
    ORBA_CENTRALIZER_TWISTED_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2` THEN
    ASM_REWRITE_TAC[GSYM gl2_regular_semisimple];
    MATCH_MP_TAC ORBA_FACTORIZED_BOREL_BOUNDED THEN
    MAP_EVERY EXISTS_TAC
     [`fa:((A->complex)->complex)^2^2->complex`;
         `ffin:((A->bool)->(num->A->bool) #
         (num->A->bool)->bool)^2^2->complex`] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_unit_factorization]) THEN
    ASM_REWRITE_TAC[ORBA_LAMBDA_FST_SND] THEN SIMP_TAC[]]);;

(* The archimedean component of the lower side.                              *)

let ORBA_LOWER_ARCH = prove
 (`!(k:A ring) (gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2) fa ta.
     number_field k /\ is_arch_test_factor k fa /\
     gam IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
     gl2_regular_semisimple (adele_ring k) gam /\
     haar_measure
       (subgroup_generated (general_linear_group(infinite_adele_ring (k:A
           ring)):(((A->complex)->complex)^2^2)group)
          (group_centralizer (general_linear_group(infinite_adele_ring (k:A
              ring)):(((A->complex)->complex)^2^2)group) {ring_matrix_map FST
              gam}))
       (subtopology (general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology (k:A
           ring)):(((A->complex)->complex)^2^2)topology)
          (group_centralizer (general_linear_group(infinite_adele_ring (k:A
              ring)):(((A->complex)->complex)^2^2)group) {ring_matrix_map FST
              gam})) ta
     ==> topological_group (general_linear_group(infinite_adele_ring (k:A
         ring)):(((A->complex)->complex)^2^2)group) (general_linear_topology
         (infinite_adele_ring (k:A ring)) (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology) /\
         hausdorff_space (general_linear_topology (infinite_adele_ring (k:A
             ring)) (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology) /\
         locally_compact_space (general_linear_topology (infinite_adele_ring
             (k:A ring)) (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology) /\
         second_countable (general_linear_topology (infinite_adele_ring (k:A
             ring)) (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology) /\
         group_homomorphism ((general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group),
             (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group)) (\x. x) /\
         continuous_map ((general_linear_topology (infinite_adele_ring (k:A
             ring)) (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology),
             (general_linear_topology (infinite_adele_ring (k:A ring))
             (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology)) (\x. x) /\
         ring_matrix_map FST gam IN group_carrier
             (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group) /\
         haar_measure (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group)
             (general_linear_topology (infinite_adele_ring (k:A ring))
             (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology) (arch_haar_gl2 k) /\
         (!x y. x IN {t | t IN group_carrier
             (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group) /\ group_mul
             (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group) (group_mul
             (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group) t (ring_matrix_map FST
             gam)) (group_inv (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group) t) = (ring_matrix_map
             FST gam)} /\
                y IN {t | t IN group_carrier
                    (general_linear_group(infinite_adele_ring (k:A
                    ring)):(((A->complex)->complex)^2^2)group) /\ group_mul
                    (general_linear_group(infinite_adele_ring (k:A
                    ring)):(((A->complex)->complex)^2^2)group) (group_mul
                    (general_linear_group(infinite_adele_ring (k:A
                    ring)):(((A->complex)->complex)^2^2)group) t
                    (ring_matrix_map FST gam)) (group_inv
                    (general_linear_group(infinite_adele_ring (k:A
                    ring)):(((A->complex)->complex)^2^2)group) t) =
                    (ring_matrix_map FST gam)}
                ==> group_mul (general_linear_group(infinite_adele_ring (k:A
                    ring)):(((A->complex)->complex)^2^2)group) x y = group_mul
                    (general_linear_group(infinite_adele_ring (k:A
                    ring)):(((A->complex)->complex)^2^2)group) y x) /\
         haar_measure
           (subgroup_generated (general_linear_group(infinite_adele_ring (k:A
               ring)):(((A->complex)->complex)^2^2)group)
              {t | t IN group_carrier (general_linear_group(infinite_adele_ring
                  (k:A ring)):(((A->complex)->complex)^2^2)group) /\ group_mul
                  (general_linear_group(infinite_adele_ring (k:A
                  ring)):(((A->complex)->complex)^2^2)group) (group_mul
                  (general_linear_group(infinite_adele_ring (k:A
                  ring)):(((A->complex)->complex)^2^2)group) t (ring_matrix_map
                  FST gam)) (group_inv
                  (general_linear_group(infinite_adele_ring (k:A
                  ring)):(((A->complex)->complex)^2^2)group) t) =
                  (ring_matrix_map FST gam)})
           (subtopology (general_linear_topology (infinite_adele_ring (k:A
               ring)) (infinite_adele_topology (k:A
               ring)):(((A->complex)->complex)^2^2)topology)
              {t | t IN group_carrier (general_linear_group(infinite_adele_ring
                  (k:A ring)):(((A->complex)->complex)^2^2)group) /\ group_mul
                  (general_linear_group(infinite_adele_ring (k:A
                  ring)):(((A->complex)->complex)^2^2)group) (group_mul
                  (general_linear_group(infinite_adele_ring (k:A
                  ring)):(((A->complex)->complex)^2^2)group) t (ring_matrix_map
                  FST gam)) (group_inv
                  (general_linear_group(infinite_adele_ring (k:A
                  ring)):(((A->complex)->complex)^2^2)group) t) =
                  (ring_matrix_map FST gam)}) ta /\
         borel_measurable_map ((general_linear_topology (infinite_adele_ring
             (k:A ring)) (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology),euclidean) fa /\
         (?bd. !x. x IN group_carrier (general_linear_group(infinite_adele_ring
             (k:A ring)):(((A->complex)->complex)^2^2)group) ==> norm(fa x) <=
             bd) /\
         group_homomorphism ((general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2)group),
             (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group)) (ring_matrix_map FST)
             /\
         continuous_map ((general_linear_topology (adele_ring (k:A ring))
             (adele_topology (k:A ring)):((((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology),
             (general_linear_topology (infinite_adele_ring (k:A ring))
             (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology)) (ring_matrix_map
             FST)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ORBA_ARCH_GL_TOPOLOGY; GROUP_HOMOMORPHISM_ID;
              CONTINUOUS_MAP_ID; GROUP_HOMOMORPHISM_GL2_ADELE_ARCH] THEN
  ASM_SIMP_TAC[ORBA_ARCH_GL_FULL; CONTINUOUS_MAP_GL2_ADELE_ARCH] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ORBA_ARCH_TEST_FACTOR) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (gam:(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
       group_carrier (general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group)`; `ring_matrix_map FST
       (gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2):((A->complex)->complex)^2^2`]
   ORBA_CENTRALIZER_TWISTED_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
  EXISTS_TAC `ring_matrix_map FST (gam:(((A->complex)->complex) #
      ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool))^2^2):((A->complex)->complex)^2^2` THEN
  ASM_REWRITE_TAC[GSYM gl2_regular_semisimple] THEN
  SUBGOAL_THEN
   `ring_homomorphism (adele_ring k,infinite_adele_ring k)
      (FST:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))->((A->complex)->complex))`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]; ALL_TAC] THEN
  MATCH_MP_TAC GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
  EXISTS_TAC `adele_ring (k:A ring)` THEN
  ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]);;

(* The component of the lower side at a prime p.                             *)

let ORBA_LOCAL_RING_HOM = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})
     ==> ring_homomorphism (adele_ring k,(fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) p))) (\a. SND a p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool)). SND a (p:A->bool)) = (\b. b p) o SND`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `finite_adele_ring(ring_of_integers(k:A ring))` THEN
  CONJ_TAC THENL [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND]; ALL_TAC] THEN
  MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let ORBA_LOWER_LOCAL = prove
 (`!(k:A ring) (gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2) fv tp p.
     number_field k /\ prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)}) /\ is_local_test_fn k p fv /\
     gam IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
     gl2_regular_semisimple (adele_ring k) gam /\
     haar_measure
       (subgroup_generated (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
          (group_centralizer (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) {local_at
              k p gam}))
       (subtopology (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
           p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology)
          (group_centralizer (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) {local_at
              k p gam})) tp
     ==> topological_group (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
         (general_linear_topology (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) p)) (adic_completion_field_topology
         (ring_of_integers (k:A ring)) p):(((num->A->bool) #
         (num->A->bool)->bool)^2^2)topology) /\
         hausdorff_space (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
             p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology) /\
         locally_compact_space (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
             p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology) /\
         second_countable (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
             p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology) /\
         group_homomorphism ((general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group),
             (general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
             (num->A->bool)->bool)^2^2)group)) (\x. x) /\
         continuous_map ((general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
             p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology),
             (general_linear_topology (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) (adic_completion_field_topology
             (ring_of_integers (k:A ring)) p):(((num->A->bool) #
             (num->A->bool)->bool)^2^2)topology)) (\x. x) /\
         local_at k p gam IN group_carrier (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) /\
         haar_measure (general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
             (num->A->bool)->bool)^2^2)group) (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
             p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology)
             (local_haar k p) /\
         (!x y. x IN {t | t IN group_carrier (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) /\
             group_mul (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) (group_mul
             (general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
             (num->A->bool)->bool)^2^2)group) t (local_at k p gam)) (group_inv
             (general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
             (num->A->bool)->bool)^2^2)group) t) = (local_at k p gam)} /\
                y IN {t | t IN group_carrier (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)group) /\ group_mul
                    (general_linear_group (fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)group) (group_mul
                    (general_linear_group (fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)group) t (local_at k p gam))
                    (group_inv (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)group) t) = (local_at k p gam)}
                ==> group_mul (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)group) x y = group_mul
                    (general_linear_group (fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)group) y x) /\
         haar_measure
           (subgroup_generated (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers (k:A
               ring)) p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
              {t | t IN group_carrier (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) /\ group_mul
                  (general_linear_group (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) (group_mul
                  (general_linear_group (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) t (local_at k p gam))
                  (group_inv (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) t) = (local_at k p gam)})
           (subtopology (general_linear_topology
               (fraction_ring(adic_completion_ring (ring_of_integers (k:A
               ring)) p)) (adic_completion_field_topology (ring_of_integers
               (k:A ring)) p):(((num->A->bool) #
               (num->A->bool)->bool)^2^2)topology)
              {t | t IN group_carrier (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) /\ group_mul
                  (general_linear_group (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) (group_mul
                  (general_linear_group (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) t (local_at k p gam))
                  (group_inv (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) t) = (local_at k p gam)}) tp
                  /\
         borel_measurable_map ((general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
             p):(((num->A->bool) #
             (num->A->bool)->bool)^2^2)topology),euclidean) fv /\
         (?bd. !x. x IN group_carrier (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) ==>
             norm(fv x) <= bd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_GL_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] LOCAL_HAAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ORBA_LOCAL_TEST_FN) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_AT_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `local_at (k:A ring) p (gam:(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
       group_carrier (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
       (num->A->bool)->bool)^2^2)group)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
       (num->A->bool)->bool)^2^2)group)`; `local_at (k:A ring) p
       (gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2)`]
   ORBA_CENTRALIZER_TWISTED_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
  EXISTS_TAC `local_at (k:A ring) p (gam:(((A->complex)->complex) #
      ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)` THEN
  ASM_REWRITE_TAC[GSYM gl2_regular_semisimple] THEN
  REWRITE_TAC[ORBA_LOCAL_AT] THEN
  MATCH_MP_TAC GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
  EXISTS_TAC `adele_ring (k:A ring)` THEN
  ASM_SIMP_TAC[ORBA_LOCAL_RING_HOM; RING_MATRIX_GENERAL_LINEAR_GROUP]);;

(* The local test functions of the lower side at the primes of sx, and the   *)
(* gluing of prescribed components into a point integral outside sx.         *)

let ORBA_LOWER_PSIL_TEST = prove
 (`!(k:A ring) s1 f fa ffin fs sx p.
     number_field k /\ is_unit_factorization k s1 f fa ffin fs /\
     (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})) /\ p IN sx
     ==> is_local_test_fn k p
           (if p IN s1 then fs p
            else (\y. if y IN local_integral_set k p
                      then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [is_unit_factorization]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBA_UNIT_INDICATOR_TEST_FN THEN ASM_SIMP_TAC[]]);;

let ORBA_LOWER_GLUE = prove
 (`!(k:A ring) sx (ya:((A->complex)->complex)^2^2)
     (yl:(A->bool)->((num->A->bool) # (num->A->bool)->bool)^2^2).
     number_field k /\ FINITE sx /\ (!p. p IN sx ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     ya IN group_carrier (general_linear_group(infinite_adele_ring (k:A
         ring)):(((A->complex)->complex)^2^2)group) /\
     (!p. p IN sx ==> yl p IN group_carrier (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group))
     ==> ?x. x IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\ x IN {x:(((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> local_at (k:A ring) p x IN
         local_integral_set k p} /\
             ring_matrix_map FST x = ya /\
             !p. p IN sx ==> local_at k p x = yl p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ya:((A->complex)->complex)^2^2`;
       `yl:(A->bool)->((num->A->bool) # (num->A->bool)->bool)^2^2`;
    `sx:(A->bool)->bool`] ORBA_ADELE_GLUE_LOCAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(((A->complex)->complex) #
      ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loc"))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THENL
   [USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
      ORBA_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of] THEN SIMP_TAC[];
    USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The product formulas of FLT/cbd_orb_measure.ml over k in the form of the  *)
(* abstract theorem (the cut-off as membership in the set of the points      *)
(* integral outside s, the infinite part as ring_matrix_map FST).            *)
(* ------------------------------------------------------------------------- *)

let ORBA_HAAR_PRODUCT_K = prove
 (`!(k:A ring).
     number_field k
     ==> ?c. &0 < c /\
             !s (fa:((A->complex)->complex)^2^2->complex)
                (fs:(A->bool)->((num->A->bool) #
                    (num->A->bool)->bool)^2^2->complex).
                FINITE s /\ (!p. p IN s ==> prime_ideal (ring_of_integers (k:A
                    ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
                borel_measurable_map ((general_linear_topology
                    (infinite_adele_ring (k:A ring)) (infinite_adele_topology
                    (k:A ring)):(((A->complex)->complex)^2^2)topology),
                    euclidean) fa /\
                measure_integrable (arch_haar_gl2 k) fa /\
                (!p. p IN s
                     ==> borel_measurable_map ((general_linear_topology
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)) (adic_completion_field_topology
                         (ring_of_integers (k:A ring)) p):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)topology),euclidean) (fs p)
                         /\
                         measure_integrable (local_haar k p) (fs p))
                ==> measure_integral (@m:((((A->complex)->complex) #
                    ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2)measure_space. haar_measure
                    (general_linear_group(adele_ring (k:A ring)))
                    (general_linear_topology (adele_ring (k:A ring))
                    (adele_topology (k:A ring))) m)
                      (\x. if x IN {x:(((A->complex)->complex) #
                          ((A->bool)->(num->A->bool) #
                          (num->A->bool)->bool))^2^2 | !p. prime_ideal
                          (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
                          ring)}) /\ ~(p IN s) ==> local_at (k:A ring) p x IN
                          local_integral_set k p}
                           then fa(ring_matrix_map FST x) *
                                cproduct s (\p. fs p (local_at k p x))
                           else Cx(&0)) =
                    Cx c * measure_integral (arch_haar_gl2 k) fa *
                    cproduct s (\p. measure_integral (local_haar k p) (fs p))`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ADELE_GL2_HAAR_INTEGRAL_LOCAL_PRODUCT) THEN
  REWRITE_TAC[ORBA_LAMBDA_FST_SND; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prod")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "prod" (MP_TAC o SPECL
   [`s:(A->bool)->bool`; `fa:((A->complex)->complex)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool) # (num->A->bool)->bool)^2^2->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

let ORBA_CENTRALIZER_PRODUCT_K = prove
 (`!(k:A ring) (c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2) s nu.
     number_field k /\ c IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\ FINITE s /\
     (!p. p IN s ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})) /\
     haar_measure (subgroup_generated (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) (group_centralizer
         (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group) {c}))
       (subtopology (general_linear_topology (adele_ring (k:A ring))
           (adele_topology (k:A ring)):((((A->complex)->complex) #
           ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
           (group_centralizer (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2)group) {c})) nu
     ==> ?ta ts.
           haar_measure
             (subgroup_generated (general_linear_group(infinite_adele_ring (k:A
                 ring)):(((A->complex)->complex)^2^2)group)
                (group_centralizer (general_linear_group(infinite_adele_ring
                    (k:A ring)):(((A->complex)->complex)^2^2)group)
                    {ring_matrix_map FST c}))
             (subtopology (general_linear_topology (infinite_adele_ring (k:A
                 ring)) (infinite_adele_topology (k:A
                 ring)):(((A->complex)->complex)^2^2)topology)
                (group_centralizer (general_linear_group(infinite_adele_ring
                    (k:A ring)):(((A->complex)->complex)^2^2)group)
                    {ring_matrix_map FST c})) ta /\
           (!p. p IN s
                ==> haar_measure
                      (subgroup_generated (general_linear_group
                          (fraction_ring(adic_completion_ring (ring_of_integers
                          (k:A ring)) p)):(((num->A->bool) #
                          (num->A->bool)->bool)^2^2)group)
                         (group_centralizer (general_linear_group
                             (fraction_ring(adic_completion_ring
                             (ring_of_integers (k:A ring)) p)):(((num->A->bool)
                             # (num->A->bool)->bool)^2^2)group) {local_at k p
                             c}))
                      (subtopology (general_linear_topology
                          (fraction_ring(adic_completion_ring (ring_of_integers
                          (k:A ring)) p)) (adic_completion_field_topology
                          (ring_of_integers (k:A ring)) p):(((num->A->bool) #
                          (num->A->bool)->bool)^2^2)topology)
                         (group_centralizer (general_linear_group
                             (fraction_ring(adic_completion_ring
                             (ring_of_integers (k:A ring)) p)):(((num->A->bool)
                             # (num->A->bool)->bool)^2^2)group) {local_at k p
                             c}))
                      (ts p)) /\
           !(fa:((A->complex)->complex)^2^2->complex)
               (fs:(A->bool)->((num->A->bool) #
               (num->A->bool)->bool)^2^2->complex).
              borel_measurable_map ((general_linear_topology
                  (infinite_adele_ring (k:A ring)) (infinite_adele_topology
                  (k:A ring)):(((A->complex)->complex)^2^2)topology),euclidean)
                  fa /\
              measure_integrable ta fa /\
              (!p. p IN s
                   ==> borel_measurable_map ((general_linear_topology
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)) (adic_completion_field_topology
                       (ring_of_integers (k:A ring)) p):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)topology),euclidean) (fs p) /\
                       measure_integrable (ts p) (fs p))
              ==> measure_integral nu
                    (\x. if x IN {x:(((A->complex)->complex) #
                        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2
                        | !p. prime_ideal (ring_of_integers (k:A ring)) p /\
                        ~(p = {ring_0 (k:A ring)}) /\ ~(p IN s) ==> local_at
                        (k:A ring) p x IN local_integral_set k p}
                         then fa(ring_matrix_map FST x) *
                              cproduct s (\p. fs p (local_at k p x))
                         else Cx(&0)) =
                  measure_integral ta fa *
                  cproduct s (\p. measure_integral (ts p) (fs p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ADELE_GL2_CENTRALIZER_HAAR_LOCAL_PRODUCT) THEN
  REWRITE_TAC[ORBA_LAMBDA_FST_SND; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `ta:(((A->complex)->complex)^2^2)measure_space` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `ts:(A->bool)->(((num->A->bool) #
      (num->A->bool)->bool)^2^2)measure_space` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prod"))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "prod" (MP_TAC o SPECL
   [`fa:((A->complex)->complex)^2^2->complex`; `fs:(A->bool)->((num->A->bool) #
       (num->A->bool)->bool)^2^2->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lower side: the orbital integral of a unit factorized test function   *)
(* at a regular semisimple gam, integral with unit discriminant outside sx,  *)
(* is 0 with a local factor vanishing on its orbit, or c0 times the product  *)
(* of local orbital integrals (the instance of the abstract theorem).        *)
(* ------------------------------------------------------------------------- *)

let ORBA_LOWER_SIDE =
  let facts_tac =
    MP_TAC(ISPECL
     [`k:A ring`; `s1:(A->bool)->bool`; `f:(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
          `ffin:((A->bool)->(num->A->bool) #
          (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool) #
          (num->A->bool)->bool)^2^2->complex`; `gam:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2`;
      `nu1:((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)measure_space`] ORBA_LOWER_GLOBAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    USE_THEN "uf" (STRIP_ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [is_unit_factorization]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2`;
         `fa:((A->complex)->complex)^2^2->complex`;
      `ta:(((A->complex)->complex)^2^2)measure_space`] ORBA_LOWER_ARCH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    MP_TAC(ISPECL [`k:A ring`; `sx:(A->bool)->bool`]
      ORBA_INTEGRAL_OUTSIDE_SUBGROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    USE_THEN "orb" (ASSUME_TAC o REWRITE_RULE[ORBA_ORBITAL_AS_TWISTED]) THEN
    SUBGOAL_THEN `(gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2) IN {x:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 | !p.
        prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
        ring)}) /\ ~(p IN sx) ==> local_at (k:A ring) p x IN local_integral_set
        k p}` (LABEL_TAC "gu") THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      USE_THEN "gp" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] in
  let local_tac =
    SUBGOAL_THEN
     `!p. p IN sx
          ==> topological_group (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
              (general_linear_topology (fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring)) p)) (adic_completion_field_topology
              (ring_of_integers (k:A ring)) p):(((num->A->bool) #
              (num->A->bool)->bool)^2^2)topology) /\
              hausdorff_space (general_linear_topology
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (adic_completion_field_topology (ring_of_integers
                  (k:A ring)) p):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)topology) /\
              locally_compact_space (general_linear_topology
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (adic_completion_field_topology (ring_of_integers
                  (k:A ring)) p):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)topology) /\
              second_countable (general_linear_topology
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (adic_completion_field_topology (ring_of_integers
                  (k:A ring)) p):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)topology) /\
              group_homomorphism ((general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group), (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group)) (\x. x) /\
              continuous_map ((general_linear_topology
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (adic_completion_field_topology (ring_of_integers
                  (k:A ring)) p):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)topology), (general_linear_topology
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (adic_completion_field_topology (ring_of_integers
                  (k:A ring)) p):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)topology)) (\x. x) /\
              local_at k p (gam:(((A->complex)->complex) #
                  ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
                  group_carrier (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) /\
              haar_measure (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) (general_linear_topology
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (adic_completion_field_topology (ring_of_integers
                  (k:A ring)) p):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)topology) (local_haar k p) /\
              (!x y. x IN {t | t IN group_carrier (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) /\ group_mul
                  (general_linear_group (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) (group_mul
                  (general_linear_group (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) t (local_at k p gam))
                  (group_inv (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) t) = (local_at k p gam)} /\
                     y IN {t | t IN group_carrier (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) /\ group_mul
                         (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) (group_mul
                         (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) t (local_at k p gam))
                         (group_inv (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) t) = (local_at k p
                         gam)}
                     ==> group_mul (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) x y = group_mul
                         (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) y x) /\
              haar_measure
                (subgroup_generated (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)group)
                   {t | t IN group_carrier (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) /\ group_mul
                       (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) (group_mul
                       (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) t (local_at k p gam))
                       (group_inv (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) t) = (local_at k p
                       gam)})
                (subtopology (general_linear_topology
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)) (adic_completion_field_topology
                    (ring_of_integers (k:A ring)) p):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)topology)
                   {t | t IN group_carrier (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) /\ group_mul
                       (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) (group_mul
                       (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) t (local_at k p gam))
                       (group_inv (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) t) = (local_at k p
                       gam)})
                ((ts:(A->bool)->(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)measure_space) p) /\
              borel_measurable_map ((general_linear_topology
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (adic_completion_field_topology (ring_of_integers
                  (k:A ring)) p):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)topology),euclidean) (if p IN
                  (s1:(A->bool)->bool) then (fs:(A->bool)->((num->A->bool) #
                  (num->A->bool)->bool)^2^2->complex) p else (\y. if y IN
                  local_integral_set (k:A ring) p then Cx(&1) else Cx(&0))) /\
              (?bd. !x. x IN group_carrier (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group)
                        ==> norm((if p IN (s1:(A->bool)->bool) then
                            (fs:(A->bool)->((num->A->bool) #
                            (num->A->bool)->bool)^2^2->complex) p else (\y. if
                            y IN local_integral_set (k:A ring) p then Cx(&1)
                            else Cx(&0))) x) <= bd)`
    (LABEL_TAC "locf") THENL
     [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC ORBA_LOWER_LOCAL THEN
      USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ORBA_LOWER_PSIL_TEST THEN
        MAP_EVERY EXISTS_TAC
         [`f:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
             (num->A->bool)->bool))^2^2->complex`;
             `fa:((A->complex)->complex)^2^2->complex`;
          `ffin:((A->bool)->(num->A->bool) #
              (num->A->bool)->bool)^2^2->complex`; `sx:(A->bool)->bool`] THEN
        ASM_REWRITE_TAC[];
        USE_THEN "hl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN sx
          ==> group_homomorphism ((general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group), (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group))
              (local_at k p) /\
              continuous_map ((general_linear_topology (adele_ring (k:A ring))
                  (adele_topology (k:A ring)):((((A->complex)->complex) #
                  ((A->bool)->(num->A->bool) #
                  (num->A->bool)->bool))^2^2)topology),
                  (general_linear_topology (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p))
                  (adic_completion_field_topology (ring_of_integers (k:A ring))
                  p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology))
                  (local_at k p)`
    (LABEL_TAC "plocf") THENL
     [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC ORBA_LOCAL_AT_HOMOMORPHISM THEN ASM_SIMP_TAC[];
      ALL_TAC] in
  let more_tac =
    SUBGOAL_THEN
     `!ka kl. compact_in (general_linear_topology (infinite_adele_ring (k:A
         ring)) (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology) ka /\
              (!p. p IN sx ==> compact_in (general_linear_topology
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (adic_completion_field_topology (ring_of_integers
                  (k:A ring)) p):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)topology) (kl p))
              ==> compact_in (general_linear_topology (adele_ring (k:A ring))
                  (adele_topology (k:A ring)):((((A->complex)->complex) #
                  ((A->bool)->(num->A->bool) #
                  (num->A->bool)->bool))^2^2)topology)
                   {x | x IN group_carrier (general_linear_group(adele_ring
                       (k:A ring)):((((A->complex)->complex) #
                       ((A->bool)->(num->A->bool) #
                       (num->A->bool)->bool))^2^2)group) /\ x IN
                       {x:(((A->complex)->complex) # ((A->bool)->(num->A->bool)
                       # (num->A->bool)->bool))^2^2 | !p. prime_ideal
                       (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
                       ring)}) /\ ~(p IN sx) ==> local_at (k:A ring) p x IN
                       local_integral_set k p} /\
                        ring_matrix_map FST x IN ka /\
                        !p. p IN sx ==> local_at k p x IN kl p}`
    (LABEL_TAC "boxf") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBA_COMPACT_BOX THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!ya yl. ya IN group_carrier (general_linear_group(infinite_adele_ring
         (k:A ring)):(((A->complex)->complex)^2^2)group) /\
              (!p. p IN sx ==> yl p IN group_carrier (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group))
              ==> ?x. x IN group_carrier (general_linear_group(adele_ring (k:A
                  ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool)
                  # (num->A->bool)->bool))^2^2)group) /\ x IN
                  {x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                  (num->A->bool)->bool))^2^2 | !p. prime_ideal
                  (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
                  /\ ~(p IN sx) ==> local_at (k:A ring) p x IN
                  local_integral_set k p} /\
                      ring_matrix_map FST x = ya /\
                      !p. p IN sx ==> local_at k p x = yl p`
    (LABEL_TAC "gluef") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBA_LOWER_GLUE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\ x IN {x:(((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> local_at (k:A ring) p x IN
         local_integral_set k p}
          ==> (f:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2->complex) (group_mul
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) (group_inv
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) x) (group_mul
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) gam x)) =
              (fa:((A->complex)->complex)^2^2->complex)
               (group_mul (general_linear_group(infinite_adele_ring (k:A
                   ring)):(((A->complex)->complex)^2^2)group) (group_inv
                   (general_linear_group(infinite_adele_ring (k:A
                   ring)):(((A->complex)->complex)^2^2)group) (ring_matrix_map
                   FST x)) (group_mul (general_linear_group(infinite_adele_ring
                   (k:A ring)):(((A->complex)->complex)^2^2)group)
                   (ring_matrix_map FST gam) (ring_matrix_map FST x))) *
              cproduct sx
               (\p. (if p IN (s1:(A->bool)->bool) then
                   (fs:(A->bool)->((num->A->bool) #
                   (num->A->bool)->bool)^2^2->complex) p else (\y. if y IN
                   local_integral_set (k:A ring) p then Cx(&1) else Cx(&0)))
                     (group_mul (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) (group_inv
                         (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) (local_at k p x))
                         (group_mul (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) (local_at k p gam)
                         (local_at k p x))))`
    (LABEL_TAC "factf") THENL
     [X_GEN_TAC `x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2` THEN STRIP_TAC THEN
      MATCH_MP_TAC ORBA_LOWER_FACT THEN
      EXISTS_TAC `ffin:((A->bool)->(num->A->bool) #
          (num->A->bool)->bool)^2^2->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
          ~((f:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2->complex) (group_mul
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) (group_inv
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) x) (group_mul
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) gam x)) = vec 0)
          ==> ?t0 x1. t0 IN {t | t IN group_carrier
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) /\ group_mul
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) (group_mul
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) t gam) (group_inv
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2)group) t) = gam} /\
                      x1 IN group_carrier (general_linear_group(adele_ring (k:A
                          ring)):((((A->complex)->complex) #
                          ((A->bool)->(num->A->bool) #
                          (num->A->bool)->bool))^2^2)group) /\ x1 IN
                          {x:(((A->complex)->complex) #
                          ((A->bool)->(num->A->bool) #
                          (num->A->bool)->bool))^2^2 | !p. prime_ideal
                          (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
                          ring)}) /\ ~(p IN sx) ==> local_at (k:A ring) p x IN
                          local_integral_set k p} /\
                      x = group_mul (general_linear_group(adele_ring (k:A
                          ring)):((((A->complex)->complex) #
                          ((A->bool)->(num->A->bool) #
                          (num->A->bool)->bool))^2^2)group) t0 x1`
    (LABEL_TAC "goodf") THENL
     [X_GEN_TAC `x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2` THEN STRIP_TAC THEN
      MATCH_MP_TAC ORBA_LOWER_GOOD THEN
      MAP_EVERY EXISTS_TAC
       [`s1:(A->bool)->bool`; `f:(((A->complex)->complex) #
           ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2->complex`;
        `fa:((A->complex)->complex)^2^2->complex`;
            `ffin:((A->bool)->(num->A->bool) #
            (num->A->bool)->bool)^2^2->complex`;
        `fs:(A->bool)->((num->A->bool) #
            (num->A->bool)->bool)^2^2->complex`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] in
  let inst_tac =
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group)`; `(general_linear_topology
         (adele_ring (k:A ring)) (adele_topology (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)topology)`; `\x:(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2.
         x`; `gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2`;
      `(@m:((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)measure_space. haar_measure
          (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
          ring))) m)`; `nu1:((((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)measure_space`;
      `f:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2->complex`; `v:complex`;
      `(general_linear_group(infinite_adele_ring (k:A
          ring)):(((A->complex)->complex)^2^2)group)`;
          `(general_linear_topology (infinite_adele_ring (k:A ring))
          (infinite_adele_topology (k:A
          ring)):(((A->complex)->complex)^2^2)topology)`;
          `\x:((A->complex)->complex)^2^2. x`;
      `ring_matrix_map FST (gam:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2):((A->complex)->complex)^2^2`;
      `arch_haar_gl2 (k:A
          ring)`; `ta:(((A->complex)->complex)^2^2)measure_space`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `\p:A->bool. (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
          (num->A->bool)->bool)^2^2)group)`; `\p:A->bool.
          (general_linear_topology (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) p)) (adic_completion_field_topology
          (ring_of_integers (k:A ring)) p):(((num->A->bool) #
          (num->A->bool)->bool)^2^2)topology)`;
      `\(p:A->bool) (x:((num->A->bool) # (num->A->bool)->bool)^2^2). x`;
      `\p:A->bool. local_at (k:A ring) p (gam:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)`;
      `\p:A->bool. local_haar (k:A ring) p`;
      `ts:(A->bool)->(((num->A->bool) #
          (num->A->bool)->bool)^2^2)measure_space`;
      `\p:A->bool. (if p IN (s1:(A->bool)->bool) then
          (fs:(A->bool)->((num->A->bool) # (num->A->bool)->bool)^2^2->complex)
          p else (\y. if y IN local_integral_set (k:A ring) p then Cx(&1) else
          Cx(&0)))`;
      `sx:(A->bool)->bool`; `ring_matrix_map FST:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2->((A->complex)->complex)^2^2`;
      `local_at (k:A ring)`; `{x:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 | !p.
          prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
          ring)}) /\ ~(p IN sx) ==> local_at (k:A ring) p x IN
          local_integral_set k p}`; `c0:real`]
     ORBA_PRODUCT_ORBITAL) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  let concl_tac =
    DISCH_THEN(DISJ_CASES_THEN2
     (fun th -> DISJ1_TAC THEN ACCEPT_TAC th) MP_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `wa:((A->complex)->complex)^2^2->real`
     (X_CHOOSE_THEN `wl:(A->bool)->((num->A->bool) #
         (num->A->bool)->bool)^2^2->real`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "wl") ASSUME_TAC)))) THEN
    DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`measure_integral (arch_haar_gl2 (k:A ring))
        (\y. (wa:((A->complex)->complex)^2^2->real) y %
             (fa:((A->complex)->complex)^2^2->complex)
              (group_mul (general_linear_group(infinite_adele_ring (k:A
                  ring)):(((A->complex)->complex)^2^2)group) (group_inv
                  (general_linear_group(infinite_adele_ring (k:A
                  ring)):(((A->complex)->complex)^2^2)group) y) (group_mul
                  (general_linear_group(infinite_adele_ring (k:A
                  ring)):(((A->complex)->complex)^2^2)group) (ring_matrix_map
                  FST (gam:(((A->complex)->complex) #
                  ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))
                  y)))`;
      `\p:A->bool.
          measure_integral (local_haar (k:A ring) p)
           (\y. (wl:(A->bool)->((num->A->bool) #
               (num->A->bool)->bool)^2^2->real) p y %
                (if p IN (s1:(A->bool)->bool) then
                    (fs:(A->bool)->((num->A->bool) #
                    (num->A->bool)->bool)^2^2->complex) p else (\y. if y IN
                    local_integral_set (k:A ring) p then Cx(&1) else Cx(&0)))
                 (group_mul (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) p)):(((num->A->bool) #
                     (num->A->bool)->bool)^2^2)group) (group_inv
                     (general_linear_group (fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                     (num->A->bool)->bool)^2^2)group) y) (group_mul
                     (general_linear_group (fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
                     (num->A->bool)->bool)^2^2)group) (local_at k p
                     (gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool)
                     # (num->A->bool)->bool))^2^2)) y)))`]
    THEN
    REWRITE_TAC[ORBA_ORBITAL_AS_TWISTED; is_twisted_orbital_integral_on] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `wa:((A->complex)->complex)^2^2->real` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      EXISTS_TAC `(wl:(A->bool)->((num->A->bool) #
          (num->A->bool)->bool)^2^2->real) p` THEN
      CONJ_TAC THENL
       [USE_THEN "wl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[]];
      ASM_REWRITE_TAC[]] in
  prove
 (`!(k:A ring) c0 s1 f fa ffin fs sx (gam:(((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) nu1 ta ts v.
     number_field k /\ is_unit_factorization k s1 f fa ffin fs /\
     FINITE sx /\ s1 SUBSET sx /\ (!p. p IN sx ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     gam IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
     gl2_regular_semisimple (adele_ring k) gam /\
     (!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx)
          ==> local_at k p gam IN local_integral_set k p /\
              ring_matrix_scalar (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_sub
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_pow (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_matrix_trace
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (local_at k p gam)) 2) (ring_mul
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_of_num (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) 4) (ring_matrix_det
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (local_at k p gam)))) IN
              local_integral_set k p) /\
     (!ha hl. borel_measurable_map ((general_linear_topology
         (infinite_adele_ring (k:A ring)) (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology),euclidean) ha /\
              measure_integrable (arch_haar_gl2 k) ha /\
              (!p. p IN sx
                   ==> borel_measurable_map ((general_linear_topology
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)) (adic_completion_field_topology
                       (ring_of_integers (k:A ring)) p):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)topology),euclidean) (hl p) /\
                       measure_integrable (local_haar k p) (hl p))
              ==> measure_integral (@m:((((A->complex)->complex) #
                  ((A->bool)->(num->A->bool) #
                  (num->A->bool)->bool))^2^2)measure_space. haar_measure
                  (general_linear_group(adele_ring (k:A ring)))
                  (general_linear_topology (adele_ring (k:A ring))
                  (adele_topology (k:A ring))) m)
                    (\x. if x IN {x:(((A->complex)->complex) #
                        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2
                        | !p. prime_ideal (ring_of_integers (k:A ring)) p /\
                        ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==> local_at
                        (k:A ring) p x IN local_integral_set k p}
                         then ha(ring_matrix_map FST x) *
                              cproduct sx (\p. hl p (local_at k p x))
                         else Cx(&0)) =
                  Cx c0 * measure_integral (arch_haar_gl2 k) ha *
                  cproduct sx (\p. measure_integral (local_haar k p) (hl p)))
                      /\
     haar_measure
       (subgroup_generated (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2)group) (group_centralizer
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2)group) {gam}))
       (subtopology (general_linear_topology (adele_ring (k:A ring))
           (adele_topology (k:A ring)):((((A->complex)->complex) #
           ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
           (group_centralizer (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
           (num->A->bool)->bool))^2^2)group) {gam})) nu1 /\
     haar_measure
       (subgroup_generated (general_linear_group(infinite_adele_ring (k:A
           ring)):(((A->complex)->complex)^2^2)group)
          (group_centralizer (general_linear_group(infinite_adele_ring (k:A
              ring)):(((A->complex)->complex)^2^2)group) {ring_matrix_map FST
              gam}))
       (subtopology (general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology (k:A
           ring)):(((A->complex)->complex)^2^2)topology)
          (group_centralizer (general_linear_group(infinite_adele_ring (k:A
              ring)):(((A->complex)->complex)^2^2)group) {ring_matrix_map FST
              gam})) ta /\
     (!p. p IN sx
          ==> haar_measure
                (subgroup_generated (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)group)
                   (group_centralizer (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) {local_at k p gam}))
                (subtopology (general_linear_topology
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)) (adic_completion_field_topology
                    (ring_of_integers (k:A ring)) p):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)topology)
                   (group_centralizer (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) {local_at k p gam}))
                       (ts p)) /\
     (!ha hl. borel_measurable_map ((general_linear_topology
         (infinite_adele_ring (k:A ring)) (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology),euclidean) ha /\
              measure_integrable ta ha /\
              (!p. p IN sx
                   ==> borel_measurable_map ((general_linear_topology
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)) (adic_completion_field_topology
                       (ring_of_integers (k:A ring)) p):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)topology),euclidean) (hl p) /\
                       measure_integrable (ts p) (hl p))
              ==> measure_integral nu1
                    (\x. if x IN {x:(((A->complex)->complex) #
                        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2
                        | !p. prime_ideal (ring_of_integers (k:A ring)) p /\
                        ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==> local_at
                        (k:A ring) p x IN local_integral_set k p}
                         then ha(ring_matrix_map FST x) *
                              cproduct sx (\p. hl p (local_at k p x))
                         else Cx(&0)) =
                  measure_integral ta ha *
                  cproduct sx (\p. measure_integral (ts p) (hl p))) /\
     is_orbital_integral_on (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) (general_linear_topology (adele_ring
         (k:A ring)) (adele_topology (k:A ring)):((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology) gam
         (@m:((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)measure_space. haar_measure
         (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
         (adele_ring (k:A ring)) (adele_topology (k:A ring))) m) nu1 f v
     ==> v = Cx(&0) /\
         ((!y. y IN group_carrier (general_linear_group(infinite_adele_ring
             (k:A ring)):(((A->complex)->complex)^2^2)group)
               ==> fa (group_mul (general_linear_group(infinite_adele_ring (k:A
                   ring)):(((A->complex)->complex)^2^2)group) (group_inv
                   (general_linear_group(infinite_adele_ring (k:A
                   ring)):(((A->complex)->complex)^2^2)group) y) (group_mul
                   (general_linear_group(infinite_adele_ring (k:A
                   ring)):(((A->complex)->complex)^2^2)group) (ring_matrix_map
                   FST gam) y)) = vec 0) \/
          (?p. p IN sx /\
               !y. y IN group_carrier (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) p)):(((num->A->bool) #
                   (num->A->bool)->bool)^2^2)group)
                   ==> (if p IN (s1:(A->bool)->bool) then
                       (fs:(A->bool)->((num->A->bool) #
                       (num->A->bool)->bool)^2^2->complex) p else (\y. if y IN
                       local_integral_set (k:A ring) p then Cx(&1) else
                       Cx(&0)))
                        (group_mul (general_linear_group
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)):(((num->A->bool)
                            # (num->A->bool)->bool)^2^2)group) (group_inv
                            (general_linear_group
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)):(((num->A->bool)
                            # (num->A->bool)->bool)^2^2)group) y) (group_mul
                            (general_linear_group
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)):(((num->A->bool)
                            # (num->A->bool)->bool)^2^2)group) (local_at k p
                            gam) y)) = vec 0)) \/
         (?va vl.
            is_orbital_integral_on (general_linear_group(infinite_adele_ring
                (k:A ring)):(((A->complex)->complex)^2^2)group)
                (general_linear_topology (infinite_adele_ring (k:A ring))
                (infinite_adele_topology (k:A
                ring)):(((A->complex)->complex)^2^2)topology)
              (ring_matrix_map FST gam) (arch_haar_gl2 k) ta fa va /\
            (!p. p IN sx
                 ==> is_orbital_integral_on (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) p)):(((num->A->bool) #
                     (num->A->bool)->bool)^2^2)group) (general_linear_topology
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) p)) (adic_completion_field_topology
                     (ring_of_integers (k:A ring)) p):(((num->A->bool) #
                     (num->A->bool)->bool)^2^2)topology)
                       (local_at k p gam) (local_haar k p) (ts p)
                       (if p IN (s1:(A->bool)->bool) then
                           (fs:(A->bool)->((num->A->bool) #
                           (num->A->bool)->bool)^2^2->complex) p else (\y. if y
                           IN local_integral_set (k:A ring) p then Cx(&1) else
                           Cx(&0))) (vl p)) /\
            v = Cx c0 * va * cproduct sx vl)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf";"uf";"fin";"sub";"pr";"gam";"rs";"gp";"hp";"h1";"ha";"hl";
           "cp";"orb"] (CONJUNCTS th))) THEN
  facts_tac THEN local_tac THEN more_tac THEN inst_tac THEN concl_tac);;

(* ========================================================================= *)
(* Part X. ORB_ADELIC_VANISH.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A scalar that is a twisted norm does not change "is a twisted norm up to  *)
(* conjugacy": if j(c1) = y^-1 N(d) y and c0 = z1 c1 with j(z1) = N(w1) for  *)
(* a unit w1, then j(c0) = y^-1 N(w1 d) y.                                   *)
(* ------------------------------------------------------------------------- *)

let ORBA_NORM_SCALAR_TRANSFER = prove
 (`!(r:A ring) (r':B ring) (j:A->B) (s:B->B) n (c0:A^2^2) z1 w1 (c1:A^2^2)
    d y.
     ring_homomorphism (r,r') j /\ ring_homomorphism (r',r') s /\
     ring_unit r z1 /\ ring_matrix r c1 /\ ring_unit r' w1 /\
     sigma_norm_pow (unit_group r') s n w1 = j z1 /\
     c0 = ring_matrix_mul r (ring_matrix_scalar r z1) c1 /\
     d IN group_carrier (general_linear_group r') /\
     y IN group_carrier (general_linear_group r') /\
     ring_matrix_map j c1 =
     group_mul (general_linear_group r') (group_inv (general_linear_group r')
         y)
       (group_mul (general_linear_group r')
          (sigma_norm_pow (general_linear_group r') (ring_matrix_map s) n d)
          y)
     ==> ?d'. d' IN group_carrier (general_linear_group r') /\
              ring_matrix_map j c0 =
              group_mul (general_linear_group r')
                (group_inv (general_linear_group r') y)
                (group_mul (general_linear_group r')
                   (sigma_norm_pow (general_linear_group r')
                      (ring_matrix_map s) n d') y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["hj";"hs";"z1";"c1";"w1";"nw";"c0";"d";"y";"nc"] (CONJUNCTS th)))
  THEN
  EXISTS_TAC `ring_matrix_mul r' (ring_matrix_scalar r' (w1:B)) (d:B^2^2)` THEN
  MP_TAC(ISPECL [`r':B ring`; `s:B->B`; `n:num`; `w1:B`; `d:B^2^2`]
    ORBA_SIGMA_NORM_POW_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "nw" SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "c0" SUBST1_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group (r':B ring):(B^2^2)group`;
      `ring_matrix_scalar r' (w1:B):B^2^2`; `d:B^2^2`] GROUP_MUL) THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `j:A->B`;
    `ring_matrix_scalar r (z1:A):A^2^2`; `c1:A^2^2`] RING_MATRIX_MAP_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_UNIT_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:A->B`; `z1:A`]
    (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_SCALAR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "nc" SUBST1_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC ORBA_SCALAR_CONJ THEN
  SUBGOAL_THEN
   `(j:A->B) z1 IN ring_carrier r' /\
    sigma_norm_pow (general_linear_group r') (ring_matrix_map (s:B->B)) n
      (d:B^2^2) IN group_carrier (general_linear_group r') /\
    group_inv (general_linear_group r') (y:B^2^2) IN
    group_carrier (general_linear_group r')`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER];
      MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r':B ring`; `r':B ring`; `s:B->B`]
       (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM);
      ASM_SIMP_TAC[GROUP_INV]];
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    USE_THEN "y" MP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]
    THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Base change and the twist in the semilocal component, for one adele (the  *)
(* entries of ORBA_SEMILOCAL_BASECHANGE and ORBA_SEMILOCAL_TWIST).           *)
(* ------------------------------------------------------------------------- *)

let ORBA_SEMILOCAL_BASECHANGE_ENTRY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p (a:(((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
     ==> RESTRICTION (prime_fibre (k,l) h p)
           (SND (adele_transport (k,l) h a)) =
         completion_fibre_hom (k,l) h p (SND a p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[adele_transport; completion_fibre_hom;
              finite_adele_transport; prime_fibre] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:B->bool` THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `prime_ideal (ring_of_integers l) (q:B->bool) /\
    IMAGE (h:A->B) p SUBSET q` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[]);;

let ORBA_SEMILOCAL_TWIST_ENTRY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) p (a:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\ prime_ideal (ring_of_integers
         (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
     ==> RESTRICTION (prime_fibre (k,l) h p)
           (SND (adele_transport (l,l) sg a)) =
         sigma_tensor (k,l) h p sg
           (RESTRICTION (prime_fibre (k,l) h p) (SND a))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[sigma_tensor; adele_transport; finite_adele_transport] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:B->bool` THEN
  REWRITE_TAC[RESTRICTION] THEN
  ASM_CASES_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p` THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
                 `q:B->bool`] GALOIS_PRIME_FIBRE_PREIMAGE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The components of the idelic norm identity: at infinity and in the fibre  *)
(* at a prime p, the twisted norm of the component of an idele w of l is the *)
(* base change of the component of its idele norm.                           *)
(* ------------------------------------------------------------------------- *)

let ORBA_ARCH_NORM_UNIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) w.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     ring_unit (adele_ring l) w
     ==> sigma_norm_pow (unit_group (infinite_adele_ring l))
           (infinite_adele_transport (l,l) sg) (extension_degree (k:A ring,l:B
               ring) h) (FST w) =
         infinite_adele_transport (k,l) h (FST (idelic_norm (k,l) h w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBA_IDELE_NORM_SIGMA) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(ISPECL
   [`unit_group (adele_ring (l:B ring))`;
    `unit_group (infinite_adele_ring (l:B ring))`;
    `FST:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))->((B->complex)->complex)`; `adele_transport (l:B
        ring,l) sg`;
    `infinite_adele_transport (l:B ring,l) sg`; `(extension_degree (k:A
        ring,l:B ring) h)`; `w:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))`]
   SIGMA_NORM_POW_HOM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[adele_transport];
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[adele_transport] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let ORBA_FIBRE_NORM_UNIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) p w.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
         /\ ring_unit (adele_ring l) w
     ==> sigma_norm_pow (unit_group (completion_fibre (k:A ring,l:B ring) h p))
         (sigma_tensor (k,l) h p sg)
           (extension_degree (k:A ring,l:B ring) h) (RESTRICTION (prime_fibre
               (k,l) h p) (SND w)) =
         completion_fibre_hom (k,l) h p (SND (idelic_norm (k,l) h w) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B
      ring`; `h:A->B`; `sg:B->B`; `w:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool))`]
    ORBA_IDELE_NORM_SIGMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBM_ADELE_FIBRE_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`unit_group (adele_ring (l:B ring))`; `unit_group (completion_fibre (k:A
       ring,l:B ring) h p)`;
    `\a:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)). RESTRICTION (prime_fibre (k:A ring,l:B ring) h
        p) (SND a)`;
    `adele_transport (l:B ring,l) sg`;
    `sigma_tensor (k:A ring,l:B ring) h p sg`; `(extension_degree (k:A ring,l:B
        ring) h)`; `w:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))`]
   SIGMA_NORM_POW_HOM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))` THEN DISCH_TAC THEN
      MATCH_MP_TAC ORBA_SEMILOCAL_TWIST_ENTRY THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ORBA_SEMILOCAL_BASECHANGE_ENTRY THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The components of the adelic matrix of a rational matrix; cancellation of *)
(* a scalar by its inverse; the inverse of an idelic norm is an idelic norm. *)
(* ------------------------------------------------------------------------- *)

let ORBA_RATIONAL_ARCH = prove
 (`!(k:A ring) (c:A^2^2).
     ring_matrix_map FST (ring_matrix_map (adele_map (k:A ring))
         c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2) = ring_matrix_map (infinite_adele_map k)
         c`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; adele_map]);;

let ORBA_SCALAR_CANCEL = prove
 (`!(r:A ring) a b (x:A^N^N).
     a IN ring_carrier r /\ b IN ring_carrier r /\
     ring_mul r a b = ring_1 r /\ ring_matrix r x
     ==> x = ring_matrix_mul r (ring_matrix_scalar r a)
               (ring_matrix_mul r (ring_matrix_scalar r b) x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
               RING_MATRIX_SCALAR_MUL; RING_MATRIX_SCALAR_1;
               RING_MATRIX_MUL_LID]);;

let ORBA_NORM_IDELE_INVERSE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) z.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     z IN IMAGE (idelic_norm (k,l) h) {y | ring_unit (adele_ring l) y}
     ==> ring_unit (adele_ring k) z /\
         ?w1. ring_unit (adele_ring l) w1 /\
              ring_unit (adele_ring k) (idelic_norm (k,l) h w1) /\
              ring_mul (adele_ring k) (idelic_norm (k,l) h w1) z =
              ring_1 (adele_ring k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `w0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP ORBA_HOM) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  EXISTS_TAC `ring_inv (adele_ring l) (w0:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool)))` THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_LINV]);;

(* ------------------------------------------------------------------------- *)
(* At one place (components pk of the adeles of k, pq of the adeles of l,    *)
(* base change j and twist s of the components): if the component of z x is  *)
(* a twisted norm up to conjugacy and the inverse z1 of z is the norm of w1  *)
(* at this place, then the component of x is a twisted norm up to conjugacy. *)
(* ------------------------------------------------------------------------- *)

let ORBA_VANISH_PLACE = prove
 (`!(ra:C ring) (rb:D ring) (r:A ring) (r':B ring) (pk:C->A) (pq:D->B)
    (j:A->B) (s:B->B) n (x:C^2^2) z z1 w1.
     ring_homomorphism (ra,r) pk /\ ring_homomorphism (rb,r') pq /\
     ring_homomorphism (r,r') j /\ ring_homomorphism (r',r') s /\
     ring_matrix ra x /\ ring_unit ra z /\ ring_unit ra z1 /\
     ring_mul ra z1 z = ring_1 ra /\ ring_unit rb w1 /\
     sigma_norm_pow (unit_group r') s n (pq w1) = j (pk z1) /\
     (?d y. d IN group_carrier (general_linear_group r') /\
            y IN group_carrier (general_linear_group r') /\
            ring_matrix_map j
              (ring_matrix_map pk
                 (ring_matrix_mul ra (ring_matrix_scalar ra z) x)) =
            group_mul (general_linear_group r')
              (group_inv (general_linear_group r') y)
              (group_mul (general_linear_group r')
                 (sigma_norm_pow (general_linear_group r')
                    (ring_matrix_map s) n d) y))
     ==> ?d y. d IN group_carrier (general_linear_group r') /\
               y IN group_carrier (general_linear_group r') /\
               ring_matrix_map j (ring_matrix_map pk x) =
               group_mul (general_linear_group r')
                 (group_inv (general_linear_group r') y)
                 (group_mul (general_linear_group r')
                    (sigma_norm_pow (general_linear_group r')
                       (ring_matrix_map s) n d) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["hpk";"hpq";"hj";"hs";"x";"z";"z1";"inv";"w1";"nu";"ex"]
          (CONJUNCTS th))) THEN
  REMOVE_THEN "ex" (X_CHOOSE_THEN `d:B^2^2`
    (X_CHOOSE_THEN `y:B^2^2` STRIP_ASSUME_TAC)) THEN
  ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN EXISTS_TAC `y:B^2^2` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `j:A->B`; `s:B->B`; `n:num`;
    `ring_matrix_map (pk:C->A) (x:C^2^2)`; `(pk:C->A) z1`; `(pq:D->B) w1`;
    `ring_matrix_map (pk:C->A)
       (ring_matrix_mul ra (ring_matrix_scalar ra z) (x:C^2^2))`;
    `d:B^2^2`; `y:B^2^2`] ORBA_NORM_SCALAR_TRANSFER) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ra:C ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `ra:C ring` THEN
    ASM_REWRITE_TAC[RING_MATRIX_MUL];
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `rb:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ra:C ring`; `z1:C`; `z:C`; `x:C^2^2`]
   (INST_TYPE [`:2`,`:N`] ORBA_SCALAR_CANCEL)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  MP_TAC(ISPECL
   [`ra:C ring`; `r:A ring`; `pk:C->A`;
    `ring_matrix_scalar ra (z1:C):C^2^2`;
    `ring_matrix_mul ra (ring_matrix_scalar ra z) (x:C^2^2)`]
   RING_MATRIX_MAP_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_UNIT_IN_CARRIER; RING_MATRIX_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[]);;

(* The instances at infinity and in the fibre at a prime.                    *)

let ORBA_VANISH_ARCH = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) z w1.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     c IN group_carrier(general_linear_group k) /\
     ring_unit (adele_ring k) z /\ ring_unit (adele_ring l) w1 /\
     ring_unit (adele_ring k) (idelic_norm (k,l) h w1) /\
     ring_mul (adele_ring k) (idelic_norm (k,l) h w1) z =
     ring_1 (adele_ring k) /\
     (?d y. d IN group_carrier (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\ y IN group_carrier
         (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\
            (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
                h):((A->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
                (ring_matrix_map FST (ring_matrix_mul (adele_ring (k:A ring))
                (ring_matrix_scalar (adele_ring (k:A ring)) z) (ring_matrix_map
                (adele_map (k:A ring)) c:(((A->complex)->complex) #
                ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))) =
            group_mul (general_linear_group(infinite_adele_ring (l:B
                ring)):(((B->complex)->complex)^2^2)group) (group_inv
                (general_linear_group(infinite_adele_ring (l:B
                ring)):(((B->complex)->complex)^2^2)group) y)
              (group_mul (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) (sigma_norm_pow
                  (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map
                  (infinite_adele_transport (l:B ring,l)
                  sg):((B->complex)->complex)^2^2 ->
                  ((B->complex)->complex)^2^2) (extension_degree (k:A ring,l:B
                  ring) h) d) y))
     ==> ?d y. d IN group_carrier (general_linear_group(infinite_adele_ring
         (l:B ring)):(((B->complex)->complex)^2^2)group) /\ y IN group_carrier
         (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\
               (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
                   h):((A->complex)->complex)^2^2 ->
                   ((B->complex)->complex)^2^2) (ring_matrix_map FST
                   (ring_matrix_map (adele_map (k:A ring))
                   c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                   (num->A->bool)->bool))^2^2)) =
               group_mul (general_linear_group(infinite_adele_ring (l:B
                   ring)):(((B->complex)->complex)^2^2)group) (group_inv
                   (general_linear_group(infinite_adele_ring (l:B
                   ring)):(((B->complex)->complex)^2^2)group) y)
                 (group_mul (general_linear_group(infinite_adele_ring (l:B
                     ring)):(((B->complex)->complex)^2^2)group)
                    (sigma_norm_pow (general_linear_group(infinite_adele_ring
                        (l:B ring)):(((B->complex)->complex)^2^2)group)
                        (ring_matrix_map (infinite_adele_transport (l:B ring,l)
                        sg):((B->complex)->complex)^2^2 ->
                        ((B->complex)->complex)^2^2) (extension_degree (k:A
                        ring,l:B ring) h) d) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nfk";"nfl";"hom";"gal";"sg";"gen";"c";"z";"w1";"z1";"inv";"ex"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_ring (l:B ring)`;
    `infinite_adele_ring (k:A ring)`; `infinite_adele_ring (l:B ring)`;
    `FST:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))->((A->complex)->complex)`;
        `FST:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))->((B->complex)->complex)`;
    `infinite_adele_transport (k:A ring,l:B ring) h`;
    `infinite_adele_transport (l:B ring,l) sg`; `(extension_degree (k:A
        ring,l:B ring) h)`; `(ring_matrix_map (adele_map (k:A ring))
        c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2)`;
    `z:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))`; `idelic_norm (k:A ring,l:B ring) h
        w1`; `w1:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))`]
   ORBA_VANISH_PLACE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
    REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
    MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT THEN
    MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC ORBA_ARCH_NORM_UNIT THEN ASM_REWRITE_TAC[]]);;

let ORBA_VANISH_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) z w1 p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     c IN group_carrier(general_linear_group k) /\
     ring_unit (adele_ring k) z /\ ring_unit (adele_ring l) w1 /\
     ring_unit (adele_ring k) (idelic_norm (k,l) h w1) /\
     ring_mul (adele_ring k) (idelic_norm (k,l) h w1) z =
     ring_1 (adele_ring k) /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
         /\
     (?d y. d IN group_carrier (general_linear_group (completion_fibre (k:A
         ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)group) /\ y IN group_carrier
         (general_linear_group (completion_fibre (k:A ring,l:B ring) h
         p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group) /\
            (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
                p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
                (local_at k p (ring_matrix_mul (adele_ring (k:A ring))
                (ring_matrix_scalar (adele_ring (k:A ring)) z) (ring_matrix_map
                (adele_map (k:A ring)) c:(((A->complex)->complex) #
                ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))) =
            group_mul (general_linear_group (completion_fibre (k:A ring,l:B
                ring) h p):(((B->bool)->(num->B->bool) #
                (num->B->bool)->bool)^2^2)group) (group_inv
                (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                p):(((B->bool)->(num->B->bool) #
                (num->B->bool)->bool)^2^2)group) y)
              (group_mul (general_linear_group (completion_fibre (k:A ring,l:B
                  ring) h p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group)
                 (sigma_norm_pow (general_linear_group (completion_fibre (k:A
                     ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool)^2^2)group)
                    (ring_matrix_map (sigma_tensor (k,l) h p sg))
                        (extension_degree (k:A ring,l:B ring) h) d)
                 y))
     ==> ?d y. d IN group_carrier (general_linear_group (completion_fibre (k:A
         ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)group) /\ y IN group_carrier
         (general_linear_group (completion_fibre (k:A ring,l:B ring) h
         p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group) /\
               (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
                   p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                   ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
                   (local_at k p (ring_matrix_map (adele_map (k:A ring))
                   c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                   (num->A->bool)->bool))^2^2)) =
               group_mul (general_linear_group (completion_fibre (k:A ring,l:B
                   ring) h p):(((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool)^2^2)group) (group_inv
                   (general_linear_group (completion_fibre (k:A ring,l:B ring)
                   h p):(((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool)^2^2)group) y)
                 (group_mul (general_linear_group (completion_fibre (k:A
                     ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool)^2^2)group)
                    (sigma_norm_pow (general_linear_group (completion_fibre
                        (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                        (num->B->bool)->bool)^2^2)group)
                       (ring_matrix_map (sigma_tensor (k,l) h p sg))
                           (extension_degree (k:A ring,l:B ring) h) d)
                    y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ORBA_LOCAL_AT] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nfk";"nfl";"hom";"gal";"sg";"gen";"c";"z";"w1";"z1";"inv";
           "pp1";"pp2";"ex"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_ring (l:B ring)`;
    `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        p))`; `(completion_fibre (k:A ring,l:B ring) h p)`;
    `\a:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool)). SND a (p:A->bool)`;
    `\a:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)). RESTRICTION (prime_fibre (k:A ring,l:B ring) h
        p) (SND a)`;
    `completion_fibre_hom (k:A ring,l:B ring) h p`;
    `sigma_tensor (k:A ring,l:B ring) h p sg`; `(extension_degree (k:A ring,l:B
        ring) h)`; `(ring_matrix_map (adele_map (k:A ring))
        c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2)`;
    `z:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))`; `idelic_norm (k:A ring,l:B ring) h
        w1`; `w1:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))`]
   ORBA_VANISH_PLACE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ORBA_LOCAL_RING_HOM THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBM_ADELE_FIBRE_MAP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
      SIGMA_TENSOR_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC ORBA_FIBRE_NORM_UNIT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant of a scalar multiple; the component at a prime of a      *)
(* scalar matrix; an idele is a unit at almost all primes.                   *)
(* ------------------------------------------------------------------------- *)

let ORBA_DISC_SCALAR = prove
 (`!(r:A ring) a (x:A^2^2).
     a IN ring_carrier r /\ ring_matrix r x
     ==> ring_sub r
           (ring_pow r
              (ring_matrix_trace r
                 (ring_matrix_mul r (ring_matrix_scalar r a) x)) 2)
           (ring_mul r (ring_of_num r 4)
              (ring_matrix_det r
                 (ring_matrix_mul r (ring_matrix_scalar r a) x))) =
         ring_mul r (ring_pow r a 2)
           (ring_sub r (ring_pow r (ring_matrix_trace r x) 2)
              (ring_mul r (ring_of_num r 4) (ring_matrix_det r x)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_SCALAR_MUL;
               DIMINDEX_2] THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^2^2`] RING_MATRIX_TRACE_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^2^2`] RING_MATRIX_DET) THEN
  SPEC_TAC(`ring_matrix_det r (x:A^2^2)`,`dt:A`) THEN
  SPEC_TAC(`ring_matrix_trace r (x:A^2^2)`,`t:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC `(a:A) IN ring_carrier r` THEN
  UNDISCH_TAC `(t:A) IN ring_carrier r` THEN
  UNDISCH_TAC `(dt:A) IN ring_carrier r` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC);;

let ORBA_SCALAR_LOCAL_AT = prove
 (`!(k:A ring) p z.
     number_field k /\ prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})
     ==> local_at k p (ring_matrix_scalar (adele_ring k) z) =
         ring_matrix_scalar (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) (SND z p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ORBA_LOCAL_AT] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `(fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) p))`; `\a:(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool)). SND a (p:A->bool)`;
    `z:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))`] (INST_TYPE [`:2`,`:N`]
        RING_MATRIX_MAP_SCALAR)) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC ORBA_LOCAL_RING_HOM THEN ASM_REWRITE_TAC[]);;

let ORBA_IDELE_UNIT_COFINITE = prove
 (`!(k:A ring) z.
     number_field k /\ ring_unit (adele_ring k) z
     ==> FINITE {p | prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)}) /\
                     ~(ring_matrix_scalar (fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) p)) (SND z p) IN
                       local_integral_set k p)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_matrix_scalar (adele_ring k) (z:(((A->complex)->complex)
       # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))):(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2`]
   ORBA_LOCAL_AT_INTEGRAL_COFINITE) THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers (k:A ring)) (p:A->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(p:A->bool) = {ring_0 (k:A ring)}` THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ORBA_SCALAR_LOCAL_AT]);;

(* The good-prime hypothesis of the lower side for gam = z x, from the same  *)
(* for x and the integrality of the scalar z at p.                           *)

let ORBA_GOOD_PRIME_SCALAR = prove
 (`!(k:A ring) p z (x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2).
     number_field k /\ prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)}) /\
     ring_unit (adele_ring k) z /\ ring_matrix (adele_ring k) x /\
     ring_matrix_scalar (fraction_ring(adic_completion_ring (ring_of_integers
         (k:A ring)) p)) (SND z p) IN local_integral_set k p /\
     local_at k p x IN local_integral_set k p /\
     ring_matrix_scalar (fraction_ring(adic_completion_ring (ring_of_integers
         (k:A ring)) p)) (ring_sub (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) p)) (ring_pow
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
         (ring_matrix_trace (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) p)) (local_at k p x)) 2) (ring_mul
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
         (ring_of_num (fraction_ring(adic_completion_ring (ring_of_integers
         (k:A ring)) p)) 4) (ring_matrix_det
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
         (local_at k p x)))) IN
     local_integral_set k p
     ==> local_at k p (ring_matrix_mul (adele_ring (k:A ring))
         (ring_matrix_scalar (adele_ring (k:A ring)) z) x) IN
         local_integral_set k p /\
         ring_matrix_scalar (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) (ring_sub
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (ring_pow (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) (ring_matrix_trace
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (local_at k p (ring_matrix_mul (adele_ring (k:A ring))
             (ring_matrix_scalar (adele_ring (k:A ring)) z) x))) 2) (ring_mul
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (ring_of_num (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) 4) (ring_matrix_det
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (local_at k p (ring_matrix_mul (adele_ring (k:A ring))
             (ring_matrix_scalar (adele_ring (k:A ring)) z) x))))) IN
         local_integral_set k p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A
      ring`; `p:A->bool`] ORBA_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN
  DISCH_THEN(LABEL_TAC "mulc" o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_RING_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `local_at (k:A ring) p (ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_scalar (adele_ring (k:A ring)) z) x) =
    ring_matrix_mul (fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) p)) (ring_matrix_scalar (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) p)) (SND z p))
      (local_at k p x)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `z:(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))`]
      ORBA_SCALAR_LOCAL_AT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[ORBA_LOCAL_AT] THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND (z:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))) (p:A->bool) IN ring_carrier
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)) /\
    ring_matrix (fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) p)) (local_at (k:A ring) p (x:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`adele_ring (k:A ring)`; `(fraction_ring(adic_completion_ring
           (ring_of_integers (k:A ring)) p))`; `\a:(((A->complex)->complex) #
           ((A->bool)->(num->A->bool) # (num->A->bool)->bool)). SND a
           (p:A->bool)`;
        `z:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
            (num->A->bool)->bool))`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      REWRITE_TAC[ORBA_LOCAL_AT] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
    THEN USE_THEN "mulc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ORBA_DISC_SCALAR; RING_POW_2] THEN
  SUBGOAL_THEN
   `(ring_sub (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       p)) (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) p)) (ring_matrix_trace (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) p)) (local_at (k:A ring) p
       (x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2))) 2) (ring_mul
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
       (ring_of_num (fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) p)) 4) (ring_matrix_det (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) p)) (local_at (k:A ring) p
       (x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2))))) IN
    ring_carrier (fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) p))`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_SUB; RING_POW; RING_MUL; RING_OF_NUM; RING_MATRIX_DET;
             RING_MATRIX_TRACE_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_scalar (fraction_ring(adic_completion_ring (ring_of_integers
       (k:A ring)) p))
      (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers (k:A
          ring)) p))
         (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers (k:A
             ring)) p)) (SND (z:(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))) (p:A->bool))
             (SND z p))
         (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers (k:A
             ring)) p)) (ring_pow (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) (ring_matrix_trace
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (local_at (k:A ring) p (x:(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))) 2)
             (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
             (k:A ring)) p)) (ring_of_num (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) 4) (ring_matrix_det
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (local_at (k:A ring) p (x:(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)))))) =
    group_mul (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
        (num->A->bool)->bool)^2^2)group)
      (group_mul (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
          (num->A->bool)->bool)^2^2)group)
         (ring_matrix_scalar (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) (SND (z:(((A->complex)->complex)
             # ((A->bool)->(num->A->bool) # (num->A->bool)->bool)))
             (p:A->bool)))
         (ring_matrix_scalar (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) (SND z p)))
      (ring_matrix_scalar (fraction_ring(adic_completion_ring (ring_of_integers
          (k:A ring)) p))
         (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers (k:A
             ring)) p)) (ring_pow (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) (ring_matrix_trace
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (local_at (k:A ring) p (x:(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))) 2)
             (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
             (k:A ring)) p)) (ring_of_num (fraction_ring(adic_completion_ring
             (ring_of_integers (k:A ring)) p)) 4) (ring_matrix_det
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (local_at (k:A ring) p (x:(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_MUL];
    USE_THEN "mulc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mulc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The components of a regular semisimple element of GL2 of the adeles of k  *)
(* are regular semisimple elements of the component groups.                  *)

let ORBA_LOCAL_ELEMENTS = prove
 (`!(k:A ring) (gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2).
     number_field k /\ gam IN group_carrier (general_linear_group(adele_ring
         (k:A ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
     gl2_regular_semisimple (adele_ring k) gam
     ==> ring_matrix_map FST gam IN group_carrier
         (general_linear_group(infinite_adele_ring (k:A
         ring)):(((A->complex)->complex)^2^2)group) /\
         gl2_regular_semisimple (infinite_adele_ring k)
           (ring_matrix_map FST gam) /\
         !p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
             ring)})
             ==> local_at k p gam IN group_carrier (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                 ring)) p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
                 /\
                 gl2_regular_semisimple (fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) p)) (local_at k p gam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix (adele_ring k) (gam:(((A->complex)->complex) #
      ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool))^2^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_AT_HOMOMORPHISM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM o CONJUNCT1)
      THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ORBA_LOCAL_AT] THEN
      MATCH_MP_TAC GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
      EXISTS_TAC `adele_ring (k:A ring)` THEN
      ASM_SIMP_TAC[ORBA_LOCAL_RING_HOM]]]);;

(* ------------------------------------------------------------------------- *)
(* From the conclusion of the lower side: if at infinity or at a prime of sx *)
(* the component of gam is not a twisted norm up to conjugacy, the matching  *)
(* statement at that place (its second clause) makes the local orbital       *)
(* integral vanish, hence the product.                                       *)
(* ------------------------------------------------------------------------- *)

let ORBA_VANISH_OF_PRODUCT =
  let arch_tac =
    SUBGOAL_THEN `va = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]) THEN
    USE_THEN "ma" (MP_TAC o CONJUNCT2 o REWRITE_RULE
     [are_matching_arch;
       INFINITE_ADELE_TRANSPORT_LAMBDA; are_matching_on; LET_DEF;
      LET_END_DEF]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_matrix_map FST (gam:(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2):((A->complex)->complex)^2^2`;
      `ta:(((A->complex)->complex)^2^2)measure_space`] THEN
    ASM_REWRITE_TAC[] in
  let prime_tac =
    FIRST_X_ASSUM(X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "pr" (MP_TAC o SPEC `p0:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(vl:(A->bool)->complex) p0 = Cx(&0)` ASSUME_TAC THENL
     [USE_THEN "ml" (MP_TAC o SPEC `p0:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `phv:((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2->complex`
       (MP_TAC o CONJUNCT2 o REWRITE_RULE
         [are_matching_local; are_matching_on; LET_DEF; LET_END_DEF])) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`local_at (k:A ring) p0 (gam:(((A->complex)->complex) #
           ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)`;
        `(ts:(A->bool)->(((num->A->bool) #
            (num->A->bool)->bool)^2^2)measure_space) p0`] THEN
      USE_THEN "loc" (MP_TAC o SPEC `p0:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "hl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "ol" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `cproduct sx (vl:(A->bool)->complex) = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN EXISTS_TAC `p0:A->bool` THEN
      ASM_REWRITE_TAC[]] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) s1 fa fs sx
     (gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
     (num->A->bool)->bool))^2^2)
    ta ts c0 v pha.
     number_field k /\ FINITE sx /\ (!p. p IN sx ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     gam IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
     gl2_regular_semisimple (adele_ring k) gam /\
     haar_measure
       (subgroup_generated (general_linear_group(infinite_adele_ring (k:A
           ring)):(((A->complex)->complex)^2^2)group)
          (group_centralizer (general_linear_group(infinite_adele_ring (k:A
              ring)):(((A->complex)->complex)^2^2)group) {ring_matrix_map FST
              gam}))
       (subtopology (general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology (k:A
           ring)):(((A->complex)->complex)^2^2)topology)
          (group_centralizer (general_linear_group(infinite_adele_ring (k:A
              ring)):(((A->complex)->complex)^2^2)group) {ring_matrix_map FST
              gam})) ta /\
     (!p. p IN sx
          ==> haar_measure
                (subgroup_generated (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)group)
                   (group_centralizer (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) {local_at k p gam}))
                (subtopology (general_linear_topology
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)) (adic_completion_field_topology
                    (ring_of_integers (k:A ring)) p):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)topology)
                   (group_centralizer (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)group) {local_at k p gam}))
                       (ts p)) /\
     are_matching_arch (k,l) h sg pha fa /\
     (!p. p IN sx ==> ?phv. are_matching_local (k,l) h p sg phv (if p IN
         (s1:(A->bool)->bool) then (fs:(A->bool)->((num->A->bool) #
         (num->A->bool)->bool)^2^2->complex) p else (\y. if y IN
         local_integral_set (k:A ring) p then Cx(&1) else Cx(&0)))) /\
     (~(?d y. d IN group_carrier (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\ y IN group_carrier
         (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\
              (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
                  h):((A->complex)->complex)^2^2 ->
                  ((B->complex)->complex)^2^2) (ring_matrix_map FST gam) =
              group_mul (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) (group_inv
                  (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) y)
                (group_mul (general_linear_group(infinite_adele_ring (l:B
                    ring)):(((B->complex)->complex)^2^2)group)
                   (sigma_norm_pow (general_linear_group(infinite_adele_ring
                       (l:B ring)):(((B->complex)->complex)^2^2)group)
                       (ring_matrix_map (infinite_adele_transport (l:B ring,l)
                       sg):((B->complex)->complex)^2^2 ->
                       ((B->complex)->complex)^2^2) (extension_degree (k:A
                       ring,l:B ring) h) d) y)) \/
      (?p. p IN sx /\
           ~(?d y. d IN group_carrier (general_linear_group (completion_fibre
               (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) /\
                   y IN group_carrier (general_linear_group (completion_fibre
                       (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) /\
                   (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
                       p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                       ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
                       (local_at k p gam) =
                   group_mul (general_linear_group (completion_fibre (k:A
                       ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) (group_inv
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) y)
                     (group_mul (general_linear_group (completion_fibre (k:A
                         ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group)
                        (sigma_norm_pow (general_linear_group (completion_fibre
                            (k:A ring,l:B ring) h
                            p):(((B->bool)->(num->B->bool) #
                            (num->B->bool)->bool)^2^2)group)
                           (ring_matrix_map (sigma_tensor (k,l) h p sg))
                           (extension_degree (k:A ring,l:B ring) h) d) y)))) /\
     (v = Cx(&0) /\
      ((!y. y IN group_carrier (general_linear_group(infinite_adele_ring (k:A
          ring)):(((A->complex)->complex)^2^2)group)
            ==> fa (group_mul (general_linear_group(infinite_adele_ring (k:A
                ring)):(((A->complex)->complex)^2^2)group) (group_inv
                (general_linear_group(infinite_adele_ring (k:A
                ring)):(((A->complex)->complex)^2^2)group) y) (group_mul
                (general_linear_group(infinite_adele_ring (k:A
                ring)):(((A->complex)->complex)^2^2)group) (ring_matrix_map FST
                gam) y)) = vec 0) \/
       (?p. p IN sx /\
            !y. y IN group_carrier (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                ring)) p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
                ==> (if p IN (s1:(A->bool)->bool) then
                    (fs:(A->bool)->((num->A->bool) #
                    (num->A->bool)->bool)^2^2->complex) p else (\y. if y IN
                    local_integral_set (k:A ring) p then Cx(&1) else Cx(&0)))
                     (group_mul (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) (group_inv
                         (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) y) (group_mul
                         (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) p)):(((num->A->bool) #
                         (num->A->bool)->bool)^2^2)group) (local_at k p gam)
                         y)) = vec 0)) \/
      (?va vl.
         is_orbital_integral_on (general_linear_group(infinite_adele_ring (k:A
             ring)):(((A->complex)->complex)^2^2)group)
             (general_linear_topology (infinite_adele_ring (k:A ring))
             (infinite_adele_topology (k:A
             ring)):(((A->complex)->complex)^2^2)topology)
           (ring_matrix_map FST gam) (arch_haar_gl2 k) ta fa va /\
         (!p. p IN sx
              ==> is_orbital_integral_on (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)group) (general_linear_topology
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (adic_completion_field_topology (ring_of_integers
                  (k:A ring)) p):(((num->A->bool) #
                  (num->A->bool)->bool)^2^2)topology)
                    (local_at k p gam) (local_haar k p) (ts p)
                    (if p IN (s1:(A->bool)->bool) then
                        (fs:(A->bool)->((num->A->bool) #
                        (num->A->bool)->bool)^2^2->complex) p else (\y. if y IN
                        local_integral_set (k:A ring) p then Cx(&1) else
                        Cx(&0))) (vl p)) /\
         v = Cx c0 * va * cproduct sx vl))
     ==> v = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nf";"fin";"pr";"gam";"rs";"ha";"hl";"ma";"ml";"nn";"side"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `gam:(((A->complex)->complex) #
      ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool))^2^2`] ORBA_LOCAL_ELEMENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loc"))) THEN
  REMOVE_THEN "side" (DISJ_CASES_THEN2
   (fun th -> REWRITE_TAC[th]) MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `va:complex`
   (X_CHOOSE_THEN `vl:(A->bool)->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "oa")
       (CONJUNCTS_THEN2 (LABEL_TAC "ol") SUBST1_TAC)))) THEN
  REMOVE_THEN "nn" DISJ_CASES_TAC THENL [arch_tac; prime_tac]);;

(* ------------------------------------------------------------------------- *)
(* The indicators of the integral points match at a prime where l is         *)
(* unramified: one prime above (INERT_UNIT_MATCHING) or several (LS_SPLIT_   *)
(* UNIT). The generator of a cyclic group of prime order is not the          *)
(* identity.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ORBA_GENERATOR_NOT_ID = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ prime(extension_degree (k,l) h) /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h
     ==> ~(sg = group_id(galois_group (k,l) h))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `finite_extension (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (k:A ring,l:B ring) h`;
    `{group_id (galois_group (k:A ring,l:B ring) h)}`]
   CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[CARD_SING] THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC `prime(extension_degree (k:A ring,l:B ring) h)` THEN
    REWRITE_TAC[SYM th; PRIME_1]));;

let ORBA_UNIT_MATCHING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ prime(extension_degree (k,l) h) /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
         /\
     (!q. q IN prime_fibre (k,l) h p
          ==> ramification_index (ring_of_integers k,ring_of_integers l) h q =
              1)
     ==> are_matching_local (k,l) h p sg
           (\x. if x IN semilocal_integral_set (k,l) h p
                then Cx(&1) else Cx(&0))
           (\x. if x IN local_integral_set k p then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?w. prime_fibre (k:A ring,l:B ring) h p = {w}` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `w:B->bool`) THEN
    MATCH_MP_TAC INERT_UNIT_MATCHING THEN EXISTS_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ORBA_GENERATOR_NOT_ID THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_SING]];
    MATCH_MP_TAC LS_SPLIT_UNIT THEN
    ASM_REWRITE_TAC[cbd_cyclic_extension]]);;

(* The primes that are bad for a rational elliptic matrix c: a finite set    *)
(* outside which the component of c is integral with unit discriminant       *)
(* (ORB_RATIONAL_GOOD_PRIMES, at d = y = 1).                                 *)

let ORBA_RATIONAL_GOOD_K = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ prime(extension_degree (k,l) h) /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     c IN gl2_elliptic_cell k
     ==> ?bs. FINITE bs /\ (!p. p IN bs ==> prime_ideal (ring_of_integers (k:A
         ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
              !p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
                  (k:A ring)}) /\ ~(p IN bs)
                  ==> local_at k p (ring_matrix_map (adele_map (k:A ring))
                      c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                      (num->A->bool)->bool))^2^2) IN local_integral_set k p /\
                      ring_matrix_scalar (fraction_ring(adic_completion_ring
                          (ring_of_integers (k:A ring)) p))
                        (ring_sub (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (ring_pow
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p))
                            (ring_matrix_trace
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (local_at k p
                            (ring_matrix_map (adele_map (k:A ring))
                            c:(((A->complex)->complex) #
                            ((A->bool)->(num->A->bool) #
                            (num->A->bool)->bool))^2^2))) 2) (ring_mul
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (ring_of_num
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) 4)
                            (ring_matrix_det
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (local_at k p
                            (ring_matrix_map (adele_map (k:A ring))
                            c:(((A->complex)->complex) #
                            ((A->bool)->(num->A->bool) #
                            (num->A->bool)->bool))^2^2))))) IN
                      local_integral_set k p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`;
    `group_id (general_linear_group (l:B ring)):B^2^2`;
    `group_id (general_linear_group (l:B ring)):B^2^2`]
   ORB_RATIONAL_GOOD_PRIMES) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(fun th -> EXISTS_TAC (rand(concl th)) THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN GEN_TAC THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* ORB_ADELIC_VANISH. c is not a norm: by ORB_NORM_CLASS_IMAGE_LOCAL it is   *)
(* not a norm up to conjugacy at infinity or at a prime v0; sx is s1 with    *)
(* the primes that are bad for c or for z and with v0; the orbital           *)
(* integral at z c is a product over infinity and sx (lower side), and the   *)
(* factor at the place where c is not a norm vanishes by the second clause   *)
(* of the matching statement there.                                          *)
(* ------------------------------------------------------------------------- *)

let ORB_ADELIC_VANISH =
  let setup_tac =
    REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       (zip ["nfk";"nfl";"hom";"gal";"prime";"sg";"gen";"fs1";"ps1";"unr";
             "mat";"ell";"nn";"zn";"h1";"orb"] (CONJUNCTS th))) THEN
    USE_THEN "mat" (MP_TAC o REWRITE_RULE[are_matching_at]) THEN
    DISCH_THEN(X_CHOOSE_THEN `pha:((B->complex)->complex)^2^2->complex`
     (X_CHOOSE_THEN `phf:((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2->complex`
       (X_CHOOSE_THEN `phs:(A->bool)->((B->bool)->(num->B->bool) #
           (num->B->bool)->bool)^2^2->complex`
         (X_CHOOSE_THEN `fa:((A->complex)->complex)^2^2->complex`
           (X_CHOOSE_THEN `ffin:((A->bool)->(num->A->bool) #
               (num->A->bool)->bool)^2^2->complex`
             (X_CHOOSE_THEN `fs:(A->bool)->((num->A->bool) #
                 (num->A->bool)->bool)^2^2->complex`
               (CONJUNCTS_THEN2 (LABEL_TAC "sf")
                 (CONJUNCTS_THEN2 (LABEL_TAC "uf")
                   (CONJUNCTS_THEN2 (LABEL_TAC "ma")
                     (LABEL_TAC "mloc")))))))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B
        ring`; `h:A->B`; `z:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))`]
      ORBA_NORM_IDELE_INVERSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zu")
     (X_CHOOSE_THEN `w1:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))`
       (CONJUNCTS_THEN2 (LABEL_TAC "w1")
         (CONJUNCTS_THEN2 (LABEL_TAC "z1") (LABEL_TAC "inv"))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] ORBA_ELLIPTIC_REGULAR_SEMISIMPLE)
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cg") (LABEL_TAC "crs"))] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`; `z:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))`] ORBA_LOWER_ELEMENT)
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rc")
       (CONJUNCTS_THEN2 (LABEL_TAC "gam") (LABEL_TAC "rs")))] in
  let place_tac =
    SUBGOAL_THEN
     `?vs. FINITE vs /\ (!p. p IN vs ==> prime_ideal (ring_of_integers (k:A
         ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
           (~(?d y. d IN group_carrier
               (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) /\
                    y IN group_carrier
                        (general_linear_group(infinite_adele_ring (l:B
                        ring)):(((B->complex)->complex)^2^2)group) /\
                    (ring_matrix_map (infinite_adele_transport (k:A ring,l:B
                        ring) h):((A->complex)->complex)^2^2 ->
                        ((B->complex)->complex)^2^2) (ring_matrix_map FST
                        (ring_matrix_map (adele_map (k:A ring))
                        c:(((A->complex)->complex) # ((A->bool)->(num->A->bool)
                        # (num->A->bool)->bool))^2^2)) =
                    group_mul (general_linear_group(infinite_adele_ring (l:B
                        ring)):(((B->complex)->complex)^2^2)group) (group_inv
                        (general_linear_group(infinite_adele_ring (l:B
                        ring)):(((B->complex)->complex)^2^2)group) y)
                      (group_mul (general_linear_group(infinite_adele_ring (l:B
                          ring)):(((B->complex)->complex)^2^2)group)
                         (sigma_norm_pow
                             (general_linear_group(infinite_adele_ring (l:B
                             ring)):(((B->complex)->complex)^2^2)group)
                             (ring_matrix_map (infinite_adele_transport (l:B
                             ring,l) sg):((B->complex)->complex)^2^2 ->
                             ((B->complex)->complex)^2^2) (extension_degree
                             (k:A ring,l:B ring) h) d) y)) \/
            (?p. p IN vs /\
                 ~(?d y. d IN group_carrier (general_linear_group
                     (completion_fibre (k:A ring,l:B ring) h
                     p):(((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool)^2^2)group) /\
                         y IN group_carrier (general_linear_group
                             (completion_fibre (k:A ring,l:B ring) h
                             p):(((B->bool)->(num->B->bool) #
                             (num->B->bool)->bool)^2^2)group) /\
                         (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
                             ring) h p):((num->A->bool) #
                             (num->A->bool)->bool)^2^2 ->
                             ((B->bool)->(num->B->bool) #
                             (num->B->bool)->bool)^2^2) (local_at k p
                             (ring_matrix_map (adele_map (k:A ring))
                             c:(((A->complex)->complex) #
                             ((A->bool)->(num->A->bool) #
                             (num->A->bool)->bool))^2^2)) =
                         group_mul (general_linear_group (completion_fibre (k:A
                             ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                             (num->B->bool)->bool)^2^2)group) (group_inv
                             (general_linear_group (completion_fibre (k:A
                             ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                             (num->B->bool)->bool)^2^2)group) y)
                           (group_mul (general_linear_group (completion_fibre
                               (k:A ring,l:B ring) h
                               p):(((B->bool)->(num->B->bool) #
                               (num->B->bool)->bool)^2^2)group)
                              (sigma_norm_pow (general_linear_group
                                  (completion_fibre (k:A ring,l:B ring) h
                                  p):(((B->bool)->(num->B->bool) #
                                  (num->B->bool)->bool)^2^2)group)
                                 (ring_matrix_map (sigma_tensor (k,l) h p sg))
                                 (extension_degree (k:A ring,l:B ring) h) d)
                                     y))))`
    (X_CHOOSE_THEN `vs:(A->bool)->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "fvs")
        (CONJUNCTS_THEN2 (LABEL_TAC "pvs") (LABEL_TAC "cn")))) THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
       (REWRITE_RULE[INFINITE_ADELE_TRANSPORT_LAMBDA; GSYM ORBA_RATIONAL_ARCH;
                     GSYM ORBG_LOCAL_AT_RATIONAL]
          ORB_NORM_CLASS_IMAGE_LOCAL)) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[DE_MORGAN_THM; NOT_FORALL_THM; NOT_IMP] THEN
      DISCH_THEN(DISJ_CASES_THEN2
       (X_CHOOSE_THEN `v0:A->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THENL
       [EXISTS_TAC `{v0:A->bool}` THEN REWRITE_TAC[FINITE_SING; IN_SING] THEN
        CONJ_TAC THENL
         [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        DISJ2_TAC THEN EXISTS_TAC `v0:A->bool` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `{}:(A->bool)->bool` THEN
        ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY]];
      ALL_TAC] in
  let sets_tac =
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`]
      ORBA_RATIONAL_GOOD_K) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `bs:(A->bool)->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "fbs")
        (CONJUNCTS_THEN2 (LABEL_TAC "pbs") (LABEL_TAC "gbs")))) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))`] ORBA_IDELE_UNIT_COFINITE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `zs = {p | prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
         (k:A ring)}) /\
                ~(ring_matrix_scalar (fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) p)) (SND
                    (z:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))) p) IN
                  local_integral_set (k:A ring) p)}` THEN
    DISCH_THEN(LABEL_TAC "fzs") THEN
    SUBGOAL_THEN
     `(!p. p IN zs ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})) /\
      (!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
          ring)}) /\ ~(p IN zs)
           ==> ring_matrix_scalar (fraction_ring(adic_completion_ring
               (ring_of_integers (k:A ring)) p)) (SND
               (z:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
               (num->A->bool)->bool))) p) IN
               local_integral_set (k:A ring) p)`
    (CONJUNCTS_THEN2 (LABEL_TAC "pzs") (LABEL_TAC "gzs")) THENL
     [EXPAND_TAC "zs" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN
      GEN_TAC THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    ABBREV_TAC `sx:(A->bool)->bool = s1 UNION (bs UNION (zs UNION vs))` THEN
    SUBGOAL_THEN
     `FINITE (sx:(A->bool)->bool) /\ s1 SUBSET sx /\
      (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
          {ring_0 (k:A ring)})) /\
      (!p. p IN vs ==> p IN sx) /\
      (!p. ~(p IN sx) ==> ~(p IN s1) /\ ~(p IN bs) /\ ~(p IN zs))`
    (fun th ->
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       (zip ["fsx";"ssx";"psx";"vsx";"nsx"] (CONJUNCTS th))) THENL
     [EXPAND_TAC "sx" THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[FINITE_UNION];
        REWRITE_TAC[SUBSET; IN_UNION] THEN SIMP_TAC[];
        REWRITE_TAC[IN_UNION] THEN GEN_TAC THEN STRIP_TAC THENL
         [USE_THEN "ps1" MATCH_MP_TAC; USE_THEN "pbs" MATCH_MP_TAC;
          USE_THEN "pzs" MATCH_MP_TAC; USE_THEN "pvs" MATCH_MP_TAC] THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_UNION] THEN SIMP_TAC[];
        REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN SIMP_TAC[]];
      ALL_TAC] in
  let good_tac =
    SUBGOAL_THEN
     `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx)
          ==> local_at k p (ring_matrix_mul (adele_ring (k:A ring))
              (ring_matrix_scalar (adele_ring (k:A ring)) z) (ring_matrix_map
              (adele_map (k:A ring)) c:(((A->complex)->complex) #
              ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)) IN
              local_integral_set k p /\
              ring_matrix_scalar (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p))
                (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers
                    (k:A ring)) p)) (ring_pow
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)) (ring_matrix_trace
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)) (local_at k p (ring_matrix_mul (adele_ring (k:A
                    ring)) (ring_matrix_scalar (adele_ring (k:A ring)) z)
                    (ring_matrix_map (adele_map (k:A ring))
                    c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2)))) 2) (ring_mul
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)) (ring_of_num (fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) p)) 4) (ring_matrix_det
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)) (local_at k p (ring_matrix_mul (adele_ring (k:A
                    ring)) (ring_matrix_scalar (adele_ring (k:A ring)) z)
                    (ring_matrix_map (adele_map (k:A ring))
                    c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2)))))) IN
              local_integral_set k p`
    (LABEL_TAC "gp") THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      USE_THEN "nsx" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MATCH_MP_TAC ORBA_GOOD_PRIME_SCALAR THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
        USE_THEN "gzs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "gbs" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        USE_THEN "gbs" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      ALL_TAC] in
  let meas_tac =
    MP_TAC(ISPEC `k:A ring` ORBA_HAAR_PRODUCT_K) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:real`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "hp0" o SPEC `sx:(A->bool)->bool`))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
         (adele_ring (k:A ring)) z) (ring_matrix_map (adele_map (k:A ring))
         c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2))`; `sx:(A->bool)->bool`;
      `nu1:((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)measure_space`]
          ORBA_CENTRALIZER_PRODUCT_K) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ta:(((A->complex)->complex)^2^2)measure_space`
     (X_CHOOSE_THEN `ts:(A->bool)->(((num->A->bool) #
         (num->A->bool)->bool)^2^2)measure_space`
       (CONJUNCTS_THEN2 (LABEL_TAC "hta")
         (CONJUNCTS_THEN2 (LABEL_TAC "hts") (LABEL_TAC "cp"))))) in
  let matching_tac =
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(p:A->bool) IN s1` THENL
     [EXISTS_TAC `(phs:(A->bool)->((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2->complex) p` THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "mloc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC
       `\x:((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2.
           if x IN semilocal_integral_set (k:A ring,l:B ring) h p
           then Cx(&1) else Cx(&0)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ORBA_UNIT_MATCHING THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "psx" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      USE_THEN "unr" MATCH_MP_TAC THEN EXISTS_TAC `p:A->bool` THEN
      ASM_REWRITE_TAC[]] in
  let nonnorm_tac =
    USE_THEN "cn" (DISJ_CASES_THEN2 (LABEL_TAC "cna")
     (X_CHOOSE_THEN `p0:A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cnp")))) THENL
     [DISJ1_TAC THEN USE_THEN "cna" MP_TAC THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC ORBA_VANISH_ARCH THEN
      MAP_EVERY EXISTS_TAC [`z:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))`; `w1:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))`] THEN
      ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `p0:A->bool` THEN CONJ_TAC THENL
       [USE_THEN "vsx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "cnp" MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_TAC THEN MATCH_MP_TAC ORBA_VANISH_FIBRE THEN
      MAP_EVERY EXISTS_TAC [`z:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))`; `w1:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))`] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "pvs" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]] in
  let side_tac =
    MATCH_MP_TAC ORBA_LOWER_SIDE THEN
    MAP_EVERY EXISTS_TAC
     [`f:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2->complex`; `ffin:((A->bool)->(num->A->bool)
         # (num->A->bool)->bool)^2^2->complex`;
      `nu1:((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)measure_space`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "hp0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) s1 ph f (c:A^2^2) z nu1 v.
   cbd_cyclic_extension (k,l) h sg /\
   FINITE s1 /\
   (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
   (!p q. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ~(p IN s1) /\ q IN prime_fibre (k,l) h p
          ==> ramification_index (ring_of_integers k,ring_of_integers l) h q =
              1) /\
   are_matching_at (k,l) h sg s1 ph f /\
   c IN gl2_elliptic_cell k /\
   ~(?d. d IN group_carrier(general_linear_group l:(B^2^2)group) /\ is_norm_rep
       (k,l) h sg c d) /\
   z IN (IMAGE (idelic_norm (k,l) h) {y | ring_unit (adele_ring l) y}) /\
   haar_measure
     (subgroup_generated (general_linear_group(adele_ring
         k):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) (group_centralizer
         (general_linear_group(adele_ring k):((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group)
         {ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
         (z)) ((ring_matrix_map (adele_map k) (c):((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)))}))
     (subtopology (general_linear_topology (adele_ring k) (adele_topology
         k):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)topology) (group_centralizer
         (general_linear_group(adele_ring k):((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)group)
         {ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
         (z)) ((ring_matrix_map (adele_map k) (c):((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)))})) nu1 /\
   is_orbital_integral_on (general_linear_group(adele_ring
       k):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2)group) (general_linear_topology (adele_ring
       k) (adele_topology k):((((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)topology)
       (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) (z))
       ((ring_matrix_map (adele_map k) (c):((((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)))) (@m.
       haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) nu1 f
              v
   ==> v = Cx(&0)`,
  setup_tac THEN place_tac THEN sets_tac THEN good_tac THEN meas_tac THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `s1:(A->bool)->bool`;
    `fa:((A->complex)->complex)^2^2->complex`; `fs:(A->bool)->((num->A->bool) #
        (num->A->bool)->bool)^2^2->complex`;
    `sx:(A->bool)->bool`; `(ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_scalar (adele_ring (k:A ring)) z) (ring_matrix_map
        (adele_map (k:A ring)) c:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))`;
    `ta:(((A->complex)->complex)^2^2)measure_space`;
    `ts:(A->bool)->(((num->A->bool) #
        (num->A->bool)->bool)^2^2)measure_space`; `c0:real`; `v:complex`;
    `pha:((B->complex)->complex)^2^2->complex`] ORBA_VANISH_OF_PRODUCT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL [matching_tac; nonnorm_tac; side_tac]);;

(* ========================================================================= *)
(* Part XI. The upper side: GL2 of the adeles of l by its infinite part and  *)
(* its semilocal components at the primes of k.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The semilocal component at p and the components at the primes q of l      *)
(* above p: projection, entries, integrality.                                *)
(* ------------------------------------------------------------------------- *)

let ORBA_SEMILOCAL_PROJECTION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p q (x:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2).
     q IN prime_fibre (k,l) h p
     ==> ring_matrix_map (\y. y q) (semilocal_component (k:A ring,l:B ring) h p
         (ring_matrix_map SND x)) = local_at l q x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[semilocal_component; ORBA_LOCAL_AT] THEN
  ASM_SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; semilocal_eval;
               RESTRICTION]);;

let ORBA_SEMILOCAL_ENTRY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p (x:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) i j.
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
     ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
         x))$i$j = RESTRICTION (prime_fibre (k,l) h p) (SND(x$i$j))`,
  SIMP_TAC[semilocal_component; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2;
           semilocal_eval]);;

let ORBA_SEMILOCAL_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p (x:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
         /\ x IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)
     ==> ((semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND x))
         IN semilocal_integral_set (k,l) h p <=>
          !q. q IN prime_fibre (k,l) h p
              ==> local_at l q x IN local_integral_set l q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBA_SEMILOCAL_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP ORBA_HOM o CONJUNCT1)] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN prime_fibre (k:A ring,l:B ring) h p
        ==> (local_at l q (x:(((B->complex)->complex) #
            ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) IN
            local_integral_set l q <=>
             !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> SND(x$i$j) q IN (IMAGE (ring_fractionate
                       (adic_completion_ring (ring_of_integers (l:B ring)) q)
                       {a | ring_regular (adic_completion_ring
                       (ring_of_integers (l:B ring)) q) a})
                       (ring_carrier(adic_completion_ring (ring_of_integers
                       (l:B ring)) q))) /\
                       SND((ring_matrix_inv (adele_ring l) x)$i$j) q IN
                       (IMAGE (ring_fractionate (adic_completion_ring
                           (ring_of_integers (l:B ring)) q) {a | ring_regular
                           (adic_completion_ring (ring_of_integers (l:B ring))
                           q) a}) (ring_carrier(adic_completion_ring
                           (ring_of_integers (l:B ring)) q))))`
  (fun th -> SIMP_TAC[th]) THENL
   [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBA_LOCAL_AT_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `q:B->bool`] PRIME_FIBRE_NONZERO) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[semilocal_integral_set; integral_units_set;
              integral_matrix_set; IN_ELIM_THM;
              CONJUNCT1(SPEC_ALL SEMILOCAL_INTEGERS_EQ_IMAGE)] THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group (completion_fibre (k:A ring,l:B ring) h
       p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
       (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
       (x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2))) =
    (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
        (ring_matrix_inv (adele_ring l) (x:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
    THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ORBA_SEMILOCAL_ENTRY; IN_CARTESIAN_PRODUCT; RESTRICTION;
               REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Every nonzero prime of l lies in the fibre of exactly one nonzero prime   *)
(* of k; equality in GL2 of the adeles of l by the infinite part and the     *)
(* semilocal components.                                                     *)
(* ------------------------------------------------------------------------- *)

let ORBA_PRIME_ABOVE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) q.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
     ==> ?p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ q IN prime_fibre (k,l) h p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
    FINITE_ADELE_BASECHANGE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `{a | a IN ring_carrier(ring_of_integers (k:A ring)) /\ (h:A->B) a IN q}`
  THEN ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM]);;

let ORBA_FIBRE_UNIQUE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p p' q.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
         /\ prime_ideal (ring_of_integers (k:A ring)) p' /\ ~(p' = {ring_0 (k:A
         ring)}) /\
     q IN prime_fibre (k,l) h p /\ q IN prime_fibre (k,l) h p'
     ==> p = p'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p':A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]));;

let ORBA_SEMILOCAL_GL_EQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (x:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
     (y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
     (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     x IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ y IN group_carrier
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group) /\
     ring_matrix_map FST x = ring_matrix_map FST y /\
     (!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) ==> (semilocal_component (k:A ring,l:B ring) h p
         (ring_matrix_map SND x)) = (semilocal_component (k:A ring,l:B ring) h
         p (ring_matrix_map SND y)))
     ==> x = y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBA_ADELE_GL_EQ THEN
  EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
    ORBA_PRIME_ABOVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    ORBA_SEMILOCAL_PROJECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The ring of the fibre over p as a product: its elements, the projections  *)
(* to the completions of l, equality of matrices by their projections.       *)
(* ------------------------------------------------------------------------- *)

let ORBA_FIBRE_CARRIER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p (x:((B->bool)->(num->B->bool) #
     (num->B->bool)->bool)).
     x IN ring_carrier (completion_fibre (k:A ring,l:B ring) h p) <=>
     (!q. ~(q IN prime_fibre (k,l) h p) ==> x q = ARB) /\
     (!q. q IN prime_fibre (k,l) h p ==> x q IN ring_carrier
         (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
         q)))`,
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
              IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM]);;

let ORBA_FIBRE_PROJECTION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p q.
     q IN prime_fibre (k,l) h p
     ==> ring_homomorphism ((completion_fibre (k:A ring,l:B ring) h p),
         (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q)))
         (\y. y q) /\
         group_homomorphism ((general_linear_group (completion_fibre (k:A
             ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)group), (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
             q)):(((num->B->bool) # (num->B->bool)->bool)^2^2)group))
           (ring_matrix_map (\y. y q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\P:B->bool.
       fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`;
    `prime_fibre (k:A ring,l:B ring) h p`; `q:B->bool`]
   RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[GSYM COMPLETION_FIBRE_PRIME_FIBRE] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[th; MATCH_MP
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) th]));;

let ORBA_FIBRE_GL_EQ =
  let ext_tac lbl =
    USE_THEN lbl (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `q:B->bool` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) p (u:((B->bool)->(num->B->bool) #
     (num->B->bool)->bool)^2^2) (u':((B->bool)->(num->B->bool) #
     (num->B->bool)->bool)^2^2).
     u IN group_carrier (general_linear_group (completion_fibre (k:A ring,l:B
         ring) h p):(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)group) /\ u' IN group_carrier
         (general_linear_group (completion_fibre (k:A ring,l:B ring) h
         p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group) /\
     (!q. q IN prime_fibre (k,l) h p
          ==> ring_matrix_map (\y. y q) u = ring_matrix_map (\y. y q) u')
     ==> u = u'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "u" o
    REWRITE_RULE[ring_matrix; DIMINDEX_2; ORBA_FIBRE_CARRIER] o
    MATCH_MP RING_MATRIX_GENERAL_LINEAR_GROUP)
   (CONJUNCTS_THEN2
     (LABEL_TAC "u'" o
      REWRITE_RULE[ring_matrix; DIMINDEX_2; ORBA_FIBRE_CARRIER] o
      MATCH_MP RING_MATRIX_GENERAL_LINEAR_GROUP)
     (LABEL_TAC "pr"))) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:B->bool` THEN
  ASM_CASES_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p` THENL
   [USE_THEN "pr" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\m:((num->B->bool) #
        (num->B->bool)->bool)^2^2. m$i$j`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2];
    ext_tac "u" THEN DISCH_THEN SUBST1_TAC THEN
    ext_tac "u'" THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Gluing over l in semilocal terms: an element of GL2 of the adeles of l    *)
(* with given infinite part, given semilocal components at finitely many     *)
(* primes of k and the identity at all the others.                           *)
(* ------------------------------------------------------------------------- *)

let ORBA_FIBRE_MEMBER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p q.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
         /\ q IN prime_fibre (k,l) h p
     ==> (prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 (l:B
         ring)})) /\
         {a | a IN ring_carrier(ring_of_integers k) /\ h a IN q} = p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let ORBA_FIBRES_FINITE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) f.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE f /\ (!p. p IN f ==> prime_ideal (ring_of_integers (k:A ring)) p /\
         ~(p = {ring_0 (k:A ring)}))
     ==> FINITE (UNIONS (IMAGE (prime_fibre (k,l) h) f))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_SIMP_TAC[RING_OF_INTEGERS]);;

let ORBA_FIBRES_MEMBER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) f q.
     q IN UNIONS (IMAGE (prime_fibre (k,l) h) f) <=>
     ?p. p IN f /\ q IN prime_fibre (k,l) h p`,
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE]);;

let ORBA_SEMILOCAL_GLUE =
  let fib_tac =
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `q:B->bool`] ORBA_FIBRE_MEMBER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  let proj_tac =
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `q:B->bool`] ORBA_FIBRE_PROJECTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  let data_tac =
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ORBA_FIBRES_FINITE THEN ASM_SIMP_TAC[];
      X_GEN_TAC `q:B->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
      USE_THEN "tl" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      fib_tac THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      ASM_REWRITE_TAC[] THEN proj_tac THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM o CONJUNCT2) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] in
  let comp_tac =
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `q:B->bool`; `b:(((B->complex)->complex) #
                       ((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool))^2^2`]
      ORBA_SEMILOCAL_PROJECTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    fib_tac THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ct")) THEN
    USE_THEN "loc" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ct" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `(p:A->bool) IN f` THENL
     [SUBGOAL_THEN
       `?p':A->bool. p' IN f /\
                     (q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p'`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
      EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `~(?p':A->bool. p' IN f /\
                       (q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p')`
      (fun th -> ASM_REWRITE_TAC[th]) THENL
       [DISCH_THEN(X_CHOOSE_THEN `p':A->bool` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `~((p:A->bool) IN f)` THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `p:A->bool = p'` (fun th -> ASM_REWRITE_TAC[th]) THEN
        MATCH_MP_TAC ORBA_FIBRE_UNIQUE THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`] THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "tl" (MP_TAC o SPEC `p':A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        proj_tac THEN
        DISCH_THEN(fun th -> REWRITE_TAC
         [CONJUNCT1(CONJUNCT2(MATCH_MP ORBA_HOM (CONJUNCT2 th)))])]] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (ya:((B->complex)->complex)^2^2)
    (tl:(A->bool)->((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
        (f:(A->bool)->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     ya IN group_carrier (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\ FINITE f /\
     (!p. p IN f ==> (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})) /\ tl p IN group_carrier (general_linear_group
         (completion_fibre (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool)
         # (num->B->bool)->bool)^2^2)group))
     ==> ?b. b IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ ring_matrix_map FST b = ya /\
             !p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
                 (k:A ring)})
                 ==> (semilocal_component (k:A ring,l:B ring) h p
                     (ring_matrix_map SND b)) =
                     if p IN f then tl p else group_id (general_linear_group
                         (completion_fibre (k:A ring,l:B ring) h
                         p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"ya";"fin";"tl"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `ya:((B->complex)->complex)^2^2`;
    `\q:B->bool.
        (ring_matrix_map (\y:((B->bool)->(num->B->bool) #
            (num->B->bool)->bool). y q)
          ((tl:(A->bool)->((B->bool)->(num->B->bool) #
              (num->B->bool)->bool)^2^2)
             {a | a IN ring_carrier(ring_of_integers (k:A ring)) /\
                  (h:A->B) a IN q}):((num->B->bool) #
                      (num->B->bool)->bool)^2^2)`;
    `UNIONS (IMAGE (prime_fibre (k:A ring,l:B ring) h) f)`]
   ORBA_ADELE_GLUE_LOCAL) THEN
  REWRITE_TAC[ORBA_FIBRES_MEMBER] THEN
  ANTS_TAC THENL [data_tac; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) #
      (num->B->bool)->bool))^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loc")))) THEN
  EXISTS_TAC `b:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
      (num->B->bool)->bool))^2^2` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBA_SEMILOCAL_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `b:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2` o CONJUNCT1 o
    MATCH_MP ORBA_HOM o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
    `(semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
        (b:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)))`;
    `if (p:A->bool) IN f then (tl:(A->bool)->((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2) p
     else group_id (general_linear_group (completion_fibre (k:A ring,l:B ring)
         h p):(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)group)`] ORBA_FIBRE_GL_EQ) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID]; comp_tac]);;

(* ------------------------------------------------------------------------- *)
(* The points of GL2 of the adeles of l that are semilocally integral at     *)
(* the primes of k outside sx are the points integral at the primes of l     *)
(* outside the fibres over sx: an open subgroup.                             *)
(* ------------------------------------------------------------------------- *)

let ORBA_USL_EQ =
  let uniq_tac lbl =
    DISCH_THEN(X_CHOOSE_THEN `p':A->bool` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN lbl MP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `p:A->bool = p'` (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC ORBA_FIBRE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "pr" (MP_TAC o SPEC `p':A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]] in
  let int_tac =
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool))^2^2`] ORBA_SEMILOCAL_INTEGRAL)
                       THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) sx (x:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})) /\ x IN group_carrier
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)
     ==> (x IN {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers (k:A
         ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
         semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND x) IN
         semilocal_integral_set (k:A ring,l:B ring) h p} <=> x IN
         {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2 | !q. prime_ideal (ring_of_integers (l:B
         ring)) q /\ ~(q = {ring_0 (l:B ring)}) /\ ~(q IN (UNIONS (IMAGE
         (prime_fibre (k:A ring,l:B ring) h) sx))) ==> local_at (l:B ring) q x
         IN local_integral_set l q})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"pr";"x"] (CONJUNCTS th))) THEN
  REWRITE_TAC[IN_ELIM_THM; ORBA_FIBRES_MEMBER] THEN EQ_TAC THEN
  DISCH_THEN(LABEL_TAC "int") THENL
   [X_GEN_TAC `q:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nq"))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
      ORBA_PRIME_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    int_tac THEN
    DISCH_THEN(fun th ->
      USE_THEN "int" (MP_TAC o SPEC `p:A->bool`) THEN REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REMOVE_THEN "nq" MP_TAC THEN REWRITE_TAC[] THEN
      EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `p:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "np"))) THEN
    int_tac THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `q:B->bool`] ORBA_FIBRE_MEMBER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1)] THEN
    USE_THEN "int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN uniq_tac "np"]);;

let ORBA_USL_SUBGROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sx.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)}))
     ==> group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) INTER {x:(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
         (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring)
         h p} =
         group_carrier (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) INTER
             {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2 | !q. prime_ideal (ring_of_integers
             (l:B ring)) q /\ ~(q = {ring_0 (l:B ring)}) /\ ~(q IN (UNIONS
             (IMAGE (prime_fibre (k:A ring,l:B ring) h) sx))) ==> local_at (l:B
             ring) q x IN local_integral_set l q} /\
         (group_carrier (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) INTER
             {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers
             (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
             semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
             x) IN semilocal_integral_set (k:A ring,l:B ring) h p}) subgroup_of
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) /\
         open_in (general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology)
             (group_carrier (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) INTER
             {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers
             (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
             semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
             x) IN semilocal_integral_set (k:A ring,l:B ring) h p})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2` THEN
    REWRITE_TAC[IN_INTER] THEN
    ASM_CASES_TAC `(x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2) IN group_carrier
        (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
        # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ORBA_USL_EQ THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC ORBA_INTEGRAL_OUTSIDE_SUBGROUP THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Compact boxes in GL2 of the adeles of l in semilocal terms: the fibre     *)
(* projections are continuous, the box over l that contains the semilocal    *)
(* box is compact, and the semilocal conditions are closed.                  *)
(* ------------------------------------------------------------------------- *)

let ORBA_FIBRE_PROJECTION_CONTINUOUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p q.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ q IN prime_fibre (k,l) h p
     ==> continuous_map ((general_linear_topology (completion_fibre (k:A
         ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B ring)
         h p) (\P. adic_completion_field_topology (ring_of_integers (l:B ring))
         P)):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)topology),
         (general_linear_topology (fraction_ring(adic_completion_ring
         (ring_of_integers (l:B ring)) q)) (adic_completion_field_topology
         (ring_of_integers (l:B ring)) q):(((num->B->bool) #
         (num->B->bool)->bool)^2^2)topology))
           (ring_matrix_map (\y. y q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    ORBA_FIBRE_MEMBER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    SEMILOCAL_TOPOLOGY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_ring] o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] ORBA_LOCAL_GL_TOPOLOGY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_ring] o CONJUNCT1)] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `q:B->bool`] ORBA_FIBRE_PROJECTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MP_TAC(ISPECL
     [`\P:B->bool.
         adic_completion_field_topology (ring_of_integers (l:B ring)) P`;
      `prime_fibre (k:A ring,l:B ring) h p`; `q:B->bool`]
     CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[]]);;

let ORBA_SEMILOCAL_CLOSED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sx
    (kl:(A->bool)->(((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2)->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE sx /\ (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p
         /\ ~(p = {ring_0 (k:A ring)})) /\
     (!p. p IN sx ==> compact_in (general_linear_topology (completion_fibre
         (k:A ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
         ring) h p) (\P. adic_completion_field_topology (ring_of_integers (l:B
         ring)) P)):(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)topology) (kl p))
     ==> closed_in (general_linear_topology (adele_ring (l:B ring))
         (adele_topology (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology)
          {x | x IN topspace (general_linear_topology (adele_ring (l:B ring))
              (adele_topology (l:B ring)):((((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology)
              /\
               !p. p IN sx
                   ==> x IN {x | x IN topspace (general_linear_topology
                       (adele_ring (l:B ring)) (adele_topology (l:B
                       ring)):((((B->complex)->complex) #
                       ((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool))^2^2)topology) /\
                                 (semilocal_component (k:A ring,l:B ring) h p
                                     (ring_matrix_map SND x)) IN kl p}}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"fin";"pr";"kl"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`(general_linear_topology (adele_ring (l:B ring)) (adele_topology (l:B
       ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)topology)`;
    `\p:A->bool. {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2 | x IN topspace (general_linear_topology
        (adele_ring (l:B ring)) (adele_topology (l:B
        ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)topology) /\
                    (semilocal_component (k:A ring,l:B ring) h p
                        (ring_matrix_map SND x)) IN
                    (kl:(A->bool)->(((B->bool)->(num->B->bool) #
                        (num->B->bool)->bool)^2^2)->bool) p}`;
    `sx:(A->bool)->bool`] CLOSED_IN_FORALL_FINITE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`\x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2. (semilocal_component (k:A ring,l:B ring) h p
       (ring_matrix_map SND x))`; `(general_linear_topology (adele_ring (l:B
       ring)) (adele_topology (l:B ring)):((((B->complex)->complex) #
       ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)topology)`; `(general_linear_topology
       (completion_fibre (k:A ring,l:B ring) h p) (product_topology
       (prime_fibre (k:A ring,l:B ring) h p) (\P.
       adic_completion_field_topology (ring_of_integers (l:B ring))
       P)):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)topology)`;
    `(kl:(A->bool)->(((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2)->bool) p`]
   CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBA_SEMILOCAL_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; SIMP_TAC[]];
      USE_THEN "kl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let ORBA_SEMILOCAL_BOX_OUTER =
  let fibm_tac =
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `q:B->bool`] ORBA_FIBRE_MEMBER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "pr" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) sx (ka:(((B->complex)->complex)^2^2)->bool)
    (kl:(A->bool)->(((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2)->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE sx /\ (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p
         /\ ~(p = {ring_0 (k:A ring)})) /\
     compact_in (general_linear_topology (infinite_adele_ring (l:B ring))
         (infinite_adele_topology (l:B
         ring)):(((B->complex)->complex)^2^2)topology) ka /\
     (!p. p IN sx ==> compact_in (general_linear_topology (completion_fibre
         (k:A ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
         ring) h p) (\P. adic_completion_field_topology (ring_of_integers (l:B
         ring)) P)):(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)topology) (kl p))
     ==> compact_in (general_linear_topology (adele_ring (l:B ring))
         (adele_topology (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology)
          {x | x IN group_carrier (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) /\ x IN
              {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2 | !q. prime_ideal (ring_of_integers
              (l:B ring)) q /\ ~(q = {ring_0 (l:B ring)}) /\ ~(q IN (UNIONS
              (IMAGE (prime_fibre (k:A ring,l:B ring) h) sx))) ==> local_at
              (l:B ring) q x IN local_integral_set l q} /\
               ring_matrix_map FST x IN ka /\
               !q. q IN (UNIONS (IMAGE (prime_fibre (k:A ring,l:B ring) h) sx))
                   ==> local_at l q x IN
                       IMAGE (ring_matrix_map (\y. y q)) (kl {a | a IN
                           ring_carrier(ring_of_integers (k:A ring)) /\
                           (h:A->B) a IN q})}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"fin";"pr";"ka";"kl"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(UNIONS (IMAGE (prime_fibre (k:A ring,l:B ring) h)
       sx))`; `ka:(((B->complex)->complex)^2^2)->bool`;
    `\q:B->bool.
        IMAGE (ring_matrix_map (\y:((B->bool)->(num->B->bool) #
            (num->B->bool)->bool). y q):((B->bool)->(num->B->bool) #
            (num->B->bool)->bool)^2^2->((num->B->bool) #
            (num->B->bool)->bool)^2^2)
              ((kl:(A->bool)->(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)->bool) {a | a IN
                  ring_carrier(ring_of_integers (k:A ring)) /\ (h:A->B) a IN
                  q})`]
   ORBA_COMPACT_BOX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ORBA_FIBRES_MEMBER] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ORBA_FIBRES_FINITE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    fibm_tac THEN SIMP_TAC[];
    X_GEN_TAC `q:B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    fibm_tac THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `(general_linear_topology
        (completion_fibre (k:A ring,l:B ring) h p) (product_topology
        (prime_fibre (k:A ring,l:B ring) h p) (\P.
        adic_completion_field_topology (ring_of_integers (l:B ring))
        P)):(((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2)topology)` THEN
    CONJ_TAC THENL
     [USE_THEN "kl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ORBA_FIBRE_PROJECTION_CONTINUOUS THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "pr" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

let ORBA_SEMILOCAL_BOX =
  let image_tac =
    DISCH_THEN(LABEL_TAC "k1") THEN X_GEN_TAC `q:B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `q:B->bool`] ORBA_FIBRE_MEMBER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "pr" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(semilocal_component (k:A ring,l:B
        ring) h p (ring_matrix_map SND (x:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ORBA_SEMILOCAL_PROJECTION THEN
      ASM_REWRITE_TAC[];
      USE_THEN "k1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) sx (ka:(((B->complex)->complex)^2^2)->bool)
    (kl:(A->bool)->(((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2)->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE sx /\ (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p
         /\ ~(p = {ring_0 (k:A ring)})) /\
     compact_in (general_linear_topology (infinite_adele_ring (l:B ring))
         (infinite_adele_topology (l:B
         ring)):(((B->complex)->complex)^2^2)topology) ka /\
     (!p. p IN sx ==> compact_in (general_linear_topology (completion_fibre
         (k:A ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
         ring) h p) (\P. adic_completion_field_topology (ring_of_integers (l:B
         ring)) P)):(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)topology) (kl p))
     ==> compact_in (general_linear_topology (adele_ring (l:B ring))
         (adele_topology (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology)
          {x | x IN group_carrier (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) /\ x IN
              {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers
              (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
              semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
              x) IN semilocal_integral_set (k:A ring,l:B ring) h p} /\
               ring_matrix_map FST x IN ka /\
               !p. p IN sx ==> (semilocal_component (k:A ring,l:B ring) h p
                   (ring_matrix_map SND x)) IN kl p}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP ORBA_SEMILOCAL_BOX_OUTER th) THEN
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"fin";"pr";"ka";"kl"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sx:(A->bool)->bool`;
                 `kl:(A->bool)->(((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool)^2^2)->bool`]
    ORBA_SEMILOCAL_CLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier (general_linear_group(adele_ring (l:B
       ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)group) /\ x IN {x:(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
       prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
       ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
       (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring) h
       p} /\
         ring_matrix_map FST x IN (ka:(((B->complex)->complex)^2^2)->bool) /\
         !p. p IN sx
             ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
                 SND x)) IN (kl:(A->bool)->(((B->bool)->(num->B->bool) #
                 (num->B->bool)->bool)^2^2)->bool) p} =
    {x | x IN topspace (general_linear_topology (adele_ring (l:B ring))
        (adele_topology (l:B ring)):((((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology) /\
         !p. p IN sx
             ==> x IN {x | x IN topspace (general_linear_topology (adele_ring
                 (l:B ring)) (adele_topology (l:B
                 ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
                 # (num->B->bool)->bool))^2^2)topology) /\
                           (semilocal_component (k:A ring,l:B ring) h p
                               (ring_matrix_map SND x)) IN kl p}} INTER
    {x | x IN group_carrier (general_linear_group(adele_ring (l:B
        ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)group) /\ x IN {x:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !q.
        prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 (l:B
        ring)}) /\ ~(q IN (UNIONS (IMAGE (prime_fibre (k:A ring,l:B ring) h)
        sx))) ==> local_at (l:B ring) q x IN local_integral_set l q} /\
         ring_matrix_map FST x IN ka /\
         !q. q IN (UNIONS (IMAGE (prime_fibre (k:A ring,l:B ring) h) sx))
             ==> local_at l q x IN
                 IMAGE (ring_matrix_map (\y. y q)) (kl {a | a IN
                     ring_carrier(ring_of_integers (k:A ring)) /\ (h:A->B) a IN
                     q})}`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2` THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; ORBA_FIBRES_MEMBER] THEN
  USE_THEN "nl" (fun th -> REWRITE_TAC
   [el 4 (CONJUNCTS(MATCH_MP ORBA_ADELE_GL_TOPOLOGY th))]) THEN
  ASM_CASES_TAC `(x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
      (num->B->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sx:(A->bool)->bool`;
                 `x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool))^2^2`] ORBA_USL_EQ) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; ORBA_FIBRES_MEMBER] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(TAUT
   `(k1 ==> k2) ==> (u1 /\ a1 /\ k1 <=> k1 /\ u1 /\ a1 /\ k2)`) THEN
  image_tac);;

let ORBA_UPPER_GLUE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sx (ya:((B->complex)->complex)^2^2)
    (yl:(A->bool)->((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE sx /\ (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p
         /\ ~(p = {ring_0 (k:A ring)})) /\
     ya IN group_carrier (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\
     (!p. p IN sx ==> yl p IN group_carrier (general_linear_group
         (completion_fibre (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool)
         # (num->B->bool)->bool)^2^2)group))
     ==> ?x. x IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ x IN {x:(((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
         (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring)
         h p} /\
             ring_matrix_map FST x = ya /\
             !p. p IN sx ==> (semilocal_component (k:A ring,l:B ring) h p
                 (ring_matrix_map SND x)) = yl p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B
      ring`; `h:A->B`; `ya:((B->complex)->complex)^2^2`;
                 `yl:(A->bool)->((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool)^2^2`; `sx:(A->bool)->bool`]
    ORBA_SEMILOCAL_GLUE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sc"))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  USE_THEN "sc" (MP_TAC o SPEC `p:A->bool`) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
  ASM_REWRITE_TAC[GROUP_ID_IN_SEMILOCAL_INTEGRAL_SET]);;

(* ------------------------------------------------------------------------- *)
(* Semilocal test functions: Borel measurable and bounded; the indicator of  *)
(* the semilocally integral points; the local factors of a semilocally       *)
(* factorized test function at the primes of sx.                             *)
(* ------------------------------------------------------------------------- *)

let ORBA_SEMILOCAL_TEST_FN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p (ps:((B->bool)->(num->B->bool) #
     (num->B->bool)->bool)^2^2->complex).
     is_semilocal_test_fn (k,l) h p ps
     ==> continuous_map ((general_linear_topology (completion_fibre (k:A
         ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B ring)
         h p) (\P. adic_completion_field_topology (ring_of_integers (l:B ring))
         P)):(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)topology),euclidean) ps /\
         borel_measurable_map ((general_linear_topology (completion_fibre (k:A
             ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
             ring) h p) (\P. adic_completion_field_topology (ring_of_integers
             (l:B ring)) P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology),euclidean) ps /\
         ?bd. !x. x IN group_carrier (general_linear_group (completion_fibre
             (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)group) ==> norm(ps x) <= bd`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_semilocal_test_fn; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ORBA_LOCALLY_CONSTANT_TEST) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

let ORBA_SEMILOCAL_INDICATOR_TEST_FN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
     ==> is_semilocal_test_fn (k,l) h p
           (\x. if x IN semilocal_integral_set (k,l) h p
                then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  REWRITE_TAC[is_semilocal_test_fn; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:((B->bool)->(num->B->bool) #
       (num->B->bool)->bool)^2^2` THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `(m:((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) IN
         semilocal_integral_set (k:A ring,l:B ring) h p`
    THENL
     [EXISTS_TAC `semilocal_integral_set (k:A ring,l:B ring) h p` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      EXISTS_TAC
       `topspace (general_linear_topology (completion_fibre (k:A ring,l:B ring)
           h p) (product_topology (prime_fibre (k:A ring,l:B ring) h p) (\P.
           adic_completion_field_topology (ring_of_integers (l:B ring))
           P)):(((B->bool)->(num->B->bool) #
           (num->B->bool)->bool)^2^2)topology) DIFF
        semilocal_integral_set (k:A ring,l:B ring) h p` THEN
      ASM_SIMP_TAC[OPEN_IN_DIFF; OPEN_IN_TOPSPACE; COMPACT_IN_IMP_CLOSED_IN;
                   IN_DIFF]];
    EXISTS_TAC `semilocal_integral_set (k:A ring,l:B ring) h p` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let ORBA_UPPER_PSIL_TEST = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s1 ph pha phf phs sx p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     is_semilocal_factorization (k,l) h s1 ph pha phf phs /\
     (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})) /\ p IN sx
     ==> is_semilocal_test_fn (k,l) h p (if p IN (s1:(A->bool)->bool) then
         (phs:(A->bool)->((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
         semilocal_integral_set (k:A ring,l:B ring) h p then Cx(&1) else
         Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [is_semilocal_factorization]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBA_SEMILOCAL_INDICATOR_TEST_FN THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The finite factor of a semilocal factorization over s1 at a point that    *)
(* is semilocally integral outside a finite set sx containing s1: the        *)
(* product over sx of the semilocal factors, with the indicator of the       *)
(* semilocally integral points at the primes of sx outside s1.               *)
(* ------------------------------------------------------------------------- *)

let ORBA_SEMI_FACTOR_ON_INTEGRAL =
  let case1_tac =
    USE_THEN "c4" (MP_TAC o SPEC `gf:((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN X_GEN_TAC `p:A->bool` THEN
      STRIP_TAC THEN ASM_CASES_TAC `(p:A->bool) IN sx` THENL
       [USE_THEN "all" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `cproduct s1
       (\p:A->bool.
          (if p IN (s1:(A->bool)->bool) then
              (phs:(A->bool)->((B->bool)->(num->B->bool) #
              (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
              semilocal_integral_set (k:A ring,l:B ring) h p then Cx(&1) else
              Cx(&0)))
          (semilocal_component (k:A ring,l:B ring) h p
              (gf:((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)))`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_SUPERSET THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[]] in
  let case2_tac =
    USE_THEN "some" (MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "c5" (MP_TAC o SPEC `gf:((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN EXISTS_TAC `p0:A->bool` THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN
    EXISTS_TAC `p0:A->bool` THEN ASM_REWRITE_TAC[] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) s1 ph pha phf phs sx
     (xg:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
     (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     is_semilocal_factorization (k,l) h s1 ph pha phf phs /\
     FINITE sx /\ s1 SUBSET sx /\ (!p. p IN sx ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     xg IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ xg IN {x:(((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
         (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring)
         h p}
     ==> phf(ring_matrix_map SND xg) =
         cproduct sx (\p. (if p IN (s1:(A->bool)->bool) then
             (phs:(A->bool)->((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
             semilocal_integral_set (k:A ring,l:B ring) h p then Cx(&1) else
             Cx(&0))) (semilocal_component (k:A ring,l:B ring) h p
             (ring_matrix_map SND xg)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_semilocal_factorization; IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"fa";"ffin";"fs";"c4";"c5";"c6";"fin";"sub";
           "pr";"xg";"int"] (CONJUNCTS th))) THEN
  ABBREV_TAC `gf:((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2 =
      ring_matrix_map SND (xg:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)` THEN
  SUBGOAL_THEN
   `(gf:((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) IN
    group_carrier
     (general_linear_group (finite_adele_ring (ring_of_integers (l:B ring))))`
  (LABEL_TAC "gf") THENL
   [EXPAND_TAC "gf" THEN MATCH_MP_TAC ADELICGL2_SND_GL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ_CASES_THEN2 (LABEL_TAC "all") (LABEL_TAC "some") (SPEC
   `!p. p IN sx /\ ~(p IN s1)
        ==> semilocal_component (k:A ring,l:B ring) h p
            (gf:((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) IN
            semilocal_integral_set (k,l) h p`
   EXCLUDED_MIDDLE) THENL [case1_tac; case2_tac]);;

(* ------------------------------------------------------------------------- *)
(* The factorization of a semilocally factorized test function on twisted    *)
(* orbits of points semilocally integral outside sx.                         *)
(* ------------------------------------------------------------------------- *)

let ORBA_HOM_TWISTED_ORBIT = prove
 (`!(G:A group) (G':B group) (fn:A->B) (s:A->A) (s':B->B) d x.
     group_homomorphism (G,G') fn /\ d IN group_carrier G /\
     x IN group_carrier G /\ s x IN group_carrier G /\ fn(s x) = s'(fn x)
     ==> fn(group_mul G (group_inv G x) (group_mul G d (s x))) =
         group_mul G' (group_inv G' (fn x))
           (group_mul G' (fn d) (s' (fn x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let ORBA_USL_TWIST = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) sx (x:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     x IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ x IN {x:(((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
         (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring)
         h p}
     ==> (ring_matrix_map (adele_transport (l:B ring,l)
         sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) x IN
         group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ (ring_matrix_map (adele_transport
         (l:B ring,l) sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool)
         # (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) x IN
         {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers (k:A
         ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
         semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND x) IN
         semilocal_integral_set (k:A ring,l:B ring) h p}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBA_ADELIC_MAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM o el 2 o CONJUNCTS) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
                 `x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool))^2^2`] ORBA_SEMILOCAL_TWIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `sg:B->B`]
    SIGMA_GL_SEMILOCAL_INTEGRAL_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let ORBA_USL_ORBIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) sx (del:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
    (x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})) /\
     del IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ del IN
         {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers (k:A
         ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
         semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND x) IN
         semilocal_integral_set (k:A ring,l:B ring) h p} /\
     x IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ x IN {x:(((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
         (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring)
         h p}
     ==> (ring_matrix_map (adele_transport (l:B ring,l)
         sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) x IN
         group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\
         (group_mul (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) (group_inv
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) x) (group_mul
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) del ((ring_matrix_map
             (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) x))) IN group_carrier
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) /\
         (group_mul (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) (group_inv
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) x) (group_mul
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) del ((ring_matrix_map
             (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) x))) IN {x:(((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
             prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
             ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring)
             h p (ring_matrix_map SND x) IN semilocal_integral_set (k:A
             ring,l:B ring) h p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sx:(A->bool)->bool`]
    ORBA_USL_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[subgroup_of; IN_INTER] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `sx:(A->bool)->bool`; `x:(((B->complex)->complex) #
                     ((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool))^2^2`] ORBA_USL_TWIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[]);;

let ORBA_UPPER_FACT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) s1 ph pha phf phs sx
    (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2) (x:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     is_semilocal_factorization (k,l) h s1 ph pha phf phs /\
     FINITE sx /\ s1 SUBSET sx /\ (!p. p IN sx ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     del IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ del IN
         {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers (k:A
         ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
         semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND x) IN
         semilocal_integral_set (k:A ring,l:B ring) h p} /\
     x IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ x IN {x:(((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
         (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring)
         h p}
     ==> ph (group_mul (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) (group_inv
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group) x)
         (group_mul (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) del ((ring_matrix_map
         (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
         (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2) x))) =
         pha (group_mul (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) (group_inv
             (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map FST
             x)) (group_mul (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map FST
             del) ((ring_matrix_map (infinite_adele_transport (l:B ring,l)
             sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
             (ring_matrix_map FST x)))) *
         cproduct sx
          (\p. (if p IN (s1:(A->bool)->bool) then
              (phs:(A->bool)->((B->bool)->(num->B->bool) #
              (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
              semilocal_integral_set (k:A ring,l:B ring) h p then Cx(&1) else
              Cx(&0)))
                (group_mul (general_linear_group (completion_fibre (k:A
                    ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group) (group_inv
                    (general_linear_group (completion_fibre (k:A ring,l:B ring)
                    h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group) (semilocal_component (k:A
                    ring,l:B ring) h p (ring_matrix_map SND x))) (group_mul
                    (general_linear_group (completion_fibre (k:A ring,l:B ring)
                    h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group) (semilocal_component (k:A
                    ring,l:B ring) h p (ring_matrix_map SND del)) ((sigma_gl
                    (k:A ring,l:B ring) h p sg) (semilocal_component (k:A
                    ring,l:B ring) h p (ring_matrix_map SND x))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `sx:(A->bool)->bool`; `del:(((B->complex)->complex) #
                     ((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool))^2^2`; `x:(((B->complex)->complex) #
                     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2`]
    ORBA_USL_ORBIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
      (num->B->bool)->bool))^2^2 = (group_mul (general_linear_group(adele_ring
      (l:B ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
      (num->B->bool)->bool))^2^2)group) (group_inv
      (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group) x)
      (group_mul (general_linear_group(adele_ring (l:B
      ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
      (num->B->bool)->bool))^2^2)group) del ((ring_matrix_map (adele_transport
      (l:B ring,l) sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
      (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) x)))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) #
      (num->B->bool)->bool))^2^2` o last o CONJUNCTS o
    GEN_REWRITE_RULE I [is_semilocal_factorization]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ORBA_LAMBDA_FST_SND] THEN DISCH_THEN SUBST1_TAC THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN EXPAND_TAC "y" THEN
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)`;
         `(general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group)`; `ring_matrix_map
         FST:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2->((B->complex)->complex)^2^2`;
      `(ring_matrix_map (adele_transport (l:B ring,l)
          sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)`; `(ring_matrix_map
          (infinite_adele_transport (l:B ring,l)
          sg):((B->complex)->complex)^2^2 ->
          ((B->complex)->complex)^2^2)`; `del:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`; `x:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2`]
     ORBA_HOM_TWISTED_ORBIT) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_GL2_ADELE_ARCH; ORBA_ARCH_TRANSPORT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `s1:(A->bool)->bool`;
    `ph:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2->complex`;
        `pha:((B->complex)->complex)^2^2->complex`;
    `phf:((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2->complex`;
        `phs:(A->bool)->((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2->complex`;
    `sx:(A->bool)->bool`; `y:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2`] ORBA_SEMI_FACTOR_ON_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN EXPAND_TAC "y" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBA_SEMILOCAL_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
       ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)group)`; `(general_linear_group
       (completion_fibre (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
       (num->B->bool)->bool)^2^2)group)`; `\x:(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2.
       (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND x))`;
    `(ring_matrix_map (adele_transport (l:B ring,l)
        sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)`; `(sigma_gl
        (k:A ring,l:B ring) h p sg)`; `del:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2`; `x:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2`]
   ORBA_HOM_TWISTED_ORBIT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ORBA_SEMILOCAL_TWIST THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Where a semilocally factorized function does not vanish, the point is     *)
(* semilocally integral at every prime outside s1.                           *)
(* ------------------------------------------------------------------------- *)

let ORBA_SEMI_FACTOR_NONZERO_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s1 ph pha phf phs
     (y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
     (num->B->bool)->bool))^2^2).
     is_semilocal_factorization (k,l) h s1 ph pha phf phs /\
     y IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ ~(ph y = vec 0)
     ==> !p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ ~(p IN s1)
             ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
                 SND y)) IN semilocal_integral_set (k,l) h p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_semilocal_factorization] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["fa";"ffin";"fs";"c4";"c5";"c6";"y";"nz"] (CONJUNCTS th)))
  THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "nz" MP_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "c6" (MP_TAC o SPEC `y:(((B->complex)->complex) #
      ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "c5" (MP_TAC o SPEC
   `(lambda i j. SND((y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)$i$j)):((B->bool)->(num->B->bool) #
       (num->B->bool)->bool)^2^2`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ORBA_LAMBDA_FST_SND] THEN
      MATCH_MP_TAC ADELICGL2_SND_GL THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `p:A->bool` THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; ORBA_LAMBDA_FST_SND]];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]]);;

(* ------------------------------------------------------------------------- *)
(* GL2 of the fibre ring over p as a locally compact second countable        *)
(* Hausdorff group with the Haar measure semilocal_haar.                     *)
(* ------------------------------------------------------------------------- *)

let ORBA_FIBRE_GL_TOPOLOGY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
     ==> topological_group (general_linear_group (completion_fibre (k:A
         ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)group) (general_linear_topology
         (completion_fibre (k:A ring,l:B ring) h p) (product_topology
         (prime_fibre (k:A ring,l:B ring) h p) (\P.
         adic_completion_field_topology (ring_of_integers (l:B ring))
         P)):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)topology)
         /\
         hausdorff_space (general_linear_topology (completion_fibre (k:A
             ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
             ring) h p) (\P. adic_completion_field_topology (ring_of_integers
             (l:B ring)) P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology) /\
         locally_compact_space (general_linear_topology (completion_fibre (k:A
             ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
             ring) h p) (\P. adic_completion_field_topology (ring_of_integers
             (l:B ring)) P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology) /\
         second_countable (general_linear_topology (completion_fibre (k:A
             ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
             ring) h p) (\P. adic_completion_field_topology (ring_of_integers
             (l:B ring)) P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology) /\
         topspace (general_linear_topology (completion_fibre (k:A ring,l:B
             ring) h p) (product_topology (prime_fibre (k:A ring,l:B ring) h p)
             (\P. adic_completion_field_topology (ring_of_integers (l:B ring))
             P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology) = group_carrier
             (general_linear_group (completion_fibre (k:A ring,l:B ring) h
             p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
             /\
         haar_measure (general_linear_group (completion_fibre (k:A ring,l:B
             ring) h p):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)group) (general_linear_topology
             (completion_fibre (k:A ring,l:B ring) h p) (product_topology
             (prime_fibre (k:A ring,l:B ring) h p) (\P.
             adic_completion_field_topology (ring_of_integers (l:B ring))
             P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology) (semilocal_haar (k,l) h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS];
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)])] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    SEMILOCAL_HAAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])] THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    SEMILOCAL_TOPOLOGY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[LOCALLY_COMPACT_SPACE_PRODUCT_TOPOLOGY] THEN
    DISJ2_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `prime_fibre (k:A ring,l:B ring) h p` THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_PRIME_FIBRE THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
      X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                     `q:B->bool`] ORBA_FIBRE_MEMBER) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1)] THEN
      MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `q:B->bool`]
        ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL;
                   RING_OF_INTEGERS_FINITE_QUOTIENT; RING_OF_INTEGERS] THEN
      SIMP_TAC[]];
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [topological_ring]);
      MATCH_MP_TAC SECOND_COUNTABLE_SEMILOCAL_TOPOLOGY THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS]]]);;

(* ------------------------------------------------------------------------- *)
(* Two generic lemmas for the local places: the norm conjugacy relation is   *)
(* carried by a homomorphism that intertwines the twists; and the data on    *)
(* the twisted centralizer transported from the centralizer (the transported *)
(* Haar measure, the coupling, commutativity).                               *)
(* ------------------------------------------------------------------------- *)

let ORBA_NCONJ_TRANSFER = prove
 (`!(G:A group) (H:B group) (fn:A->B) (s:A->A) (s':B->B) n d y (a:A) (b:B).
     group_homomorphism (G,H) fn /\
     (!t. t IN group_carrier G ==> s t IN group_carrier G) /\
     (!t. t IN group_carrier G ==> fn(s t) = s'(fn t)) /\
     d IN group_carrier G /\ y IN group_carrier G /\ fn a = b /\
     a = group_mul G (group_inv G y)
           (group_mul G (sigma_norm_pow G s n d) y)
     ==> b = group_mul H (group_inv H (fn y))
               (group_mul H (sigma_norm_pow H s' n (fn d)) (fn y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) SUBST1_TAC)))))) THEN
  SUBGOAL_THEN `sigma_norm_pow (G:A group) s n d IN group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `H:B group`; `fn:A->B`; `s:A->A`; `s':B->B`; `n:num`;
    `d:A`] SIGMA_NORM_POW_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let ORBA_TWISTED_DATA = prove
 (`!(G1:A group) (tpa:A topology) (G2:B group) (tpb:B topology)
    (j:A->B) (s:B->B) (c:A) (d:B) (y:B) (nu1:A measure_space).
     topological_group G2 tpb /\ hausdorff_space tpb /\
     locally_compact_space tpb /\ second_countable tpa /\
     group_homomorphism (G1,G2) j /\ continuous_map (tpa,tpb) j /\
     (!a b. a IN group_carrier G1 /\ b IN group_carrier G1 /\ j a = j b
            ==> a = b) /\
     group_homomorphism (G2,G2) s /\ continuous_map (tpb,tpb) s /\
     d IN group_carrier G2 /\ y IN group_carrier G2 /\
     (!a b. a IN group_centralizer G1 {c} /\ b IN group_centralizer G1 {c}
            ==> group_mul G1 a b = group_mul G1 b a) /\
     IMAGE (\t. group_mul G2 (group_inv G2 y) (group_mul G2 t y))
       {t | t IN group_carrier G2 /\ group_mul G2 (group_mul G2 t d) (group_inv
           G2 (s t)) = d} =
     IMAGE j (group_centralizer G1 {c}) /\
     haar_measure (subgroup_generated G1 (group_centralizer G1 {c}))
       (subtopology tpa (group_centralizer G1 {c})) nu1
     ==> (!t. t IN group_centralizer G1 {c}
              ==> group_conjugation G2 y (j t) IN {t | t IN group_carrier G2 /\
                  group_mul G2 (group_mul G2 t d) (group_inv G2 (s t)) = d}) /\
         haar_measure (subgroup_generated G2 {t | t IN group_carrier G2 /\
             group_mul G2 (group_mul G2 t d) (group_inv G2 (s t)) = d})
           (subtopology tpb {t | t IN group_carrier G2 /\ group_mul G2
               (group_mul G2 t d) (group_inv G2 (s t)) = d})
           (pushforward_measure (group_conjugation G2 y o j)
              {t | t IN group_carrier G2 /\ group_mul G2 (group_mul G2 t d)
                  (group_inv G2 (s t)) = d} nu1) /\
         twisted_coupled G2 j y nu1
           (pushforward_measure (group_conjugation G2 y o j)
              {t | t IN group_carrier G2 /\ group_mul G2 (group_mul G2 t d)
                  (group_inv G2 (s t)) = d} nu1) /\
         (!u v. u IN {t | t IN group_carrier G2 /\ group_mul G2 (group_mul G2 t
             d) (group_inv G2 (s t)) = d} /\ v IN {t | t IN group_carrier G2 /\
             group_mul G2 (group_mul G2 t d) (group_inv G2 (s t)) = d}
                ==> group_mul G2 u v = group_mul G2 v u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["tg";"hd";"lc";"sc";"hj";"cj";"inj";"hs";"cs";"d";"y";"ab";"im";
           "nu"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`G2:B group`; `tpb:B topology`; `s:B->B`; `d:B`]
    TWISTED_CENTRALIZER_SUBGROUP_CLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`G1:A group`; `tpa:A topology`; `G2:B group`; `tpb:B topology`;
    `group_centralizer (G1:A group) {c}`; `{t | t IN group_carrier (G2:B group)
        /\ group_mul (G2:B group) (group_mul (G2:B group) t d) (group_inv (G2:B
        group) (s t)) = d}`;
    `j:A->B`; `y:B`; `nu1:A measure_space`] ORBA_HAAR_TRANSPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER; SUBSET];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL
   [`G1:A group`; `G2:B group`; `j:A->B`;
    `group_centralizer (G1:A group) {c}`; `{t | t IN group_carrier (G2:B group)
        /\ group_mul (G2:B group) (group_mul (G2:B group) t d) (group_inv (G2:B
        group) (s t)) = d}`;
    `y:B`] ORBA_ABELIAN_TRANSFER) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER] THEN
  SIMP_TAC[SUBSET; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The base change map from the completion of k at p to the fibre ring:      *)
(* an injective continuous ring homomorphism; on GL2 an injective            *)
(* continuous group homomorphism.                                            *)
(* ------------------------------------------------------------------------- *)

let ORBA_FIBRE_BASECHANGE =
  let fib_tac =
    X_GEN_TAC `q:B->bool` THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[el 2 (CONJUNCTS th); el 3 (CONJUNCTS th)]) THEN
    ASM_REWRITE_TAC[completion_fibre_hom; RESTRICTION; IN_ELIM_THM] in
  let inj_tac =
    ASM_REWRITE_TAC[ring_monomorphism] THEN
    MAP_EVERY X_GEN_TAC [`a:((num->A->bool) #
        (num->A->bool)->bool)`; `b:((num->A->bool) #
        (num->A->bool)->bool)`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    USE_THEN "fib" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism])
     (LABEL_TAC "eq" o CONJUNCT2)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "eq" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[] in
  let cont_tac =
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; completion_fibre_hom; prime_fibre;
                  RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
      USE_THEN "fib" (MP_TAC o SPEC `q:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)] THEN
        MP_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
      REWRITE_TAC[ETA_AX]] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
     ==> ring_monomorphism ((fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) p)), (completion_fibre (k:A ring,l:B
         ring) h p))
           (completion_fibre_hom (k,l) h p) /\
         continuous_map
           (adic_completion_field_topology (ring_of_integers k) p,
            (product_topology (prime_fibre (k:A ring,l:B ring) h p) (\P.
                adic_completion_field_topology (ring_of_integers (l:B ring))
                P))) (completion_fibre_hom (k,l) h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!q. q IN prime_fibre (k:A ring,l:B ring) h p
        ==> ring_monomorphism ((fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) p)),
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            q)))
              (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p q) /\
            continuous_map
              (adic_completion_field_topology (ring_of_integers k) p,
               adic_completion_field_topology (ring_of_integers l) q)
              (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p q) /\
            !a. completion_fibre_hom (k,l) h p a q =
                adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers l) h p q a`
  (LABEL_TAC "fib") THENL [fib_tac; ALL_TAC] THEN
  CONJ_TAC THENL [inj_tac; cont_tac]);;

let ORBA_FIBRE_BASECHANGE_GL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
     ==> group_homomorphism ((general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group),
         (general_linear_group (completion_fibre (k:A ring,l:B ring) h
         p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group))
         (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
         p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) /\
         continuous_map ((general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
             p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology),
             (general_linear_topology (completion_fibre (k:A ring,l:B ring) h
             p) (product_topology (prime_fibre (k:A ring,l:B ring) h p) (\P.
             adic_completion_field_topology (ring_of_integers (l:B ring))
             P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology)) (ring_matrix_map
             (completion_fibre_hom (k:A ring,l:B ring) h p):((num->A->bool) #
             (num->A->bool)->bool)^2^2 -> ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2) /\
         (!a b. a IN group_carrier (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) /\ b IN
             group_carrier (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) /\
                (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
                    p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                    ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) a =
                    (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring)
                    h p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                    ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) b
                ==> a = b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBA_FIBRE_BASECHANGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_GL_TOPOLOGY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_ring] o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    SEMILOCAL_TOPOLOGY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_ring] o CONJUNCT1)] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
               CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       p))`; `(completion_fibre (k:A ring,l:B ring) h
       p)`; `completion_fibre_hom (k:A ring,l:B ring) h p`;
    `a:((num->A->bool) # (num->A->bool)->bool)^2^2`; `b:((num->A->bool) #
        (num->A->bool)->bool)^2^2`] RING_MATRIX_MAP_INJECTIVE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The twisted centralizer at infinity, with the Haar measure transported    *)
(* from the centralizer on the lower side (ORB_TWISTED_CENTRALIZER_ARCH).    *)
(* ------------------------------------------------------------------------- *)

let ORBA_UPPER_ARCH_DATA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:((A->complex)->complex)^2^2)
    (d:((B->complex)->complex)^2^2) (y:((B->complex)->complex)^2^2) ta.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     c IN group_carrier (general_linear_group(infinite_adele_ring (k:A
         ring)):(((A->complex)->complex)^2^2)group) /\
     gl2_regular_semisimple (infinite_adele_ring k) c /\
     d IN group_carrier (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\ y IN group_carrier
         (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\
     (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
         h):((A->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2) c =
     group_mul (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) (group_inv
         (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) y)
       (group_mul (general_linear_group(infinite_adele_ring (l:B
           ring)):(((B->complex)->complex)^2^2)group) (sigma_norm_pow
           (general_linear_group(infinite_adele_ring (l:B
           ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map
           (infinite_adele_transport (l:B ring,l)
           sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
           (extension_degree (k:A ring,l:B ring) h) d) y) /\
     haar_measure
       (subgroup_generated (general_linear_group(infinite_adele_ring (k:A
           ring)):(((A->complex)->complex)^2^2)group) (group_centralizer
           (general_linear_group(infinite_adele_ring (k:A
           ring)):(((A->complex)->complex)^2^2)group) {c}))
       (subtopology (general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology (k:A
           ring)):(((A->complex)->complex)^2^2)topology) (group_centralizer
           (general_linear_group(infinite_adele_ring (k:A
           ring)):(((A->complex)->complex)^2^2)group) {c})) ta
     ==> (!t. t IN group_centralizer (general_linear_group(infinite_adele_ring
         (k:A ring)):(((A->complex)->complex)^2^2)group) {c}
              ==> group_conjugation (general_linear_group(infinite_adele_ring
                  (l:B ring)):(((B->complex)->complex)^2^2)group) y
                  ((ring_matrix_map (infinite_adele_transport (k:A ring,l:B
                  ring) h):((A->complex)->complex)^2^2 ->
                  ((B->complex)->complex)^2^2) t) IN
                  {t | t IN group_carrier
                      (general_linear_group(infinite_adele_ring (l:B
                      ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
                      (general_linear_group(infinite_adele_ring (l:B
                      ring)):(((B->complex)->complex)^2^2)group) (group_mul
                      (general_linear_group(infinite_adele_ring (l:B
                      ring)):(((B->complex)->complex)^2^2)group) t d)
                      (group_inv (general_linear_group(infinite_adele_ring (l:B
                      ring)):(((B->complex)->complex)^2^2)group)
                      ((ring_matrix_map (infinite_adele_transport (l:B ring,l)
                      sg):((B->complex)->complex)^2^2 ->
                      ((B->complex)->complex)^2^2) t)) = d}) /\
         haar_measure
           (subgroup_generated (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) {t | t IN
               group_carrier (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
               (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) (group_mul
               (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) t d) (group_inv
               (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) ((ring_matrix_map
               (infinite_adele_transport (l:B ring,l)
               sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
               t)) = d})
           (subtopology (general_linear_topology (infinite_adele_ring (l:B
               ring)) (infinite_adele_topology (l:B
               ring)):(((B->complex)->complex)^2^2)topology) {t | t IN
               group_carrier (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
               (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) (group_mul
               (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) t d) (group_inv
               (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) ((ring_matrix_map
               (infinite_adele_transport (l:B ring,l)
               sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
               t)) = d})
           (pushforward_measure (group_conjugation
               (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) y o (ring_matrix_map
               (infinite_adele_transport (k:A ring,l:B ring)
               h):((A->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2))
              {t | t IN group_carrier (general_linear_group(infinite_adele_ring
                  (l:B ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
                  (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) (group_mul
                  (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) t d) (group_inv
                  (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) ((ring_matrix_map
                  (infinite_adele_transport (l:B ring,l)
                  sg):((B->complex)->complex)^2^2 ->
                  ((B->complex)->complex)^2^2) t)) = d} ta) /\
         twisted_coupled (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map
             (infinite_adele_transport (k:A ring,l:B ring)
             h):((A->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2) y
             ta
           (pushforward_measure (group_conjugation
               (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group) y o (ring_matrix_map
               (infinite_adele_transport (k:A ring,l:B ring)
               h):((A->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2))
              {t | t IN group_carrier (general_linear_group(infinite_adele_ring
                  (l:B ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
                  (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) (group_mul
                  (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) t d) (group_inv
                  (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) ((ring_matrix_map
                  (infinite_adele_transport (l:B ring,l)
                  sg):((B->complex)->complex)^2^2 ->
                  ((B->complex)->complex)^2^2) t)) = d} ta) /\
         (!u v. u IN {t | t IN group_carrier
             (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
             (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) (group_mul
             (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) t d) (group_inv
             (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) ((ring_matrix_map
             (infinite_adele_transport (l:B ring,l)
             sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
             t)) = d} /\
                v IN {t | t IN group_carrier
                    (general_linear_group(infinite_adele_ring (l:B
                    ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
                    (general_linear_group(infinite_adele_ring (l:B
                    ring)):(((B->complex)->complex)^2^2)group) (group_mul
                    (general_linear_group(infinite_adele_ring (l:B
                    ring)):(((B->complex)->complex)^2^2)group) t d) (group_inv
                    (general_linear_group(infinite_adele_ring (l:B
                    ring)):(((B->complex)->complex)^2^2)group)
                    ((ring_matrix_map (infinite_adele_transport (l:B ring,l)
                    sg):((B->complex)->complex)^2^2 ->
                    ((B->complex)->complex)^2^2) t)) = d}
                ==> group_mul (general_linear_group(infinite_adele_ring (l:B
                    ring)):(((B->complex)->complex)^2^2)group) u v = group_mul
                    (general_linear_group(infinite_adele_ring (l:B
                    ring)):(((B->complex)->complex)^2^2)group) v u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,l) sg` ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    ORBA_ARCH_TWIST_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
    ORBA_ARCH_TWIST_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group)`; `(general_linear_topology
       (infinite_adele_ring (k:A ring)) (infinite_adele_topology (k:A
       ring)):(((A->complex)->complex)^2^2)topology)`;
       `(general_linear_group(infinite_adele_ring (l:B
       ring)):(((B->complex)->complex)^2^2)group)`; `(general_linear_topology
       (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B
       ring)):(((B->complex)->complex)^2^2)topology)`; `(ring_matrix_map
       (infinite_adele_transport (k:A ring,l:B ring)
       h):((A->complex)->complex)^2^2 ->
       ((B->complex)->complex)^2^2)`; `(ring_matrix_map
       (infinite_adele_transport (l:B ring,l) sg):((B->complex)->complex)^2^2
       -> ((B->complex)->complex)^2^2)`;
    `c:((A->complex)->complex)^2^2`; `d:((B->complex)->complex)^2^2`;
        `y:((B->complex)->complex)^2^2`;
    `ta:(((A->complex)->complex)^2^2)measure_space`] ORBA_TWISTED_DATA) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ORBA_ARCH_GL_TOPOLOGY; ORBA_ARCH_GL_FULL] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `infinite_adele_ring (l:B ring)`;
      `infinite_adele_transport (k:A ring,l:B ring) h`;
      `a:((A->complex)->complex)^2^2`; `b:((A->complex)->complex)^2^2`]
          RING_MATRIX_MAP_INJECTIVE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP;
                 INFINITE_ADELE_BASECHANGE];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `c:((A->complex)->complex)^2^2` THEN
    ASM_REWRITE_TAC[GSYM gl2_regular_semisimple];
    MATCH_MP_TAC(REWRITE_RULE[INFINITE_ADELE_TRANSPORT_LAMBDA]
      ORB_TWISTED_CENTRALIZER_ARCH)
    THEN ASM_REWRITE_TAC[]]);;

(* The same in the fibre over a prime p (ORB_TWISTED_CENTRALIZER_FIBRE).     *)

let ORBA_UPPER_FIBRE_DATA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) p (c:((num->A->bool) #
     (num->A->bool)->bool)^2^2)
    (d:((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
        (y:((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) tp.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\
     c IN group_carrier (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) /\
         gl2_regular_semisimple (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) p)) c /\
     d IN group_carrier (general_linear_group (completion_fibre (k:A ring,l:B
         ring) h p):(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)group) /\ y IN group_carrier
         (general_linear_group (completion_fibre (k:A ring,l:B ring) h
         p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group) /\
     (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
         p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) c =
     group_mul (general_linear_group (completion_fibre (k:A ring,l:B ring) h
         p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
         (group_inv (general_linear_group (completion_fibre (k:A ring,l:B ring)
         h p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group) y)
       (group_mul (general_linear_group (completion_fibre (k:A ring,l:B ring) h
           p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
          (sigma_norm_pow (general_linear_group (completion_fibre (k:A ring,l:B
              ring) h p):(((B->bool)->(num->B->bool) #
              (num->B->bool)->bool)^2^2)group) (sigma_gl (k:A ring,l:B ring) h
              p sg) (extension_degree (k:A ring,l:B ring) h) d) y) /\
     haar_measure
       (subgroup_generated (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
           (group_centralizer (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) {c}))
       (subtopology (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
           p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology)
           (group_centralizer (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) {c})) tp
     ==> (!t. t IN group_centralizer (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group) {c}
              ==> group_conjugation (general_linear_group (completion_fibre
                  (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) y ((ring_matrix_map
                  (completion_fibre_hom (k:A ring,l:B ring) h
                  p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                  ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) t) IN
                  {t | t IN group_carrier (general_linear_group
                      (completion_fibre (k:A ring,l:B ring) h
                      p):(((B->bool)->(num->B->bool) #
                      (num->B->bool)->bool)^2^2)group) /\ group_mul
                      (general_linear_group (completion_fibre (k:A ring,l:B
                      ring) h p):(((B->bool)->(num->B->bool) #
                      (num->B->bool)->bool)^2^2)group) (group_mul
                      (general_linear_group (completion_fibre (k:A ring,l:B
                      ring) h p):(((B->bool)->(num->B->bool) #
                      (num->B->bool)->bool)^2^2)group) t d) (group_inv
                      (general_linear_group (completion_fibre (k:A ring,l:B
                      ring) h p):(((B->bool)->(num->B->bool) #
                      (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A ring,l:B
                      ring) h p sg) t)) = d}) /\
         haar_measure
           (subgroup_generated (general_linear_group (completion_fibre (k:A
               ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) {t | t IN group_carrier
               (general_linear_group (completion_fibre (k:A ring,l:B ring) h
               p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) /\ group_mul
               (general_linear_group (completion_fibre (k:A ring,l:B ring) h
               p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) (group_mul
               (general_linear_group (completion_fibre (k:A ring,l:B ring) h
               p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) t d) (group_inv
               (general_linear_group (completion_fibre (k:A ring,l:B ring) h
               p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A ring,l:B ring)
               h p sg) t)) = d})
           (subtopology (general_linear_topology (completion_fibre (k:A
               ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
               ring) h p) (\P. adic_completion_field_topology (ring_of_integers
               (l:B ring)) P)):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)topology) {t | t IN group_carrier
               (general_linear_group (completion_fibre (k:A ring,l:B ring) h
               p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) /\ group_mul
               (general_linear_group (completion_fibre (k:A ring,l:B ring) h
               p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) (group_mul
               (general_linear_group (completion_fibre (k:A ring,l:B ring) h
               p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) t d) (group_inv
               (general_linear_group (completion_fibre (k:A ring,l:B ring) h
               p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A ring,l:B ring)
               h p sg) t)) = d})
           (pushforward_measure (group_conjugation (general_linear_group
               (completion_fibre (k:A ring,l:B ring) h
               p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) y o (ring_matrix_map
               (completion_fibre_hom (k:A ring,l:B ring) h p):((num->A->bool) #
               (num->A->bool)->bool)^2^2 -> ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2))
              {t | t IN group_carrier (general_linear_group (completion_fibre
                  (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) /\ group_mul
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (group_mul
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) t d) (group_inv
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A ring,l:B
                  ring) h p sg) t)) = d} tp) /\
         twisted_coupled (general_linear_group (completion_fibre (k:A ring,l:B
             ring) h p):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)group) (ring_matrix_map
             (completion_fibre_hom (k:A ring,l:B ring) h p):((num->A->bool) #
             (num->A->bool)->bool)^2^2 -> ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2) y tp
           (pushforward_measure (group_conjugation (general_linear_group
               (completion_fibre (k:A ring,l:B ring) h
               p):(((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2)group) y o (ring_matrix_map
               (completion_fibre_hom (k:A ring,l:B ring) h p):((num->A->bool) #
               (num->A->bool)->bool)^2^2 -> ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2))
              {t | t IN group_carrier (general_linear_group (completion_fibre
                  (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) /\ group_mul
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (group_mul
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) t d) (group_inv
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A ring,l:B
                  ring) h p sg) t)) = d} tp) /\
         (!u v. u IN {t | t IN group_carrier (general_linear_group
             (completion_fibre (k:A ring,l:B ring) h
             p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
             /\ group_mul (general_linear_group (completion_fibre (k:A ring,l:B
             ring) h p):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)group) (group_mul (general_linear_group
             (completion_fibre (k:A ring,l:B ring) h
             p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
             t d) (group_inv (general_linear_group (completion_fibre (k:A
             ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A ring,l:B ring) h
             p sg) t)) = d} /\
                v IN {t | t IN group_carrier (general_linear_group
                    (completion_fibre (k:A ring,l:B ring) h
                    p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group) /\ group_mul
                    (general_linear_group (completion_fibre (k:A ring,l:B ring)
                    h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group) (group_mul
                    (general_linear_group (completion_fibre (k:A ring,l:B ring)
                    h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group) t d) (group_inv
                    (general_linear_group (completion_fibre (k:A ring,l:B ring)
                    h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A ring,l:B
                    ring) h p sg) t)) = d}
                ==> group_mul (general_linear_group (completion_fibre (k:A
                    ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group) u v = group_mul
                    (general_linear_group (completion_fibre (k:A ring,l:B ring)
                    h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group) v u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBA_FIBRE_BASECHANGE_GL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    ORBA_SIGMA_GL_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBA_FIBRE_GL_TOPOLOGY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
      (map (fun i -> el i (CONJUNCTS th)) [0;1;2]))] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_GL_TOPOLOGY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o el 5 o CONJUNCTS)] THEN
  MP_TAC(ISPECL
   [`(general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
       (num->A->bool)->bool)^2^2)group)`; `(general_linear_topology
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
       (adic_completion_field_topology (ring_of_integers (k:A ring))
       p):(((num->A->bool) #
       (num->A->bool)->bool)^2^2)topology)`; `(general_linear_group
       (completion_fibre (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
       (num->B->bool)->bool)^2^2)group)`; `(general_linear_topology
       (completion_fibre (k:A ring,l:B ring) h p) (product_topology
       (prime_fibre (k:A ring,l:B ring) h p) (\P.
       adic_completion_field_topology (ring_of_integers (l:B ring))
       P)):(((B->bool)->(num->B->bool) #
       (num->B->bool)->bool)^2^2)topology)`; `(ring_matrix_map
       (completion_fibre_hom (k:A ring,l:B ring) h p):((num->A->bool) #
       (num->A->bool)->bool)^2^2 -> ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool)^2^2)`;
    `(sigma_gl (k:A ring,l:B ring) h p sg)`; `c:((num->A->bool) #
        (num->A->bool)->bool)^2^2`; `d:((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2`; `y:((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2`;
    `tp:(((num->A->bool) #
        (num->A->bool)->bool)^2^2)measure_space`] ORBA_TWISTED_DATA) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `c:((num->A->bool) # (num->A->bool)->bool)^2^2` THEN
    ASM_REWRITE_TAC[GSYM gl2_regular_semisimple];
    REWRITE_TAC[ORBG_SIGMA_GL] THEN
    MATCH_MP_TAC ORB_TWISTED_CENTRALIZER_FIBRE THEN
    ASM_REWRITE_TAC[ORBG_SIGMA_GL]]);;

(* ------------------------------------------------------------------------- *)
(* The product formula of a measure nu2 coupled to a measure nu1 that has    *)
(* one: nu2 is the image of nu1 under t -> y0 j(t) y0^-1, and the local      *)
(* measures of nu2 are the images of those of nu1 under local maps ma, ml p  *)
(* that the component maps intertwine with it.                               *)
(* ------------------------------------------------------------------------- *)

let ORBA_COUPLED_PRODUCT =
  let eqon_tac =
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:XA->complex) f2.
         (!x. x IN measure_carrier m ==> f x = f2 x)
         ==> measure_integral m f = measure_integral m f2`) in
  let c2_tac =
    USE_THEN "c2" (MP_TAC o SPEC `t:XB` o REWRITE_RULE[SUBSET]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] in
  let transfer_tac =
    ABBREV_TAC
     `efn = \x:XB. if x IN U2
                   then (fa:YB->complex)((pa2:XB->YB) x) *
                        cproduct sx
                         (\p:P. (fl:P->ZB->complex) p ((pl2:P->XB->ZB) p x))
                   else Cx(&0)` THEN
    TRANS_TAC EQ_TRANS
     `measure_integral (nu1:XA measure_space)
        ((efn:XB->complex) o group_conjugation G2 y0 o (j:XA->XB))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `measure_integral
          (pushforward_measure
            (\t. group_mul G2 (group_inv G2 y0) (group_mul G2 t y0))
            (group_carrier G2) (nu2:XB measure_space))
          ((efn:XB->complex) o group_conjugation G2 y0)` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\t:XB. group_mul G2 (group_inv G2 y0) (group_mul G2 t y0)`;
          `group_carrier (G2:XB group)`; `nu2:XB measure_space`;
          `(efn:XB->complex) o group_conjugation G2 y0`]
         MEASURE_INTEGRAL_PUSHFORWARD) THEN
        ANTS_TAC THENL
         [X_GEN_TAC `t:XB` THEN DISCH_TAC THEN REWRITE_TAC[] THEN c2_tac THEN
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
          DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
        eqon_tac THEN X_GEN_TAC `t:XB` THEN DISCH_TAC THEN
        REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN c2_tac THEN
        REWRITE_TAC[group_conjugation] THEN GROUP_TAC;
        USE_THEN "cpl" (SUBST1_TAC o GEN_REWRITE_RULE I [twisted_coupled]) THEN
        MP_TAC(ISPECL
         [`j:XA->XB`; `group_carrier (G2:XB group)`; `nu1:XA measure_space`;
          `(efn:XB->complex) o group_conjugation G2 y0`]
         MEASURE_INTEGRAL_PUSHFORWARD) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
        REWRITE_TAC[o_ASSOC]];
      ALL_TAC] in
  let pp_tac =
    SUBGOAL_THEN
     `!p:P. p IN sx
            ==> (measure_integrable
                   (pushforward_measure ((ml:P->ZA->ZB) p) (Hl p) (ts p))
                   ((fl:P->ZB->complex) p) <=>
                 measure_integrable (ts p) (fl p o ml p)) /\
                measure_integral
                  (pushforward_measure (ml p) (Hl p) (ts p)) (fl p) =
                measure_integral (ts p) (fl p o ml p)`
    (LABEL_TAC "pp") THENL
     [X_GEN_TAC `p:P` THEN DISCH_TAC THEN
      MATCH_MP_TAC MEASURE_INTEGRAL_PUSHFORWARD THEN
      X_GEN_TAC `t:ZA` THEN DISCH_TAC THEN
      USE_THEN "mlc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cproduct sx
       (\p:P. measure_integral
                (pushforward_measure ((ml:P->ZA->ZB) p) (Hl p) (ts p))
                ((fl:P->ZB->complex) p)) =
      cproduct sx (\p. measure_integral (ts p) (fl p o ml p))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] in
  let hyp_tac =
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `topa2:YB topology` THEN
      ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP];
      USE_THEN "iffa" (fun th -> USE_THEN "ifa" (fun th2 ->
        ACCEPT_TAC(EQ_MP th th2)));
      X_GEN_TAC `p:P` THEN DISCH_TAC THEN
      USE_THEN "fl" (MP_TAC o SPEC `p:P`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN CONJ_TAC THENL
       [MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
        EXISTS_TAC `(topl2:P->ZB topology) p` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        USE_THEN "ml" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "pp" (MP_TAC o SPEC `p:P`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
        ASM_REWRITE_TAC[]]] in
  let lower_tac =
    MP_TAC(ISPECL
     [`ma:YA->YB`; `Ha:YB->bool`; `ta:YA measure_space`; `fa:YB->complex`]
     MEASURE_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iffa") SUBST1_TAC) THEN
    pp_tac THEN
    USE_THEN "low" (MP_TAC o SPECL
     [`(fa:YB->complex) o (ma:YA->YB)`;
      `\p:P. (fl:P->ZB->complex) p o (ml:P->ZA->ZB) p`]) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [hyp_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    eqon_tac THEN X_GEN_TAC `t:XA` THEN DISCH_TAC THEN
    EXPAND_TAC "efn" THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "int" (MP_TAC o SPEC `t:XA`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "pl"))) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[] in
  prove
 (`!(G2:XB group) (j:XA->XB) (y0:XB) (nu1:XA measure_space)
    (nu2:XB measure_space) (pa1:XA->YA) (pl1:P->XA->ZA) (U1:XA->bool)
    (pa2:XB->YB) (pl2:P->XB->ZB) (U2:XB->bool)
    (topa1:YA topology) (topa2:YB topology)
    (topl1:P->ZA topology) (topl2:P->ZB topology)
    (ma:YA->YB) (ml:P->ZA->ZB) (Ha:YB->bool) (Hl:P->ZB->bool)
    (ta:YA measure_space) (ts:P->ZA measure_space) (sx:P->bool).
     y0 IN group_carrier G2 /\
     measure_carrier nu2 SUBSET group_carrier G2 /\
     (!t. t IN measure_carrier nu1 ==> j t IN group_carrier G2) /\
     twisted_coupled G2 j y0 nu1 nu2 /\
     continuous_map (topa1,topa2) ma /\
     (!p. p IN sx ==> continuous_map (topl1 p,topl2 p) (ml p)) /\
     (!t. t IN measure_carrier ta ==> ma t IN Ha) /\
     (!p t. p IN sx /\ t IN measure_carrier (ts p) ==> ml p t IN Hl p) /\
     (!t. t IN measure_carrier nu1
          ==> (group_conjugation G2 y0 (j t) IN U2 <=> t IN U1) /\
              pa2 (group_conjugation G2 y0 (j t)) = ma (pa1 t) /\
              (!p. p IN sx
                   ==> pl2 p (group_conjugation G2 y0 (j t)) =
                       ml p (pl1 p t))) /\
     (!fa fl. borel_measurable_map (topa1,euclidean) fa /\
              measure_integrable ta fa /\
              (!p. p IN sx
                   ==> borel_measurable_map (topl1 p,euclidean) (fl p) /\
                       measure_integrable (ts p) (fl p))
              ==> measure_integral nu1
                    (\x. if x IN U1
                         then fa(pa1 x) * cproduct sx (\p. fl p (pl1 p x))
                         else Cx(&0)) =
                  measure_integral ta fa *
                  cproduct sx (\p. measure_integral (ts p) (fl p)))
     ==> !fa fl. borel_measurable_map (topa2,euclidean) fa /\
                 measure_integrable (pushforward_measure ma Ha ta) fa /\
                 (!p. p IN sx
                      ==> borel_measurable_map (topl2 p,euclidean) (fl p) /\
                          measure_integrable
                            (pushforward_measure (ml p) (Hl p) (ts p))
                            (fl p))
                 ==> measure_integral nu2
                       (\x. if x IN U2
                            then fa(pa2 x) * cproduct sx (\p. fl p (pl2 p x))
                            else Cx(&0)) =
                     measure_integral (pushforward_measure ma Ha ta) fa *
                     cproduct sx
                      (\p. measure_integral
                             (pushforward_measure (ml p) (Hl p) (ts p))
                             (fl p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["yy";"c2";"j";"cpl";"ma";"ml";"mac";"mlc";"int";"low"]
          (CONJUNCTS th))) THEN
  MAP_EVERY X_GEN_TAC [`fa:YB->complex`; `fl:P->ZB->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bfa")
   (CONJUNCTS_THEN2 (LABEL_TAC "ifa") (LABEL_TAC "fl"))) THEN
  transfer_tac THEN lower_tac);;

(* ------------------------------------------------------------------------- *)
(* The descent of integrality along the base change map: the map from the    *)
(* completion of k at p to the completion of l at a prime q above p takes    *)
(* integers to integers, and an element with integral image is integral.     *)
(* ------------------------------------------------------------------------- *)

let ORBA_FIELD_HOM_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p q x.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     q IN prime_fibre (k,l) h p /\ x IN (IMAGE (ring_fractionate
         (adic_completion_ring (ring_of_integers (k:A ring)) p) {a |
         ring_regular (adic_completion_ring (ring_of_integers (k:A ring)) p)
         a}) (ring_carrier(adic_completion_ring (ring_of_integers (k:A ring))
         p)))
     ==> adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h p q x IN (IMAGE
               (ring_fractionate (adic_completion_ring (ring_of_integers (l:B
               ring)) q) {a | ring_regular (adic_completion_ring
               (ring_of_integers (l:B ring)) q) a})
               (ring_carrier(adic_completion_ring (ring_of_integers (l:B ring))
               q)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"pr";"pn";"q";"x"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    ORBA_FIBRE_MEMBER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "ct"))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
    FINITE_ADELE_BASECHANGE_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "ct" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "fh" o last o CONJUNCTS) THEN
  REMOVE_THEN "x" MP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->A->bool`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  EXISTS_TAC
   `adic_completion_ring_hom (ring_of_integers (l:B ring)) q (h:A->B) y`
  THEN CONJ_TAC THENL
   [USE_THEN "fh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `ring_of_integers (l:B ring)`;
      `h:A->B`; `p:A->bool`; `q:B->bool`]
     RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL]
      THEN USE_THEN "q" MP_TAC THEN
      REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;

let ORBA_FIELD_HOM_INTEGRAL_DESCENT =
  let unit_tac =
    REWRITE_TAC[ring_unit; el 2 (CONJUNCTS SUBRING_GENERATED);
                el 5 (CONJUNCTS SUBRING_GENERATED);
                MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING
                 (ISPECL [`ring_of_integers (l:B ring)`; `q:B->bool`]
                   SUBRING_ADIC_COMPLETION_INTEGERS)] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `adic_completion_field_hom (ring_of_integers (k:A ring),
        ring_of_integers (l:B ring)) h p q (ring_inv
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            p)) x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ORBA_FIELD_HOM_INTEGRAL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         p))`; `(fraction_ring(adic_completion_ring (ring_of_integers (l:B
         ring)) q))`;
      `adic_completion_field_hom (ring_of_integers (k:A ring),
         ring_of_integers (l:B ring)) h p q`] RING_HOMOMORPHISM_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`x:((num->A->bool) # (num->A->bool)->bool)`; `ring_inv
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
         (x:((num->A->bool) # (num->A->bool)->bool))`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV;
                 FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) p q x.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     q IN prime_fibre (k,l) h p /\ x IN ring_carrier
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
         /\
     adic_completion_field_hom
       (ring_of_integers k,ring_of_integers l) h p q x IN (IMAGE
           (ring_fractionate (adic_completion_ring (ring_of_integers (l:B
           ring)) q) {a | ring_regular (adic_completion_ring (ring_of_integers
           (l:B ring)) q) a}) (ring_carrier(adic_completion_ring
           (ring_of_integers (l:B ring)) q)))
     ==> x IN (IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
         (k:A ring)) p) {a | ring_regular (adic_completion_ring
         (ring_of_integers (k:A ring)) p) a})
         (ring_carrier(adic_completion_ring (ring_of_integers (k:A ring))
         p)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"pr";"pn";"q";"x";"fx"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    SUBRING_ADIC_COMPLETION_INTEGERS) THEN
  DISCH_THEN(LABEL_TAC "sk") THEN
  ASM_CASES_TAC `(x:((num->A->bool) # (num->A->bool)->bool)) = ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      p))` THENL
   [USE_THEN "sk" (MP_TAC o el 1 o CONJUNCTS o REWRITE_RULE[subring_of]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`; `x:((num->A->bool)
      # (num->A->bool)->bool)`]
    ADIC_COMPLETION_FIELD_INTEGRAL_OR_INV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC (LABEL_TAC "inv")) THEN
  USE_THEN "q" (STRIP_ASSUME_TAC o REWRITE_RULE[prime_fibre; IN_ELIM_THM]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      el 2 o CONJUNCTS)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`;
                 `x:((num->A->bool) #
                     (num->A->bool)->bool)`]
                     ADIC_COMPLETION_FIELD_HOM_INTEGRAL_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN unit_tac; ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN
  USE_THEN "sk" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
  SIMP_TAC[]);;

let ORBA_FIBRE_NONEMPTY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
     ==> ?q. q IN prime_fibre (k,l) h p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[prime_fibre; GSYM MEMBER_NOT_EMPTY] THEN SIMP_TAC[]);;

(* The same for the map into the fibre ring, and for matrices.               *)

let ORBA_FIBRE_HOM_INTEGRAL_IFF = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p x.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ x IN ring_carrier (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) p))
     ==> (completion_fibre_hom (k,l) h p x IN semilocal_integers (k,l) h p <=>
          x IN (IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
              (k:A ring)) p) {a | ring_regular (adic_completion_ring
              (ring_of_integers (k:A ring)) p) a})
              (ring_carrier(adic_completion_ring (ring_of_integers (k:A ring))
              p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT1(SPEC_ALL SEMILOCAL_INTEGERS_EQ_IMAGE);
              IN_CARTESIAN_PRODUCT] THEN
  SUBGOAL_THEN
   `!q. q IN prime_fibre (k:A ring,l:B ring) h p
        ==> completion_fibre_hom (k,l) h p x q =
            adic_completion_field_hom
              (ring_of_integers k,ring_of_integers l) h p q x`
  (fun th -> SIMP_TAC[th]) THENL
   [REWRITE_TAC[completion_fibre_hom; prime_fibre; RESTRICTION; IN_ELIM_THM]
    THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `EXTENSIONAL (prime_fibre (k:A ring,l:B ring) h p)
      (completion_fibre_hom (k,l) h p (x:((num->A->bool) #
          (num->A->bool)->bool)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[completion_fibre_hom; prime_fibre;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBA_FIBRE_NONEMPTY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `q0:B->bool`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `q0:B->bool`; `x:((num->A->bool) # (num->A->bool)->bool)`]
      ORBA_FIELD_HOM_INTEGRAL_DESCENT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBA_FIELD_HOM_INTEGRAL THEN ASM_REWRITE_TAC[]]);;

let ORBA_FIBRE_INTEGRAL_DESCENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p (t:((num->A->bool) #
     (num->A->bool)->bool)^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ t IN group_carrier (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
     ==> ((ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
         p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) t IN
         semilocal_integral_set (k,l) h p <=>
          t IN local_integral_set k p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBA_FIBRE_BASECHANGE_GL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      let hm = MATCH_MP ORBA_HOM (CONJUNCT1 th) in
      ASSUME_TAC(CONJUNCT1 hm) THEN
      LABEL_TAC "hinv" (CONJUNCT1(CONJUNCT2(CONJUNCT2 hm))))] THEN
  SUBGOAL_THEN
   `!m:((num->A->bool) # (num->A->bool)->bool)^2^2.
      m IN group_carrier (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
      ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                ==> (((ring_matrix_map (completion_fibre_hom (k:A ring,l:B
                    ring) h p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                    ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
                    m)$i$j IN semilocal_integers (k,l) h p <=>
                     m$i$j IN (IMAGE (ring_fractionate (adic_completion_ring
                         (ring_of_integers (k:A ring)) p) {a | ring_regular
                         (adic_completion_ring (ring_of_integers (k:A ring)) p)
                         a}) (ring_carrier(adic_completion_ring
                         (ring_of_integers (k:A ring)) p))))`
  (LABEL_TAC "ent") THENL
   [X_GEN_TAC `m:((num->A->bool) #
       (num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
    MATCH_MP_TAC ORBA_FIBRE_HOM_INTEGRAL_IFF THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) p))`; `m:((num->A->bool) # (num->A->bool)->bool)^2^2`]
      RING_MATRIX_GENERAL_LINEAR_GROUP) THEN
    ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ORBA_LOCAL_INTEGRAL_SET; semilocal_integral_set;
              integral_units_set; integral_matrix_set; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group (completion_fibre (k:A ring,l:B ring) h
       p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
       ((ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
       p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
       (t:((num->A->bool) # (num->A->bool)->bool)^2^2)) =
    (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
        p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) (group_inv
        (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) p)):(((num->A->bool) #
        (num->A->bool)->bool)^2^2)group) t)`
  SUBST1_TAC THENL
   [REMOVE_THEN "hinv" (fun th -> ASM_SIMP_TAC[th]);
    REMOVE_THEN "hinv" (K ALL_TAC)] THEN
  USE_THEN "ent" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation and homomorphisms; conjugation by an element of a subgroup.   *)
(* ------------------------------------------------------------------------- *)

let ORBA_HOM_CONJUGATION = prove
 (`!(G:A group) (G':B group) (fn:A->B) a x.
     group_homomorphism (G,G') fn /\ a IN group_carrier G /\
     x IN group_carrier G
     ==> fn(group_conjugation G a x) = group_conjugation G' (fn a) (fn x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[group_conjugation] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let ORBA_CONJUGATION_IN_SUBGROUP = prove
 (`!(G:A group) (H:A->bool) a x.
     H subgroup_of G /\ a IN H /\ x IN group_carrier G
     ==> (group_conjugation G a x IN H <=> x IN H)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `x:A = group_mul G (group_inv G a)
              (group_mul G (group_conjugation G a x) a)`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_conjugation] THEN GROUP_TAC; ASM_SIMP_TAC[]];
    REWRITE_TAC[group_conjugation] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The map t -> y0 (base change of t) y0^-1 on GL2 of the adeles in terms    *)
(* of the components, for y0 semilocally integral outside sx.                *)
(* ------------------------------------------------------------------------- *)

let ORBA_UPPER_INTERTWINE =
  let loc_tac =
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBA_SEMILOCAL_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)`; `(general_linear_group
         (completion_fibre (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool)
         # (num->B->bool)->bool)^2^2)group)`; `\x:(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2.
         (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
         x))`;
      `y0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`; `(ring_matrix_map (adele_transport (k:A
          ring,l:B ring) h):(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 ->
          (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2) (t:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)`] ORBA_HOM_CONJUGATION) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC ORBA_SEMILOCAL_BASECHANGE THEN
    ASM_REWRITE_TAC[] in
  let int_tac =
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC(MESON[]
     `(!p:C. P p ==> (Q p <=> R p))
      ==> ((!p. P p ==> Q p) <=> (!p. P p ==> R p))`) THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ORBA_LOCAL_AT_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `t:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2` o CONJUNCT1 o
        MATCH_MP ORBA_HOM o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `local_at (k:A ring) p (t:(((A->complex)->complex) #
                       ((A->bool)->(num->A->bool) #
                       (num->A->bool)->bool))^2^2)`]
      ORBA_FIBRE_INTEGRAL_DESCENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC ORBA_CONJUGATION_IN_SUBGROUP THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                     `sg:B->B`] SIGMA_GL_SEMILOCAL_INTEGRAL_SET) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; SIMP_TAC[]];
      USE_THEN "yint" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        ORBA_FIBRE_BASECHANGE_GL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM o CONJUNCT1)] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) sx (y0:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
    (t:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})) /\
     y0 IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\
     (!p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ ~(p IN sx)
          ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
              y0)) IN semilocal_integral_set (k,l) h p) /\
     t IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group)
     ==> (group_conjugation (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) y0 ((ring_matrix_map
         (adele_transport (k:A ring,l:B ring) h):(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 ->
         (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2) t) IN {x:(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
         (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring)
         h p} <=>
          t IN {x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
              (num->A->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers
              (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
              local_at (k:A ring) p x IN local_integral_set k p}) /\
         ring_matrix_map FST (group_conjugation
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) y0 ((ring_matrix_map
             (adele_transport (k:A ring,l:B ring) h):(((A->complex)->complex) #
             ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) t)) =
         (group_conjugation (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map FST
             y0) o (ring_matrix_map (infinite_adele_transport (k:A ring,l:B
             ring) h):((A->complex)->complex)^2^2 ->
             ((B->complex)->complex)^2^2))
           (ring_matrix_map FST t) /\
         (!p. p IN sx
              ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
                  SND (group_conjugation (general_linear_group(adele_ring (l:B
                  ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool))^2^2)group) y0 ((ring_matrix_map
                  (adele_transport (k:A ring,l:B ring)
                  h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                  (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
                  ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
                  t)))) =
                  (group_conjugation (general_linear_group (completion_fibre
                      (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                      (num->B->bool)->bool)^2^2)group) (semilocal_component
                      (k:A ring,l:B ring) h p (ring_matrix_map SND y0)) o
                      (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
                      ring) h p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                      ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2))
                    (local_at k p t))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"sg";"pr";"y0";"yint";"t"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBA_ADELIC_MAPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `t:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2` o CONJUNCT1 o
      MATCH_MP ORBA_HOM o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "at") THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
       ring)})
        ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
            (group_conjugation (general_linear_group(adele_ring (l:B
            ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
            (num->B->bool)->bool))^2^2)group) y0
                      ((ring_matrix_map (adele_transport (k:A ring,l:B ring)
                          h):(((A->complex)->complex) #
                          ((A->bool)->(num->A->bool) #
                          (num->A->bool)->bool))^2^2 ->
                          (((B->complex)->complex) # ((B->bool)->(num->B->bool)
                          # (num->B->bool)->bool))^2^2)
                          (t:(((A->complex)->complex) #
                          ((A->bool)->(num->A->bool) #
                          (num->A->bool)->bool))^2^2))))) =
            group_conjugation (general_linear_group (completion_fibre (k:A
                ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                (num->B->bool)->bool)^2^2)group) (semilocal_component (k:A
                ring,l:B ring) h p (ring_matrix_map SND y0))
              ((ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
                  p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                  ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
                  (local_at k p t))`
  (LABEL_TAC "loc") THENL [loc_tac; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [int_tac;
    REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)`;
         `(general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group)`; `ring_matrix_map
         FST:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2->((B->complex)->complex)^2^2`;
      `y0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`; `(ring_matrix_map (adele_transport (k:A
          ring,l:B ring) h):(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 ->
          (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2) (t:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)`] ORBA_HOM_CONJUGATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_GL2_ADELE_ARCH];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ORBA_ARCH_TRANSPORT];
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "loc" MATCH_MP_TAC THEN USE_THEN "pr" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The product formula of the measure nu2 on the twisted centralizer, with   *)
(* the local measures transported from the lower side (instance of           *)
(* ORBA_COUPLED_PRODUCT).                                                    *)
(* ------------------------------------------------------------------------- *)

let ORBA_UPPER_CENTRALIZER_PRODUCT =
  let maps_tac =
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
      ORBA_ADELIC_MAPS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM o CONJUNCT1)] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "c1" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[] in
  let conta_tac =
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
        `(general_linear_topology (infinite_adele_ring (l:B ring))
        (infinite_adele_topology (l:B
        ring)):(((B->complex)->complex)^2^2)topology)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        ORBA_ARCH_TWIST_HOMOMORPHISM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
      MATCH_MP_TAC HOMEOMORPHIC_MAP_GROUP_CONJUGATION THEN
      REWRITE_TAC[ORBA_ARCH_GL_TOPOLOGY] THEN
      MP_TAC(ISPEC `l:B ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] in
  let contp_tac =
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
        `(general_linear_topology (completion_fibre (k:A ring,l:B ring) h p)
        (product_topology (prime_fibre (k:A ring,l:B ring) h p) (\P.
        adic_completion_field_topology (ring_of_integers (l:B ring))
        P)):(((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2)topology)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        ORBA_FIBRE_BASECHANGE_GL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
      MATCH_MP_TAC HOMEOMORPHIC_MAP_GROUP_CONJUGATION THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
          ORBA_FIBRE_GL_TOPOLOGY) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
          ORBA_SEMILOCAL_HOMOMORPHISM) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(MP_TAC o SPEC `y0:(((B->complex)->complex) #
              ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2` o CONJUNCT1 o
            MATCH_MP ORBA_HOM o CONJUNCT1)] THEN
        ASM_REWRITE_TAC[]]] in
  let int_tac =
    X_GEN_TAC `t:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `sx:(A->bool)->bool`;
      `y0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`; `t:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2`] ORBA_UPPER_INTERTWINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "c1" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[o_THM]] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) sx (y0:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
    (nu1:((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2)measure_space)
        (nu2:((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)measure_space)
    (ta:(((A->complex)->complex)^2^2)measure_space)
        (ts:(A->bool)->(((num->A->bool) #
        (num->A->bool)->bool)^2^2)measure_space)
    (Ha:(((B->complex)->complex)^2^2)->bool)
        (Hl:(A->bool)->(((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2)->bool).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})) /\
     y0 IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\
     (!p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ ~(p IN sx)
          ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
              y0)) IN semilocal_integral_set (k,l) h p) /\
     measure_carrier nu1 SUBSET group_carrier (general_linear_group(adele_ring
         (k:A ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\
     measure_carrier nu2 SUBSET group_carrier (general_linear_group(adele_ring
         (l:B ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\
     twisted_coupled (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) (ring_matrix_map (adele_transport
         (k:A ring,l:B ring) h):(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 ->
         (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2) y0 nu1 nu2 /\
     (!t. t IN measure_carrier ta
          ==> group_conjugation (general_linear_group(infinite_adele_ring (l:B
              ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map FST
              y0) ((ring_matrix_map (infinite_adele_transport (k:A ring,l:B
              ring) h):((A->complex)->complex)^2^2 ->
              ((B->complex)->complex)^2^2) t) IN
              Ha) /\
     (!p t. p IN sx /\ t IN measure_carrier (ts p)
            ==> group_conjugation (general_linear_group (completion_fibre (k:A
                ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                (num->B->bool)->bool)^2^2)group) (semilocal_component (k:A
                ring,l:B ring) h p (ring_matrix_map SND y0)) ((ring_matrix_map
                (completion_fibre_hom (k:A ring,l:B ring) h p):((num->A->bool)
                # (num->A->bool)->bool)^2^2 -> ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool)^2^2) t) IN
                Hl p) /\
     (!fa fl. borel_measurable_map ((general_linear_topology
         (infinite_adele_ring (k:A ring)) (infinite_adele_topology (k:A
         ring)):(((A->complex)->complex)^2^2)topology),euclidean) fa /\
              measure_integrable ta fa /\
              (!p. p IN sx
                   ==> borel_measurable_map ((general_linear_topology
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) p)) (adic_completion_field_topology
                       (ring_of_integers (k:A ring)) p):(((num->A->bool) #
                       (num->A->bool)->bool)^2^2)topology),euclidean) (fl p) /\
                       measure_integrable (ts p) (fl p))
              ==> measure_integral nu1
                    (\x. if x IN {x:(((A->complex)->complex) #
                        ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2
                        | !p. prime_ideal (ring_of_integers (k:A ring)) p /\
                        ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==> local_at
                        (k:A ring) p x IN local_integral_set k p}
                         then fa(ring_matrix_map FST x) *
                              cproduct sx (\p. fl p (local_at k p x))
                         else Cx(&0)) =
                  measure_integral ta fa *
                  cproduct sx (\p. measure_integral (ts p) (fl p)))
     ==> !fa fl.
           borel_measurable_map ((general_linear_topology (infinite_adele_ring
               (l:B ring)) (infinite_adele_topology (l:B
               ring)):(((B->complex)->complex)^2^2)topology),euclidean) fa /\
           measure_integrable
             (pushforward_measure
               (group_conjugation (general_linear_group(infinite_adele_ring
                   (l:B ring)):(((B->complex)->complex)^2^2)group)
                   (ring_matrix_map FST y0) o (ring_matrix_map
                   (infinite_adele_transport (k:A ring,l:B ring)
                   h):((A->complex)->complex)^2^2 ->
                   ((B->complex)->complex)^2^2))
               Ha ta) fa /\
           (!p. p IN sx
                ==> borel_measurable_map ((general_linear_topology
                    (completion_fibre (k:A ring,l:B ring) h p)
                    (product_topology (prime_fibre (k:A ring,l:B ring) h p)
                    (\P. adic_completion_field_topology (ring_of_integers (l:B
                    ring)) P)):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)topology),euclidean) (fl p) /\
                    measure_integrable
                      (pushforward_measure
                        (group_conjugation (general_linear_group
                            (completion_fibre (k:A ring,l:B ring) h
                            p):(((B->bool)->(num->B->bool) #
                            (num->B->bool)->bool)^2^2)group)
                            (semilocal_component (k:A ring,l:B ring) h p
                            (ring_matrix_map SND y0)) o (ring_matrix_map
                            (completion_fibre_hom (k:A ring,l:B ring) h
                            p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                            ((B->bool)->(num->B->bool) #
                            (num->B->bool)->bool)^2^2))
                        (Hl p) (ts p)) (fl p))
           ==> measure_integral nu2
                 (\x. if x IN {x:(((B->complex)->complex) #
                     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 |
                     !p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
                     {ring_0 (k:A ring)}) /\ ~(p IN sx) ==> semilocal_component
                     (k:A ring,l:B ring) h p (ring_matrix_map SND x) IN
                     semilocal_integral_set (k:A ring,l:B ring) h p}
                      then fa(ring_matrix_map FST x) *
                           cproduct sx (\p. fl p (semilocal_component (k:A
                               ring,l:B ring) h p (ring_matrix_map SND x)))
                      else Cx(&0)) =
               measure_integral
                 (pushforward_measure
                   (group_conjugation (general_linear_group(infinite_adele_ring
                       (l:B ring)):(((B->complex)->complex)^2^2)group)
                       (ring_matrix_map FST y0) o
                    (ring_matrix_map (infinite_adele_transport (k:A ring,l:B
                        ring) h):((A->complex)->complex)^2^2 ->
                        ((B->complex)->complex)^2^2)) Ha ta) fa *
               cproduct sx
                (\p. measure_integral
                       (pushforward_measure
                         (group_conjugation (general_linear_group
                             (completion_fibre (k:A ring,l:B ring) h
                             p):(((B->bool)->(num->B->bool) #
                             (num->B->bool)->bool)^2^2)group)
                             (semilocal_component (k:A ring,l:B ring) h p
                             (ring_matrix_map SND y0)) o
                          (ring_matrix_map (completion_fibre_hom (k:A ring,l:B
                              ring) h p):((num->A->bool) #
                              (num->A->bool)->bool)^2^2 ->
                              ((B->bool)->(num->B->bool) #
                              (num->B->bool)->bool)^2^2)) (Hl p) (ts p)) (fl
                              p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"sg";"pr";"y0";"yint";"c1";"c2";"cpl";"mac";
           "mlc";"low"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
       ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)group)`; `(ring_matrix_map (adele_transport
       (k:A ring,l:B ring) h):(((A->complex)->complex) #
       ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2 ->
       (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
       (num->B->bool)->bool))^2^2)`; `y0:(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2`;
    `nu1:((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2)measure_space`;
        `nu2:((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)measure_space`;
    `ring_matrix_map FST:(((A->complex)->complex) # ((A->bool)->(num->A->bool)
        # (num->A->bool)->bool))^2^2->((A->complex)->complex)^2^2`; `local_at
        (k:A ring)`;
    `{x:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers (k:A
        ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==> local_at (k:A
        ring) p x IN local_integral_set k p}`;
    `ring_matrix_map FST:(((B->complex)->complex) # ((B->bool)->(num->B->bool)
        # (num->B->bool)->bool))^2^2->((B->complex)->complex)^2^2`;
    `\(p:A->bool) (x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2). (semilocal_component (k:A ring,l:B ring) h
        p (ring_matrix_map SND x))`; `{x:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
        prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
        ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
        (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring) h
        p}`;
    `(general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology (k:A
        ring)):(((A->complex)->complex)^2^2)topology)`;
        `(general_linear_topology (infinite_adele_ring (l:B ring))
        (infinite_adele_topology (l:B
        ring)):(((B->complex)->complex)^2^2)topology)`; `\p:A->bool.
        (general_linear_topology (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) p)) (adic_completion_field_topology
        (ring_of_integers (k:A ring)) p):(((num->A->bool) #
        (num->A->bool)->bool)^2^2)topology)`;
    `\p:A->bool. (general_linear_topology (completion_fibre (k:A ring,l:B ring)
        h p) (product_topology (prime_fibre (k:A ring,l:B ring) h p) (\P.
        adic_completion_field_topology (ring_of_integers (l:B ring))
        P)):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)topology)`;
    `group_conjugation (general_linear_group(infinite_adele_ring (l:B
        ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map FST
        (y0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)) o
     (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
         h):((A->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)`;
    `\p:A->bool. group_conjugation (general_linear_group (completion_fibre (k:A
        ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2)group) (semilocal_component (k:A ring,l:B
        ring) h p (ring_matrix_map SND (y0:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))) o
                 (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
                     p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                     ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)`;
    `Ha:(((B->complex)->complex)^2^2)->bool`;
        `Hl:(A->bool)->(((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2)->bool`;
    `ta:(((A->complex)->complex)^2^2)measure_space`;
    `ts:(A->bool)->(((num->A->bool) #
        (num->A->bool)->bool)^2^2)measure_space`; `sx:(A->bool)->bool`]
   ORBA_COUPLED_PRODUCT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
       (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN maps_tac;
    conta_tac; contp_tac; int_tac]);;

(* ------------------------------------------------------------------------- *)
(* The product formula of FLT/cbd_orb_measure.ml over l in the form of the   *)
(* abstract theorem; the carrier of a Haar measure of a subgroup.            *)
(* ------------------------------------------------------------------------- *)

let ORBA_HAAR_PRODUCT_L = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h
     ==> ?c. &0 < c /\
             !s (pa:((B->complex)->complex)^2^2->complex)
                (ps:(A->bool)->((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2->complex).
                FINITE s /\ (!p. p IN s ==> prime_ideal (ring_of_integers (k:A
                    ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
                borel_measurable_map ((general_linear_topology
                    (infinite_adele_ring (l:B ring)) (infinite_adele_topology
                    (l:B ring)):(((B->complex)->complex)^2^2)topology),
                    euclidean) pa /\
                measure_integrable (arch_haar_gl2 l) pa /\
                (!p. p IN s
                     ==> borel_measurable_map ((general_linear_topology
                         (completion_fibre (k:A ring,l:B ring) h p)
                         (product_topology (prime_fibre (k:A ring,l:B ring) h
                         p) (\P. adic_completion_field_topology
                         (ring_of_integers (l:B ring))
                         P)):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)topology),euclidean) (ps p)
                         /\
                         measure_integrable (semilocal_haar (k,l) h p) (ps p))
                ==> measure_integral (@m:((((B->complex)->complex) #
                    ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2)measure_space. haar_measure
                    (general_linear_group(adele_ring (l:B ring)))
                    (general_linear_topology (adele_ring (l:B ring))
                    (adele_topology (l:B ring))) m)
                      (\x. if x IN {x:(((B->complex)->complex) #
                          ((B->bool)->(num->B->bool) #
                          (num->B->bool)->bool))^2^2 | !p. prime_ideal
                          (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
                          ring)}) /\ ~(p IN s) ==> semilocal_component (k:A
                          ring,l:B ring) h p (ring_matrix_map SND x) IN
                          semilocal_integral_set (k:A ring,l:B ring) h p}
                           then pa(ring_matrix_map FST x) *
                                cproduct s (\p. ps p (semilocal_component (k:A
                                    ring,l:B ring) h p (ring_matrix_map SND
                                    x)))
                           else Cx(&0)) =
                    Cx c * measure_integral (arch_haar_gl2 l) pa *
                    cproduct s
                     (\p. measure_integral (semilocal_haar (k,l) h p)
                            (ps p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ADELE_GL2_HAAR_INTEGRAL_SEMILOCAL_PRODUCT) THEN
  REWRITE_TAC[ORBA_LAMBDA_FST_SND; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prod")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "prod" (MP_TAC o SPECL
   [`s:(A->bool)->bool`; `pa:((B->complex)->complex)^2^2->complex`;
    `ps:(A->bool)->((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

let ORBA_HAAR_CARRIER = prove
 (`!(G:A group) (top:A topology) H nu.
     H subgroup_of G /\
     haar_measure (subgroup_generated G H) (subtopology top H) nu
     ==> measure_carrier nu = H`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [haar_measure] THEN
  REWRITE_TAC[left_invariant_measure] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The semilocal components of a point of GL2 of the adeles of l are         *)
(* integral at all but finitely many primes of k.                            *)
(* ------------------------------------------------------------------------- *)

let ORBA_SEMILOCAL_INTEGRAL_COFINITE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (x:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     x IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)
     ==> FINITE {p | (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})) /\
                     ~((semilocal_component (k:A ring,l:B ring) h p
                         (ring_matrix_map SND x)) IN semilocal_integral_set
                         (k,l) h p)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\q:B->bool. {a | a IN ring_carrier(ring_of_integers (k:A ring)) /\
       (h:A->B) a IN q})
          {q | prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0
              (l:B ring)}) /\
               ~(local_at l q (x:(((B->complex)->complex) #
                   ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) IN
                   local_integral_set l q)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC ORBA_LOCAL_AT_INTEGRAL_COFINITE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool))^2^2`] ORBA_SEMILOCAL_INTEGRAL)
                       THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:B->bool` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `q:B->bool`] ORBA_FIBRE_MEMBER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The reduction to the points semilocally integral outside sx on the upper  *)
(* side: where the test function does not vanish on the twisted orbit of     *)
(* del at x, x = t0 x1 with t0 in the twisted centralizer of del and x1      *)
(* semilocally integral outside sx. (At a prime p outside sx                 *)
(* ORB_GOOD_TWISTED_LOCAL gives x_p = t_p z_p; the t_p at the finitely many  *)
(* p where x_p is not integral are glued to t0.)                             *)
(* ------------------------------------------------------------------------- *)

let ORBA_UPPER_GOOD =
  let orbit_tac =
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)`; `(general_linear_group
         (completion_fibre (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool)
         # (num->B->bool)->bool)^2^2)group)`; `\x:(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2.
         (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
         x))`; `(ring_matrix_map (adele_transport (l:B ring,l)
         sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)`;
      `(sigma_gl (k:A ring,l:B ring) h p sg)`; `del:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`; `x:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2`]
     ORBA_HOM_TWISTED_ORBIT) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ORBA_SEMILOCAL_TWIST THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "oi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] in
  let dec_tac =
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
      ORBA_ADELIC_MAPS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(LABEL_TAC "asg" o CONJUNCT1 o MATCH_MP ORBA_HOM o
        el 2 o CONJUNCTS)] THEN
    SUBGOAL_THEN `(ring_matrix_map (adele_transport (l:B ring,l)
        sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
        (x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2) IN group_carrier
        (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
        # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)`
    (LABEL_TAC "ax") THENL
     [USE_THEN "asg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `s1:(A->bool)->bool`;
      `ph:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2->complex`;
          `pha:((B->complex)->complex)^2^2->complex`;
      `phf:((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2->complex`;
          `phs:(A->bool)->((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2->complex`;
      `(group_mul (general_linear_group(adele_ring (l:B
          ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)group) (group_inv
          (general_linear_group(adele_ring (l:B
          ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)group) (x:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)) (group_mul
          (general_linear_group(adele_ring (l:B
          ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)group) (del:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
          ((ring_matrix_map (adele_transport (l:B ring,l)
          sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
          (x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2))))`]
     ORBA_SEMI_FACTOR_NONZERO_INTEGRAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN(LABEL_TAC "oi")] THEN
    SUBGOAL_THEN
     `!p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ ~(p IN sx)
          ==> ?t z. t IN {t | t IN group_carrier (general_linear_group
              (completion_fibre (k:A ring,l:B ring) h
              p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
              /\ group_mul (general_linear_group (completion_fibre (k:A
              ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
              (num->B->bool)->bool)^2^2)group) (group_mul (general_linear_group
              (completion_fibre (k:A ring,l:B ring) h
              p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
              t (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
              SND (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)))) (group_inv (general_linear_group
              (completion_fibre (k:A ring,l:B ring) h
              p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
              ((sigma_gl (k:A ring,l:B ring) h p sg) t)) = (semilocal_component
              (k:A ring,l:B ring) h p (ring_matrix_map SND
              (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)))} /\
                    z IN semilocal_integral_set (k,l) h p /\
                    (semilocal_component (k:A ring,l:B ring) h p
                        (ring_matrix_map SND (x:(((B->complex)->complex) #
                        ((B->bool)->(num->B->bool) #
                        (num->B->bool)->bool))^2^2))) = group_mul
                        (general_linear_group (completion_fibre (k:A ring,l:B
                        ring) h p):(((B->bool)->(num->B->bool) #
                        (num->B->bool)->bool)^2^2)group) t z`
    (LABEL_TAC "dec") THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        ORBA_SEMILOCAL_HOMOMORPHISM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
      FIRST_ASSUM(MP_TAC o SPEC `x:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2` o CONJUNCT1 o
        MATCH_MP ORBA_HOM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "gp" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MATCH_MP_TAC ORB_GOOD_TWISTED_LOCAL THEN
      MAP_EVERY EXISTS_TAC
       [`(gl:(A->bool)->((num->A->bool) # (num->A->bool)->bool)^2^2)
           p`; `(yl:(A->bool)->((B->bool)->(num->B->bool) #
           (num->B->bool)->bool)^2^2) p`]
      THEN ASM_REWRITE_TAC[GSYM ORBG_SIGMA_GL] THEN orbit_tac;
      ALL_TAC] THEN
    USE_THEN "dec" (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
    THEN DISCH_THEN(X_CHOOSE_THEN `tl:(A->bool)->((B->bool)->(num->B->bool) #
        (num->B->bool)->bool)^2^2`
      (X_CHOOSE_THEN `zl:(A->bool)->((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2` (LABEL_TAC "tl"))) in
  let glue_tac =
    ABBREV_TAC
     `fx = {p | (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
         (k:A ring)})) /\ ~(p IN sx) /\
                ~((semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
                    SND (x:(((B->complex)->complex) #
                    ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)))
                    IN
                  semilocal_integral_set (k,l) h p)}` THEN
    SUBGOAL_THEN `FINITE (fx:(A->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{p | (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
           ring)})) /\
             ~((semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
                 SND (x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                 (num->B->bool)->bool))^2^2))) IN
               semilocal_integral_set (k,l) h p)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ORBA_SEMILOCAL_INTEGRAL_COFINITE THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "fx" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN fx
          ==> (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
              (k:A ring)})) /\ ~(p IN sx) /\
              ~((semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
                  SND (x:(((B->complex)->complex) # ((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool))^2^2))) IN
                semilocal_integral_set (k,l) h p)`
    (LABEL_TAC "fx") THENL
     [EXPAND_TAC "fx" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ ~(p IN sx) /\ ~(p IN fx)
          ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
              (x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2))) IN semilocal_integral_set (k,l) h
              p`
    (LABEL_TAC "fxc") THENL
     [EXPAND_TAC "fx" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `group_id
         (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group)`;
      `tl:(A->bool)->((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2`; `fx:(A->bool)->bool`]
     ORBA_SEMILOCAL_GLUE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      USE_THEN "fx" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "tl" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `t0:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "t0a") (LABEL_TAC "t0p"))))] in
  let fst_tac =
    MP_TAC(ISPEC `l:B ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM) THEN
    ASM_SIMP_TAC[ORBA_ARCH_TRANSPORT] THEN
    SUBGOAL_THEN `(ring_matrix_map (infinite_adele_transport (l:B ring,l)
        sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
        (group_id (general_linear_group(infinite_adele_ring (l:B
        ring)):(((B->complex)->complex)^2^2)group)) = group_id
        (general_linear_group(infinite_adele_ring (l:B
        ring)):(((B->complex)->complex)^2^2)group)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
        ORBA_ARCH_TWIST_HOMOMORPHISM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
        MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP ORBA_HOM o
        CONJUNCT1 o CONJUNCT2);
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID]] in
  let comp_tac =
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBA_SEMILOCAL_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o MATCH_MP ORBA_HOM o CONJUNCT1)] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
                   `t0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool))^2^2`] ORBA_SEMILOCAL_TWIST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "t0p" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
      ORBA_SIGMA_GL_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP ORBA_HOM o CONJUNCT1 o
        CONJUNCT2)] THEN
    SUBGOAL_THEN `(semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
        SND (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2))) IN group_carrier (general_linear_group
        (completion_fibre (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool)
        # (num->B->bool)->bool)^2^2)group)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THENL
     [USE_THEN "fx" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "tl" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      SUBGOAL_THEN
       `(sigma_gl (k:A ring,l:B ring) h p sg)
           ((tl:(A->bool)->((B->bool)->(num->B->bool) #
           (num->B->bool)->bool)^2^2) p) IN group_carrier (general_linear_group
           (completion_fibre (k:A ring,l:B ring) h
           p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      GROUP_TAC;
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID]] in
  let cent_tac =
    SUBGOAL_THEN `(ring_matrix_map (adele_transport (l:B ring,l)
        sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
        (t0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2) IN group_carrier
        (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
        # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)`
    (LABEL_TAC "at0") THENL
     [USE_THEN "asg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) (t0:(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) del =
      group_mul (general_linear_group(adele_ring (l:B
          ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)group) del ((ring_matrix_map
          (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
          (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2) t0)`
    (LABEL_TAC "comm") THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`;
        `group_mul (general_linear_group(adele_ring (l:B
            ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
            (num->B->bool)->bool))^2^2)group) (t0:(((B->complex)->complex) #
            ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) del`;
        `group_mul (general_linear_group(adele_ring (l:B
            ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
            (num->B->bool)->bool))^2^2)group) (del:(((B->complex)->complex) #
            ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
            ((ring_matrix_map (adele_transport (l:B ring,l)
            sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
            (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
            ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) t0)`]
       ORBA_SEMILOCAL_GL_EQ) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
      CONJ_TAC THENL [fst_tac; comp_tac];
      ALL_TAC] in
  let usl_tac =
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBA_SEMILOCAL_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)`; `(general_linear_group
         (completion_fibre (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool)
         # (num->B->bool)->bool)^2^2)group)`; `\x:(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2.
         (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
         x))`;
      `t0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`; `x:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`] ORBA_HOM_INV_MUL) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2` o CONJUNCT1 o
      MATCH_MP ORBA_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "xp") THEN
    USE_THEN "t0p" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THENL
     [USE_THEN "tl" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      SUBGOAL_THEN
       `(zl:(A->bool)->((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
           p IN group_carrier (general_linear_group (completion_fibre (k:A
           ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
           (num->B->bool)->bool)^2^2)group)`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(zl:(A->bool)->((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2) p IN
          semilocal_integral_set (k:A ring,l:B ring) h p` THEN
        REWRITE_TAC[semilocal_integral_set; integral_units_set;
                    IN_ELIM_THM] THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID];
      USE_THEN "xp" (fun th ->
        REWRITE_TAC[GROUP_INV_ID; MATCH_MP GROUP_MUL_LID th]) THEN
      USE_THEN "fxc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] in
  let final_tac =
    MAP_EVERY EXISTS_TAC
     [`t0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2`; `group_mul
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)
         (group_inv (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) t0) x`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "comm" (fun th -> REWRITE_TAC[th]) THEN GROUP_TAC;
      usl_tac;
      GROUP_TAC] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) s1 ph pha phf phs sx
    (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2) (gl:(A->bool)->((num->A->bool) #
        (num->A->bool)->bool)^2^2)
    (yl:(A->bool)->((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
        (x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ prime(extension_degree (k,l) h) /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     is_semilocal_factorization (k,l) h s1 ph pha phf phs /\
     FINITE sx /\ s1 SUBSET sx /\ (!p. p IN sx ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     del IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\
     (!p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ ~(p IN sx)
          ==> (!q. q IN prime_fibre (k,l) h p
                   ==> ramification_index
                         (ring_of_integers k,ring_of_integers l) h q = 1) /\
              gl p IN local_integral_set k p /\
              ring_matrix_scalar (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_sub
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_pow (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_matrix_trace
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (gl p)) 2) (ring_mul
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_of_num (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) 4) (ring_matrix_det
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (gl p)))) IN
              local_integral_set k p /\
              (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
                  del)) IN semilocal_integral_set (k,l) h p /\
              yl p IN semilocal_integral_set (k,l) h p /\
              (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
                  p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                  ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) (gl
                  p) =
              group_mul (general_linear_group (completion_fibre (k:A ring,l:B
                  ring) h p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (group_inv
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (yl p))
                (group_mul (general_linear_group (completion_fibre (k:A
                    ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group)
                   (sigma_norm_pow (general_linear_group (completion_fibre (k:A
                       ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) (sigma_gl (k:A ring,l:B
                       ring) h p sg) (extension_degree (k:A ring,l:B ring) h)
                       (semilocal_component (k:A ring,l:B ring) h p
                       (ring_matrix_map SND del)))
                   (yl p))) /\
     x IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\
     ~(ph (group_mul (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) (group_inv
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group) x)
         (group_mul (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) del ((ring_matrix_map
         (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
         (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2) x))) = vec 0)
     ==> ?t0 x1.
           t0 IN {t | t IN group_carrier (general_linear_group(adele_ring (l:B
               ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool))^2^2)group) /\ group_mul
               (general_linear_group(adele_ring (l:B
               ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool))^2^2)group) (group_mul
               (general_linear_group(adele_ring (l:B
               ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool))^2^2)group) t del) (group_inv
               (general_linear_group(adele_ring (l:B
               ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool))^2^2)group) ((ring_matrix_map
               (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
               ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
               (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool))^2^2) t)) = del} /\
           x1 IN group_carrier (general_linear_group(adele_ring (l:B
               ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool))^2^2)group) /\ x1 IN
               {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool))^2^2 | !p. prime_ideal (ring_of_integers
               (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
               semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
               x) IN semilocal_integral_set (k:A ring,l:B ring) h p} /\
           x = group_mul (general_linear_group(adele_ring (l:B
               ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool))^2^2)group) t0 x1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"gal";"prd";"sg";"gen";"sf";"fin";"sub";"pr";
           "del";"gp";"x";"nz"] (CONJUNCTS th))) THEN
  dec_tac THEN glue_tac THEN cent_tac THEN final_tac);;

(* ------------------------------------------------------------------------- *)
(* The data of the upper side for the abstract theorem: the group of the     *)
(* adeles of l, its component at infinity and its semilocal components.      *)
(* ------------------------------------------------------------------------- *)

let ORBA_UPPER_GLOBAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) s1 ph pha phf phs.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     is_semilocal_factorization (k,l) h s1 ph pha phf phs
     ==> topological_group (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) (general_linear_topology (adele_ring
         (l:B ring)) (adele_topology (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology) /\
         hausdorff_space (general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology)
             /\
         locally_compact_space (general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology)
             /\
         second_countable (general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology)
             /\
         group_homomorphism ((general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group),
             (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group)) (ring_matrix_map
             (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) /\
         continuous_map ((general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology),
             (general_linear_topology (adele_ring (l:B ring)) (adele_topology
             (l:B ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
             # (num->B->bool)->bool))^2^2)topology)) (ring_matrix_map
             (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
             (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2) /\
         haar_measure (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) (general_linear_topology
             (adele_ring (l:B ring)) (adele_topology (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)topology) (@m:((((B->complex)->complex)
             # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)measure_space. haar_measure
             (general_linear_group(adele_ring (l:B ring)))
             (general_linear_topology (adele_ring (l:B ring)) (adele_topology
             (l:B ring))) m) /\
         borel_measurable_map ((general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)topology),euclidean) ph /\
         (?bd. !x. x IN group_carrier (general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group) ==> norm(ph x) <= bd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` ORBA_ADELE_GL_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBA_ADELIC_MAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[el 2 (CONJUNCTS th); el 3 (CONJUNCTS th)]) THEN
  ASM_SIMP_TAC[ORBA_ADELE_HAAR] THEN
  MATCH_MP_TAC ORBA_FACTORIZED_BOREL_BOUNDED THEN
  MAP_EVERY EXISTS_TAC
   [`pha:((B->complex)->complex)^2^2->complex`; `phf:((B->bool)->(num->B->bool)
       # (num->B->bool)->bool)^2^2->complex`] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_semilocal_factorization]) THEN
  ASM_REWRITE_TAC[ORBA_LAMBDA_FST_SND] THEN SIMP_TAC[]);;

let ORBA_UPPER_ARCH = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) pha (del:(((B->complex)->complex)
     # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     is_arch_test_factor l pha /\ del IN group_carrier
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)
     ==> topological_group (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) (general_linear_topology
         (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B
         ring)):(((B->complex)->complex)^2^2)topology) /\
         hausdorff_space (general_linear_topology (infinite_adele_ring (l:B
             ring)) (infinite_adele_topology (l:B
             ring)):(((B->complex)->complex)^2^2)topology) /\
         locally_compact_space (general_linear_topology (infinite_adele_ring
             (l:B ring)) (infinite_adele_topology (l:B
             ring)):(((B->complex)->complex)^2^2)topology) /\
         second_countable (general_linear_topology (infinite_adele_ring (l:B
             ring)) (infinite_adele_topology (l:B
             ring)):(((B->complex)->complex)^2^2)topology) /\
         group_homomorphism ((general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group),
             (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group)) (ring_matrix_map
             (infinite_adele_transport (l:B ring,l)
             sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2) /\
         continuous_map ((general_linear_topology (infinite_adele_ring (l:B
             ring)) (infinite_adele_topology (l:B
             ring)):(((B->complex)->complex)^2^2)topology),
             (general_linear_topology (infinite_adele_ring (l:B ring))
             (infinite_adele_topology (l:B
             ring)):(((B->complex)->complex)^2^2)topology)) (ring_matrix_map
             (infinite_adele_transport (l:B ring,l)
             sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2) /\
         ring_matrix_map FST del IN group_carrier
             (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) /\
         haar_measure (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group)
             (general_linear_topology (infinite_adele_ring (l:B ring))
             (infinite_adele_topology (l:B
             ring)):(((B->complex)->complex)^2^2)topology) (arch_haar_gl2 l) /\
         borel_measurable_map ((general_linear_topology (infinite_adele_ring
             (l:B ring)) (infinite_adele_topology (l:B
             ring)):(((B->complex)->complex)^2^2)topology),euclidean) pha /\
         (?bd. !x. x IN group_carrier (general_linear_group(infinite_adele_ring
             (l:B ring)):(((B->complex)->complex)^2^2)group) ==> norm(pha x) <=
             bd) /\
         group_homomorphism ((general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group),
             (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group)) (ring_matrix_map FST)
             /\
         continuous_map ((general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology),
             (general_linear_topology (infinite_adele_ring (l:B ring))
             (infinite_adele_topology (l:B
             ring)):(((B->complex)->complex)^2^2)topology)) (ring_matrix_map
             FST)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ORBA_ARCH_GL_TOPOLOGY; GROUP_HOMOMORPHISM_GL2_ADELE_ARCH] THEN
  ASM_SIMP_TAC[ORBA_ARCH_GL_FULL; CONTINUOUS_MAP_GL2_ADELE_ARCH] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ORBA_ARCH_TEST_FACTOR) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
    ORBA_ARCH_TWIST_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPEC `l:B ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
  ASM_REWRITE_TAC[]);;

let ORBA_UPPER_LOCAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) ps (del:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\ (prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     is_semilocal_test_fn (k,l) h p ps /\ del IN group_carrier
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)
     ==> topological_group (general_linear_group (completion_fibre (k:A
         ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)group) (general_linear_topology
         (completion_fibre (k:A ring,l:B ring) h p) (product_topology
         (prime_fibre (k:A ring,l:B ring) h p) (\P.
         adic_completion_field_topology (ring_of_integers (l:B ring))
         P)):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)topology)
         /\
         hausdorff_space (general_linear_topology (completion_fibre (k:A
             ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
             ring) h p) (\P. adic_completion_field_topology (ring_of_integers
             (l:B ring)) P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology) /\
         locally_compact_space (general_linear_topology (completion_fibre (k:A
             ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
             ring) h p) (\P. adic_completion_field_topology (ring_of_integers
             (l:B ring)) P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology) /\
         second_countable (general_linear_topology (completion_fibre (k:A
             ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
             ring) h p) (\P. adic_completion_field_topology (ring_of_integers
             (l:B ring)) P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology) /\
         group_homomorphism ((general_linear_group (completion_fibre (k:A
             ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)group), (general_linear_group
             (completion_fibre (k:A ring,l:B ring) h
             p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group))
             (sigma_gl (k:A ring,l:B ring) h p sg) /\
         continuous_map ((general_linear_topology (completion_fibre (k:A
             ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
             ring) h p) (\P. adic_completion_field_topology (ring_of_integers
             (l:B ring)) P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology), (general_linear_topology
             (completion_fibre (k:A ring,l:B ring) h p) (product_topology
             (prime_fibre (k:A ring,l:B ring) h p) (\P.
             adic_completion_field_topology (ring_of_integers (l:B ring))
             P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology)) (sigma_gl (k:A ring,l:B ring)
             h p sg) /\
         (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
             del)) IN group_carrier (general_linear_group (completion_fibre
             (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)group) /\
         haar_measure (general_linear_group (completion_fibre (k:A ring,l:B
             ring) h p):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)group) (general_linear_topology
             (completion_fibre (k:A ring,l:B ring) h p) (product_topology
             (prime_fibre (k:A ring,l:B ring) h p) (\P.
             adic_completion_field_topology (ring_of_integers (l:B ring))
             P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology) (semilocal_haar (k,l) h p) /\
         borel_measurable_map ((general_linear_topology (completion_fibre (k:A
             ring,l:B ring) h p) (product_topology (prime_fibre (k:A ring,l:B
             ring) h p) (\P. adic_completion_field_topology (ring_of_integers
             (l:B ring)) P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology),euclidean) ps /\
         (?bd. !x. x IN group_carrier (general_linear_group (completion_fibre
             (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)group) ==> norm(ps x) <= bd) /\
         group_homomorphism ((general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group), (general_linear_group
             (completion_fibre (k:A ring,l:B ring) h
             p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group))
             (\x. (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
             SND x))) /\
         continuous_map ((general_linear_topology (adele_ring (l:B ring))
             (adele_topology (l:B ring)):((((B->complex)->complex) #
             ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology),
             (general_linear_topology (completion_fibre (k:A ring,l:B ring) h
             p) (product_topology (prime_fibre (k:A ring,l:B ring) h p) (\P.
             adic_completion_field_topology (ring_of_integers (l:B ring))
             P)):(((B->bool)->(num->B->bool) #
             (num->B->bool)->bool)^2^2)topology)) (\x. (semilocal_component
             (k:A ring,l:B ring) h p (ring_matrix_map SND x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBA_FIBRE_GL_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC(map (fun i -> el i (CONJUNCTS th)) [0;1;2;3;5])) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    ORBA_SIGMA_GL_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ORBA_SEMILOCAL_TEST_FN) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBA_SEMILOCAL_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[th] THEN
    MP_TAC(SPEC `del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2`
     (CONJUNCT1(MATCH_MP ORBA_HOM (CONJUNCT1 th))))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The upper side: the twisted orbital integral of a semilocally factorized  *)
(* test function at del, semilocally integral with the data of a good prime  *)
(* outside sx, is 0 with a local factor vanishing on its twisted orbit, or   *)
(* cl times the product of local twisted orbital integrals (the instance of  *)
(* the abstract theorem).                                                    *)
(* ------------------------------------------------------------------------- *)

let ORBA_UPPER_SIDE =
  let facts_tac =
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `s1:(A->bool)->bool`;
      `ph:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2->complex`;
          `pha:((B->complex)->complex)^2^2->complex`;
      `phf:((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2->complex`;
          `phs:(A->bool)->((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2->complex`]
     ORBA_UPPER_GLOBAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    USE_THEN "sf" (STRIP_ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [is_semilocal_factorization]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `pha:((B->complex)->complex)^2^2->complex`; `del:(((B->complex)->complex)
          # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`] ORBA_UPPER_ARCH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sx:(A->bool)->bool`]
      ORBA_USL_SUBGROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS o CONJUNCT2)] THEN
    SUBGOAL_THEN `(del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2) IN {x:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
        prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
        ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
        (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring) h
        p}` (LABEL_TAC "du") THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      USE_THEN "gp" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2.
        x IN group_carrier (general_linear_group(adele_ring (l:B
            ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
            (num->B->bool)->bool))^2^2)group)
        ==> ring_matrix_map FST ((ring_matrix_map (adele_transport (l:B ring,l)
            sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
            (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
            ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) x) =
            (ring_matrix_map (infinite_adele_transport (l:B ring,l)
            sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
            (ring_matrix_map FST x)`
    ASSUME_TAC THENL [REWRITE_TAC[ORBA_ARCH_TRANSPORT]; ALL_TAC] in
  let local_tac =
    SUBGOAL_THEN
     `!p. p IN sx
          ==> topological_group (general_linear_group (completion_fibre (k:A
              ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
              (num->B->bool)->bool)^2^2)group) (general_linear_topology
              (completion_fibre (k:A ring,l:B ring) h p) (product_topology
              (prime_fibre (k:A ring,l:B ring) h p) (\P.
              adic_completion_field_topology (ring_of_integers (l:B ring))
              P)):(((B->bool)->(num->B->bool) #
              (num->B->bool)->bool)^2^2)topology) /\
              hausdorff_space (general_linear_topology (completion_fibre (k:A
                  ring,l:B ring) h p) (product_topology (prime_fibre (k:A
                  ring,l:B ring) h p) (\P. adic_completion_field_topology
                  (ring_of_integers (l:B ring)) P)):(((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool)^2^2)topology) /\
              locally_compact_space (general_linear_topology (completion_fibre
                  (k:A ring,l:B ring) h p) (product_topology (prime_fibre (k:A
                  ring,l:B ring) h p) (\P. adic_completion_field_topology
                  (ring_of_integers (l:B ring)) P)):(((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool)^2^2)topology) /\
              second_countable (general_linear_topology (completion_fibre (k:A
                  ring,l:B ring) h p) (product_topology (prime_fibre (k:A
                  ring,l:B ring) h p) (\P. adic_completion_field_topology
                  (ring_of_integers (l:B ring)) P)):(((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool)^2^2)topology) /\
              group_homomorphism ((general_linear_group (completion_fibre (k:A
                  ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group), (general_linear_group
                  (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group)) (sigma_gl (k:A ring,l:B
                  ring) h p sg) /\
              continuous_map ((general_linear_topology (completion_fibre (k:A
                  ring,l:B ring) h p) (product_topology (prime_fibre (k:A
                  ring,l:B ring) h p) (\P. adic_completion_field_topology
                  (ring_of_integers (l:B ring)) P)):(((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool)^2^2)topology),
                  (general_linear_topology (completion_fibre (k:A ring,l:B
                  ring) h p) (product_topology (prime_fibre (k:A ring,l:B ring)
                  h p) (\P. adic_completion_field_topology (ring_of_integers
                  (l:B ring)) P)):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)topology)) (sigma_gl (k:A ring,l:B
                  ring) h p sg) /\
              (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
                  (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2))) IN group_carrier
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) /\
              haar_measure (general_linear_group (completion_fibre (k:A
                  ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (general_linear_topology
                  (completion_fibre (k:A ring,l:B ring) h p) (product_topology
                  (prime_fibre (k:A ring,l:B ring) h p) (\P.
                  adic_completion_field_topology (ring_of_integers (l:B ring))
                  P)):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)topology) (semilocal_haar (k,l) h
                  p) /\
              (!x y. x IN {t | t IN group_carrier (general_linear_group
                  (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) /\ group_mul
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (group_mul
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) t (semilocal_component (k:A
                  ring,l:B ring) h p (ring_matrix_map SND del))) (group_inv
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A ring,l:B
                  ring) h p sg) t)) = (semilocal_component (k:A ring,l:B ring)
                  h p (ring_matrix_map SND del))} /\
                     y IN {t | t IN group_carrier (general_linear_group
                         (completion_fibre (k:A ring,l:B ring) h
                         p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) /\ group_mul
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) (group_mul
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) t
                         (semilocal_component (k:A ring,l:B ring) h p
                         (ring_matrix_map SND del))) (group_inv
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A
                         ring,l:B ring) h p sg) t)) = (semilocal_component (k:A
                         ring,l:B ring) h p (ring_matrix_map SND del))}
                     ==> group_mul (general_linear_group (completion_fibre (k:A
                         ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) x y = group_mul
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) y x) /\
              haar_measure
                (subgroup_generated (general_linear_group (completion_fibre
                    (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group)
                   {t | t IN group_carrier (general_linear_group
                       (completion_fibre (k:A ring,l:B ring) h
                       p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) /\ group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) (group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) t (semilocal_component
                       (k:A ring,l:B ring) h p (ring_matrix_map SND del)))
                       (group_inv (general_linear_group (completion_fibre (k:A
                       ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A
                       ring,l:B ring) h p sg) t)) = (semilocal_component (k:A
                       ring,l:B ring) h p (ring_matrix_map SND del))})
                (subtopology (general_linear_topology (completion_fibre (k:A
                    ring,l:B ring) h p) (product_topology (prime_fibre (k:A
                    ring,l:B ring) h p) (\P. adic_completion_field_topology
                    (ring_of_integers (l:B ring))
                    P)):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)topology)
                   {t | t IN group_carrier (general_linear_group
                       (completion_fibre (k:A ring,l:B ring) h
                       p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) /\ group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) (group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) t (semilocal_component
                       (k:A ring,l:B ring) h p (ring_matrix_map SND del)))
                       (group_inv (general_linear_group (completion_fibre (k:A
                       ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A
                       ring,l:B ring) h p sg) t)) = (semilocal_component (k:A
                       ring,l:B ring) h p (ring_matrix_map SND del))})
                ((nul:(A->bool)->(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)measure_space) p) /\
              borel_measurable_map ((general_linear_topology (completion_fibre
                  (k:A ring,l:B ring) h p) (product_topology (prime_fibre (k:A
                  ring,l:B ring) h p) (\P. adic_completion_field_topology
                  (ring_of_integers (l:B ring)) P)):(((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool)^2^2)topology),euclidean) (if p IN
                  (s1:(A->bool)->bool) then
                  (phs:(A->bool)->((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
                  semilocal_integral_set (k:A ring,l:B ring) h p then Cx(&1)
                  else Cx(&0))) /\
              (?bd. !x. x IN group_carrier (general_linear_group
                  (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group)
                        ==> norm((if p IN (s1:(A->bool)->bool) then
                            (phs:(A->bool)->((B->bool)->(num->B->bool) #
                            (num->B->bool)->bool)^2^2->complex) p else (\y. if
                            y IN semilocal_integral_set (k:A ring,l:B ring) h p
                            then Cx(&1) else Cx(&0))) x) <= bd)`
    (LABEL_TAC "locf") THENL
     [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `(if p IN
           (s1:(A->bool)->bool) then (phs:(A->bool)->((B->bool)->(num->B->bool)
           # (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
           semilocal_integral_set (k:A ring,l:B ring) h p then Cx(&1) else
           Cx(&0)))`;
        `del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
            (num->B->bool)->bool))^2^2`; `p:A->bool`] ORBA_UPPER_LOCAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ORBA_UPPER_PSIL_TEST THEN
        MAP_EVERY EXISTS_TAC
         [`ph:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2->complex`;
             `pha:((B->complex)->complex)^2^2->complex`;
          `phf:((B->bool)->(num->B->bool) #
              (num->B->bool)->bool)^2^2->complex`; `sx:(A->bool)->bool`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC
       (map (fun i -> el i (CONJUNCTS th)) [0;1;2;3;4;5;6;7;8;9])) THEN
      USE_THEN "locm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN sx
          ==> group_homomorphism ((general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group), (general_linear_group
              (completion_fibre (k:A ring,l:B ring) h
              p):(((B->bool)->(num->B->bool) #
              (num->B->bool)->bool)^2^2)group)) (\x. (semilocal_component (k:A
              ring,l:B ring) h p (ring_matrix_map SND x))) /\
              continuous_map ((general_linear_topology (adele_ring (l:B ring))
                  (adele_topology (l:B ring)):((((B->complex)->complex) #
                  ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2)topology),
                  (general_linear_topology (completion_fibre (k:A ring,l:B
                  ring) h p) (product_topology (prime_fibre (k:A ring,l:B ring)
                  h p) (\P. adic_completion_field_topology (ring_of_integers
                  (l:B ring)) P)):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)topology)) (\x.
                  (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
                  SND x))) /\
              (!x. x IN group_carrier (general_linear_group(adele_ring (l:B
                  ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool))^2^2)group)
                   ==> (semilocal_component (k:A ring,l:B ring) h p
                       (ring_matrix_map SND ((ring_matrix_map (adele_transport
                       (l:B ring,l) sg):(((B->complex)->complex) #
                       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2
                       -> (((B->complex)->complex) # ((B->bool)->(num->B->bool)
                       # (num->B->bool)->bool))^2^2) x))) = (sigma_gl (k:A
                       ring,l:B ring) h p sg) (semilocal_component (k:A
                       ring,l:B ring) h p (ring_matrix_map SND x)))`
    (LABEL_TAC "plocf") THENL
     [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        ORBA_SEMILOCAL_HOMOMORPHISM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      X_GEN_TAC `x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC ORBA_SEMILOCAL_TWIST THEN ASM_REWRITE_TAC[];
      ALL_TAC] in
  let more_tac =
    SUBGOAL_THEN
     `!ka kl. compact_in (general_linear_topology (infinite_adele_ring (l:B
         ring)) (infinite_adele_topology (l:B
         ring)):(((B->complex)->complex)^2^2)topology) ka /\
              (!p. p IN sx ==> compact_in (general_linear_topology
                  (completion_fibre (k:A ring,l:B ring) h p) (product_topology
                  (prime_fibre (k:A ring,l:B ring) h p) (\P.
                  adic_completion_field_topology (ring_of_integers (l:B ring))
                  P)):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)topology) (kl p))
              ==> compact_in (general_linear_topology (adele_ring (l:B ring))
                  (adele_topology (l:B ring)):((((B->complex)->complex) #
                  ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2)topology)
                   {x | x IN group_carrier (general_linear_group(adele_ring
                       (l:B ring)):((((B->complex)->complex) #
                       ((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool))^2^2)group) /\ x IN
                       {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool)
                       # (num->B->bool)->bool))^2^2 | !p. prime_ideal
                       (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
                       ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A
                       ring,l:B ring) h p (ring_matrix_map SND x) IN
                       semilocal_integral_set (k:A ring,l:B ring) h p} /\
                        ring_matrix_map FST x IN ka /\
                        !p. p IN sx ==> (semilocal_component (k:A ring,l:B
                            ring) h p (ring_matrix_map SND x)) IN kl p}`
    (LABEL_TAC "boxf") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBA_SEMILOCAL_BOX THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!ya yl. ya IN group_carrier (general_linear_group(infinite_adele_ring
         (l:B ring)):(((B->complex)->complex)^2^2)group) /\
              (!p. p IN sx ==> yl p IN group_carrier (general_linear_group
                  (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group))
              ==> ?x. x IN group_carrier (general_linear_group(adele_ring (l:B
                  ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
                  # (num->B->bool)->bool))^2^2)group) /\ x IN
                  {x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2 | !p. prime_ideal
                  (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})
                  /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
                  (ring_matrix_map SND x) IN semilocal_integral_set (k:A
                  ring,l:B ring) h p} /\
                      ring_matrix_map FST x = ya /\
                      !p. p IN sx ==> (semilocal_component (k:A ring,l:B ring)
                          h p (ring_matrix_map SND x)) = yl p`
    (LABEL_TAC "gluef") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBA_UPPER_GLUE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ x IN {x:(((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
         prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
         (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring)
         h p}
          ==> (ph:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2->complex) (group_mul
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) (group_inv
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) x) (group_mul
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) del ((ring_matrix_map
              (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
              (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2) x))) =
              (pha:((B->complex)->complex)^2^2->complex)
               (group_mul (general_linear_group(infinite_adele_ring (l:B
                   ring)):(((B->complex)->complex)^2^2)group) (group_inv
                   (general_linear_group(infinite_adele_ring (l:B
                   ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map
                   FST x)) (group_mul (general_linear_group(infinite_adele_ring
                   (l:B ring)):(((B->complex)->complex)^2^2)group)
                   (ring_matrix_map FST del) ((ring_matrix_map
                   (infinite_adele_transport (l:B ring,l)
                   sg):((B->complex)->complex)^2^2 ->
                   ((B->complex)->complex)^2^2) (ring_matrix_map FST x)))) *
              cproduct sx
               (\p. (if p IN (s1:(A->bool)->bool) then
                   (phs:(A->bool)->((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
                   semilocal_integral_set (k:A ring,l:B ring) h p then Cx(&1)
                   else Cx(&0)))
                     (group_mul (general_linear_group (completion_fibre (k:A
                         ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) (group_inv
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) (semilocal_component
                         (k:A ring,l:B ring) h p (ring_matrix_map SND x)))
                         (group_mul (general_linear_group (completion_fibre
                         (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) (semilocal_component
                         (k:A ring,l:B ring) h p (ring_matrix_map SND del))
                         ((sigma_gl (k:A ring,l:B ring) h p sg)
                         (semilocal_component (k:A ring,l:B ring) h p
                         (ring_matrix_map SND x))))))`
    (LABEL_TAC "factf") THENL
     [X_GEN_TAC `x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2` THEN STRIP_TAC THEN
      MATCH_MP_TAC ORBA_UPPER_FACT THEN
      EXISTS_TAC `phf:((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\
          ~((ph:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2->complex) (group_mul
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) (group_inv
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) x) (group_mul
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) del ((ring_matrix_map
              (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
              (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2) x))) = vec 0)
          ==> ?t0 x1. t0 IN {t | t IN group_carrier
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) /\ group_mul
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) (group_mul
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) t del) (group_inv
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) ((ring_matrix_map
              (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
              (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2) t)) = del} /\
                      x1 IN group_carrier (general_linear_group(adele_ring (l:B
                          ring)):((((B->complex)->complex) #
                          ((B->bool)->(num->B->bool) #
                          (num->B->bool)->bool))^2^2)group) /\ x1 IN
                          {x:(((B->complex)->complex) #
                          ((B->bool)->(num->B->bool) #
                          (num->B->bool)->bool))^2^2 | !p. prime_ideal
                          (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
                          ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A
                          ring,l:B ring) h p (ring_matrix_map SND x) IN
                          semilocal_integral_set (k:A ring,l:B ring) h p} /\
                      x = group_mul (general_linear_group(adele_ring (l:B
                          ring)):((((B->complex)->complex) #
                          ((B->bool)->(num->B->bool) #
                          (num->B->bool)->bool))^2^2)group) t0 x1`
    (LABEL_TAC "goodf") THENL
     [X_GEN_TAC `x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2` THEN STRIP_TAC THEN
      MATCH_MP_TAC ORBA_UPPER_GOOD THEN
      MAP_EVERY EXISTS_TAC
       [`s1:(A->bool)->bool`; `ph:(((B->complex)->complex) #
           ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2->complex`;
        `pha:((B->complex)->complex)^2^2->complex`;
            `phf:((B->bool)->(num->B->bool) #
            (num->B->bool)->bool)^2^2->complex`;
        `phs:(A->bool)->((B->bool)->(num->B->bool) #
            (num->B->bool)->bool)^2^2->complex`;
        `gv:(A->bool)->((num->A->bool) #
            (num->A->bool)->bool)^2^2`;
            `yv:(A->bool)->((B->bool)->(num->B->bool) #
            (num->B->bool)->bool)^2^2`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] in
  let inst_tac =
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)`; `(general_linear_topology
         (adele_ring (l:B ring)) (adele_topology (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)topology)`; `(ring_matrix_map
         (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
         (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)`; `del:(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2`; `(@m:((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)measure_space.
         haar_measure (general_linear_group(adele_ring (l:B ring)))
         (general_linear_topology (adele_ring (l:B ring)) (adele_topology (l:B
         ring))) m)`;
      `nu2:((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)measure_space`;
          `ph:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2->complex`;
      `v:complex`;
      `(general_linear_group(infinite_adele_ring (l:B
          ring)):(((B->complex)->complex)^2^2)group)`;
          `(general_linear_topology (infinite_adele_ring (l:B ring))
          (infinite_adele_topology (l:B
          ring)):(((B->complex)->complex)^2^2)topology)`; `(ring_matrix_map
          (infinite_adele_transport (l:B ring,l)
          sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)`;
      `ring_matrix_map FST (del:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2):((B->complex)->complex)^2^2`;
      `arch_haar_gl2 (l:B
          ring)`; `nua:(((B->complex)->complex)^2^2)measure_space`;
      `pha:((B->complex)->complex)^2^2->complex`;
      `\p:A->bool. (general_linear_group (completion_fibre (k:A ring,l:B ring)
          h p):(((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2)group)`; `\p:A->bool.
          (general_linear_topology (completion_fibre (k:A ring,l:B ring) h p)
          (product_topology (prime_fibre (k:A ring,l:B ring) h p) (\P.
          adic_completion_field_topology (ring_of_integers (l:B ring))
          P)):(((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2)topology)`;
      `\p:A->bool. (sigma_gl (k:A ring,l:B ring) h p sg)`;
      `\p:A->bool. (semilocal_component (k:A ring,l:B ring) h p
          (ring_matrix_map SND (del:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)))`;
      `\p:A->bool. semilocal_haar (k:A ring,l:B ring) h p`;
      `nul:(A->bool)->(((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2)measure_space`;
      `\p:A->bool. (if p IN (s1:(A->bool)->bool) then
          (phs:(A->bool)->((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
          semilocal_integral_set (k:A ring,l:B ring) h p then Cx(&1) else
          Cx(&0)))`;
      `sx:(A->bool)->bool`; `ring_matrix_map FST:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2->((B->complex)->complex)^2^2`;
      `\(p:A->bool) (x:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2). (semilocal_component (k:A ring,l:B ring)
          h p (ring_matrix_map SND x))`; `{x:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 | !p.
          prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
          ring)}) /\ ~(p IN sx) ==> semilocal_component (k:A ring,l:B ring) h p
          (ring_matrix_map SND x) IN semilocal_integral_set (k:A ring,l:B ring)
          h p}`; `cl:real`]
     ORBA_PRODUCT_ORBITAL) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  let concl_tac =
    DISCH_THEN(DISJ_CASES_THEN2
     (fun th -> DISJ1_TAC THEN ACCEPT_TAC th) MP_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `wa:((B->complex)->complex)^2^2->real`
     (X_CHOOSE_THEN `wl:(A->bool)->((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2->real`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "wl") ASSUME_TAC)))) THEN
    DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`measure_integral (arch_haar_gl2 (l:B ring))
        (\y. (wa:((B->complex)->complex)^2^2->real) y %
             (pha:((B->complex)->complex)^2^2->complex)
              (group_mul (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) (group_inv
                  (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) y) (group_mul
                  (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map
                  FST (del:(((B->complex)->complex) #
                  ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))
                  ((ring_matrix_map (infinite_adele_transport (l:B ring,l)
                  sg):((B->complex)->complex)^2^2 ->
                  ((B->complex)->complex)^2^2) y))))`;
      `\p:A->bool.
          measure_integral (semilocal_haar (k:A ring,l:B ring) h p)
           (\y. (wl:(A->bool)->((B->bool)->(num->B->bool) #
               (num->B->bool)->bool)^2^2->real) p y %
                (if p IN (s1:(A->bool)->bool) then
                    (phs:(A->bool)->((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
                    semilocal_integral_set (k:A ring,l:B ring) h p then Cx(&1)
                    else Cx(&0)))
                 (group_mul (general_linear_group (completion_fibre (k:A
                     ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool)^2^2)group) (group_inv
                     (general_linear_group (completion_fibre (k:A ring,l:B
                     ring) h p):(((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool)^2^2)group) y) (group_mul
                     (general_linear_group (completion_fibre (k:A ring,l:B
                     ring) h p):(((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool)^2^2)group) (semilocal_component (k:A
                     ring,l:B ring) h p (ring_matrix_map SND
                     (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool)
                     # (num->B->bool)->bool))^2^2))) ((sigma_gl (k:A ring,l:B
                     ring) h p sg) y))))`]
    THEN
    REWRITE_TAC[is_twisted_orbital_integral_on] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `wa:((B->complex)->complex)^2^2->real` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      EXISTS_TAC `(wl:(A->bool)->((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2->real) p` THEN
      CONJ_TAC THENL
       [USE_THEN "wl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[]];
      ASM_REWRITE_TAC[]] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) cl s1 ph pha phf phs sx
    (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2) (gv:(A->bool)->((num->A->bool) #
        (num->A->bool)->bool)^2^2)
    (yv:(A->bool)->((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) nu2
        nua nul v.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ prime(extension_degree (k,l) h) /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     is_semilocal_factorization (k,l) h s1 ph pha phf phs /\
     FINITE sx /\ s1 SUBSET sx /\ (!p. p IN sx ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     del IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\
     (!p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ ~(p IN sx)
          ==> (!q. q IN prime_fibre (k,l) h p
                   ==> ramification_index
                         (ring_of_integers k,ring_of_integers l) h q = 1) /\
              gv p IN local_integral_set k p /\
              ring_matrix_scalar (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_sub
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_pow (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_matrix_trace
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (gv p)) 2) (ring_mul
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_of_num (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) 4) (ring_matrix_det
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (gv p)))) IN
              local_integral_set k p /\
              (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
                  del)) IN semilocal_integral_set (k,l) h p /\
              yv p IN semilocal_integral_set (k,l) h p /\
              (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
                  p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                  ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) (gv
                  p) =
              group_mul (general_linear_group (completion_fibre (k:A ring,l:B
                  ring) h p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (group_inv
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (yv p))
                (group_mul (general_linear_group (completion_fibre (k:A
                    ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group)
                   (sigma_norm_pow (general_linear_group (completion_fibre (k:A
                       ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) (sigma_gl (k:A ring,l:B
                       ring) h p sg) (extension_degree (k:A ring,l:B ring) h)
                       (semilocal_component (k:A ring,l:B ring) h p
                       (ring_matrix_map SND del)))
                   (yv p))) /\
     (!ha hl. borel_measurable_map ((general_linear_topology
         (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B
         ring)):(((B->complex)->complex)^2^2)topology),euclidean) ha /\
              measure_integrable (arch_haar_gl2 l) ha /\
              (!p. p IN sx
                   ==> borel_measurable_map ((general_linear_topology
                       (completion_fibre (k:A ring,l:B ring) h p)
                       (product_topology (prime_fibre (k:A ring,l:B ring) h p)
                       (\P. adic_completion_field_topology (ring_of_integers
                       (l:B ring)) P)):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)topology),euclidean) (hl p) /\
                       measure_integrable (semilocal_haar (k,l) h p) (hl p))
              ==> measure_integral (@m:((((B->complex)->complex) #
                  ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2)measure_space. haar_measure
                  (general_linear_group(adele_ring (l:B ring)))
                  (general_linear_topology (adele_ring (l:B ring))
                  (adele_topology (l:B ring))) m)
                    (\x. if x IN {x:(((B->complex)->complex) #
                        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2
                        | !p. prime_ideal (ring_of_integers (k:A ring)) p /\
                        ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
                        semilocal_component (k:A ring,l:B ring) h p
                        (ring_matrix_map SND x) IN semilocal_integral_set (k:A
                        ring,l:B ring) h p}
                         then ha(ring_matrix_map FST x) *
                              cproduct sx (\p. hl p (semilocal_component (k:A
                                  ring,l:B ring) h p (ring_matrix_map SND x)))
                         else Cx(&0)) =
                  Cx cl * measure_integral (arch_haar_gl2 l) ha *
                  cproduct sx
                   (\p. measure_integral (semilocal_haar (k,l) h p) (hl p))) /\
     (!x y. x IN {t | t IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ group_mul
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)
         (group_mul (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) t del) (group_inv
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)
         ((ring_matrix_map (adele_transport (l:B ring,l)
         sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) t)) = del} /\
            y IN {t | t IN group_carrier (general_linear_group(adele_ring (l:B
                ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2)group) /\ group_mul
                (general_linear_group(adele_ring (l:B
                ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2)group) (group_mul
                (general_linear_group(adele_ring (l:B
                ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2)group) t del) (group_inv
                (general_linear_group(adele_ring (l:B
                ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2)group) ((ring_matrix_map
                (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
                ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
                (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2) t)) = del}
            ==> group_mul (general_linear_group(adele_ring (l:B
                ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2)group) x y = group_mul
                (general_linear_group(adele_ring (l:B
                ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                (num->B->bool)->bool))^2^2)group) y x) /\
     haar_measure
       (subgroup_generated (general_linear_group(adele_ring (l:B
           ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)group) {t | t IN group_carrier
           (general_linear_group(adele_ring (l:B
           ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)group) /\ group_mul
           (general_linear_group(adele_ring (l:B
           ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)group) (group_mul
           (general_linear_group(adele_ring (l:B
           ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)group) t del) (group_inv
           (general_linear_group(adele_ring (l:B
           ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)group) ((ring_matrix_map (adele_transport
           (l:B ring,l) sg):(((B->complex)->complex) #
           ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
           (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2) t)) = del})
       (subtopology (general_linear_topology (adele_ring (l:B ring))
           (adele_topology (l:B ring)):((((B->complex)->complex) #
           ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology) {t
           | t IN group_carrier (general_linear_group(adele_ring (l:B
           ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)group) /\ group_mul
           (general_linear_group(adele_ring (l:B
           ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)group) (group_mul
           (general_linear_group(adele_ring (l:B
           ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)group) t del) (group_inv
           (general_linear_group(adele_ring (l:B
           ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)group) ((ring_matrix_map (adele_transport
           (l:B ring,l) sg):(((B->complex)->complex) #
           ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
           (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2) t)) = del}) nu2 /\
     (!x y. x IN {t | t IN group_carrier
         (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
         (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) (group_mul
         (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) t (ring_matrix_map FST
         del)) (group_inv (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) ((ring_matrix_map
         (infinite_adele_transport (l:B ring,l) sg):((B->complex)->complex)^2^2
         -> ((B->complex)->complex)^2^2) t)) = (ring_matrix_map FST del)} /\
            y IN {t | t IN group_carrier
                (general_linear_group(infinite_adele_ring (l:B
                ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
                (general_linear_group(infinite_adele_ring (l:B
                ring)):(((B->complex)->complex)^2^2)group) (group_mul
                (general_linear_group(infinite_adele_ring (l:B
                ring)):(((B->complex)->complex)^2^2)group) t (ring_matrix_map
                FST del)) (group_inv (general_linear_group(infinite_adele_ring
                (l:B ring)):(((B->complex)->complex)^2^2)group)
                ((ring_matrix_map (infinite_adele_transport (l:B ring,l)
                sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
                t)) = (ring_matrix_map FST del)}
            ==> group_mul (general_linear_group(infinite_adele_ring (l:B
                ring)):(((B->complex)->complex)^2^2)group) x y = group_mul
                (general_linear_group(infinite_adele_ring (l:B
                ring)):(((B->complex)->complex)^2^2)group) y x) /\
     haar_measure
       (subgroup_generated (general_linear_group(infinite_adele_ring (l:B
           ring)):(((B->complex)->complex)^2^2)group)
          {t | t IN group_carrier (general_linear_group(infinite_adele_ring
              (l:B ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
              (general_linear_group(infinite_adele_ring (l:B
              ring)):(((B->complex)->complex)^2^2)group) (group_mul
              (general_linear_group(infinite_adele_ring (l:B
              ring)):(((B->complex)->complex)^2^2)group) t (ring_matrix_map FST
              del)) (group_inv (general_linear_group(infinite_adele_ring (l:B
              ring)):(((B->complex)->complex)^2^2)group) ((ring_matrix_map
              (infinite_adele_transport (l:B ring,l)
              sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
              t)) = (ring_matrix_map FST del)})
       (subtopology (general_linear_topology (infinite_adele_ring (l:B ring))
           (infinite_adele_topology (l:B
           ring)):(((B->complex)->complex)^2^2)topology)
          {t | t IN group_carrier (general_linear_group(infinite_adele_ring
              (l:B ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
              (general_linear_group(infinite_adele_ring (l:B
              ring)):(((B->complex)->complex)^2^2)group) (group_mul
              (general_linear_group(infinite_adele_ring (l:B
              ring)):(((B->complex)->complex)^2^2)group) t (ring_matrix_map FST
              del)) (group_inv (general_linear_group(infinite_adele_ring (l:B
              ring)):(((B->complex)->complex)^2^2)group) ((ring_matrix_map
              (infinite_adele_transport (l:B ring,l)
              sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
              t)) = (ring_matrix_map FST del)}) nua /\
     (!p. p IN sx
          ==> (!x y. x IN {t | t IN group_carrier (general_linear_group
              (completion_fibre (k:A ring,l:B ring) h
              p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
              /\ group_mul (general_linear_group (completion_fibre (k:A
              ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
              (num->B->bool)->bool)^2^2)group) (group_mul (general_linear_group
              (completion_fibre (k:A ring,l:B ring) h
              p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
              t (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
              SND del))) (group_inv (general_linear_group (completion_fibre
              (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
              (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A ring,l:B ring) h
              p sg) t)) = (semilocal_component (k:A ring,l:B ring) h p
              (ring_matrix_map SND del))} /\
                     y IN {t | t IN group_carrier (general_linear_group
                         (completion_fibre (k:A ring,l:B ring) h
                         p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) /\ group_mul
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) (group_mul
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) t
                         (semilocal_component (k:A ring,l:B ring) h p
                         (ring_matrix_map SND del))) (group_inv
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A
                         ring,l:B ring) h p sg) t)) = (semilocal_component (k:A
                         ring,l:B ring) h p (ring_matrix_map SND del))}
                     ==> group_mul (general_linear_group (completion_fibre (k:A
                         ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) x y = group_mul
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) y x) /\
              haar_measure
                (subgroup_generated (general_linear_group (completion_fibre
                    (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group)
                   {t | t IN group_carrier (general_linear_group
                       (completion_fibre (k:A ring,l:B ring) h
                       p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) /\ group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) (group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) t (semilocal_component
                       (k:A ring,l:B ring) h p (ring_matrix_map SND del)))
                       (group_inv (general_linear_group (completion_fibre (k:A
                       ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A
                       ring,l:B ring) h p sg) t)) = (semilocal_component (k:A
                       ring,l:B ring) h p (ring_matrix_map SND del))})
                (subtopology (general_linear_topology (completion_fibre (k:A
                    ring,l:B ring) h p) (product_topology (prime_fibre (k:A
                    ring,l:B ring) h p) (\P. adic_completion_field_topology
                    (ring_of_integers (l:B ring))
                    P)):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)topology)
                   {t | t IN group_carrier (general_linear_group
                       (completion_fibre (k:A ring,l:B ring) h
                       p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) /\ group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) (group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) t (semilocal_component
                       (k:A ring,l:B ring) h p (ring_matrix_map SND del)))
                       (group_inv (general_linear_group (completion_fibre (k:A
                       ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A
                       ring,l:B ring) h p sg) t)) = (semilocal_component (k:A
                       ring,l:B ring) h p (ring_matrix_map SND del))}) (nul p))
                       /\
     (!ha hl. borel_measurable_map ((general_linear_topology
         (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B
         ring)):(((B->complex)->complex)^2^2)topology),euclidean) ha /\
              measure_integrable nua ha /\
              (!p. p IN sx
                   ==> borel_measurable_map ((general_linear_topology
                       (completion_fibre (k:A ring,l:B ring) h p)
                       (product_topology (prime_fibre (k:A ring,l:B ring) h p)
                       (\P. adic_completion_field_topology (ring_of_integers
                       (l:B ring)) P)):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)topology),euclidean) (hl p) /\
                       measure_integrable (nul p) (hl p))
              ==> measure_integral nu2
                    (\x. if x IN {x:(((B->complex)->complex) #
                        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2
                        | !p. prime_ideal (ring_of_integers (k:A ring)) p /\
                        ~(p = {ring_0 (k:A ring)}) /\ ~(p IN sx) ==>
                        semilocal_component (k:A ring,l:B ring) h p
                        (ring_matrix_map SND x) IN semilocal_integral_set (k:A
                        ring,l:B ring) h p}
                         then ha(ring_matrix_map FST x) *
                              cproduct sx (\p. hl p (semilocal_component (k:A
                                  ring,l:B ring) h p (ring_matrix_map SND x)))
                         else Cx(&0)) =
                  measure_integral nua ha *
                  cproduct sx (\p. measure_integral (nul p) (hl p))) /\
     is_twisted_orbital_integral_on (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) (general_linear_topology (adele_ring
         (l:B ring)) (adele_topology (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)topology)
         (ring_matrix_map (adele_transport (l:B ring,l)
         sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) del
         (@m:((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)measure_space. haar_measure
         (general_linear_group(adele_ring (l:B ring))) (general_linear_topology
         (adele_ring (l:B ring)) (adele_topology (l:B ring))) m)
       nu2 ph v
     ==> v = Cx(&0) /\
         ((!y. y IN group_carrier (general_linear_group(infinite_adele_ring
             (l:B ring)):(((B->complex)->complex)^2^2)group)
               ==> pha (group_mul (general_linear_group(infinite_adele_ring
                   (l:B ring)):(((B->complex)->complex)^2^2)group) (group_inv
                   (general_linear_group(infinite_adele_ring (l:B
                   ring)):(((B->complex)->complex)^2^2)group) y) (group_mul
                   (general_linear_group(infinite_adele_ring (l:B
                   ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map
                   FST del) ((ring_matrix_map (infinite_adele_transport (l:B
                   ring,l) sg):((B->complex)->complex)^2^2 ->
                   ((B->complex)->complex)^2^2) y))) =
                   vec 0) \/
          (?p. p IN sx /\
               !y. y IN group_carrier (general_linear_group (completion_fibre
                   (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                   (num->B->bool)->bool)^2^2)group)
                   ==> (if p IN (s1:(A->bool)->bool) then
                       (phs:(A->bool)->((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
                       semilocal_integral_set (k:A ring,l:B ring) h p then
                       Cx(&1) else Cx(&0)))
                        (group_mul (general_linear_group (completion_fibre (k:A
                            ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                            (num->B->bool)->bool)^2^2)group) (group_inv
                            (general_linear_group (completion_fibre (k:A
                            ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                            (num->B->bool)->bool)^2^2)group) y) (group_mul
                            (general_linear_group (completion_fibre (k:A
                            ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                            (num->B->bool)->bool)^2^2)group)
                            (semilocal_component (k:A ring,l:B ring) h p
                            (ring_matrix_map SND del)) ((sigma_gl (k:A ring,l:B
                            ring) h p sg) y))) = vec 0)) \/
         (?va vl.
            is_twisted_orbital_integral_on
                (general_linear_group(infinite_adele_ring (l:B
                ring)):(((B->complex)->complex)^2^2)group)
                (general_linear_topology (infinite_adele_ring (l:B ring))
                (infinite_adele_topology (l:B
                ring)):(((B->complex)->complex)^2^2)topology) (ring_matrix_map
                (infinite_adele_transport (l:B ring,l)
                sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
              (ring_matrix_map FST del) (arch_haar_gl2 l) nua pha va /\
            (!p. p IN sx
                 ==> is_twisted_orbital_integral_on (general_linear_group
                     (completion_fibre (k:A ring,l:B ring) h
                     p):(((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool)^2^2)group) (general_linear_topology
                     (completion_fibre (k:A ring,l:B ring) h p)
                     (product_topology (prime_fibre (k:A ring,l:B ring) h p)
                     (\P. adic_completion_field_topology (ring_of_integers (l:B
                     ring)) P)):(((B->bool)->(num->B->bool) #
                     (num->B->bool)->bool)^2^2)topology)
                       (sigma_gl (k:A ring,l:B ring) h p sg)
                           (semilocal_component (k:A ring,l:B ring) h p
                           (ring_matrix_map SND del)) (semilocal_haar (k,l) h
                           p)
                       (nul p) (if p IN (s1:(A->bool)->bool) then
                           (phs:(A->bool)->((B->bool)->(num->B->bool) #
                           (num->B->bool)->bool)^2^2->complex) p else (\y. if y
                           IN semilocal_integral_set (k:A ring,l:B ring) h p
                           then Cx(&1) else Cx(&0))) (vl p)) /\
            v = Cx cl * va * cproduct sx vl)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"gal";"prd";"sg";"gen";"sf";"fin";"sub";"pr";
           "del";"gp";"h1";"ab";"hn";"aba";"hna";"locm";"cp";"orb"]
          (CONJUNCTS th))) THEN
  facts_tac THEN local_tac THEN more_tac THEN inst_tac THEN concl_tac);;

(* ------------------------------------------------------------------------- *)
(* Part XII. ORB_ADELIC_MATCHING. First the steps at one place: orbital      *)
(* integrals of a factor that vanishes on the orbit are 0; and matching at   *)
(* a place equates the two local orbital integrals of a norm pair.           *)
(* ------------------------------------------------------------------------- *)

let ORBA_ZERO_TWISTED_INTEGRAL = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (mg:A measure_space)
    (nu:A measure_space) (psi:A->complex).
     (!y. y IN group_carrier G ==> psi (group_mul G (group_inv G y) (group_mul
         G d (s y))) = vec 0)
     ==> is_twisted_orbital_integral_on G top s d mg nu psi (Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[is_twisted_orbital_integral_on] THEN
  EXISTS_TAC `(\x. &0):A->real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TWISTED_SECTION_FN_ON_VANISHING_ORBIT THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[VECTOR_MUL_LZERO; MEASURE_INTEGRAL_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0]]);;

let ORBA_ZERO_INTEGRAL = prove
 (`!(G:A group) (top:A topology) (d:A) (mg:A measure_space)
    (nu:A measure_space) (psi:A->complex).
     (!y. y IN group_carrier G ==> psi (group_mul G (group_inv G y) (group_mul
         G d y)) = vec 0)
     ==> is_orbital_integral_on G top d mg nu psi (Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ORBA_ORBITAL_AS_TWISTED] THEN
  MATCH_MP_TAC ORBA_ZERO_TWISTED_INTEGRAL THEN ASM_REWRITE_TAC[]);;

let ORBA_PLACE_MATCHING =
  let rsn_tac =
    SUBGOAL_THEN
     `sigma_norm_pow (general_linear_group rl) (ring_matrix_map (s:B->B)) n
        (d:B^2^2) =
      group_mul (general_linear_group rl) y
        (group_mul (general_linear_group rl) (ring_matrix_map (j:A->B) c)
           (group_inv (general_linear_group rl) y))`
    SUBST1_TAC THENL
     [USE_THEN "nc" SUBST1_TAC THEN GROUP_TAC; ALL_TAC] THEN
    REWRITE_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP);
                el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    MATCH_MP_TAC ORBA_REGULAR_SEMISIMPLE_CONJUGATE THEN
    USE_THEN "y" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "c" (ASSUME_TAC o MATCH_MP RING_MATRIX_GENERAL_LINEAR_GROUP) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `rk:A ring` THEN
      USE_THEN "hj" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
      EXISTS_TAC `rk:A ring` THEN
      USE_THEN "hj" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "rs" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC] in
  prove
 (`!(rk:A ring) (topk:A topology) (rl:B ring) (topl:B topology) (j:A->B)
    (s:B->B) n mul2 muk2 (psi:B^2^2->complex) (f:A^2^2->complex)
    (c:A^2^2) (d:B^2^2) (y:B^2^2) nu1 nu2.
     are_matching_on rk topk rl topl j s n mul2 muk2 psi f /\
     ring_homomorphism (rk,rl) j /\
     group_homomorphism (general_linear_group rl,general_linear_group rl)
       (ring_matrix_map s:B^2^2->B^2^2) /\
     c IN group_carrier(general_linear_group rk) /\
     gl2_regular_semisimple rk c /\
     d IN group_carrier(general_linear_group rl) /\
     y IN group_carrier(general_linear_group rl) /\
     ring_matrix_map j c =
     group_mul (general_linear_group rl)
       (group_inv (general_linear_group rl) y)
       (group_mul (general_linear_group rl)
          (sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) n d)
          y) /\
     haar_measure
       (subgroup_generated (general_linear_group rk)
          (group_centralizer (general_linear_group rk) {c}))
       (subtopology (general_linear_topology rk topk)
          (group_centralizer (general_linear_group rk) {c})) nu1 /\
     haar_measure
       (subgroup_generated (general_linear_group rl)
          {t | t IN group_carrier (general_linear_group rl) /\ group_mul
              (general_linear_group rl) (group_mul (general_linear_group rl) t
              d) (group_inv (general_linear_group rl) ((ring_matrix_map s) t))
              = d})
       (subtopology (general_linear_topology rl topl)
          {t | t IN group_carrier (general_linear_group rl) /\ group_mul
              (general_linear_group rl) (group_mul (general_linear_group rl) t
              d) (group_inv (general_linear_group rl) ((ring_matrix_map s) t))
              = d}) nu2 /\
     twisted_coupled (general_linear_group rl) (ring_matrix_map j) y nu1 nu2
     ==> !v v'.
           is_twisted_orbital_integral_on (general_linear_group rl)
             (general_linear_topology rl topl) (ring_matrix_map s) d mul2
             nu2 psi v' /\
           is_orbital_integral_on (general_linear_group rk)
             (general_linear_topology rk topk) c muk2 nu1 f v
           ==> v' = v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["m";"hj";"hs";"c";"rs";"d";"y";"nc";"h1";"h2";"cpl"]
          (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group rl) (ring_matrix_map (s:B->B)) n
      (d:B^2^2) IN group_carrier (general_linear_group rl)`
  (LABEL_TAC "N") THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hs" (ACCEPT_TAC o CONJUNCT1 o MATCH_MP ORBA_HOM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `gl2_regular_semisimple rl
      (sigma_norm_pow (general_linear_group rl) (ring_matrix_map (s:B->B)) n
         (d:B^2^2))`
  (LABEL_TAC "rsn") THENL [rsn_tac; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "m" (MP_TAC o SPECL
   [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
    `nu2:(B^2^2)measure_space`; `v:complex`; `v':complex`] o CONJUNCT1 o
    REWRITE_RULE[are_matching_on; LET_DEF; LET_END_DEF]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local factors match at every prime of sx (the given factors at the    *)
(* primes of s1, the indicators of the integral points at the others); the   *)
(* good primes of a rational norm pair.                                      *)
(* ------------------------------------------------------------------------- *)

let ORBA_LOCAL_MATCHING_ALL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) s1 phs fs sx.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ prime(extension_degree (k,l) h) /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     (!p q. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
            ~(p IN s1) /\ q IN prime_fibre (k,l) h p
            ==> ramification_index
                  (ring_of_integers k,ring_of_integers l) h q = 1) /\
     (!p. p IN s1 ==> are_matching_local (k,l) h p sg (phs p) (fs p)) /\
     (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)}))
     ==> !p. p IN sx
             ==> are_matching_local (k,l) h p sg (if p IN (s1:(A->bool)->bool)
                 then (phs:(A->bool)->((B->bool)->(num->B->bool) #
                 (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
                 semilocal_integral_set (k:A ring,l:B ring) h p then Cx(&1)
                 else Cx(&0))) (if p IN (s1:(A->bool)->bool) then
                 (fs:(A->bool)->((num->A->bool) #
                 (num->A->bool)->bool)^2^2->complex) p else (\y. if y IN
                 local_integral_set (k:A ring) p then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"gal";"prd";"sg";"gen";"unr";"ml";"pr"]
          (CONJUNCTS th))) THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(p:A->bool) IN s1` THEN ASM_REWRITE_TAC[] THENL
   [USE_THEN "ml" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC ORBA_UNIT_MATCHING THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  USE_THEN "unr" MATCH_MP_TAC THEN EXISTS_TAC `p:A->bool` THEN
  ASM_REWRITE_TAC[]);;

let ORBA_RATIONAL_GOOD_KL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2)
    (y:B^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ prime(extension_degree (k,l) h) /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l)
     ==> ?bs. FINITE bs /\ (!p. p IN bs ==> prime_ideal (ring_of_integers (k:A
         ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
              !p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
                  (k:A ring)})) /\ ~(p IN bs)
                  ==> local_at k p (ring_matrix_map (adele_map (k:A ring))
                      c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                      (num->A->bool)->bool))^2^2) IN local_integral_set k p /\
                      ring_matrix_scalar (fraction_ring(adic_completion_ring
                          (ring_of_integers (k:A ring)) p))
                        (ring_sub (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (ring_pow
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p))
                            (ring_matrix_trace
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (local_at k p
                            (ring_matrix_map (adele_map (k:A ring))
                            c:(((A->complex)->complex) #
                            ((A->bool)->(num->A->bool) #
                            (num->A->bool)->bool))^2^2))) 2) (ring_mul
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (ring_of_num
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) 4)
                            (ring_matrix_det
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (local_at k p
                            (ring_matrix_map (adele_map (k:A ring))
                            c:(((A->complex)->complex) #
                            ((A->bool)->(num->A->bool) #
                            (num->A->bool)->bool))^2^2))))) IN
                      local_integral_set k p /\
                      (semilocal_component (k:A ring,l:B ring) h p
                          (ring_matrix_map SND (ring_matrix_map (adele_map (l:B
                          ring)) d:(((B->complex)->complex) #
                          ((B->bool)->(num->B->bool) #
                          (num->B->bool)->bool))^2^2))) IN
                      semilocal_integral_set (k,l) h p /\
                      (semilocal_component (k:A ring,l:B ring) h p
                          (ring_matrix_map SND (ring_matrix_map (adele_map (l:B
                          ring)) y:(((B->complex)->complex) #
                          ((B->bool)->(num->B->bool) #
                          (num->B->bool)->bool))^2^2))) IN
                      semilocal_integral_set (k,l) h p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`] ORB_RATIONAL_GOOD_PRIMES) THEN
  ASM_REWRITE_TAC[ORBA_LAMBDA_FST_SND] THEN
  DISCH_THEN(fun th -> EXISTS_TAC (rand(concl th)) THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN GEN_TAC THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The good primes of the adelic norm pair N(w) c, w d with the conjugator   *)
(* y: outside a finite set of primes of k the lower element is integral      *)
(* with unit discriminant and the upper element and the conjugator are       *)
(* semilocally integral.                                                     *)
(* ------------------------------------------------------------------------- *)

let ORBA_SEMILOCAL_MUL_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) p (a:(((B->complex)->complex) #
     ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
    (b:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\ (prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
     a IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\ b IN group_carrier
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group) /\
     (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND a)) IN
         semilocal_integral_set (k,l) h p /\
     (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND b)) IN
         semilocal_integral_set (k,l) h p
     ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
         (ring_matrix_mul (adele_ring l) a b))) IN
         semilocal_integral_set (k,l) h p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    ORBA_SEMILOCAL_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`a:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2`; `b:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2`] o
      el 3 o CONJUNCTS o MATCH_MP ORBA_HOM o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `sg:B->B`]
    SIGMA_GL_SEMILOCAL_INTEGRAL_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[subgroup_of] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let ORBA_PAIR_GOOD_PRIMES =
  let sets_tac =
    ABBREV_TAC
     `b2 = {p | prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
         (k:A ring)}) /\
                ~(ring_matrix_scalar (fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) p))
                    (SND (idelic_norm (k:A ring,l:B ring) h w) p) IN
                  local_integral_set k p)}` THEN
    ABBREV_TAC
     `b3 = {p | (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
         (k:A ring)})) /\
                ~((semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
                    SND (ring_matrix_scalar (adele_ring (l:B ring))
                    w:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2))) IN
                  semilocal_integral_set (k,l) h p)}` THEN
    SUBGOAL_THEN
     `(!p. p IN b2 ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
         {ring_0 (k:A ring)})) /\ (!p. p IN b3 ==> prime_ideal
         (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
      (!p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
          ring)})) /\ ~(p IN b2)
           ==> ring_matrix_scalar (fraction_ring(adic_completion_ring
               (ring_of_integers (k:A ring)) p))
                 (SND (idelic_norm (k:A ring,l:B ring) h w) p) IN
               local_integral_set k p) /\
      (!p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
          ring)})) /\ ~(p IN b3)
           ==> (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
               SND (ring_matrix_scalar (adele_ring (l:B ring))
               w:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
               (num->B->bool)->bool))^2^2))) IN
               semilocal_integral_set (k,l) h p)`
    (CONJUNCTS_THEN2 (LABEL_TAC "b2p") (CONJUNCTS_THEN2 (LABEL_TAC "b3p")
      (CONJUNCTS_THEN2 (LABEL_TAC "b2c") (LABEL_TAC "b3c")))) THENL
     [MAP_EVERY EXPAND_TAC ["b2"; "b3"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THEN GEN_TAC THEN CONV_TAC TAUT;
      ALL_TAC] in
  let good_tac =
    X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    USE_THEN "b1" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC ORBA_GOOD_PRIME_SCALAR THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "b2c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ORBA_SEMILOCAL_MUL_INTEGRAL THEN
      EXISTS_TAC `sg:B->B` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "b3c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2)
    (y:B^2^2) w.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ prime(extension_degree (k,l) h) /\
     sg IN group_carrier(galois_group (k,l) h) /\
     subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h /\
     c IN gl2_elliptic_cell k /\
     d IN group_carrier(general_linear_group l) /\
     y IN group_carrier(general_linear_group l) /\
     ring_unit (adele_ring l) w /\
     ring_unit (adele_ring k) (idelic_norm (k,l) h w)
     ==> ?bs. FINITE bs /\ (!p. p IN bs ==> prime_ideal (ring_of_integers (k:A
         ring)) p /\ ~(p = {ring_0 (k:A ring)})) /\
              !p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
                  (k:A ring)})) /\ ~(p IN bs)
                  ==> local_at k p
                        (ring_matrix_mul (adele_ring (k:A ring))
                            (ring_matrix_scalar (adele_ring (k:A ring))
                            (idelic_norm (k,l) h w)) (ring_matrix_map
                            (adele_map (k:A ring)) c:(((A->complex)->complex) #
                            ((A->bool)->(num->A->bool) #
                            (num->A->bool)->bool))^2^2)) IN
                      local_integral_set k p /\
                      ring_matrix_scalar (fraction_ring(adic_completion_ring
                          (ring_of_integers (k:A ring)) p))
                        (ring_sub (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (ring_pow
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p))
                            (ring_matrix_trace
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (local_at k p
                            (ring_matrix_mul (adele_ring (k:A ring))
                            (ring_matrix_scalar (adele_ring (k:A ring))
                            (idelic_norm (k,l) h w)) (ring_matrix_map
                            (adele_map (k:A ring)) c:(((A->complex)->complex) #
                            ((A->bool)->(num->A->bool) #
                            (num->A->bool)->bool))^2^2)))) 2) (ring_mul
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (ring_of_num
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) 4)
                            (ring_matrix_det
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)) (local_at k p
                            (ring_matrix_mul (adele_ring (k:A ring))
                            (ring_matrix_scalar (adele_ring (k:A ring))
                            (idelic_norm (k,l) h w)) (ring_matrix_map
                            (adele_map (k:A ring)) c:(((A->complex)->complex) #
                            ((A->bool)->(num->A->bool) #
                            (num->A->bool)->bool))^2^2)))))) IN
                      local_integral_set k p /\
                      (semilocal_component (k:A ring,l:B ring) h p
                          (ring_matrix_map SND (ring_matrix_mul (adele_ring
                          (l:B ring)) (ring_matrix_scalar (adele_ring (l:B
                          ring)) w) (ring_matrix_map (adele_map (l:B ring))
                          d:(((B->complex)->complex) #
                          ((B->bool)->(num->B->bool) #
                          (num->B->bool)->bool))^2^2)))) IN
                      semilocal_integral_set (k,l) h p /\
                      (semilocal_component (k:A ring,l:B ring) h p
                          (ring_matrix_map SND (ring_matrix_map (adele_map (l:B
                          ring)) y:(((B->complex)->complex) #
                          ((B->bool)->(num->B->bool) #
                          (num->B->bool)->bool))^2^2))) IN
                      semilocal_integral_set (k,l) h p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"gal";"prd";"sg";"gen";"c";"d";"y";"w";"z"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `y:B^2^2`] ORBA_RATIONAL_GOOD_KL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:(A->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "b1p") (LABEL_TAC "b1")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `idelic_norm (k:A ring,l:B ring) h w`]
    ORBA_IDELE_UNIT_COFINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar (adele_ring (l:B ring)) w:(((B->complex)->complex) #
       ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) IN
    group_carrier (general_linear_group(adele_ring (l:B
        ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)group)`
  (LABEL_TAC "sw") THENL
   [MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_matrix_map (adele_map (l:B ring))
      d:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
      (num->B->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
      ((B->bool)->(num->B->bool) #
      (num->B->bool)->bool))^2^2)group)` (LABEL_TAC "rd") THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_ADELE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (adele_ring (k:A ring)) (ring_matrix_map (adele_map
      (k:A ring)) c:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
      (num->A->bool)->bool))^2^2)`
  (LABEL_TAC "rc") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `c:A^2^2`; `idelic_norm (k:A ring,l:B ring) h w`]
     ORBA_LOWER_ELEMENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_MATRIX_GENERAL_LINEAR_GROUP o
        CONJUNCT1)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `ring_matrix_scalar (adele_ring (l:B ring)) w:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2`]
   ORBA_SEMILOCAL_INTEGRAL_COFINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  sets_tac THEN
  EXISTS_TAC `b1 UNION (b2 UNION b3):(A->bool)->bool` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
     [USE_THEN "b1p" MATCH_MP_TAC; USE_THEN "b2p" MATCH_MP_TAC;
      USE_THEN "b3p" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    good_tac]);;

(* ------------------------------------------------------------------------- *)
(* The norm conjugacy relation of the adelic pair gives the relation at      *)
(* infinity and in the fibre over every prime of k.                          *)
(* ------------------------------------------------------------------------- *)

let ORBA_LOCAL_NCONJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (gam:(((A->complex)->complex) #
     ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)
    (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2) (y0:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     sg IN group_carrier(galois_group (k,l) h) /\
     gam IN group_carrier (general_linear_group(adele_ring (k:A
         ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2)group) /\ del IN group_carrier
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group) /\
     y0 IN group_carrier (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) /\
     (ring_matrix_map (adele_transport (k:A ring,l:B ring)
         h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) gam =
     group_mul (general_linear_group(adele_ring (l:B
         ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group) (group_inv
         (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)
         # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group) y0)
       (group_mul (general_linear_group(adele_ring (l:B
           ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)group) (sigma_norm_pow
           (general_linear_group(adele_ring (l:B
           ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)group) (ring_matrix_map (adele_transport
           (l:B ring,l) sg):(((B->complex)->complex) #
           ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
           (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2) (extension_degree (k:A ring,l:B ring) h)
           del) y0)
     ==> (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
         h):((A->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
         (ring_matrix_map FST gam) =
         group_mul (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) (group_inv
             (general_linear_group(infinite_adele_ring (l:B
             ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map FST
             y0))
           (group_mul (general_linear_group(infinite_adele_ring (l:B
               ring)):(((B->complex)->complex)^2^2)group)
              (sigma_norm_pow (general_linear_group(infinite_adele_ring (l:B
                  ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map
                  (infinite_adele_transport (l:B ring,l)
                  sg):((B->complex)->complex)^2^2 ->
                  ((B->complex)->complex)^2^2) (extension_degree (k:A ring,l:B
                  ring) h)
                 (ring_matrix_map FST del))
              (ring_matrix_map FST y0)) /\
         (!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
             ring)})
              ==> (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
                  p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                  ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
                  (local_at k p gam) =
                  group_mul (general_linear_group (completion_fibre (k:A
                      ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                      (num->B->bool)->bool)^2^2)group) (group_inv
                      (general_linear_group (completion_fibre (k:A ring,l:B
                      ring) h p):(((B->bool)->(num->B->bool) #
                      (num->B->bool)->bool)^2^2)group) (semilocal_component
                      (k:A ring,l:B ring) h p (ring_matrix_map SND y0)))
                    (group_mul (general_linear_group (completion_fibre (k:A
                        ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                        (num->B->bool)->bool)^2^2)group)
                       (sigma_norm_pow (general_linear_group (completion_fibre
                           (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool)
                           # (num->B->bool)->bool)^2^2)group) (sigma_gl (k:A
                           ring,l:B ring) h p sg) (extension_degree (k:A
                           ring,l:B ring) h)
                          (semilocal_component (k:A ring,l:B ring) h p
                              (ring_matrix_map SND del)))
                       (semilocal_component (k:A ring,l:B ring) h p
                           (ring_matrix_map SND y0))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
     (zip ["nk";"nl";"hom";"sg";"gam";"del";"y0";"nc"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBA_ADELIC_MAPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "asg" o CONJUNCT1 o MATCH_MP ORBA_HOM o
      el 2 o CONJUNCTS)] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)`;
         `(general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group)`; `ring_matrix_map
         FST:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2->((B->complex)->complex)^2^2`;
      `(ring_matrix_map (adele_transport (l:B ring,l)
          sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)`; `(ring_matrix_map
          (infinite_adele_transport (l:B ring,l)
          sg):((B->complex)->complex)^2^2 ->
          ((B->complex)->complex)^2^2)`; `(extension_degree (k:A ring,l:B ring)
          h)`; `del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`; `y0:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2`;
      `(ring_matrix_map (adele_transport (k:A ring,l:B ring)
          h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
          (gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)`;
      `(ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
          h):((A->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2)
          (ring_matrix_map FST (gam:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))`]
     ORBA_NCONJ_TRANSFER) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "nc" (fun th ->
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_GL2_ADELE_ARCH;
                      ORBA_ARCH_TRANSPORT] THEN
      ACCEPT_TAC th);
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBA_SEMILOCAL_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex) #
         ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2)group)`; `(general_linear_group
         (completion_fibre (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool)
         # (num->B->bool)->bool)^2^2)group)`; `\x:(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2.
         (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
         x))`;
      `(ring_matrix_map (adele_transport (l:B ring,l)
          sg):(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2 -> (((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)`; `(sigma_gl
          (k:A ring,l:B ring) h p sg)`; `(extension_degree (k:A ring,l:B ring)
          h)`; `del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`; `y0:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2`;
      `(ring_matrix_map (adele_transport (k:A ring,l:B ring)
          h):(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2 -> (((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)
          (gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)`;
      `(ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
          p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2) (local_at
          (k:A ring) p (gam:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))`]
     ORBA_NCONJ_TRANSFER) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "nc" (fun th ->
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `t:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2` THEN DISCH_TAC THEN
        MATCH_MP_TAC ORBA_SEMILOCAL_TWIST THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC ORBA_SEMILOCAL_BASECHANGE THEN ASM_REWRITE_TAC[];
        ACCEPT_TAC th])]);;

(* ------------------------------------------------------------------------- *)
(* ORB_ADELIC_MATCHING. r is the quotient of the constants of the two        *)
(* product formulas of the Haar measures. For a norm pair, sx is s1 with     *)
(* the bad primes of the pair; both orbital integrals are products over      *)
(* infinity and sx (lower and upper side) of local orbital integrals, which  *)
(* are equal by the matching at each place (the given one at infinity and    *)
(* in s1, that of the unit elements elsewhere); when a local factor          *)
(* vanishes on its orbit on one side, the factor of the other side at that   *)
(* place has orbital integral 0 by matching, and both sides are 0.           *)
(* ------------------------------------------------------------------------- *)

let ORB_ADELIC_MATCHING =
  let setup_tac =
    REWRITE_TAC[cbd_cyclic_extension] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       (zip ["nfk";"nfl";"hom";"gal";"prime";"sg";"gen";"real"]
            (CONJUNCTS th))) THEN
    MP_TAC(ISPEC `k:A ring` ORBA_HAAR_PRODUCT_K) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ck:real`
     (CONJUNCTS_THEN2 (LABEL_TAC "ck") (LABEL_TAC "pk"))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ORBA_HAAR_PRODUCT_L) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `cl:real`
     (CONJUNCTS_THEN2 (LABEL_TAC "cl") (LABEL_TAC "pl"))) THEN
    EXISTS_TAC `cl / ck:real` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       (zip ["fs1";"ps1";"unr";"mat";"ell";"d";"y";"nc";"w";"h1";"h2";"cpl";
             "o2";"o1"] (CONJUNCTS th))) THEN
    USE_THEN "mat" (MP_TAC o REWRITE_RULE[are_matching_at]) THEN
    DISCH_THEN(X_CHOOSE_THEN `pha:((B->complex)->complex)^2^2->complex`
     (X_CHOOSE_THEN `phf:((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2->complex`
       (X_CHOOSE_THEN `phs:(A->bool)->((B->bool)->(num->B->bool) #
           (num->B->bool)->bool)^2^2->complex`
         (X_CHOOSE_THEN `fa:((A->complex)->complex)^2^2->complex`
           (X_CHOOSE_THEN `ffin:((A->bool)->(num->A->bool) #
               (num->A->bool)->bool)^2^2->complex`
             (X_CHOOSE_THEN `fs:(A->bool)->((num->A->bool) #
                 (num->A->bool)->bool)^2^2->complex`
               (CONJUNCTS_THEN2 (LABEL_TAC "sf")
                 (CONJUNCTS_THEN2 (LABEL_TAC "uf")
                   (CONJUNCTS_THEN2 (LABEL_TAC "ma")
                     (LABEL_TAC "mloc")))))))))) in
  let elements_tac =
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
      `y:B^2^2`; `w:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))`] ORBA_ADELIC_SETUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2 =
      (ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar (adele_ring
          (k:A ring)) (idelic_norm (k:A ring,l:B ring) h w)) (ring_matrix_map
          (adele_map (k:A ring)) c:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))` THEN
    ABBREV_TAC `del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2 = (ring_matrix_mul (adele_ring (l:B ring))
        (ring_matrix_scalar (adele_ring (l:B ring)) w) (ring_matrix_map
        (adele_map (l:B ring)) d:(((B->complex)->complex) #
        ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))` THEN
    ABBREV_TAC `y0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2 = (ring_matrix_map (adele_map (l:B ring))
        y:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
        (num->B->bool)->bool))^2^2)` THEN
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       (zip ["zu";"gam";"rs";"del";"y0";"anc";"hath";"cath";"hasg";"casg";
             "tsub";"tcl";"tim";"cab";"tab"] (CONJUNCTS th))) in
  let sets_tac =
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
      `y:B^2^2`; `w:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))`] ORBA_PAIR_GOOD_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `bs:(A->bool)->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "fbs")
        (CONJUNCTS_THEN2 (LABEL_TAC "pbs") (LABEL_TAC "gbs")))) THEN
    ABBREV_TAC `sx:(A->bool)->bool = s1 UNION bs` THEN
    SUBGOAL_THEN
     `FINITE (sx:(A->bool)->bool) /\ s1 SUBSET sx /\
      (!p. p IN sx ==> prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
          {ring_0 (k:A ring)})) /\
      (!p. ~(p IN sx) ==> ~(p IN s1) /\ ~(p IN bs))`
    (fun th ->
      MAP_EVERY (fun (n,th) -> LABEL_TAC n th)
       (zip ["fsx";"ssx";"psx";"nsx"] (CONJUNCTS th))) THENL
     [EXPAND_TAC "sx" THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[FINITE_UNION];
        REWRITE_TAC[SUBSET; IN_UNION] THEN SIMP_TAC[];
        REWRITE_TAC[IN_UNION] THEN GEN_TAC THEN STRIP_TAC THENL
         [USE_THEN "ps1" MATCH_MP_TAC; USE_THEN "pbs" MATCH_MP_TAC] THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN SIMP_TAC[]];
      ALL_TAC] in
  let good_tac =
    SUBGOAL_THEN
     `!p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ ~(p IN sx)
          ==> local_at k p (gam:(((A->complex)->complex) #
              ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
              local_integral_set k p /\
              ring_matrix_scalar (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_sub
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_pow (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_matrix_trace
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (local_at k p gam)) 2) (ring_mul
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_of_num (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) 4) (ring_matrix_det
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (local_at k p gam)))) IN
              local_integral_set k p /\
              (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
                  (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2))) IN
              semilocal_integral_set (k,l) h p /\
              (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
                  (y0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2))) IN semilocal_integral_set (k,l)
                  h p`
    (LABEL_TAC "gpx") THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      USE_THEN "gbs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "nsx" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)}) /\ ~(p IN sx)
          ==> local_at k p (gam:(((A->complex)->complex) #
              ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
              local_integral_set k p /\
              ring_matrix_scalar (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_sub
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_pow (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_matrix_trace
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (local_at k p gam)) 2) (ring_mul
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_of_num (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) 4) (ring_matrix_det
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (local_at k p gam)))) IN
              local_integral_set k p`
    (LABEL_TAC "gpl") THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      USE_THEN "gpx" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] in
  let lower_tac =
    MP_TAC(ISPECL
     [`k:A ring`; `gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
         (num->A->bool)->bool))^2^2`; `sx:(A->bool)->bool`;
      `nu1:((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)measure_space`]
          ORBA_CENTRALIZER_PRODUCT_K) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ta:(((A->complex)->complex)^2^2)measure_space`
     (X_CHOOSE_THEN `ts:(A->bool)->(((num->A->bool) #
         (num->A->bool)->bool)^2^2)measure_space`
       (CONJUNCTS_THEN2 (LABEL_TAC "hta")
         (CONJUNCTS_THEN2 (LABEL_TAC "hts") (LABEL_TAC "cp"))))) THEN
    USE_THEN "pk" (LABEL_TAC "hp0" o SPEC `sx:(A->bool)->bool`) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ck:real`; `s1:(A->bool)->bool`; `f:(((A->complex)->complex)
         # ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
          `ffin:((A->bool)->(num->A->bool) #
          (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool) #
          (num->A->bool)->bool)^2^2->complex`; `sx:(A->bool)->bool`;
      `gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2`; `nu1:((((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)measure_space`;
      `ta:(((A->complex)->complex)^2^2)measure_space`;
      `ts:(A->bool)->(((num->A->bool) #
          (num->A->bool)->bool)^2^2)measure_space`; `v1:complex`]
     ORBA_LOWER_SIDE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "hp0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(LABEL_TAC "low")] in
  let elem_tac =
    MP_TAC(ISPECL [`k:A ring`; `gam:(((A->complex)->complex) #
        ((A->bool)->(num->A->bool) #
        (num->A->bool)->bool))^2^2`] ORBA_LOCAL_ELEMENTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga")
     (CONJUNCTS_THEN2 (LABEL_TAC "rsa") (LABEL_TAC "gloc"))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B
         ring`; `h:A->B`; `sg:B->B`; `gam:(((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2`;
      `del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`; `y0:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`] ORBA_LOCAL_NCONJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nca") (LABEL_TAC "ncp")) THEN
    MP_TAC(ISPEC `l:B ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
    DISCH_THEN(LABEL_TAC "fstl" o CONJUNCT1 o MATCH_MP ORBA_HOM) THEN
    SUBGOAL_THEN
     `ring_matrix_map FST (del:(((B->complex)->complex) #
         ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) IN
         group_carrier (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) /\
      ring_matrix_map FST (y0:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2) IN
          group_carrier (general_linear_group(infinite_adele_ring (l:B
          ring)):(((B->complex)->complex)^2^2)group)`
    (CONJUNCTS_THEN2 (LABEL_TAC "da") (LABEL_TAC "ya")) THENL
     [CONJ_TAC THEN USE_THEN "fstl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] in
  let arch_tac =
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `ring_matrix_map FST (gam:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2):((A->complex)->complex)^2^2`;
      `ring_matrix_map FST (del:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2):((B->complex)->complex)^2^2`;
      `ring_matrix_map FST (y0:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2):((B->complex)->complex)^2^2`;
      `ta:(((A->complex)->complex)^2^2)measure_space`] ORBA_UPPER_ARCH_DATA)
          THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `nua:(((B->complex)->complex)^2^2)measure_space =
      pushforward_measure
       (group_conjugation (general_linear_group(infinite_adele_ring (l:B
           ring)):(((B->complex)->complex)^2^2)group) (ring_matrix_map FST
           (y0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)) o
        (ring_matrix_map (infinite_adele_transport (k:A ring,l:B ring)
            h):((A->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2))
       {t | t IN group_carrier (general_linear_group(infinite_adele_ring (l:B
           ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
           (general_linear_group(infinite_adele_ring (l:B
           ring)):(((B->complex)->complex)^2^2)group) (group_mul
           (general_linear_group(infinite_adele_ring (l:B
           ring)):(((B->complex)->complex)^2^2)group) t (ring_matrix_map FST
           (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2))) (group_inv
           (general_linear_group(infinite_adele_ring (l:B
           ring)):(((B->complex)->complex)^2^2)group) ((ring_matrix_map
           (infinite_adele_transport (l:B ring,l)
           sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2) t))
           = (ring_matrix_map FST (del:(((B->complex)->complex) #
           ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))}
       (ta:(((A->complex)->complex)^2^2)measure_space)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ina")
     (CONJUNCTS_THEN2 (LABEL_TAC "hnua")
       (CONJUNCTS_THEN2 (LABEL_TAC "cpla") (LABEL_TAC "aba")))) in
  let fibre_tac =
    ABBREV_TAC
     `(nul:(A->bool)->(((B->bool)->(num->B->bool) #
         (num->B->bool)->bool)^2^2)measure_space) p =
      pushforward_measure
       (group_conjugation (general_linear_group (completion_fibre (k:A ring,l:B
           ring) h p):(((B->bool)->(num->B->bool) #
           (num->B->bool)->bool)^2^2)group) (semilocal_component (k:A ring,l:B
           ring) h p (ring_matrix_map SND (y0:(((B->complex)->complex) #
           ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))) o
           (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
           p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
           ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2))
       {t | t IN group_carrier (general_linear_group (completion_fibre (k:A
           ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
           (num->B->bool)->bool)^2^2)group) /\ group_mul (general_linear_group
           (completion_fibre (k:A ring,l:B ring) h
           p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
           (group_mul (general_linear_group (completion_fibre (k:A ring,l:B
           ring) h p):(((B->bool)->(num->B->bool) #
           (num->B->bool)->bool)^2^2)group) t (semilocal_component (k:A
           ring,l:B ring) h p (ring_matrix_map SND
           (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)))) (group_inv (general_linear_group
           (completion_fibre (k:A ring,l:B ring) h
           p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
           ((sigma_gl (k:A ring,l:B ring) h p sg) t)) = (semilocal_component
           (k:A ring,l:B ring) h p (ring_matrix_map SND
           (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
           (num->B->bool)->bool))^2^2)))}
       ((ts:(A->bool)->(((num->A->bool) #
           (num->A->bool)->bool)^2^2)measure_space) p)` THEN
    SUBGOAL_THEN
     `!p. p IN sx
          ==> (!t. t IN group_centralizer (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              p)):(((num->A->bool) # (num->A->bool)->bool)^2^2)group)
                         {local_at k p (gam:(((A->complex)->complex) #
                             ((A->bool)->(num->A->bool) #
                             (num->A->bool)->bool))^2^2)}
                   ==> group_conjugation (general_linear_group
                       (completion_fibre (k:A ring,l:B ring) h
                       p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) (semilocal_component
                       (k:A ring,l:B ring) h p (ring_matrix_map SND
                       (y0:(((B->complex)->complex) #
                       ((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool))^2^2)))
                         ((ring_matrix_map (completion_fibre_hom (k:A ring,l:B
                             ring) h p):((num->A->bool) #
                             (num->A->bool)->bool)^2^2 ->
                             ((B->bool)->(num->B->bool) #
                             (num->B->bool)->bool)^2^2) t) IN
                       {t | t IN group_carrier (general_linear_group
                           (completion_fibre (k:A ring,l:B ring) h
                           p):(((B->bool)->(num->B->bool) #
                           (num->B->bool)->bool)^2^2)group) /\ group_mul
                           (general_linear_group (completion_fibre (k:A
                           ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                           (num->B->bool)->bool)^2^2)group) (group_mul
                           (general_linear_group (completion_fibre (k:A
                           ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                           (num->B->bool)->bool)^2^2)group) t
                           (semilocal_component (k:A ring,l:B ring) h p
                           (ring_matrix_map SND (del:(((B->complex)->complex) #
                           ((B->bool)->(num->B->bool) #
                           (num->B->bool)->bool))^2^2)))) (group_inv
                           (general_linear_group (completion_fibre (k:A
                           ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                           (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A
                           ring,l:B ring) h p sg) t)) = (semilocal_component
                           (k:A ring,l:B ring) h p (ring_matrix_map SND
                           (del:(((B->complex)->complex) #
                           ((B->bool)->(num->B->bool) #
                           (num->B->bool)->bool))^2^2)))}) /\
              haar_measure
                (subgroup_generated (general_linear_group (completion_fibre
                    (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group)
                   {t | t IN group_carrier (general_linear_group
                       (completion_fibre (k:A ring,l:B ring) h
                       p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) /\ group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) (group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) t (semilocal_component
                       (k:A ring,l:B ring) h p (ring_matrix_map SND del)))
                       (group_inv (general_linear_group (completion_fibre (k:A
                       ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A
                       ring,l:B ring) h p sg) t)) = (semilocal_component (k:A
                       ring,l:B ring) h p (ring_matrix_map SND del))})
                (subtopology (general_linear_topology (completion_fibre (k:A
                    ring,l:B ring) h p) (product_topology (prime_fibre (k:A
                    ring,l:B ring) h p) (\P. adic_completion_field_topology
                    (ring_of_integers (l:B ring))
                    P)):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)topology)
                   {t | t IN group_carrier (general_linear_group
                       (completion_fibre (k:A ring,l:B ring) h
                       p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) /\ group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) (group_mul
                       (general_linear_group (completion_fibre (k:A ring,l:B
                       ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) t (semilocal_component
                       (k:A ring,l:B ring) h p (ring_matrix_map SND del)))
                       (group_inv (general_linear_group (completion_fibre (k:A
                       ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A
                       ring,l:B ring) h p sg) t)) = (semilocal_component (k:A
                       ring,l:B ring) h p (ring_matrix_map SND del))})
                ((nul:(A->bool)->(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)measure_space) p) /\
              twisted_coupled (general_linear_group (completion_fibre (k:A
                  ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (ring_matrix_map
                  (completion_fibre_hom (k:A ring,l:B ring) h
                  p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                  ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
                  (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map
                  SND y0))
                ((ts:(A->bool)->(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)measure_space) p) (nul p) /\
              (!u v. u IN {t | t IN group_carrier (general_linear_group
                  (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) /\ group_mul
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (group_mul
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) t (semilocal_component (k:A
                  ring,l:B ring) h p (ring_matrix_map SND del))) (group_inv
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A ring,l:B
                  ring) h p sg) t)) = (semilocal_component (k:A ring,l:B ring)
                  h p (ring_matrix_map SND del))} /\
                     v IN {t | t IN group_carrier (general_linear_group
                         (completion_fibre (k:A ring,l:B ring) h
                         p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) /\ group_mul
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) (group_mul
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) t
                         (semilocal_component (k:A ring,l:B ring) h p
                         (ring_matrix_map SND del))) (group_inv
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A
                         ring,l:B ring) h p sg) t)) = (semilocal_component (k:A
                         ring,l:B ring) h p (ring_matrix_map SND del))}
                     ==> group_mul (general_linear_group (completion_fibre (k:A
                         ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) u v = group_mul
                         (general_linear_group (completion_fibre (k:A ring,l:B
                         ring) h p):(((B->bool)->(num->B->bool) #
                         (num->B->bool)->bool)^2^2)group) v u)`
    (LABEL_TAC "locd") THENL
     [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      USE_THEN "psx" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "gloc" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        ORBA_SEMILOCAL_HOMOMORPHISM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(LABEL_TAC "scp" o REWRITE_RULE[] o CONJUNCT1 o
          MATCH_MP ORBA_HOM o CONJUNCT1)] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
        `local_at (k:A ring) p (gam:(((A->complex)->complex) #
            ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)`;
        `(semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
            (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
            (num->B->bool)->bool))^2^2)))`; `(semilocal_component (k:A ring,l:B
            ring) h p (ring_matrix_map SND (y0:(((B->complex)->complex) #
            ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)))`;
        `(ts:(A->bool)->(((num->A->bool) #
            (num->A->bool)->bool)^2^2)measure_space) p`]
       ORBA_UPPER_FIBRE_DATA) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[];
      ALL_TAC] in
  let carrier_tac =
    SUBGOAL_THEN
     `measure_carrier (nu1:((((A->complex)->complex) #
         ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)measure_space)
         =
      group_centralizer (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)group) {gam} /\
      measure_carrier (ta:(((A->complex)->complex)^2^2)measure_space) =
      group_centralizer (general_linear_group(infinite_adele_ring (k:A
          ring)):(((A->complex)->complex)^2^2)group) {ring_matrix_map FST
          (gam:(((A->complex)->complex) # ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)} /\
      (!p. p IN sx
           ==> measure_carrier
                 ((ts:(A->bool)->(((num->A->bool) #
                     (num->A->bool)->bool)^2^2)measure_space) p) =
               group_centralizer (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                   ring)) p)):(((num->A->bool) #
                   (num->A->bool)->bool)^2^2)group) {local_at k p gam})`
    (CONJUNCTS_THEN2 (LABEL_TAC "mc1")
      (CONJUNCTS_THEN2 (LABEL_TAC "mca") (LABEL_TAC "mcp"))) THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC ORBA_HAAR_CARRIER THEN
        MAP_EVERY EXISTS_TAC [`(general_linear_group(adele_ring (k:A
            ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
            (num->A->bool)->bool))^2^2)group)`; `(general_linear_topology
            (adele_ring (k:A ring)) (adele_topology (k:A
            ring)):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
            (num->A->bool)->bool))^2^2)topology)`] THEN
        ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER];
        MATCH_MP_TAC ORBA_HAAR_CARRIER THEN
        MAP_EVERY EXISTS_TAC [`(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group)`;
            `(general_linear_topology (infinite_adele_ring (k:A ring))
            (infinite_adele_topology (k:A
            ring)):(((A->complex)->complex)^2^2)topology)`] THEN
        ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER];
        X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC ORBA_HAAR_CARRIER THEN
        MAP_EVERY EXISTS_TAC [`(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            p)):(((num->A->bool) #
            (num->A->bool)->bool)^2^2)group)`; `(general_linear_topology
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            p)) (adic_completion_field_topology (ring_of_integers (k:A ring))
            p):(((num->A->bool) # (num->A->bool)->bool)^2^2)topology)`] THEN
        REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN
        USE_THEN "hts" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] in
  let prod_tac =
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `sx:(A->bool)->bool`;
      `y0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`; `nu1:((((A->complex)->complex) #
          ((A->bool)->(num->A->bool) #
          (num->A->bool)->bool))^2^2)measure_space`;
      `nu2:((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)measure_space`;
          `ta:(((A->complex)->complex)^2^2)measure_space`;
      `ts:(A->bool)->(((num->A->bool) #
          (num->A->bool)->bool)^2^2)measure_space`;
      `{t | t IN group_carrier (general_linear_group(infinite_adele_ring (l:B
          ring)):(((B->complex)->complex)^2^2)group) /\ group_mul
          (general_linear_group(infinite_adele_ring (l:B
          ring)):(((B->complex)->complex)^2^2)group) (group_mul
          (general_linear_group(infinite_adele_ring (l:B
          ring)):(((B->complex)->complex)^2^2)group) t (ring_matrix_map FST
          (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2))) (group_inv
          (general_linear_group(infinite_adele_ring (l:B
          ring)):(((B->complex)->complex)^2^2)group) ((ring_matrix_map
          (infinite_adele_transport (l:B ring,l)
          sg):((B->complex)->complex)^2^2 -> ((B->complex)->complex)^2^2) t)) =
          (ring_matrix_map FST (del:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))}`;
      `\p:A->bool. {t | t IN group_carrier (general_linear_group
          (completion_fibre (k:A ring,l:B ring) h
          p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group) /\
          group_mul (general_linear_group (completion_fibre (k:A ring,l:B ring)
          h p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)
          (group_mul (general_linear_group (completion_fibre (k:A ring,l:B
          ring) h p):(((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2)group) t (semilocal_component (k:A ring,l:B
          ring) h p (ring_matrix_map SND (del:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))))
          (group_inv (general_linear_group (completion_fibre (k:A ring,l:B
          ring) h p):(((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2)group) ((sigma_gl (k:A ring,l:B ring) h p
          sg) t)) = (semilocal_component (k:A ring,l:B ring) h p
          (ring_matrix_map SND (del:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)))}`]
     ORBA_UPPER_CENTRALIZER_PRODUCT) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
        USE_THEN "gpx" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        MP_TAC(ISPECL
         [`(general_linear_group(adele_ring (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)group)`; `(general_linear_topology
             (adele_ring (l:B ring)) (adele_topology (l:B
             ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
             (num->B->bool)->bool))^2^2)topology)`;
          `{t | t IN group_carrier (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) /\ group_mul
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) (group_mul
              (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) t (del:(((B->complex)->complex)
              # ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))
              (group_inv (general_linear_group(adele_ring (l:B
              ring)):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) ((ring_matrix_map
              (adele_transport (l:B ring,l) sg):(((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2 ->
              (((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2) t)) = (del:(((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)}`;
          `nu2:((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)measure_space`] ORBA_HAAR_CARRIER)
              THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        SIMP_TAC[SUBSET; IN_ELIM_THM];
        MAP_EVERY X_GEN_TAC [`p:A->bool`; `t:((num->A->bool) #
            (num->A->bool)->bool)^2^2`] THEN STRIP_TAC THEN
        USE_THEN "locd" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        USE_THEN "mcp" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cp2")] in
  let gpu_tac =
    SUBGOAL_THEN
     `!p. (prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
         ring)})) /\ ~(p IN sx)
          ==> (!q. q IN prime_fibre (k:A ring,l:B ring) h p
                   ==> ramification_index
                         (ring_of_integers k,ring_of_integers l) h q = 1) /\
              local_at k p (gam:(((A->complex)->complex) #
                  ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2) IN
                  local_integral_set k p /\
              ring_matrix_scalar (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_sub
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_pow (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) (ring_matrix_trace
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (local_at k p gam)) 2) (ring_mul
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (ring_of_num (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)) 4) (ring_matrix_det
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) p)) (local_at k p gam)))) IN
              local_integral_set k p /\
              (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
                  (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2))) IN
              semilocal_integral_set (k,l) h p /\
              (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
                  (y0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2))) IN
              semilocal_integral_set (k,l) h p /\
              (ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h
                  p):((num->A->bool) # (num->A->bool)->bool)^2^2 ->
                  ((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)
                  (local_at k p gam) =
              group_mul (general_linear_group (completion_fibre (k:A ring,l:B
                  ring) h p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (group_inv
                  (general_linear_group (completion_fibre (k:A ring,l:B ring) h
                  p):(((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool)^2^2)group) (semilocal_component (k:A
                  ring,l:B ring) h p (ring_matrix_map SND y0)))
                (group_mul (general_linear_group (completion_fibre (k:A
                    ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group)
                   (sigma_norm_pow (general_linear_group (completion_fibre (k:A
                       ring,l:B ring) h p):(((B->bool)->(num->B->bool) #
                       (num->B->bool)->bool)^2^2)group) (sigma_gl (k:A ring,l:B
                       ring) h p sg) (extension_degree (k:A ring,l:B ring) h)
                       (semilocal_component (k:A ring,l:B ring) h p
                       (ring_matrix_map SND del)))
                   (semilocal_component (k:A ring,l:B ring) h p
                       (ring_matrix_map SND y0)))`
    (LABEL_TAC "gpu") THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      USE_THEN "gpx" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
        USE_THEN "unr" MATCH_MP_TAC THEN EXISTS_TAC `p:A->bool` THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "nsx" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        USE_THEN "ncp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] in
  let upper_tac =
    USE_THEN "pl" (LABEL_TAC "hpl" o SPEC `sx:(A->bool)->bool`) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `cl:real`;
      `s1:(A->bool)->bool`; `ph:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2->complex`;
      `pha:((B->complex)->complex)^2^2->complex`;
          `phf:((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2->complex`;
      `phs:(A->bool)->((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2->complex`; `sx:(A->bool)->bool`;
      `del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2`;
      `\p:A->bool. local_at (k:A ring) p (gam:(((A->complex)->complex) #
          ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)`;
      `\p:A->bool. (semilocal_component (k:A ring,l:B ring) h p
          (ring_matrix_map SND (y0:(((B->complex)->complex) #
          ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)))`;
      `nu2:((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2)measure_space`;
          `nua:(((B->complex)->complex)^2^2)measure_space`;
      `nul:(A->bool)->(((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2)measure_space`; `v2:complex`]
     ORBA_UPPER_SIDE) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN USE_THEN "hpl" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
        USE_THEN "locd" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      DISCH_THEN(LABEL_TAC "upp")] in
  let mta_tac =
    SUBGOAL_THEN
     `!v v'. is_twisted_orbital_integral_on
         (general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group) (general_linear_topology
         (infinite_adele_ring (l:B ring)) (infinite_adele_topology (l:B
         ring)):(((B->complex)->complex)^2^2)topology) (ring_matrix_map
         (infinite_adele_transport (l:B ring,l) sg):((B->complex)->complex)^2^2
         -> ((B->complex)->complex)^2^2)
               (ring_matrix_map FST (del:(((B->complex)->complex) #
                   ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2))
                   (arch_haar_gl2 l)
               (nua:(((B->complex)->complex)^2^2)measure_space)
               (pha:((B->complex)->complex)^2^2->complex) v' /\
             is_orbital_integral_on (general_linear_group(infinite_adele_ring
                 (k:A ring)):(((A->complex)->complex)^2^2)group)
                 (general_linear_topology (infinite_adele_ring (k:A ring))
                 (infinite_adele_topology (k:A
                 ring)):(((A->complex)->complex)^2^2)topology)
               (ring_matrix_map FST (gam:(((A->complex)->complex) #
                   ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))
                   (arch_haar_gl2 k)
               (ta:(((A->complex)->complex)^2^2)measure_space)
               (fa:((A->complex)->complex)^2^2->complex) v
             ==> v' = v`
    (LABEL_TAC "mta") THENL
     [MP_TAC(ISPECL
       [`infinite_adele_ring (k:A ring)`; `infinite_adele_topology (k:A ring)`;
        `infinite_adele_ring (l:B ring)`; `infinite_adele_topology (l:B ring)`;
        `infinite_adele_transport (k:A ring,l:B ring) h`;
        `infinite_adele_transport (l:B ring,l) sg`; `(extension_degree (k:A
            ring,l:B ring) h)`;
        `arch_haar_gl2 (l:B ring)`; `arch_haar_gl2 (k:A ring)`;
        `pha:((B->complex)->complex)^2^2->complex`;
            `fa:((A->complex)->complex)^2^2->complex`;
        `ring_matrix_map FST (gam:(((A->complex)->complex) #
            ((A->bool)->(num->A->bool) #
            (num->A->bool)->bool))^2^2):((A->complex)->complex)^2^2`;
        `ring_matrix_map FST (del:(((B->complex)->complex) #
            ((B->bool)->(num->B->bool) #
            (num->B->bool)->bool))^2^2):((B->complex)->complex)^2^2`;
        `ring_matrix_map FST (y0:(((B->complex)->complex) #
            ((B->bool)->(num->B->bool) #
            (num->B->bool)->bool))^2^2):((B->complex)->complex)^2^2`;
        `ta:(((A->complex)->complex)^2^2)measure_space`;
            `nua:(((B->complex)->complex)^2^2)measure_space`]
       ORBA_PLACE_MATCHING) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "ma" MP_TAC THEN
        REWRITE_TAC[are_matching_arch; INFINITE_ADELE_TRANSPORT_LAMBDA];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          ORBA_ARCH_TWIST_HOMOMORPHISM) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
          ORBA_ARCH_TWIST_HOMOMORPHISM) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
          MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
          SIMP_TAC[]]];
      ALL_TAC] in
  let pfacts_tac =
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "psx" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "gloc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "locd" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "ncp" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "hts" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `s1:(A->bool)->bool`;
      `phs:(A->bool)->((B->bool)->(num->B->bool) #
          (num->B->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool) #
          (num->A->bool)->bool)^2^2->complex`; `sx:(A->bool)->bool`]
     ORBA_LOCAL_MATCHING_ALL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `p:A->bool`)] THEN
    ASM_REWRITE_TAC[are_matching_local] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBA_SEMILOCAL_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(LABEL_TAC "scp" o REWRITE_RULE[] o CONJUNCT1 o
        MATCH_MP ORBA_HOM o CONJUNCT1)] THEN
    SUBGOAL_THEN
     `(semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
         (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
         (num->B->bool)->bool))^2^2))) IN group_carrier (general_linear_group
         (completion_fibre (k:A ring,l:B ring) h p):(((B->bool)->(num->B->bool)
         # (num->B->bool)->bool)^2^2)group) /\
      (semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
          (y0:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
          (num->B->bool)->bool))^2^2))) IN group_carrier (general_linear_group
          (completion_fibre (k:A ring,l:B ring) h
          p):(((B->bool)->(num->B->bool) # (num->B->bool)->bool)^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "scp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
      ORBA_SIGMA_GL_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      ORBA_FIBRE_BASECHANGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        CONJUNCT1)] in
  let mtp_tac =
    SUBGOAL_THEN
     `!p. p IN sx
          ==> !v v'.
                is_twisted_orbital_integral_on (general_linear_group
                    (completion_fibre (k:A ring,l:B ring) h
                    p):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)group) (general_linear_topology
                    (completion_fibre (k:A ring,l:B ring) h p)
                    (product_topology (prime_fibre (k:A ring,l:B ring) h p)
                    (\P. adic_completion_field_topology (ring_of_integers (l:B
                    ring)) P)):(((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool)^2^2)topology)
                  (sigma_gl (k:A ring,l:B ring) h p sg) (semilocal_component
                      (k:A ring,l:B ring) h p (ring_matrix_map SND
                      (del:(((B->complex)->complex) #
                      ((B->bool)->(num->B->bool) #
                      (num->B->bool)->bool))^2^2)))
                  (semilocal_haar (k,l) h p)
                  ((nul:(A->bool)->(((B->bool)->(num->B->bool) #
                      (num->B->bool)->bool)^2^2)measure_space) p)
                  (if p IN (s1:(A->bool)->bool) then
                      (phs:(A->bool)->((B->bool)->(num->B->bool) #
                      (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
                      semilocal_integral_set (k:A ring,l:B ring) h p then
                      Cx(&1) else Cx(&0))) v' /\
                is_orbital_integral_on (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)group) (general_linear_topology
                    (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                    ring)) p)) (adic_completion_field_topology
                    (ring_of_integers (k:A ring)) p):(((num->A->bool) #
                    (num->A->bool)->bool)^2^2)topology)
                  (local_at k p (gam:(((A->complex)->complex) #
                      ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2))
                      (local_haar k p)
                  ((ts:(A->bool)->(((num->A->bool) #
                      (num->A->bool)->bool)^2^2)measure_space) p)
                  (if p IN (s1:(A->bool)->bool) then
                      (fs:(A->bool)->((num->A->bool) #
                      (num->A->bool)->bool)^2^2->complex) p else (\y. if y IN
                      local_integral_set (k:A ring) p then Cx(&1) else Cx(&0)))
                      v
                ==> v' = v`
    (LABEL_TAC "mtp") THENL
     [pfacts_tac THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ORBG_SIGMA_GL]) THEN
      REWRITE_TAC[ORBG_SIGMA_GL] THEN
      MP_TAC(ISPECL
       [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           p))`;
        `adic_completion_field_topology (ring_of_integers (k:A ring)) p`;
        `(completion_fibre (k:A ring,l:B ring) h p)`; `(product_topology
            (prime_fibre (k:A ring,l:B ring) h p) (\P.
            adic_completion_field_topology (ring_of_integers (l:B ring)) P))`;
        `completion_fibre_hom (k:A ring,l:B ring) h p`;
        `sigma_tensor (k:A ring,l:B ring) h p sg`; `(extension_degree (k:A
            ring,l:B ring) h)`;
        `semilocal_haar (k:A ring,l:B ring) h p`;
        `local_haar (k:A ring) p`; `(if p IN (s1:(A->bool)->bool) then
            (phs:(A->bool)->((B->bool)->(num->B->bool) #
            (num->B->bool)->bool)^2^2->complex) p else (\y. if y IN
            semilocal_integral_set (k:A ring,l:B ring) h p then Cx(&1) else
            Cx(&0)))`; `(if p IN (s1:(A->bool)->bool) then
            (fs:(A->bool)->((num->A->bool) #
            (num->A->bool)->bool)^2^2->complex) p else (\y. if y IN
            local_integral_set (k:A ring) p then Cx(&1) else Cx(&0)))`;
        `local_at (k:A ring) p (gam:(((A->complex)->complex) #
            ((A->bool)->(num->A->bool) # (num->A->bool)->bool))^2^2)`;
        `(semilocal_component (k:A ring,l:B ring) h p (ring_matrix_map SND
            (del:(((B->complex)->complex) # ((B->bool)->(num->B->bool) #
            (num->B->bool)->bool))^2^2)))`; `(semilocal_component (k:A ring,l:B
            ring) h p (ring_matrix_map SND (y0:(((B->complex)->complex) #
            ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)))`;
        `(ts:(A->bool)->(((num->A->bool) #
            (num->A->bool)->bool)^2^2)measure_space) p`;
        `(nul:(A->bool)->(((B->bool)->(num->B->bool) #
            (num->B->bool)->bool)^2^2)measure_space) p`]
       ORBA_PLACE_MATCHING) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] in
  let quot_lemma = prove
   (`!a b x. ~(b = Cx(&0)) ==> a / b * (b * x) = a * x`,
    CONV_TAC COMPLEX_FIELD) in
  let prod0_tac vt =
    MP_TAC(ISPECL [vt; `sx:(A->bool)->bool`] CPRODUCT_EQ_0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    EXISTS_TAC `p0:A->bool` THEN ASM_REWRITE_TAC[] in
  let t00 =
    USE_THEN "v10" SUBST1_TAC THEN USE_THEN "v20" SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] in
  let t01 =
    USE_THEN "v10" SUBST1_TAC THEN USE_THEN "v2" SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    USE_THEN "lv" (DISJ_CASES_THEN2 (LABEL_TAC "la")
     (X_CHOOSE_THEN `p0:A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lp")))) THENL
     [SUBGOAL_THEN `va':complex = Cx(&0)`
      (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]) THEN
      USE_THEN "mta" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "ta" ACCEPT_TAC;
        MATCH_MP_TAC ORBA_ZERO_INTEGRAL THEN USE_THEN "la" ACCEPT_TAC];
      SUBGOAL_THEN `cproduct sx (vl':(A->bool)->complex) = Cx(&0)`
      (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      prod0_tac `vl':(A->bool)->complex` THEN
      USE_THEN "mtp" (MP_TAC o SPEC `p0:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "tp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC ORBA_ZERO_INTEGRAL THEN USE_THEN "lp" ACCEPT_TAC]] in
  let t10 =
    USE_THEN "v20" SUBST1_TAC THEN USE_THEN "v1" SUBST1_TAC THEN
    USE_THEN "uv" (DISJ_CASES_THEN2 (LABEL_TAC "ua")
     (X_CHOOSE_THEN `p0:A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "up")))) THENL
     [SUBGOAL_THEN `Cx(&0) = va`
      (fun th ->
        REWRITE_TAC[SYM th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]) THEN
      USE_THEN "mta" MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC ORBA_ZERO_TWISTED_INTEGRAL THEN
        USE_THEN "ua" ACCEPT_TAC;
        USE_THEN "oa" ACCEPT_TAC];
      SUBGOAL_THEN `cproduct sx (vl:(A->bool)->complex) = Cx(&0)`
      (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      prod0_tac `vl:(A->bool)->complex` THEN CONV_TAC SYM_CONV THEN
      USE_THEN "mtp" (MP_TAC o SPEC `p0:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC ORBA_ZERO_TWISTED_INTEGRAL THEN
        USE_THEN "up" ACCEPT_TAC;
        USE_THEN "op" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]] in
  let t11 =
    USE_THEN "v2" SUBST1_TAC THEN USE_THEN "v1" SUBST1_TAC THEN
    SUBGOAL_THEN `va':complex = va` SUBST1_TAC THENL
     [USE_THEN "mta" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "ta" ACCEPT_TAC; USE_THEN "oa" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cproduct sx (vl':(A->bool)->complex) = cproduct sx vl`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      USE_THEN "mtp" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "tp" MATCH_MP_TAC; USE_THEN "op" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[CX_DIV] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC quot_lemma THEN REWRITE_TAC[CX_INJ] THEN
    USE_THEN "ck" MP_TAC THEN REAL_ARITH_TAC in
  let cases_tac =
    REMOVE_THEN "low" (DISJ_CASES_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "v10") (LABEL_TAC "lv"))
     (X_CHOOSE_THEN `va:complex`
       (X_CHOOSE_THEN `vl:(A->bool)->complex`
         (CONJUNCTS_THEN2 (LABEL_TAC "oa")
           (CONJUNCTS_THEN2 (LABEL_TAC "op") (LABEL_TAC "v1")))))) THEN
    REMOVE_THEN "upp" (DISJ_CASES_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "v20") (LABEL_TAC "uv"))
     (X_CHOOSE_THEN `va':complex`
       (X_CHOOSE_THEN `vl':(A->bool)->complex`
         (CONJUNCTS_THEN2 (LABEL_TAC "ta")
           (CONJUNCTS_THEN2 (LABEL_TAC "tp") (LABEL_TAC "v2")))))) THENL
     [t00; t01; t10; t11] in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
   cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {}
   ==> ?r. &0 < r /\
           !s1 ph f (c:A^2^2) (d:B^2^2) (y:B^2^2) w nu1 nu2 v1 v2.
              FINITE s1 /\
   (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
   (!p q. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ~(p IN s1) /\ q IN prime_fibre (k,l) h p
          ==> ramification_index (ring_of_integers k,ring_of_integers l) h q =
              1) /\
              are_matching_at (k,l) h sg s1 ph f /\
              c IN gl2_elliptic_cell k /\ d IN
                  group_carrier(general_linear_group l:(B^2^2)group) /\ y IN
                  group_carrier(general_linear_group l:(B^2^2)group) /\
              (ring_matrix_map h:A^2^2->B^2^2) (c) =
     group_mul (general_linear_group l:(B^2^2)group) (group_inv
         (general_linear_group l:(B^2^2)group) (y))
       (group_mul (general_linear_group l:(B^2^2)group) (sigma_norm_pow
           (general_linear_group l:(B^2^2)group) (ring_matrix_map
           sg:B^2^2->B^2^2) (extension_degree(k,l) h) (d)) (y)) /\
              ring_unit (adele_ring l) w /\
              haar_measure
                (subgroup_generated (general_linear_group(adele_ring
                    k):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2)group)
                   (group_centralizer (general_linear_group(adele_ring
                       k):((((A->complex)->complex) #
                       ((A->bool)->(num->A->bool) #
                       (num->A->bool)->bool))^2^2)group) {ring_matrix_mul
                       (adele_ring k) (ring_matrix_scalar (adele_ring k)
                       (idelic_norm (k,l) h w)) ((ring_matrix_map (adele_map k)
                       (c):((((A->complex)->complex) #
                       ((A->bool)->(num->A->bool) #
                       (num->A->bool)->bool))^2^2)))}))
                (subtopology (general_linear_topology (adele_ring k)
                    (adele_topology k):((((A->complex)->complex) #
                    ((A->bool)->(num->A->bool) #
                    (num->A->bool)->bool))^2^2)topology)
                   (group_centralizer (general_linear_group(adele_ring
                       k):((((A->complex)->complex) #
                       ((A->bool)->(num->A->bool) #
                       (num->A->bool)->bool))^2^2)group) {ring_matrix_mul
                       (adele_ring k) (ring_matrix_scalar (adele_ring k)
                       (idelic_norm (k,l) h w)) ((ring_matrix_map (adele_map k)
                       (c):((((A->complex)->complex) #
                       ((A->bool)->(num->A->bool) #
                       (num->A->bool)->bool))^2^2)))})) nu1 /\
              haar_measure
                (subgroup_generated (general_linear_group(adele_ring
                    l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2)group) {t | t IN group_carrier
                    (general_linear_group(adele_ring
                    l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2)group) /\
          group_mul (general_linear_group(adele_ring
              l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) (group_mul
              (general_linear_group(adele_ring l):((((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group) t
              (ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring
              l) (w)) ((ring_matrix_map (adele_map l)
              (d):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2))))) (group_inv
              (general_linear_group(adele_ring l):((((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)
              ((ring_matrix_map (adele_transport (l,l) sg)) t)) =
              ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring l)
              (w)) ((ring_matrix_map (adele_map l)
              (d):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)))})
                (subtopology (general_linear_topology (adele_ring l)
                    (adele_topology l):((((B->complex)->complex) #
                    ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2)topology) {t | t IN
                    group_carrier (general_linear_group(adele_ring
                    l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                    (num->B->bool)->bool))^2^2)group) /\
          group_mul (general_linear_group(adele_ring
              l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)group) (group_mul
              (general_linear_group(adele_ring l):((((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group) t
              (ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring
              l) (w)) ((ring_matrix_map (adele_map l)
              (d):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2))))) (group_inv
              (general_linear_group(adele_ring l):((((B->complex)->complex) #
              ((B->bool)->(num->B->bool) # (num->B->bool)->bool))^2^2)group)
              ((ring_matrix_map (adele_transport (l,l) sg)) t)) =
              ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring l)
              (w)) ((ring_matrix_map (adele_map l)
              (d):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
              (num->B->bool)->bool))^2^2)))}) nu2 /\
              twisted_coupled (general_linear_group(adele_ring
                  l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2)group) (ring_matrix_map
                  (adele_transport (k,l) h)) (ring_matrix_map (adele_map l)
                  (y):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2)) nu1 nu2 /\
              is_twisted_orbital_integral_on (general_linear_group(adele_ring
                  l):((((B->complex)->complex) # ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2)group) (general_linear_topology
                  (adele_ring l) (adele_topology l):((((B->complex)->complex) #
                  ((B->bool)->(num->B->bool) #
                  (num->B->bool)->bool))^2^2)topology) (ring_matrix_map
                  (adele_transport (l,l) sg))
                (ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring
                    l) (w)) ((ring_matrix_map (adele_map l)
                    (d):((((B->complex)->complex) # ((B->bool)->(num->B->bool)
                    # (num->B->bool)->bool))^2^2)))) (@m. haar_measure
                    (general_linear_group(adele_ring l))
          (general_linear_topology (adele_ring l) (adele_topology l)) m) nu2 ph
              v2 /\
              is_orbital_integral_on (general_linear_group(adele_ring
                  k):((((A->complex)->complex) # ((A->bool)->(num->A->bool) #
                  (num->A->bool)->bool))^2^2)group) (general_linear_topology
                  (adele_ring k) (adele_topology k):((((A->complex)->complex) #
                  ((A->bool)->(num->A->bool) #
                  (num->A->bool)->bool))^2^2)topology)
                (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring
                    k) (idelic_norm (k,l) h w)) ((ring_matrix_map (adele_map k)
                    (c):((((A->complex)->complex) # ((A->bool)->(num->A->bool)
                    # (num->A->bool)->bool))^2^2)))) (@m. haar_measure
                    (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) nu1 f
              v1
              ==> v2 = Cx r * v1`,
  setup_tac THEN elements_tac THEN sets_tac THEN good_tac THEN lower_tac THEN
  elem_tac THEN arch_tac THEN fibre_tac THEN carrier_tac THEN prod_tac THEN
  gpu_tac THEN upper_tac THEN mta_tac THEN mtp_tac THEN cases_tac);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_orb_adelic_saved_interface;;
type_invention_error := cbd_orb_adelic_saved_tie;;
