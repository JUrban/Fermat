(* ========================================================================= *)
(* Norm classes at infinity and the local matching theorem (M) at the place  *)
(* C over R for GL2 (Langlands-Tunnell).                                     *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*   CR_MATCHING_OF_TRANSFORMS  Let muR, muC be Haar measures of GL2(R) and  *)
(*       GL2(C), ph a continuous bi-U(2)-invariant function with compact     *)
(*       support on GL2(C) and f a continuous function with compact support  *)
(*       on GL2(R). If split_transform f = kap * twisted_split_transform ph  *)
(*       off a1 * a2 = 0 and elliptic_transform f = kap *                    *)
(*       twisted_elliptic_transform ph for r > 0, 0 < th < pi, with kap =    *)
(*       cbd_real_kappa muR muC, then ph and f are matching (are_matching_on *)
(*       for real_ring, complex_ring, Cx, cnj, 2).                           *)
(*   CR_MATCHING_LOCAL  (M) For ph smooth with compact support and bi-U(2)-  *)
(*       invariant, ph and kap * (cbd_real_bc 0 ph + cbd_real_bc 1 ph) are   *)
(*       matching.                                                           *)
(*                                                                           *)
(* Both follow from one theorem on the values of the orbital integrals,      *)
(* which uses no property of the transforms:                                 *)
(*   CR_MATCHING_VALUES  For data d, c, y, nu1, nu2 as in the first clause   *)
(*       of are_matching_on, a twisted orbital integral v' of ph at d and an *)
(*       orbital integral v of f at c, there is a real n with                *)
(*         v' = muC(box_c) / n * twisted_split_transform ph a1 a2 /          *)
(*              (4 |a1 - a2|),                                               *)
(*         v  = muR(box_r) / n * split_transform f a1 a2 / (2 |a1 - a2|)     *)
(*       for some a1, a2 > 0, a1 <> a2, or the same with the elliptic        *)
(*       transforms at some r > 0, 0 < th < pi and 8 sin(th)^2, 4 sin(th)^2. *)
(*   CR_MATCHING_VALUES_NOT_NORM  An orbital integral of f at a regular      *)
(*       semisimple c that is not conjugate to a norm is muR(box_r) / n *    *)
(*       split_transform f a1 a2 / (2 |a1 - a2|) with a1 or a2 negative.     *)
(*                                                                           *)
(* The route.                                                                *)
(*  (1) Norm classes (two-by-two matrix algebra). N1 (CR_NORM_REAL_NORMAL_   *)
(*      FORM): a regular semisimple c in GL2(R) is conjugate in GL2(R) to    *)
(*      diag(a1,a2), a1 <> a2, or to r rot(th), r > 0, 0 < th < pi. N2 (CR_  *)
(*      NORM_REAL_COMMUTES): if the norm d cnj(d) is real, d commutes with   *)
(*      it. N3, N4 (CR_NORM_DIAG_FACTOR, CR_NORM_ROT_FACTOR): if the norm of *)
(*      d is diag(a1,a2), then a1, a2 > 0 and t d = diag(sqrt a1, sqrt a2)   *)
(*      cnj(t) for a diagonal t; if it is r rot(th), then t d = sqrt r       *)
(*      rot(th/2) cnj(t) for a t of the form [[P,Q],[-Q,P]]; in both cases t *)
(*      commutes with the image of the centralizer of the norm in GL2(R).    *)
(*      N5: the standard elements have these norms (CR_NORM_DIAG_STANDARD,   *)
(*      CR_NORM_ROT_STANDARD), so a regular element that is not conjugate to *)
(*      a norm is conjugate to diag(a1,a2) with a negative entry.            *)
(*  (2) Reduction to the standard elements (general lemmas, any topological  *)
(*      group). IS_TWISTED_ORBITAL_INTEGRAL_ON_CONJUGATE_HAAR: a twisted     *)
(*      orbital integral at x^-1 d s(x) for a Haar measure nu of its twisted *)
(*      centralizer is one at d for the image of nu under the conjugation by *)
(*      x (from IS_TWISTED_ORBITAL_INTEGRAL_ON_CONJUGATE_PUSHFORWARD of      *)
(*      twistedsum.ml, which goes the other way, and PUSHFORWARD_MEASURE_    *)
(*      COMPOSE). TWISTED_COUPLED_STANDARD_FORM: for data coupled as in      *)
(*      are_matching_on, the transported measures nu1' on the centralizer of *)
(*      the standard c0 and nu0 on the twisted centralizer of the standard   *)
(*      d0 satisfy nu0 (j b) = nu1' b (TWISTED_COUPLED_PUSHFORWARD_VALUE):   *)
(*      the coupling is used only through the values of the measures, and no *)
(*      uniqueness of orbital integrals or of Haar measures is needed.       *)
(*  (3) The four formulas "orbital integral = constant * transform" at the   *)
(*      standard elements: GL2_REAL_ORBITAL_INTEGRAL_SPLIT_HALF              *)
(*      (archorbsplit.ml), GL2_REAL_ORBITAL_INTEGRAL_ELLIPTIC_HALF           *)
(*      (cbd_real_orbell.ml), GL2_COMPLEX_TWISTED_ORBITAL_INTEGRAL_SPLIT,    *)
(*      .._ELLIPTIC (cbd_real_twistedorb.ml). The boxes of the two tori      *)
(*      correspond under j (CR_MATCHING_BOX_                                 *)
(*      DIAG, _ROT), so the two values have the same n.                      *)
(*  (4) For f = kap * g an orbital integral of f is kap times one of g (IS_  *)
(*      ORBITAL_INTEGRAL_ON_COMPLEX_LMUL; measure_integral is 0 for a non-   *)
(*      integrable function, so no integrability is needed), and the         *)
(*      transforms of g = cbd_real_bc 0 ph + cbd_real_bc 1 ph are those of   *)
(*      ph (CR_BC_SPLIT_SUM, CR_BC_ELLIPTIC).                                *)
(*                                                                           *)
(* Part I (sections A to D) consists of general lemmas.                      *)
(*                                                                           *)
(* Loading: the definitions and the common block (cbd_real_defs.ml),         *)
(* cbd_real_iwasawa.ml and cbd_real_twistedorb.ml (twisted centralizers and  *)
(* twisted orbital integrals; their general lemmas on complex 2 x 2 matrices *)
(* are used), cbd_real_twisted.ml, cbd_real_abel.ml, cbd_real_elliptic.ml,   *)
(* cbd_real_orbell.ml, and last twistedsum.ml (the conjugation lemmas).      *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 47 theorems of this file are kept.  *)

let cbd_real_matching_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_iwasawa.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_twisted.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_twistedorb.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_abel.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_elliptic.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_orbell.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := cbd_real_matching_saved_tie;;

let cbd_real_matching_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Part I. General lemmas.                                                   *)
(*                                                                           *)
(* A. Integrals and orbital integrals of scalar multiples.                   *)
(* ------------------------------------------------------------------------- *)

(* A complex factor comes out of a measure_integral with no integrability   *)
(* condition (both sides are 0 when the function is not integrable).         *)

let MEASURE_INTEGRAL_COMPLEX_LMUL_EQ = prove
 (`!(m:A measure_space) (f:A->complex) (a:complex).
        measure_integral m (\x. a * f x) = a * measure_integral m f`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `a = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `~measure_integrable m (\x:A. a * (f:A->complex) x)`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `inv a:complex` o
      MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LINV; COMPLEX_MUL_LID; ETA_AX];
    ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

(* An orbital integral of a nonzero multiple a * psi is a times an orbital   *)
(* integral of psi (the same section function serves).                       *)

let IS_ORBITAL_INTEGRAL_ON_COMPLEX_LMUL = prove
 (`!(G:A group) (top:A topology) (d:A) (mu:A measure_space)
    (nu:A measure_space) (psi:A->complex) (a:complex) (v:complex).
     ~(a = Cx(&0)) /\
     is_orbital_integral_on G top d mu nu (\x. a * psi x) v
     ==> ?v0. is_orbital_integral_on G top d mu nu psi v0 /\ v = a * v0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[is_orbital_integral_on; section_fn_on; COMPLEX_VEC_0;
                  COMPLEX_ENTIRE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `measure_integral (mu:A measure_space)
     (\x:A. (w:A->real) x %
            (psi:A->complex)
              (group_mul G (group_inv G x) (group_mul G d x)))` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `w:A->real` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_EQ] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; COMPLEX_CMUL] THEN
    GEN_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* B. Twisted centralizers under twisted conjugation; Haar measures on them. *)
(* ------------------------------------------------------------------------- *)

(* The centralizer of an element is its twisted centralizer for the          *)
(* identity map.                                                             *)

let GROUP_CENTRALIZER_SING_TWISTED = prove
 (`!(G:A group) (c:A).
     c IN group_carrier G
     ==> group_centralizer G {c} =
         {t | t IN group_carrier G /\
              group_mul G (group_mul G t c) (group_inv G t) = c}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_centralizer; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `t:A` THEN
  REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`; FORALL_UNWIND_THM2] THEN
  ASM_CASES_TAC `(t:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  GROUP_TAC);;

(* A Haar measure of a subset h of a topological group, in the form of       *)
(* are_matching_on, has carrier h, and h is the carrier of the subgroup it   *)
(* generates.                                                                *)

let HAAR_MEASURE_SUBTOPOLOGY_CARRIER = prove
 (`!(G:A group) (top:A topology) (h:A->bool) (nu:A measure_space).
     topological_group G top /\ h SUBSET group_carrier G /\
     haar_measure (subgroup_generated G h) (subtopology top h) nu
     ==> measure_carrier nu = h /\
         group_carrier (subgroup_generated G h) = h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group] o
    CONJUNCT1 o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure] o
    el 3 o CONJUNCTS o GEN_REWRITE_RULE I [haar_measure]) THEN
  ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
  FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  ASM SET_TAC[]);;

(* Conjugation by x carries the twisted centralizer of x^-1 d s(x) onto that *)
(* of d (the converse direction of TWISTED_CENTRALIZER_CONJUGATION_IMAGE).   *)

let TWISTED_CENTRALIZER_CONJUGATION_IMAGE_INV = prove
 (`!(G:A group) (s:A->A) (d:A) (x:A).
     group_homomorphism(G,G) s /\ d IN group_carrier G /\ x IN group_carrier G
     ==> IMAGE (group_conjugation G x)
           {t | t IN group_carrier G /\
                group_mul G
                  (group_mul G t
                     (group_mul G (group_mul G (group_inv G x) d) (s x)))
                  (group_inv G (s t)) =
                group_mul G (group_mul G (group_inv G x) d) (s x)} =
         {t | t IN group_carrier G /\
              group_mul G (group_mul G t d) (group_inv G (s t)) = d}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`; `x:A`]
    TWISTED_CENTRALIZER_CONJUGATION_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!t:A. t IN s ==> f t = t) ==> IMAGE f s = s`) THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION_RINV]);;

(* Transport of a twisted orbital integral from a twisted conjugate e = x^-1 *)
(* d s(x) to d itself: the Haar measure nu of the twisted centralizer of e   *)
(* is pushed forward by the conjugation by x. (The direction opposite to     *)
(* IS_TWISTED_ORBITAL_INTEGRAL_ON_CONJUGATE_PUSHFORWARD, from which it       *)
(* follows since the two conjugations are inverse to each other.)            *)

let IS_TWISTED_ORBITAL_INTEGRAL_ON_CONJUGATE_HAAR = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space)
    (nu:A measure_space) (d:A) (e:A) (x:A).
     topological_group G top /\ group_homomorphism(G,G) s /\
     left_invariant_measure G mu /\
     d IN group_carrier G /\ x IN group_carrier G /\
     e = group_mul G (group_mul G (group_inv G x) d) (s x) /\
     haar_measure
       (subgroup_generated G
          {t | t IN group_carrier G /\
               group_mul G (group_mul G t e) (group_inv G (s t)) = e})
       (subtopology top
          {t | t IN group_carrier G /\
               group_mul G (group_mul G t e) (group_inv G (s t)) = e}) nu
     ==> haar_measure
           (subgroup_generated G
              {t | t IN group_carrier G /\
                   group_mul G (group_mul G t d) (group_inv G (s t)) = d})
           (subtopology top
              {t | t IN group_carrier G /\
                   group_mul G (group_mul G t d) (group_inv G (s t)) = d})
           (pushforward_measure (group_conjugation G x)
              {t | t IN group_carrier G /\
                   group_mul G (group_mul G t d) (group_inv G (s t)) = d}
              nu) /\
         measure_carrier nu =
         {t | t IN group_carrier G /\
              group_mul G (group_mul G t e) (group_inv G (s t)) = e} /\
         (!t. t IN group_carrier G /\
              group_mul G (group_mul G t e) (group_inv G (s t)) = e
              ==> group_conjugation G x t IN group_carrier G /\
                  group_mul G (group_mul G (group_conjugation G x t) d)
                              (group_inv G (s (group_conjugation G x t))) =
                  d) /\
         (!(psi:A->real^N) z.
            is_twisted_orbital_integral_on G top s e mu nu psi z
            ==> is_twisted_orbital_integral_on G top s d mu
                  (pushforward_measure (group_conjugation G x)
                     {t | t IN group_carrier G /\
                          group_mul G (group_mul G t d) (group_inv G (s t)) =
                          d}
                     nu) psi z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  ABBREV_TAC
   `H1 = {t:A | t IN group_carrier G /\
                group_mul G
                  (group_mul G t
                     (group_mul G (group_mul G (group_inv G x) d) (s x)))
                  (group_inv G (s t)) =
                group_mul G (group_mul G (group_inv G x) d) (s x)}` THEN
  POP_ASSUM(LABEL_TAC "h1") THEN
  ABBREV_TAC
   `H2 = {t:A | t IN group_carrier G /\
                group_mul G (group_mul G t d) (group_inv G (s t)) = d}` THEN
  POP_ASSUM(LABEL_TAC "h2") THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_group]) THEN
  SUBGOAL_THEN `(H1:A->bool) SUBSET group_carrier G /\
                (H2:A->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "h1" (SUBST1_TAC o SYM) THEN
    USE_THEN "h2" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (group_conjugation G (x:A)) H1 = H2` ASSUME_TAC THENL
   [USE_THEN "h1" (SUBST1_TAC o SYM) THEN
    USE_THEN "h2" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC TWISTED_CENTRALIZER_CONJUGATION_IMAGE_INV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (group_conjugation G (group_inv G (x:A))) H2 = H1`
  ASSUME_TAC THENL
   [USE_THEN "h1" (SUBST1_TAC o SYM) THEN
    USE_THEN "h2" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC TWISTED_CENTRALIZER_CONJUGATION_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H1:A->bool`;
                 `nu:A measure_space`] HAAR_MEASURE_SUBTOPOLOGY_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!t:A. t IN H1 ==> group_conjugation G x t IN H2) /\
    (!t:A. t IN H2 ==> group_conjugation G (group_inv G x) t IN H1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (group_conjugation G (x:A)) H1 = H2` THEN
    UNDISCH_TAC `IMAGE (group_conjugation G (group_inv G (x:A))) H2 = H1` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_measure (subgroup_generated G (H2:A->bool)) (subtopology top H2)
      (pushforward_measure (group_conjugation G (x:A)) H2 nu)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated G (H1:A->bool)`;
      `subgroup_generated G (H2:A->bool)`;
      `subtopology top (H1:A->bool)`; `subtopology top (H2:A->bool)`;
      `group_conjugation G (x:A)`; `nu:A measure_space`]
     HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_ISOMORPHISM_BETWEEN_SUBGROUPS THEN
        ASM_SIMP_TAC[GROUP_ISOMORPHISM_CONJUGATION];
        MATCH_MP_TAC HOMEOMORPHIC_MAP_SUBTOPOLOGIES THEN
        ASM_SIMP_TAC[HOMEOMORPHIC_MAP_GROUP_CONJUGATION] THEN
        ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET u ==> u INTER s = s`]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H2:A->bool`;
      `pushforward_measure (group_conjugation G (x:A))
         (group_carrier (subgroup_generated G (H2:A->bool))) nu`]
      HAAR_MEASURE_SUBTOPOLOGY_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o
      REWRITE_RULE[CONJUNCT2 th])) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_conjugation G (x:A) t IN H2` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "h1" (SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      USE_THEN "h2" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`psi:A->real^N`; `z:real^N`] THEN DISCH_TAC THEN
  MATCH_MP_TAC IS_TWISTED_ORBITAL_INTEGRAL_ON_CONJUGATE_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC [`H1:A->bool`; `x:A`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [left_invariant_measure]) THEN
  MP_TAC(ISPECL [`group_conjugation G (x:A)`; `H2:A->bool`;
                 `nu:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[ETA_AX] THEN
  SUBGOAL_THEN
   `pushforward_measure (group_conjugation G (group_inv G (x:A))) H1
      (pushforward_measure (group_conjugation G x) H2 nu) = nu`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`group_conjugation G (x:A)`; `group_conjugation G (group_inv G (x:A))`;
    `\t:A. t`; `H2:A->bool`; `H1:A->bool`; `nu:A measure_space`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_CONJUGATION_LINV THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(t:A) IN H1` THEN
    UNDISCH_TAC `(H1:A->bool) SUBSET group_carrier G` THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPEC `nu:A measure_space` PUSHFORWARD_MEASURE_ID) THEN
    ASM_REWRITE_TAC[]]);;

(* The same for untwisted orbital integrals and centralizers.                *)

let IS_ORBITAL_INTEGRAL_ON_CONJUGATE_HAAR = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (nu:A measure_space)
    (c:A) (e:A) (x:A).
     topological_group G top /\ left_invariant_measure G mu /\
     c IN group_carrier G /\ x IN group_carrier G /\
     e = group_mul G (group_mul G (group_inv G x) c) x /\
     haar_measure (subgroup_generated G (group_centralizer G {e}))
                  (subtopology top (group_centralizer G {e})) nu
     ==> haar_measure (subgroup_generated G (group_centralizer G {c}))
                      (subtopology top (group_centralizer G {c}))
           (pushforward_measure (group_conjugation G x)
              (group_centralizer G {c}) nu) /\
         measure_carrier nu = group_centralizer G {e} /\
         (!t. t IN group_centralizer G {e}
              ==> group_conjugation G x t IN group_centralizer G {c}) /\
         (!(psi:A->real^N) z.
            is_orbital_integral_on G top e mu nu psi z
            ==> is_orbital_integral_on G top c mu
                  (pushforward_measure (group_conjugation G x)
                     (group_centralizer G {c}) nu) psi z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(e:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "haar_measure"))
        (concl th))) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl)) THEN
  ASM_SIMP_TAC[GROUP_CENTRALIZER_SING_TWISTED; IN_ELIM_THM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `\y:A. y`; `mu:A measure_space`;
    `nu:A measure_space`; `c:A`; `e:A`; `x:A`]
   IS_TWISTED_ORBITAL_INTEGRAL_ON_CONJUGATE_HAAR) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* reduction to standard forms with coupled measures (draft).               *)

(* ------------------------------------------------------------------------- *)
(* C. The reduction to standard forms: algebra, and the coupled measures.    *)
(* ------------------------------------------------------------------------- *)

(* If the twisted conjugate d2 of d by w = y h satisfies t0 d2 = d0 s(t0)    *)
(* for an element t0 that commutes with the twisted centralizer of d0, then  *)
(* d is the twisted conjugate of d0 by x = t0 w^-1, and on the twisted       *)
(* centralizer of d the conjugation by x is the conjugation by w^-1.         *)

let TWISTED_CONJUGATE_COMMUTING_FACTOR = prove
 (`!(G:A group) (s:A->A) (d:A) (d0:A) (y:A) (h:A) (t0:A).
     group_homomorphism(G,G) s /\
     d IN group_carrier G /\ d0 IN group_carrier G /\
     y IN group_carrier G /\ h IN group_carrier G /\ t0 IN group_carrier G /\
     group_mul G t0
       (group_mul G (group_mul G (group_inv G (group_mul G y h)) d)
                    (s (group_mul G y h))) =
     group_mul G d0 (s t0) /\
     (!z. z IN group_carrier G /\
          group_mul G (group_mul G z d0) (group_inv G (s z)) = d0
          ==> group_mul G t0 z = group_mul G z t0)
     ==> ?x. x IN group_carrier G /\
             d = group_mul G (group_mul G (group_inv G x) d0) (s x) /\
             !t. t IN group_carrier G /\
                 group_mul G (group_mul G t d) (group_inv G (s t)) = d
                 ==> group_conjugation G x t =
                     group_conjugation G (group_inv G h)
                       (group_mul G (group_inv G y) (group_mul G t y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  ABBREV_TAC `w:A = group_mul G y h` THEN
  SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->A) w IN group_carrier G /\ s t0 IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `x:A = group_mul G t0 (group_inv G w)` THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `d:A = group_mul G (group_mul G (group_inv G x) d0) (s x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(s:A->A) x = group_mul G (s t0) (group_inv G (s w))`
    SUBST1_TAC THENL
     [EXPAND_TAC "x" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    EXPAND_TAC "x" THEN
    UNDISCH_TAC
     `group_mul G t0
        (group_mul G (group_mul G (group_inv G w) d) ((s:A->A) w)) =
      group_mul G d0 (s t0)` THEN
    GROUP_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_conjugation G x (t:A) IN
    {t | t IN group_carrier G /\
         group_mul G (group_mul G t d0) (group_inv G ((s:A->A) t)) = d0}`
  MP_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d0:A`; `x:A`]
      TWISTED_CENTRALIZER_CONJUGATION_IMAGE_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  REWRITE_TAC[group_conjugation] THEN
  MAP_EVERY EXPAND_TAC ["x"; "w"] THEN GROUP_TAC);;

(* The values of two pushed-forward measures that are coupled as in          *)
(* are_matching_on: nu2 lives on a subset hd of gl, nu1 on a subset zc of    *)
(* gk, and the images of nu2 under y^-1 . y and of nu1 under j agree on gl.  *)
(* If on hd the conjugation by x is y^-1 . y followed by the conjugation by  *)
(* j(g)^-1, then the image of nu2 under the conjugation by x and the image   *)
(* of nu1 under the conjugation by g^-1 have the same values at j(b) and b.  *)

let TWISTED_COUPLED_PUSHFORWARD_VALUE = prove
 (`!(gk:A group) (gl:B group) (j:A->B)
    (nu1:A measure_space) (nu2:B measure_space) (y:B) (x:B) (g:A)
    (hd:B->bool) (zc:A->bool) (z0:A->bool).
     group_monomorphism (gk,gl) j /\
     y IN group_carrier gl /\ g IN group_carrier gk /\
     measure_carrier nu2 = hd /\ hd SUBSET group_carrier gl /\
     measure_carrier nu1 = zc /\ zc SUBSET group_carrier gk /\
     z0 SUBSET group_carrier gk /\
     (!t. t IN hd ==> group_conjugation gl x t IN IMAGE j z0) /\
     (!u. u IN zc ==> group_conjugation gk (group_inv gk g) u IN z0) /\
     (!t. t IN hd
          ==> group_conjugation gl x t =
              group_conjugation gl (group_inv gl (j g))
                (group_mul gl (group_inv gl y) (group_mul gl t y))) /\
     twisted_coupled gl j y nu1 nu2
     ==> !b. b SUBSET z0
             ==> measure_value
                   (pushforward_measure (group_conjugation gl x)
                      (IMAGE j z0) nu2) (IMAGE j b) =
                 measure_value
                   (pushforward_measure
                      (group_conjugation gk (group_inv gk g)) z0 nu1) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `b:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP GROUP_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(!t:B. t IN hd ==> t IN group_carrier gl) /\
    (!u:A. u IN zc ==> u IN group_carrier gk) /\
    (!u:A. u IN z0 ==> u IN group_carrier gk) /\
    (!u:A. u IN b ==> u IN group_carrier gk)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(hd:B->bool) SUBSET group_carrier gl`;
      `(zc:A->bool) SUBSET group_carrier gk`;
      `(z0:A->bool) SUBSET group_carrier gk`;
      `(b:A->bool) SUBSET z0`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  (* the two values through PUSHFORWARD_MEASURE *)
  MP_TAC(ISPECL
   [`group_conjugation gl (x:B)`; `IMAGE (j:A->B) z0`;
    `nu2:B measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o last o CONJUNCTS)] THEN
  MP_TAC(ISPECL
   [`group_conjugation gk (group_inv gk (g:A))`; `z0:A->bool`;
    `nu1:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o last o CONJUNCTS)] THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[IMAGE_SUBSET] THEN
  (* the coupling at a suitable set *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [twisted_coupled]) THEN
  DISCH_THEN(MP_TAC o C AP_THM
   `{m:B | m IN group_carrier gl /\
           group_conjugation gl (group_inv gl ((j:A->B) g)) m IN
           IMAGE j (b:A->bool)}` o
   AP_TERM `measure_value:B measure_space->(B->bool)->real`) THEN
  MP_TAC(ISPECL
   [`\t:B. group_mul gl (group_inv gl y) (group_mul gl t y)`;
    `group_carrier gl:B->bool`;
    `nu2:B measure_space`] PUSHFORWARD_MEASURE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS)] THEN
  MP_TAC(ISPECL
   [`j:A->B`; `group_carrier gl:B->bool`;
    `nu1:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o last o CONJUNCTS)] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{m:B | m IN group_carrier gl /\
           group_conjugation gl (group_inv gl ((j:A->B) g)) m IN
           IMAGE j (b:A->bool)} SUBSET group_carrier gl`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!(f:C->real) (g:D->real) a1 b1 a2 b2.
        a1 = b1 /\ a2 = b2 ==> f a1 = g a2 ==> f b1 = g b2`) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:B` THEN
    ASM_CASES_TAC `(t:B) IN hd` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    X_GEN_TAC `u:A` THEN
    ASM_CASES_TAC `(u:A) IN zc` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(u:A) IN group_carrier gk /\ group_inv gk (g:A) IN group_carrier gk`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_conjugation gl (group_inv gl ((j:A->B) g)) (j (u:A)) =
      j (group_conjugation gk (group_inv gk g) u)`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_conjugation] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `group_conjugation gk (group_inv gk g) (u:A) IN group_carrier gk`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_CONJUGATION]; ALL_TAC] THEN
    EQ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `b0:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `group_conjugation gk (group_inv gk g) (u:A) = b0`
      SUBST1_TAC THENL
       [UNDISCH_TAC `group_monomorphism (gk,gl) (j:A->B)` THEN
        REWRITE_TAC[group_monomorphism] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[]];
      DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]]);;

(* Reduction of the data of a matching pair to standard forms. gk and gl are *)
(* topological groups, j an embedding of gk into gl, s an endomorphism of    *)
(* gl; c in gk and d in gl are the given elements with Haar measures nu1 of  *)
(* the centralizer of c and nu2 of the twisted centralizer of d, coupled     *)
(* through y; c0 = g^-1 c g and d0 are the standard elements, d = x^-1 d0    *)
(* s(x), and on the twisted centralizer of d the conjugation by x is y^-1 .  *)
(* y followed by the conjugation by j(g)^-1. If the twisted centralizer of   *)
(* d0 is the image under j of the centralizer of c0, then there are Haar     *)
(* measures nu1' of the centralizer of c0 and nu0 of the twisted centralizer *)
(* of d0 such that orbital integrals at c for nu1 are orbital integrals at   *)
(* c0 for nu1', twisted orbital integrals at d for nu2 are twisted orbital   *)
(* integrals at d0 for nu0, and nu0 (j b) = nu1' b for every subset b of the *)
(* centralizer of c0.                                                        *)

let TWISTED_COUPLED_STANDARD_FORM = prove
 (`!(gk:A group) (tk:A topology) (gl:B group) (tl:B topology)
    (j:A->B) (s:B->B) (muk:A measure_space) (mul:B measure_space)
    (nu1:A measure_space) (nu2:B measure_space)
    (c:A) (c0:A) (g:A) (d:B) (d0:B) (y:B) (x:B).
     topological_group gk tk /\ topological_group gl tl /\
     group_monomorphism (gk,gl) j /\ group_homomorphism (gl,gl) s /\
     left_invariant_measure gk muk /\ left_invariant_measure gl mul /\
     c IN group_carrier gk /\ g IN group_carrier gk /\
     d0 IN group_carrier gl /\ y IN group_carrier gl /\
     x IN group_carrier gl /\
     c0 = group_mul gk (group_inv gk g) (group_mul gk c g) /\
     d = group_mul gl (group_mul gl (group_inv gl x) d0) (s x) /\
     (!t. t IN group_carrier gl /\
          group_mul gl (group_mul gl t d) (group_inv gl (s t)) = d
          ==> group_conjugation gl x t =
              group_conjugation gl (group_inv gl (j g))
                (group_mul gl (group_inv gl y) (group_mul gl t y))) /\
     {t | t IN group_carrier gl /\
          group_mul gl (group_mul gl t d0) (group_inv gl (s t)) = d0} =
     IMAGE j (group_centralizer gk {c0}) /\
     haar_measure (subgroup_generated gk (group_centralizer gk {c}))
                  (subtopology tk (group_centralizer gk {c})) nu1 /\
     haar_measure
       (subgroup_generated gl
          {t | t IN group_carrier gl /\
               group_mul gl (group_mul gl t d) (group_inv gl (s t)) = d})
       (subtopology tl
          {t | t IN group_carrier gl /\
               group_mul gl (group_mul gl t d) (group_inv gl (s t)) = d})
       nu2 /\
     twisted_coupled gl j y nu1 nu2
     ==> ?nu1' nu0.
           haar_measure (subgroup_generated gk (group_centralizer gk {c0}))
                        (subtopology tk (group_centralizer gk {c0})) nu1' /\
           haar_measure
             (subgroup_generated gl
                {t | t IN group_carrier gl /\
                     group_mul gl (group_mul gl t d0) (group_inv gl (s t)) =
                     d0})
             (subtopology tl
                {t | t IN group_carrier gl /\
                     group_mul gl (group_mul gl t d0) (group_inv gl (s t)) =
                     d0})
             nu0 /\
           (!(f:A->real^N) v.
              is_orbital_integral_on gk tk c muk nu1 f v
              ==> is_orbital_integral_on gk tk c0 muk nu1' f v) /\
           (!(psi:B->real^M) v.
              is_twisted_orbital_integral_on gl tl s d mul nu2 psi v
              ==> is_twisted_orbital_integral_on gl tl s d0 mul nu0 psi v) /\
           (!b. b SUBSET group_centralizer gk {c0}
                ==> measure_value nu0 (IMAGE j b) = measure_value nu1' b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `(c0:A) IN group_carrier gk` ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gl:B group`; `tl:B topology`; `s:B->B`; `mul:B measure_space`;
    `nu2:B measure_space`; `d0:B`; `d:B`; `x:B`]
   (INST_TYPE [`:M`,`:N`] IS_TWISTED_ORBITAL_INTEGRAL_ON_CONJUGATE_HAAR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`gk:A group`; `tk:A topology`; `muk:A measure_space`;
    `nu1:A measure_space`; `c0:A`; `c:A`; `group_inv gk (g:A)`]
   IS_ORBITAL_INTEGRAL_ON_CONJUGATE_HAAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN EXPAND_TAC "c0" THEN GROUP_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  EXISTS_TAC `pushforward_measure (group_conjugation gk (group_inv gk (g:A)))
                (group_centralizer gk {c0}) nu1` THEN
  EXISTS_TAC `pushforward_measure (group_conjugation gl (x:B))
                {t | t IN group_carrier gl /\
                     group_mul gl (group_mul gl t d0) (group_inv gl (s t)) =
                     d0} nu2` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TWISTED_COUPLED_PUSHFORWARD_VALUE THEN
  MAP_EVERY EXISTS_TAC
   [`y:B`;
    `{t:B | t IN group_carrier gl /\
            group_mul gl (group_mul gl t d) (group_inv gl (s t)) = d}`;
    `group_centralizer gk {c:A}`] THEN
  ASM_REWRITE_TAC[SUBSET_RESTRICT; GROUP_CENTRALIZER_SUBSET_CARRIER;
                  IN_ELIM_THM] THEN
  X_GEN_TAC `t:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(rhs(concl th)) &&
    can (find_term (fun t -> t = `IMAGE (j:A->B)`)) (rhs(concl th)))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* D. The norm x s(x) and its behaviour under twisted conjugation.           *)
(* ------------------------------------------------------------------------- *)

let SIGMA_NORM_POW_2 = prove
 (`!(G:A group) (s:A->A) (x:A).
     group_homomorphism (G,G) s /\ x IN group_carrier G
     ==> sigma_norm_pow G s 2 x = group_mul G x (s x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 = SUC 1`; sigma_norm_pow] THEN
  ASM_SIMP_TAC[SIGMA_NORM_POW_1]);;

(* For an involution s that fixes h: the norm of the twisted conjugate of d  *)
(* by y h is the conjugate by h of the conjugate by y of the norm of d.      *)

let TWISTED_CONJUGATE_NORM_2 = prove
 (`!(G:A group) (s:A->A) (d:A) (y:A) (h:A).
     group_homomorphism (G,G) s /\
     d IN group_carrier G /\ y IN group_carrier G /\ h IN group_carrier G /\
     s(s y) = y /\ s h = h
     ==> group_mul G
           (group_mul G (group_mul G (group_inv G (group_mul G y h)) d)
                        (s (group_mul G y h)))
           (s (group_mul G (group_mul G (group_inv G (group_mul G y h)) d)
                           (s (group_mul G y h)))) =
         group_mul G (group_inv G h)
           (group_mul G
              (group_mul G (group_inv G y)
                           (group_mul G (group_mul G d (s d)) y)) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `(s:A->A) y IN group_carrier G /\ s d IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the memberships one by one: the simplifier proves side conditions only  *)
  (* to a small depth                                                        *)
  SUBGOAL_THEN
   `group_mul G y h IN group_carrier G /\
    group_mul G ((s:A->A) y) h IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `group_inv G (group_mul G y h):A IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (group_mul G y h)) d:A IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part II. Norm classes at infinity.                                        *)
(*                                                                           *)
(* E. Real 2 x 2 matrices: regular semisimple elements and normal forms.     *)
(* ------------------------------------------------------------------------- *)

let CR_GL2_REGULAR_SEMISIMPLE_REAL = prove
 (`!c:real^2^2.
     gl2_regular_semisimple real_ring c <=>
     ~((c$1$1 + c$2$2) pow 2 - &4 * (c$1$1 * c$2$2 - c$1$2 * c$2$1) = &0)`,
  GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN
  SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_REAL_RING] THEN
  SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING] THEN
  REWRITE_TAC[REAL_RING_CLAUSES; REAL_RING_SUB; REAL_RING_POW;
              REAL_RING_OF_NUM; IN_UNIV]);;

let CR_NORM_REAL_CONJ = prove
 (`!(x:real^2^2) (c:real^2^2) (c0:real^2^2).
     ~(det x = &0) /\ c ** x = x ** c0
     ==> x IN group_carrier (general_linear_group real_ring) /\
         matrix_inv x ** c ** x = c0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM;
              INVERTIBLE_DET_NZ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[MATRIX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[MATRIX_INV; INVERTIBLE_DET_NZ; MATRIX_MUL_LID]);;

(* N1: every regular semisimple element of GL2(R) is conjugate to a diagonal *)
(* matrix with distinct nonzero entries or to r rot(th), r > 0, 0 < th < pi. *)

let CR_NORM_REAL_NORMAL_FORM = prove
 (`!c:real^2^2.
     c IN group_carrier (general_linear_group real_ring) /\
     gl2_regular_semisimple real_ring c
     ==> ?x. x IN group_carrier (general_linear_group real_ring) /\
             ((?a1 a2. ~(a1 * a2 = &0) /\ ~(a1 = a2) /\
                       matrix_inv x ** c ** x =
                       (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2)) \/
              (?r th. &0 < r /\ &0 < th /\ th < pi /\
                      matrix_inv x ** c ** x =
                      (vector[vector[r * cos th; r * sin th];
                              vector[--(r * sin th); r * cos th]]:real^2^2)))`,
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `e:real`; `d:real`] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE
   [CR_GL2_REGULAR_SEMISIMPLE_REAL; RING_MAT2_COMPONENT;
    GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM; INVERTIBLE_DET_NZ;
    DET_2]) THEN
  STRIP_TAC THEN REWRITE_TAC[RING_MAT2_REAL_VECTOR] THEN
  DISJ_CASES_TAC(REAL_ARITH
   `(a + d) pow 2 - &4 * (a * d - b * e) < &0 \/
    &0 <= (a + d) pow 2 - &4 * (a * d - b * e)`)
  THENL
   [(* the elliptic case *)
    SUBGOAL_THEN `&0 < a * d - b * e` ASSUME_TAC THENL
     [MP_TAC(SPEC `a + d:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `r = sqrt(a * d - b * e)` THEN
    SUBGOAL_THEN `&0 < r /\ r pow 2 = a * d - b * e` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN
      ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs((a + d) / (&2 * r)) < &1` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM ABS_SQUARE_LT_1; REAL_POW_DIV] THEN
      SUBGOAL_THEN `&0 < (&2 * r) pow 2` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
      ASM_REWRITE_TAC[REAL_POW_MUL] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `th = acs((a + d) / (&2 * r))` THEN
    SUBGOAL_THEN `&0 < th /\ th < pi /\ &2 * r * cos th = a + d`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "th" THEN
      MP_TAC(SPEC `(a + d) / (&2 * r)` ACS_BOUNDS_LT) THEN
      MP_TAC(SPEC `(a + d) / (&2 * r)` COS_ACS) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(r = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sin th` ASSUME_TAC THENL
     [MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(e = &0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(SPEC `a - d:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < r * sin th /\
                  (r * sin th) pow 2 + (r * cos th) pow 2 = a * d - b * e`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
      MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
      UNDISCH_TAC `r pow 2 = a * d - b * e` THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    ABBREV_TAC `p = r * cos th` THEN ABBREV_TAC `q = r * sin th` THEN
    EXISTS_TAC `vector[vector[q; p - a]; vector[&0; --e]]:real^2^2` THEN
    MP_TAC(ISPECL
     [`vector[vector[q; p - a]; vector[&0; --e]]:real^2^2`;
      `vector[vector[a; b]; vector[e; d]]:real^2^2`;
      `vector[vector[p; q]; vector[--q; p]]:real^2^2`]
     CR_NORM_REAL_CONJ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[DET_2; CART_EQ; DIMINDEX_2; FORALL_2; matrix_mul;
                  LAMBDA_BETA; SUM_2; VECTOR_2; ARITH] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_ENTIRE;
                    REAL_NEG_EQ_0] THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `q pow 2 + p pow 2 = a * d - b * e` THEN
        UNDISCH_TAC `&2 * p = a + d` THEN CONV_TAC REAL_RING];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC [`r:real`; `th:real`] THEN ASM_REWRITE_TAC[]];
    (* the split case *)
    SUBGOAL_THEN `&0 < (a + d) pow 2 - &4 * (a * d - b * e)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `sD = sqrt((a + d) pow 2 - &4 * (a * d - b * e))` THEN
    SUBGOAL_THEN
     `&0 < sD /\ sD pow 2 = (a + d) pow 2 - &4 * (a * d - b * e)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "sD" THEN
      ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ABBREV_TAC `l1 = (a + d + sD) / &2` THEN
    ABBREV_TAC `l2 = (a + d - sD) / &2` THEN
    SUBGOAL_THEN `~(l1 * l2 = &0) /\ ~(l1:real = l2)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `l1 * l2 = a * d - b * e` SUBST1_TAC THENL
         [MAP_EVERY EXPAND_TAC ["l1"; "l2"] THEN
          UNDISCH_TAC
           `sD pow 2 = (a + d) pow 2 - &4 * (a * d - b * e)` THEN
          CONV_TAC REAL_RING;
          ASM_REWRITE_TAC[]];
        MAP_EVERY EXPAND_TAC ["l1"; "l2"] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISJ_CASES_TAC(REAL_ARITH `d <= a \/ a < d`) THENL
     [EXISTS_TAC `vector[vector[l1 - d; b]; vector[e; l2 - a]]:real^2^2` THEN
      MP_TAC(ISPECL
       [`vector[vector[l1 - d; b]; vector[e; l2 - a]]:real^2^2`;
        `vector[vector[a; b]; vector[e; d]]:real^2^2`;
        `vector[vector[l1; &0]; vector[&0; l2]]:real^2^2`]
       CR_NORM_REAL_CONJ) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[DET_2; CART_EQ; DIMINDEX_2; FORALL_2; matrix_mul;
                    LAMBDA_BETA; SUM_2; VECTOR_2; ARITH] THEN
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC(REAL_ARITH
           `!z. &0 < z /\ &2 * x = --z ==> ~(x = &0)`) THEN
          EXISTS_TAC `sD * (sD + (a - d))` THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          MAP_EVERY EXPAND_TAC ["l1"; "l2"] THEN
          UNDISCH_TAC
           `sD pow 2 = (a + d) pow 2 - &4 * (a * d - b * e)` THEN
          CONV_TAC REAL_RING;
          MAP_EVERY EXPAND_TAC ["l1"; "l2"] THEN
          UNDISCH_TAC
           `sD pow 2 = (a + d) pow 2 - &4 * (a * d - b * e)` THEN
          CONV_TAC REAL_RING];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
        MAP_EVERY EXISTS_TAC [`l1:real`; `l2:real`] THEN ASM_REWRITE_TAC[]];
      EXISTS_TAC `vector[vector[b; l2 - d]; vector[l1 - a; e]]:real^2^2` THEN
      MP_TAC(ISPECL
       [`vector[vector[b; l2 - d]; vector[l1 - a; e]]:real^2^2`;
        `vector[vector[a; b]; vector[e; d]]:real^2^2`;
        `vector[vector[l1; &0]; vector[&0; l2]]:real^2^2`]
       CR_NORM_REAL_CONJ) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[DET_2; CART_EQ; DIMINDEX_2; FORALL_2; matrix_mul;
                    LAMBDA_BETA; SUM_2; VECTOR_2; ARITH] THEN
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC(REAL_ARITH
           `!z. &0 < z /\ &2 * x = z ==> ~(x = &0)`) THEN
          EXISTS_TAC `sD * (sD + (d - a))` THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          MAP_EVERY EXPAND_TAC ["l1"; "l2"] THEN
          UNDISCH_TAC
           `sD pow 2 = (a + d) pow 2 - &4 * (a * d - b * e)` THEN
          CONV_TAC REAL_RING;
          MAP_EVERY EXPAND_TAC ["l1"; "l2"] THEN
          UNDISCH_TAC
           `sD pow 2 = (a + d) pow 2 - &4 * (a * d - b * e)` THEN
          CONV_TAC REAL_RING];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
        MAP_EVERY EXISTS_TAC [`l1:real`; `l2:real`] THEN
        ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* F. Complex 2 x 2 matrices whose norm d cnj(d) is real.                    *)
(* ------------------------------------------------------------------------- *)

let CR_NORM_CNJ_CNJ = prove
 (`!x:complex^2^2. ring_matrix_map cnj (ring_matrix_map cnj x) = x`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2; CNJ_CNJ]);;

let CR_NORM_CNJ_CX = prove
 (`!c:real^2^2.
     ring_matrix_map cnj (ring_matrix_map Cx c) = ring_matrix_map Cx c`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2; CNJ_CX]);;

(* N2: if d cnj(d) is real, then d commutes with it.                         *)

let CR_NORM_REAL_COMMUTES = prove
 (`!(d:complex^2^2) (c:real^2^2).
     ring_matrix_mul complex_ring d (ring_matrix_map cnj d) =
     ring_matrix_map Cx c
     ==> ring_matrix_mul complex_ring d (ring_matrix_map Cx c) =
         ring_matrix_mul complex_ring (ring_matrix_map Cx c) d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul complex_ring (ring_matrix_map cnj d) d =
    ring_matrix_map Cx (c:real^2^2)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM
      `ring_matrix_map cnj:complex^2^2->complex^2^2`) THEN
    REWRITE_TAC[CR_GL2C_CNJ_MUL; CR_NORM_CNJ_CNJ; CR_NORM_CNJ_CX];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2]);;

(* The standard elements and their norms (the easy half of N5).              *)

let CR_NORM_DIAG_STANDARD = prove
 (`!a1 a2:real.
     &0 < a1 /\ &0 < a2
     ==> ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2)) IN
         group_carrier (general_linear_group complex_ring) /\
         ring_matrix_mul complex_ring
           (ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2)))
           (ring_matrix_map cnj
              (ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2)))) =
         ring_matrix_map Cx
           (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; RING_MATRIX_MAP_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; GSYM RING_MAT2_REAL_VECTOR;
              CNJ_CX; RING_MAT2_EQ] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; GSYM CX_SUB; CX_INJ] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID;
              REAL_SUB_RZERO; REAL_ENTIRE] THEN
  REWRITE_TAC[GSYM REAL_POW_2] THEN
  ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE; SQRT_EQ_0; REAL_LT_IMP_NZ]);;

let CR_NORM_HALF_ANGLE = prove
 (`!r th:real.
     &0 < r
     ==> (sqrt r * cos(th / &2)) pow 2 - (sqrt r * sin(th / &2)) pow 2 =
         r * cos th /\
         &2 * (sqrt r * cos(th / &2)) * (sqrt r * sin(th / &2)) =
         r * sin th /\
         (sqrt r * cos(th / &2)) pow 2 + (sqrt r * sin(th / &2)) pow 2 = r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `th / &2` COS_DOUBLE) THEN
  MP_TAC(SPEC `th / &2` SIN_DOUBLE) THEN
  MP_TAC(SPEC `th / &2` SIN_CIRCLE) THEN
  REWRITE_TAC[REAL_ARITH `&2 * x / &2 = x`] THEN
  MP_TAC(SPEC `r:real` SQRT_POW_2) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONV_TAC REAL_RING);;

let CR_NORM_ROT_STANDARD = prove
 (`!r th:real.
     &0 < r
     ==> ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
                   (Cx(--(sqrt r * sin(th / &2))))
                   (Cx(sqrt r * cos(th / &2))) IN
         group_carrier (general_linear_group complex_ring) /\
         ring_matrix_mul complex_ring
           (ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
                      (Cx(--(sqrt r * sin(th / &2))))
                      (Cx(sqrt r * cos(th / &2))))
           (ring_matrix_map cnj
              (ring_mat2 (Cx(sqrt r * cos(th / &2)))
                         (Cx(sqrt r * sin(th / &2)))
                         (Cx(--(sqrt r * sin(th / &2))))
                         (Cx(sqrt r * cos(th / &2))))) =
         ring_matrix_map Cx
           (vector[vector[r * cos th; r * sin th];
                   vector[--(r * sin th); r * cos th]]:real^2^2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `th:real` o
    MATCH_MP CR_NORM_HALF_ANGLE) THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; RING_MATRIX_MAP_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; GSYM RING_MAT2_REAL_VECTOR;
              CNJ_CX; RING_MAT2_EQ] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; GSYM CX_SUB; CX_INJ] THEN
  SUBGOAL_THEN `~(r = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC REAL_RING);;

(* N3: an element of GL2(C) whose norm is the real diagonal matrix with      *)
(* distinct entries a1, a2 is diagonal, a1 and a2 are positive, and it is    *)
(* twisted conjugate to diag(sqrt a1, sqrt a2) by a diagonal matrix.         *)

let CR_NORM_CSQRT_CNJ = prove
 (`!z:complex. cnj(csqrt z) * z = Cx(norm z) * csqrt z`,
  GEN_TAC THEN ABBREV_TAC `e = csqrt z` THEN
  SUBGOAL_THEN `z:complex = e pow 2` SUBST1_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[CSQRT]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_POW; CX_POW] THEN
  MP_TAC(SPEC `e:complex` COMPLEX_MUL_CNJ) THEN CONV_TAC COMPLEX_RING);;

let CR_NORM_DIAG_FACTOR = prove
 (`!(d:complex^2^2) (a1:real) (a2:real).
     d IN group_carrier (general_linear_group complex_ring) /\ ~(a1 = a2) /\
     ring_matrix_mul complex_ring d (ring_matrix_map cnj d) =
     ring_matrix_map Cx (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2)
     ==> &0 < a1 /\ &0 < a2 /\
         ?t. t IN group_carrier (general_linear_group complex_ring) /\
             ring_matrix_mul complex_ring t d =
             ring_matrix_mul complex_ring
               (ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2)))
               (ring_matrix_map cnj t) /\
             !z. z IN IMAGE (ring_matrix_map Cx)
                        (group_centralizer (general_linear_group real_ring)
                           {(vector[vector[a1; &0];
                                    vector[&0; a2]]:real^2^2)})
                 ==> ring_matrix_mul complex_ring t z =
                     ring_matrix_mul complex_ring z t`,
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`p:complex`; `q:complex`; `u:complex`; `w:complex`;
    `a1:real`; `a2:real`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE
   [GSYM RING_MAT2_REAL_VECTOR; RING_MATRIX_MAP_MAT2;
    COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] o
   MATCH_MP CR_NORM_REAL_COMMUTES) THEN
  SUBGOAL_THEN `~(Cx a1 = Cx a2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `q = Cx(&0) /\ u = Cx(&0)`
     (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [MP_TAC th THEN UNDISCH_TAC `~(Cx a1 = Cx a2)` THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o
   REWRITE_RULE[COMPLEX_MUL_CNJ; GSYM CX_POW; CX_INJ] o
   REWRITE_RULE
   [GSYM RING_MAT2_REAL_VECTOR; RING_MATRIX_MAP_MAT2;
    COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; CNJ_CX;
    COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
    COMPLEX_ADD_RID] o
   check (fun th ->
    can (find_term (fun t ->
           t = `ring_matrix_map cnj:complex^2^2->complex^2^2`))
        (concl th))) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2]) THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; COMPLEX_ENTIRE;
              DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm(p:complex) /\ &0 < norm(w:complex)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a1 /\ &0 < a2 /\ sqrt a1 = norm(p:complex) /\
                sqrt a2 = norm(w:complex)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a1"; "a2"] THEN
    ASM_SIMP_TAC[REAL_POW_LT; POW_2_SQRT; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a1 * a2 = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_mat2 (cnj(csqrt p)) (Cx(&0)) (Cx(&0)) (cnj(csqrt w))` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; RING_MATRIX_MAP_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; CNJ_CX; CNJ_CNJ] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
              COMPLEX_ADD_RID; COMPLEX_SUB_RZERO; COMPLEX_ENTIRE;
              CNJ_EQ_0; CSQRT_EQ_0; CR_NORM_CSQRT_CNJ] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CENTRALIZER_DIAG_GL2_REAL] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; GSYM RING_MAT2_REAL_VECTOR;
              RING_MATRIX_MAP_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
              RING_MAT2_EQ] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

(* Matrices of the form [[a,b],[-b,a]] commute.                              *)

let CR_NORM_ROT_COMMUTE = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     ring_matrix_mul complex_ring
       (ring_mat2 a b (--b) a) (ring_mat2 c d (--d) c) =
     ring_matrix_mul complex_ring
       (ring_mat2 c d (--d) c) (ring_mat2 a b (--b) a)`,
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* N4: an element of GL2(C) whose norm is r rot(th), sin th not 0, is        *)
(* twisted conjugate to sqrt r rot(th / 2) by a matrix of the form           *)
(* [[P,Q],[-Q,P]]. (In the coordinates x + i y, x - i y of such matrices:    *)
(* d = (d1,d2), the norm is (d1 cnj d2, d2 cnj d1) = (z^2, cnj(z)^2) with    *)
(* z = m + i n, and t = (z, cnj d1).)                                        *)

let CR_NORM_ROT_FACTOR = prove
 (`!(d:complex^2^2) (r:real) (th:real).
     d IN group_carrier (general_linear_group complex_ring) /\
     &0 < r /\ ~(sin th = &0) /\
     ring_matrix_mul complex_ring d (ring_matrix_map cnj d) =
     ring_matrix_map Cx
       (vector[vector[r * cos th; r * sin th];
               vector[--(r * sin th); r * cos th]]:real^2^2)
     ==> ?t. t IN group_carrier (general_linear_group complex_ring) /\
             ring_matrix_mul complex_ring t d =
             ring_matrix_mul complex_ring
               (ring_mat2 (Cx(sqrt r * cos(th / &2)))
                          (Cx(sqrt r * sin(th / &2)))
                          (Cx(--(sqrt r * sin(th / &2))))
                          (Cx(sqrt r * cos(th / &2))))
               (ring_matrix_map cnj t) /\
             !z. z IN IMAGE (ring_matrix_map Cx)
                        (group_centralizer (general_linear_group real_ring)
                           {(vector[vector[r * cos th; r * sin th];
                                    vector[--(r * sin th);
                                           r * cos th]]:real^2^2)})
                 ==> ring_matrix_mul complex_ring t z =
                     ring_matrix_mul complex_ring z t`,
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`p:complex`; `q:complex`; `u:complex`; `w:complex`;
    `r:real`; `th:real`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE
   [GSYM RING_MAT2_REAL_VECTOR; RING_MATRIX_MAP_MAT2;
    COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; CX_NEG] o
   MATCH_MP CR_NORM_REAL_COMMUTES) THEN
  SUBGOAL_THEN `~(Cx(r * sin th) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `u:complex = --q /\ w:complex = p`
     (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [MP_TAC th THEN UNDISCH_TAC `~(Cx(r * sin th) = Cx(&0))` THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE
   [GSYM RING_MAT2_REAL_VECTOR; RING_MATRIX_MAP_MAT2;
    COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; CX_NEG; CNJ_NEG] o
   check (fun th ->
    can (find_term (fun t ->
           t = `ring_matrix_map cnj:complex^2^2->complex^2^2`))
        (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `th:real` o
    MATCH_MP CR_NORM_HALF_ANGLE) THEN
  REWRITE_TAC[CX_NEG] THEN
  ABBREV_TAC `m = Cx(sqrt r * cos(th / &2))` THEN
  ABBREV_TAC `n = Cx(sqrt r * sin(th / &2))` THEN
  SUBGOAL_THEN
   `Cx(r * cos th) = m pow 2 - n pow 2 /\
    Cx(r * sin th) = Cx(&2) * m * n /\
    m pow 2 + n pow 2 = Cx r /\ cnj m = m /\ cnj n = n`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_SUB; GSYM CX_ADD; GSYM CX_MUL;
                CNJ_CX; CX_INJ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "norm") THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2]) THEN
  SUBGOAL_THEN `~(cnj p * cnj p - cnj q * --cnj q = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_NEG; GSYM CNJ_SUB; CNJ_EQ_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx r = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `ring_mat2 ((m + ii * n + cnj p - ii * cnj q) / Cx(&2))
              (--ii * (m + ii * n - cnj p + ii * cnj q) / Cx(&2))
              (--(--ii * (m + ii * n - cnj p + ii * cnj q) / Cx(&2)))
              ((m + ii * n + cnj p - ii * cnj q) / Cx(&2))` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; RING_MATRIX_MAP_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REWRITE_TAC[CNJ_DIV; CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_NEG; CNJ_II; CNJ_CNJ;
              CNJ_CX] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`m pow 2 + n pow 2 = Cx r`; `~(Cx r = Cx(&0))`;
      `~(cnj p * cnj p - cnj q * --cnj q = Cx(&0))`] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    USE_THEN "norm" MP_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD;
    USE_THEN "norm" MP_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD;
    USE_THEN "norm" MP_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD;
    USE_THEN "norm" MP_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[CENTRALIZER_ELLIPTIC_GL2_REAL] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; GSYM RING_MAT2_REAL_VECTOR;
                RING_MATRIX_MAP_MAT2; CX_NEG] THEN
    REPEAT STRIP_TAC THEN MATCH_ACCEPT_TAC CR_NORM_ROT_COMMUTE]);;

(* the standard elements (draft).                                            *)

(* ------------------------------------------------------------------------- *)
(* G. GL2(R) inside GL2(C): the norm relation of are_matching_on and the     *)
(*    standard elements; which regular elements are conjugate to norms.      *)
(* ------------------------------------------------------------------------- *)

let CR_NORM_CX_HOMOMORPHISM = prove
 (`group_homomorphism
    (general_linear_group real_ring:(real^2^2)group,
     general_linear_group complex_ring) (ring_matrix_map Cx) /\
   group_monomorphism
    (general_linear_group real_ring:(real^2^2)group,
     general_linear_group complex_ring) (ring_matrix_map Cx)`,
  SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP; RING_HOMOMORPHISM_CX;
           GROUP_MONOMORPHISM_GENERAL_LINEAR_GROUP; RING_MONOMORPHISM_CX]);;

(* The conjugate g^-1 c g in GL2(R), in the two notations.                  *)

let CR_NORM_REAL_CONJ_GROUP = prove
 (`!(g:real^2^2) (c:real^2^2).
     g IN group_carrier (general_linear_group real_ring)
     ==> group_mul (general_linear_group real_ring)
           (group_inv (general_linear_group real_ring) g)
           (group_mul (general_linear_group real_ring) c g) =
         matrix_inv g ** c ** g`,
  SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM]);;

(* The image of a conjugate matrix_inv g ** c ** g.                          *)

let CR_NORM_CX_CONJ = prove
 (`!(g:real^2^2) (c:real^2^2).
     g IN group_carrier (general_linear_group real_ring) /\
     c IN group_carrier (general_linear_group real_ring)
     ==> ring_matrix_map Cx (matrix_inv g ** c ** g) =
         ring_matrix_mul complex_ring
           (ring_matrix_inv complex_ring (ring_matrix_map Cx g))
           (ring_matrix_mul complex_ring
              (ring_matrix_map Cx c) (ring_matrix_map Cx g))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM CR_NORM_REAL_CONJ_GROUP] THEN
  STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [group_homomorphism]
    (CONJUNCT1 CR_NORM_CX_HOMOMORPHISM)) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

(* The norm relation of are_matching_on, read for the twisted conjugate of d *)
(* by w = y j(g), g a conjugator of c in GL2(R): its norm is the image of    *)
(* g^-1 c g.                                                                 *)

let CR_NORM_CLASS_NORM = prove
 (`!(d:complex^2^2) (y:complex^2^2) (c:real^2^2) (g:real^2^2).
     d IN group_carrier (general_linear_group complex_ring) /\
     y IN group_carrier (general_linear_group complex_ring) /\
     c IN group_carrier (general_linear_group real_ring) /\
     g IN group_carrier (general_linear_group real_ring) /\
     ring_matrix_map Cx c =
     group_mul (general_linear_group complex_ring)
       (group_inv (general_linear_group complex_ring) y)
       (group_mul (general_linear_group complex_ring)
          (sigma_norm_pow (general_linear_group complex_ring)
             (ring_matrix_map cnj) 2 d) y)
     ==> group_mul (general_linear_group complex_ring)
           (group_mul (general_linear_group complex_ring)
              (group_inv (general_linear_group complex_ring)
                 (group_mul (general_linear_group complex_ring) y
                    (ring_matrix_map Cx g))) d)
           (ring_matrix_map cnj
              (group_mul (general_linear_group complex_ring) y
                 (ring_matrix_map Cx g))) IN
         group_carrier (general_linear_group complex_ring) /\
         ring_matrix_mul complex_ring
           (group_mul (general_linear_group complex_ring)
              (group_mul (general_linear_group complex_ring)
                 (group_inv (general_linear_group complex_ring)
                    (group_mul (general_linear_group complex_ring) y
                       (ring_matrix_map Cx g))) d)
              (ring_matrix_map cnj
                 (group_mul (general_linear_group complex_ring) y
                    (ring_matrix_map Cx g))))
           (ring_matrix_map cnj
              (group_mul (general_linear_group complex_ring)
                 (group_mul (general_linear_group complex_ring)
                    (group_inv (general_linear_group complex_ring)
                       (group_mul (general_linear_group complex_ring) y
                          (ring_matrix_map Cx g))) d)
                 (ring_matrix_map cnj
                    (group_mul (general_linear_group complex_ring) y
                       (ring_matrix_map Cx g))))) =
         ring_matrix_map Cx (matrix_inv g ** c ** g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC CR_GL2C_CNJ_HOMOMORPHISM THEN
  SUBGOAL_THEN
   `ring_matrix_map Cx (g:real^2^2) IN
    group_carrier (general_linear_group complex_ring)`
  ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1 CR_NORM_CX_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group complex_ring) y
      (ring_matrix_map Cx (g:real^2^2)) IN
    group_carrier (general_linear_group complex_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; CR_GL2C_CNJ_IN]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `ring_matrix_map cnj:complex^2^2->complex^2^2`;
    `d:complex^2^2`; `y:complex^2^2`; `ring_matrix_map Cx (g:real^2^2)`]
   TWISTED_CONJUGATE_NORM_2) THEN
  ASM_REWRITE_TAC[CR_NORM_CNJ_CNJ; CR_NORM_CNJ_CX] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CR_NORM_CX_CONJ; SIGMA_NORM_POW_2;
               CONJUNCT2 GENERAL_LINEAR_GROUP]);;

(* The split case: if g^-1 c g = diag(a1,a2), then a1, a2 > 0 and d is a     *)
(* twisted conjugate of diag(sqrt a1, sqrt a2) by an element x whose         *)
(* conjugation is, on the twisted centralizer of d, the one of the coupling. *)

let CR_NORM_CLASS_DIAG = prove
 (`!(d:complex^2^2) (y:complex^2^2) (c:real^2^2) (g:real^2^2)
    (a1:real) (a2:real).
     d IN group_carrier (general_linear_group complex_ring) /\
     y IN group_carrier (general_linear_group complex_ring) /\
     c IN group_carrier (general_linear_group real_ring) /\
     g IN group_carrier (general_linear_group real_ring) /\
     ~(a1 = a2) /\
     ring_matrix_map Cx c =
     group_mul (general_linear_group complex_ring)
       (group_inv (general_linear_group complex_ring) y)
       (group_mul (general_linear_group complex_ring)
          (sigma_norm_pow (general_linear_group complex_ring)
             (ring_matrix_map cnj) 2 d) y) /\
     matrix_inv g ** c ** g =
     (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2)
     ==> &0 < a1 /\ &0 < a2 /\
         ?x. x IN group_carrier (general_linear_group complex_ring) /\
             d = group_mul (general_linear_group complex_ring)
                   (group_mul (general_linear_group complex_ring)
                      (group_inv (general_linear_group complex_ring) x)
                      (ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0))
                                 (Cx(sqrt a2))))
                   (ring_matrix_map cnj x) /\
             !t. t IN group_carrier (general_linear_group complex_ring) /\
                 group_mul (general_linear_group complex_ring)
                   (group_mul (general_linear_group complex_ring) t d)
                   (group_inv (general_linear_group complex_ring)
                      (ring_matrix_map cnj t)) = d
                 ==> group_conjugation (general_linear_group complex_ring)
                       x t =
                     group_conjugation (general_linear_group complex_ring)
                       (group_inv (general_linear_group complex_ring)
                          (ring_matrix_map Cx g))
                       (group_mul (general_linear_group complex_ring)
                          (group_inv (general_linear_group complex_ring) y)
                          (group_mul (general_linear_group complex_ring)
                             t y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:complex^2^2`; `y:complex^2^2`; `c:real^2^2`;
                `g:real^2^2`] CR_NORM_CLASS_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `d2 = group_mul (general_linear_group complex_ring)
           (group_mul (general_linear_group complex_ring)
              (group_inv (general_linear_group complex_ring)
                 (group_mul (general_linear_group complex_ring) y
                    (ring_matrix_map Cx (g:real^2^2)))) d)
           (ring_matrix_map cnj
              (group_mul (general_linear_group complex_ring) y
                 (ring_matrix_map Cx g)))` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`d2:complex^2^2`; `a1:real`; `a2:real`]
    CR_NORM_DIAG_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t0:complex^2^2` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `ring_matrix_map cnj:complex^2^2->complex^2^2`;
    `d:complex^2^2`;
    `ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))`;
    `y:complex^2^2`; `ring_matrix_map Cx (g:real^2^2)`; `t0:complex^2^2`]
   TWISTED_CONJUGATE_COMMUTING_FACTOR) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[CR_GL2C_CNJ_HOMOMORPHISM; CR_NORM_DIAG_STANDARD] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(CONJUNCT1 CR_NORM_CX_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP];
    MP_TAC(SPECL [`a1:real`; `a2:real`] CR_TWISTED_CENTRALIZER_DIAG) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]]);;

(* (draft).                                                                  *)

let CR_NORM_CLASS_ROT = prove
 (`!(d:complex^2^2) (y:complex^2^2) (c:real^2^2) (g:real^2^2)
    (r:real) (th:real).
     d IN group_carrier (general_linear_group complex_ring) /\
     y IN group_carrier (general_linear_group complex_ring) /\
     c IN group_carrier (general_linear_group real_ring) /\
     g IN group_carrier (general_linear_group real_ring) /\
     &0 < r /\ ~(sin th = &0) /\
     ring_matrix_map Cx c =
     group_mul (general_linear_group complex_ring)
       (group_inv (general_linear_group complex_ring) y)
       (group_mul (general_linear_group complex_ring)
          (sigma_norm_pow (general_linear_group complex_ring)
             (ring_matrix_map cnj) 2 d) y) /\
     matrix_inv g ** c ** g =
     (vector[vector[r * cos th; r * sin th];
             vector[--(r * sin th); r * cos th]]:real^2^2)
     ==> ?x. x IN group_carrier (general_linear_group complex_ring) /\
             d = group_mul (general_linear_group complex_ring)
                   (group_mul (general_linear_group complex_ring)
                      (group_inv (general_linear_group complex_ring) x)
                      (ring_mat2 (Cx(sqrt r * cos(th / &2)))
                                 (Cx(sqrt r * sin(th / &2)))
                                 (Cx(--(sqrt r * sin(th / &2))))
                                 (Cx(sqrt r * cos(th / &2)))))
                   (ring_matrix_map cnj x) /\
             !t. t IN group_carrier (general_linear_group complex_ring) /\
                 group_mul (general_linear_group complex_ring)
                   (group_mul (general_linear_group complex_ring) t d)
                   (group_inv (general_linear_group complex_ring)
                      (ring_matrix_map cnj t)) = d
                 ==> group_conjugation (general_linear_group complex_ring)
                       x t =
                     group_conjugation (general_linear_group complex_ring)
                       (group_inv (general_linear_group complex_ring)
                          (ring_matrix_map Cx g))
                       (group_mul (general_linear_group complex_ring)
                          (group_inv (general_linear_group complex_ring) y)
                          (group_mul (general_linear_group complex_ring)
                             t y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:complex^2^2`; `y:complex^2^2`; `c:real^2^2`;
                `g:real^2^2`] CR_NORM_CLASS_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `d2 = group_mul (general_linear_group complex_ring)
           (group_mul (general_linear_group complex_ring)
              (group_inv (general_linear_group complex_ring)
                 (group_mul (general_linear_group complex_ring) y
                    (ring_matrix_map Cx (g:real^2^2)))) d)
           (ring_matrix_map cnj
              (group_mul (general_linear_group complex_ring) y
                 (ring_matrix_map Cx g)))` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`d2:complex^2^2`; `r:real`; `th:real`]
    CR_NORM_ROT_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:complex^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `ring_matrix_map cnj:complex^2^2->complex^2^2`;
    `d:complex^2^2`;
    `ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
               (Cx(--(sqrt r * sin(th / &2))))
               (Cx(sqrt r * cos(th / &2)))`;
    `y:complex^2^2`; `ring_matrix_map Cx (g:real^2^2)`; `t0:complex^2^2`]
   TWISTED_CONJUGATE_COMMUTING_FACTOR) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[CR_GL2C_CNJ_HOMOMORPHISM; CR_NORM_ROT_STANDARD] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(CONJUNCT1 CR_NORM_CX_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP];
    MP_TAC(SPECL [`r:real`; `th:real`] CR_TWISTED_CENTRALIZER_ROT) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]]);;

(* An element c of GL2(R) with a conjugate g^-1 c g whose image is the norm  *)
(* of some d0 is conjugate to a norm in the sense of are_matching_on.        *)

let CR_NORM_CLASS_IS_NORM = prove
 (`!(c:real^2^2) (g:real^2^2) (d0:complex^2^2).
     c IN group_carrier (general_linear_group real_ring) /\
     g IN group_carrier (general_linear_group real_ring) /\
     d0 IN group_carrier (general_linear_group complex_ring) /\
     ring_matrix_mul complex_ring d0 (ring_matrix_map cnj d0) =
     ring_matrix_map Cx (matrix_inv g ** c ** g)
     ==> ?d y. d IN group_carrier (general_linear_group complex_ring) /\
               y IN group_carrier (general_linear_group complex_ring) /\
               ring_matrix_map Cx c =
               group_mul (general_linear_group complex_ring)
                 (group_inv (general_linear_group complex_ring) y)
                 (group_mul (general_linear_group complex_ring)
                    (sigma_norm_pow (general_linear_group complex_ring)
                       (ring_matrix_map cnj) 2 d) y)`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
   (GEN_REWRITE_RULE I [group_homomorphism]
     (CONJUNCT1 CR_NORM_CX_HOMOMORPHISM))) THEN
  SUBGOAL_THEN
   `ring_matrix_map Cx (g:real^2^2) IN
    group_carrier (general_linear_group complex_ring) /\
    ring_matrix_map Cx (c:real^2^2) IN
    group_carrier (general_linear_group complex_ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`d0:complex^2^2`;
    `group_inv (general_linear_group complex_ring)
       (ring_matrix_map Cx (g:real^2^2))`] THEN
  ASM_SIMP_TAC[GROUP_INV; SIGMA_NORM_POW_2; CR_GL2C_CNJ_HOMOMORPHISM] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group complex_ring) d0
      (ring_matrix_map cnj d0) =
    group_mul (general_linear_group complex_ring)
      (group_inv (general_linear_group complex_ring)
         (ring_matrix_map Cx (g:real^2^2)))
      (group_mul (general_linear_group complex_ring)
         (ring_matrix_map Cx (c:real^2^2)) (ring_matrix_map Cx g))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP; CR_NORM_CX_CONJ];
    GROUP_TAC]);;

(* N5: a regular element conjugate to diag(a1,a2) is conjugate to a norm if  *)
(* and only if a1 and a2 are positive; an element conjugate to r rot(th) is  *)
(* always conjugate to a norm. So a regular semisimple element that is not   *)
(* conjugate to a norm is conjugate to diag(a1,a2) with a negative entry.    *)

let CR_NORM_CLASS_DIAG_EQ = prove
 (`!(c:real^2^2) (g:real^2^2) (a1:real) (a2:real).
     c IN group_carrier (general_linear_group real_ring) /\
     g IN group_carrier (general_linear_group real_ring) /\
     ~(a1 = a2) /\
     matrix_inv g ** c ** g =
     (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2)
     ==> ((?d y. d IN group_carrier (general_linear_group complex_ring) /\
                 y IN group_carrier (general_linear_group complex_ring) /\
                 ring_matrix_map Cx c =
                 group_mul (general_linear_group complex_ring)
                   (group_inv (general_linear_group complex_ring) y)
                   (group_mul (general_linear_group complex_ring)
                      (sigma_norm_pow (general_linear_group complex_ring)
                         (ring_matrix_map cnj) 2 d) y)) <=>
          &0 < a1 /\ &0 < a2)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `d:complex^2^2`
     (X_CHOOSE_THEN `y:complex^2^2` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`d:complex^2^2`; `y:complex^2^2`; `c:real^2^2`;
                  `g:real^2^2`; `a1:real`; `a2:real`] CR_NORM_CLASS_DIAG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    STRIP_TAC THEN MATCH_MP_TAC CR_NORM_CLASS_IS_NORM THEN
    MAP_EVERY EXISTS_TAC
     [`g:real^2^2`;
      `ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))`] THEN
    ASM_SIMP_TAC[CR_NORM_DIAG_STANDARD]]);;

let CR_NORM_CLASS_ROT_IS_NORM = prove
 (`!(c:real^2^2) (g:real^2^2) (r:real) (th:real).
     c IN group_carrier (general_linear_group real_ring) /\
     g IN group_carrier (general_linear_group real_ring) /\
     &0 < r /\
     matrix_inv g ** c ** g =
     (vector[vector[r * cos th; r * sin th];
             vector[--(r * sin th); r * cos th]]:real^2^2)
     ==> ?d y. d IN group_carrier (general_linear_group complex_ring) /\
               y IN group_carrier (general_linear_group complex_ring) /\
               ring_matrix_map Cx c =
               group_mul (general_linear_group complex_ring)
                 (group_inv (general_linear_group complex_ring) y)
                 (group_mul (general_linear_group complex_ring)
                    (sigma_norm_pow (general_linear_group complex_ring)
                       (ring_matrix_map cnj) 2 d) y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CR_NORM_CLASS_IS_NORM THEN
  MAP_EVERY EXISTS_TAC
   [`g:real^2^2`;
    `ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
               (Cx(--(sqrt r * sin(th / &2))))
               (Cx(sqrt r * cos(th / &2)))`] THEN
  ASM_SIMP_TAC[CR_NORM_ROT_STANDARD]);;

let CR_NORM_NOT_NORM_NORMAL_FORM = prove
 (`!c:real^2^2.
     c IN group_carrier (general_linear_group real_ring) /\
     gl2_regular_semisimple real_ring c /\
     ~(?d y. d IN group_carrier (general_linear_group complex_ring) /\
             y IN group_carrier (general_linear_group complex_ring) /\
             ring_matrix_map Cx c =
             group_mul (general_linear_group complex_ring)
               (group_inv (general_linear_group complex_ring) y)
               (group_mul (general_linear_group complex_ring)
                  (sigma_norm_pow (general_linear_group complex_ring)
                     (ring_matrix_map cnj) 2 d) y))
     ==> ?x a1 a2.
           x IN group_carrier (general_linear_group real_ring) /\
           ~(a1 * a2 = &0) /\ ~(a1 = a2) /\ (a1 < &0 \/ a2 < &0) /\
           matrix_inv x ** c ** x =
           (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2)`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(SPEC `c:real^2^2` CR_NORM_REAL_NORMAL_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `a1:real` (X_CHOOSE_THEN `a2:real` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `th:real` STRIP_ASSUME_TAC)))
  THENL
   [MP_TAC(SPECL [`c:real^2^2`; `g:real^2^2`; `a1:real`; `a2:real`]
      CR_NORM_CLASS_DIAG_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`g:real^2^2`; `a1:real`; `a2:real`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(a1 * a2 = &0)` THEN REWRITE_TAC[REAL_ENTIRE] THEN
    UNDISCH_TAC `~(&0 < a1 /\ &0 < a2)` THEN REAL_ARITH_TAC;
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC CR_NORM_CLASS_ROT_IS_NORM THEN
    MAP_EVERY EXISTS_TAC [`g:real^2^2`; `r:real`; `th:real`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* H. The boxes of the tori and the positivity of the box of GL2(R).         *)
(* ------------------------------------------------------------------------- *)

let CR_MATCHING_BOX_DIAG = prove
 (`!z:real^2^2->bool.
     {t | t IN IMAGE (ring_matrix_map Cx) z /\
          Re(t$1$1) IN real_interval[&1,exp(&1)] /\
          Re(t$2$2) IN real_interval[&1,exp(&1)]} =
     IMAGE (ring_matrix_map Cx)
       {t | t IN z /\ t$1$1 IN real_interval[&1,exp(&1)] /\
            t$2$2 IN real_interval[&1,exp(&1)]}`,
  GEN_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(!u. u IN z ==> (P((f:A->B) u) <=> Q u))
    ==> {t | t IN IMAGE f z /\ P t} = IMAGE f {u | u IN z /\ Q u}`) THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH; RE_CX]);;

let CR_MATCHING_BOX_ROT = prove
 (`!z:real^2^2->bool.
     {t | t IN IMAGE (ring_matrix_map Cx) z /\
          Re(ring_matrix_det complex_ring t) IN real_interval[&1,exp(&2)]} =
     IMAGE (ring_matrix_map Cx)
       {t | t IN z /\ det t IN real_interval[&1,exp(&2)]}`,
  GEN_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(!u. u IN z ==> (P((f:A->B) u) <=> Q u))
    ==> {t | t IN IMAGE f z /\ P t} = IMAGE f {u | u IN z /\ Q u}`) THEN
  SIMP_TAC[CR_MATRIX_DET_2; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH;
           DET_2; GSYM CX_MUL; GSYM CX_SUB; RE_CX]);;

let CR_MATCHING_BOX_R_POS = prove
 (`!mu:(real^2^2)measure_space.
     haar_measure (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) mu
     ==> &0 < measure_value mu cbd_real_box_r`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `cg:real` STRIP_ASSUME_TAC o
    MATCH_MP (INST_TYPE [`:1`,`:N`] GL2_REAL_HAAR_INTEGRAL_SPLIT_CHART)) THEN
  MP_TAC(ISPECL [`mu:(real^2^2)measure_space`; `cg:real`]
    (INST_TYPE [`:1`,`:N`] GL2_REAL_HAAR_SPLIT_BOX_MEASURE_N)) THEN
  ASM_REWRITE_TAC[GSYM cbd_real_box_r] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[PI_POS]);;

(* of data, and the two interface theorems (draft).                          *)

(* ------------------------------------------------------------------------- *)
(* Part III. Matching.                                                       *)
(*                                                                           *)
(* I. The values of the orbital integrals of a matching pair of data.        *)
(* ------------------------------------------------------------------------- *)

(* The split case of the first clause of are_matching_on.                    *)

let CR_MATCHING_VALUES_DIAG = prove
 (`!(muR:(real^2^2)measure_space) (muC:(complex^2^2)measure_space)
    (ph:complex^2^2->complex) (f:real^2^2->complex)
    (d:complex^2^2) (c:real^2^2) (y:complex^2^2) (g:real^2^2)
    (nu1:(real^2^2)measure_space) (nu2:(complex^2^2)measure_space)
    (v:complex) (v':complex) (a1:real) (a2:real).
     haar_measure (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) muR /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) muC /\
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\
     compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of
        {x | ~(ph x = vec 0)}) /\
     cbd_real_u2_bi_invariant ph /\
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       f /\
     compact_in (general_linear_topology real_ring euclideanreal)
       (general_linear_topology real_ring euclideanreal closure_of
        {x | ~(f x = vec 0)}) /\
     d IN group_carrier (general_linear_group complex_ring) /\
     c IN group_carrier (general_linear_group real_ring) /\
     y IN group_carrier (general_linear_group complex_ring) /\
     g IN group_carrier (general_linear_group real_ring) /\
     ~(a1 = a2) /\
     ring_matrix_map Cx c =
     group_mul (general_linear_group complex_ring)
       (group_inv (general_linear_group complex_ring) y)
       (group_mul (general_linear_group complex_ring)
          (sigma_norm_pow (general_linear_group complex_ring)
             (ring_matrix_map cnj) 2 d) y) /\
     matrix_inv g ** c ** g =
     (vector[vector[a1; &0]; vector[&0; a2]]:real^2^2) /\
     haar_measure
       (subgroup_generated (general_linear_group real_ring)
          (group_centralizer (general_linear_group real_ring) {c}))
       (subtopology (general_linear_topology real_ring euclideanreal)
          (group_centralizer (general_linear_group real_ring) {c})) nu1 /\
     haar_measure
       (subgroup_generated (general_linear_group complex_ring)
          {t | t IN group_carrier (general_linear_group complex_ring) /\
               group_mul (general_linear_group complex_ring)
                 (group_mul (general_linear_group complex_ring) t d)
                 (group_inv (general_linear_group complex_ring)
                    (ring_matrix_map cnj t)) = d})
       (subtopology (general_linear_topology complex_ring euclidean)
          {t | t IN group_carrier (general_linear_group complex_ring) /\
               group_mul (general_linear_group complex_ring)
                 (group_mul (general_linear_group complex_ring) t d)
                 (group_inv (general_linear_group complex_ring)
                    (ring_matrix_map cnj t)) = d}) nu2 /\
     twisted_coupled (general_linear_group complex_ring)
       (ring_matrix_map Cx) y nu1 nu2 /\
     is_twisted_orbital_integral_on (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean)
       (ring_matrix_map cnj) d muC nu2 ph v' /\
     is_orbital_integral_on (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) c muR nu1 f v
     ==> &0 < a1 /\ &0 < a2 /\
         ?n. v' = Cx(measure_value muC cbd_real_box_c / n) *
                  twisted_split_transform ph a1 a2 /
                  Cx(&4 * abs(a1 - a2)) /\
             v = Cx(measure_value muR cbd_real_box_r / n) *
                 split_transform f a1 a2 / Cx(&2 * abs(a1 - a2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:complex^2^2`; `y:complex^2^2`; `c:real^2^2`;
                `g:real^2^2`; `a1:real`; `a2:real`] CR_NORM_CLASS_DIAG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:complex^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(a1 * a2 = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group real_ring:(real^2^2)group)
      (general_linear_topology real_ring euclideanreal) /\
    left_invariant_measure (general_linear_group real_ring)
      (muR:(real^2^2)measure_space) /\
    topological_group (general_linear_group complex_ring:(complex^2^2)group)
      (general_linear_topology complex_ring euclidean) /\
    left_invariant_measure (general_linear_group complex_ring)
      (muC:(complex^2^2)measure_space)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`haar_measure (general_linear_group real_ring)
         (general_linear_topology real_ring euclideanreal)
         (muR:(real^2^2)measure_space)`;
      `haar_measure (general_linear_group complex_ring)
         (general_linear_topology complex_ring euclidean)
         (muC:(complex^2^2)measure_space)`] THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`] CR_TWISTED_CENTRALIZER_DIAG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group real_ring:(real^2^2)group`;
    `general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
    `general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `ring_matrix_map Cx:real^2^2->complex^2^2`;
    `ring_matrix_map cnj:complex^2^2->complex^2^2`;
    `muR:(real^2^2)measure_space`; `muC:(complex^2^2)measure_space`;
    `nu1:(real^2^2)measure_space`; `nu2:(complex^2^2)measure_space`;
    `c:real^2^2`; `vector[vector[a1; &0]; vector[&0; a2]]:real^2^2`;
    `g:real^2^2`; `d:complex^2^2`;
    `ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))`;
    `y:complex^2^2`; `x:complex^2^2`]
   (INST_TYPE [`:2`,`:N`; `:2`,`:M`] TWISTED_COUPLED_STANDARD_FORM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CR_NORM_CX_HOMOMORPHISM; CR_GL2C_CNJ_HOMOMORPHISM;
                 CR_NORM_DIAG_STANDARD; CR_NORM_REAL_CONJ_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu1':(real^2^2)measure_space`
   (X_CHOOSE_THEN `nu0:(complex^2^2)measure_space` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC
   `measure_value (nu1':(real^2^2)measure_space)
      {t:real^2^2 | t IN group_centralizer (general_linear_group real_ring)
                           {vector[vector[a1; &0]; vector[&0; a2]]} /\
                    t$1$1 IN real_interval[&1,exp(&1)] /\
                    t$2$2 IN real_interval[&1,exp(&1)]}` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`ph:complex^2^2->complex`;
                  `muC:(complex^2^2)measure_space`]
      GL2_COMPLEX_TWISTED_ORBITAL_INTEGRAL_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`a1:real`; `a2:real`; `nu0:(complex^2^2)measure_space`;
      `v':complex`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CR_MATCHING_BOX_DIAG] THEN
    ASM_SIMP_TAC[SUBSET_RESTRICT];
    MP_TAC(ISPECL [`f:real^2^2->complex`; `muR:(real^2^2)measure_space`]
      (REWRITE_RULE[GSYM cbd_real_box_r]
         GL2_REAL_ORBITAL_INTEGRAL_SPLIT_HALF)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`a1:real`; `a2:real`; `nu1':(real^2^2)measure_space`; `v:complex`]) THEN
    ASM_SIMP_TAC[]]);;

(* theorem and the two interface theorems (draft).                           *)

let CR_MATCHING_VALUES_ROT = prove
 (`!(muR:(real^2^2)measure_space) (muC:(complex^2^2)measure_space)
    (ph:complex^2^2->complex) (f:real^2^2->complex)
    (d:complex^2^2) (c:real^2^2) (y:complex^2^2) (g:real^2^2)
    (nu1:(real^2^2)measure_space) (nu2:(complex^2^2)measure_space)
    (v:complex) (v':complex) (r:real) (th:real).
     haar_measure (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) muR /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) muC /\
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\
     compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of
        {x | ~(ph x = vec 0)}) /\
     cbd_real_u2_bi_invariant ph /\
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       f /\
     compact_in (general_linear_topology real_ring euclideanreal)
       (general_linear_topology real_ring euclideanreal closure_of
        {x | ~(f x = vec 0)}) /\
     d IN group_carrier (general_linear_group complex_ring) /\
     c IN group_carrier (general_linear_group real_ring) /\
     y IN group_carrier (general_linear_group complex_ring) /\
     g IN group_carrier (general_linear_group real_ring) /\
     &0 < r /\ ~(sin th = &0) /\
     ring_matrix_map Cx c =
     group_mul (general_linear_group complex_ring)
       (group_inv (general_linear_group complex_ring) y)
       (group_mul (general_linear_group complex_ring)
          (sigma_norm_pow (general_linear_group complex_ring)
             (ring_matrix_map cnj) 2 d) y) /\
     matrix_inv g ** c ** g =
     (vector[vector[r * cos th; r * sin th];
             vector[--(r * sin th); r * cos th]]:real^2^2) /\
     haar_measure
       (subgroup_generated (general_linear_group real_ring)
          (group_centralizer (general_linear_group real_ring) {c}))
       (subtopology (general_linear_topology real_ring euclideanreal)
          (group_centralizer (general_linear_group real_ring) {c})) nu1 /\
     haar_measure
       (subgroup_generated (general_linear_group complex_ring)
          {t | t IN group_carrier (general_linear_group complex_ring) /\
               group_mul (general_linear_group complex_ring)
                 (group_mul (general_linear_group complex_ring) t d)
                 (group_inv (general_linear_group complex_ring)
                    (ring_matrix_map cnj t)) = d})
       (subtopology (general_linear_topology complex_ring euclidean)
          {t | t IN group_carrier (general_linear_group complex_ring) /\
               group_mul (general_linear_group complex_ring)
                 (group_mul (general_linear_group complex_ring) t d)
                 (group_inv (general_linear_group complex_ring)
                    (ring_matrix_map cnj t)) = d}) nu2 /\
     twisted_coupled (general_linear_group complex_ring)
       (ring_matrix_map Cx) y nu1 nu2 /\
     is_twisted_orbital_integral_on (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean)
       (ring_matrix_map cnj) d muC nu2 ph v' /\
     is_orbital_integral_on (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) c muR nu1 f v
     ==> ?n. v' = Cx(measure_value muC cbd_real_box_c / n) *
                  twisted_elliptic_transform ph r th /
                  Cx(&8 * sin th pow 2) /\
             v = Cx(measure_value muR cbd_real_box_r / n) *
                 elliptic_transform f r th / Cx(&4 * sin th pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:complex^2^2`; `y:complex^2^2`; `c:real^2^2`;
                `g:real^2^2`; `r:real`; `th:real`] CR_NORM_CLASS_ROT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:complex^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group real_ring:(real^2^2)group)
      (general_linear_topology real_ring euclideanreal) /\
    left_invariant_measure (general_linear_group real_ring)
      (muR:(real^2^2)measure_space) /\
    topological_group (general_linear_group complex_ring:(complex^2^2)group)
      (general_linear_topology complex_ring euclidean) /\
    left_invariant_measure (general_linear_group complex_ring)
      (muC:(complex^2^2)measure_space)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`haar_measure (general_linear_group real_ring)
         (general_linear_topology real_ring euclideanreal)
         (muR:(real^2^2)measure_space)`;
      `haar_measure (general_linear_group complex_ring)
         (general_linear_topology complex_ring euclidean)
         (muC:(complex^2^2)measure_space)`] THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_TWISTED_CENTRALIZER_ROT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group real_ring:(real^2^2)group`;
    `general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
    `general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `ring_matrix_map Cx:real^2^2->complex^2^2`;
    `ring_matrix_map cnj:complex^2^2->complex^2^2`;
    `muR:(real^2^2)measure_space`; `muC:(complex^2^2)measure_space`;
    `nu1:(real^2^2)measure_space`; `nu2:(complex^2^2)measure_space`;
    `c:real^2^2`;
    `vector[vector[r * cos th; r * sin th];
            vector[--(r * sin th); r * cos th]]:real^2^2`;
    `g:real^2^2`; `d:complex^2^2`;
    `ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
               (Cx(--(sqrt r * sin(th / &2))))
               (Cx(sqrt r * cos(th / &2)))`;
    `y:complex^2^2`; `x:complex^2^2`]
   (INST_TYPE [`:2`,`:N`; `:2`,`:M`] TWISTED_COUPLED_STANDARD_FORM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CR_NORM_CX_HOMOMORPHISM; CR_GL2C_CNJ_HOMOMORPHISM;
                 CR_NORM_ROT_STANDARD; CR_NORM_REAL_CONJ_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu1':(real^2^2)measure_space`
   (X_CHOOSE_THEN `nu0:(complex^2^2)measure_space` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC
   `measure_value (nu1':(real^2^2)measure_space)
      {t:real^2^2 | t IN group_centralizer (general_linear_group real_ring)
                           {vector[vector[r * cos th; r * sin th];
                                   vector[--(r * sin th); r * cos th]]} /\
                    det t IN real_interval[&1,exp(&2)]}` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`ph:complex^2^2->complex`;
                  `muC:(complex^2^2)measure_space`]
      GL2_COMPLEX_TWISTED_ORBITAL_INTEGRAL_ELLIPTIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`r:real`; `th:real`; `nu0:(complex^2^2)measure_space`;
      `v':complex`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CR_MATCHING_BOX_ROT] THEN
    ASM_SIMP_TAC[SUBSET_RESTRICT];
    MP_TAC(ISPECL [`f:real^2^2->complex`; `muR:(real^2^2)measure_space`]
      GL2_REAL_ORBITAL_INTEGRAL_ELLIPTIC_HALF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`r:real`; `th:real`; `nu1':(real^2^2)measure_space`; `v:complex`]) THEN
    ASM_SIMP_TAC[]]);;

(* The two cases together (the first clause of are_matching_on).             *)

let CR_MATCHING_VALUES = prove
 (`!(muR:(real^2^2)measure_space) (muC:(complex^2^2)measure_space)
    (ph:complex^2^2->complex) (f:real^2^2->complex)
    (d:complex^2^2) (c:real^2^2) (y:complex^2^2)
    (nu1:(real^2^2)measure_space) (nu2:(complex^2^2)measure_space)
    (v:complex) (v':complex).
     haar_measure (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) muR /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) muC /\
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\
     compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of
        {x | ~(ph x = vec 0)}) /\
     cbd_real_u2_bi_invariant ph /\
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       f /\
     compact_in (general_linear_topology real_ring euclideanreal)
       (general_linear_topology real_ring euclideanreal closure_of
        {x | ~(f x = vec 0)}) /\
     d IN group_carrier (general_linear_group complex_ring) /\
     c IN group_carrier (general_linear_group real_ring) /\
     gl2_regular_semisimple real_ring c /\
     y IN group_carrier (general_linear_group complex_ring) /\
     ring_matrix_map Cx c =
     group_mul (general_linear_group complex_ring)
       (group_inv (general_linear_group complex_ring) y)
       (group_mul (general_linear_group complex_ring)
          (sigma_norm_pow (general_linear_group complex_ring)
             (ring_matrix_map cnj) 2 d) y) /\
     haar_measure
       (subgroup_generated (general_linear_group real_ring)
          (group_centralizer (general_linear_group real_ring) {c}))
       (subtopology (general_linear_topology real_ring euclideanreal)
          (group_centralizer (general_linear_group real_ring) {c})) nu1 /\
     haar_measure
       (subgroup_generated (general_linear_group complex_ring)
          {t | t IN group_carrier (general_linear_group complex_ring) /\
               group_mul (general_linear_group complex_ring)
                 (group_mul (general_linear_group complex_ring) t d)
                 (group_inv (general_linear_group complex_ring)
                    (ring_matrix_map cnj t)) = d})
       (subtopology (general_linear_topology complex_ring euclidean)
          {t | t IN group_carrier (general_linear_group complex_ring) /\
               group_mul (general_linear_group complex_ring)
                 (group_mul (general_linear_group complex_ring) t d)
                 (group_inv (general_linear_group complex_ring)
                    (ring_matrix_map cnj t)) = d}) nu2 /\
     twisted_coupled (general_linear_group complex_ring)
       (ring_matrix_map Cx) y nu1 nu2 /\
     is_twisted_orbital_integral_on (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean)
       (ring_matrix_map cnj) d muC nu2 ph v' /\
     is_orbital_integral_on (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) c muR nu1 f v
     ==> (?a1 a2 n.
            &0 < a1 /\ &0 < a2 /\ ~(a1 = a2) /\
            v' = Cx(measure_value muC cbd_real_box_c / n) *
                 twisted_split_transform ph a1 a2 / Cx(&4 * abs(a1 - a2)) /\
            v = Cx(measure_value muR cbd_real_box_r / n) *
                split_transform f a1 a2 / Cx(&2 * abs(a1 - a2))) \/
         (?r th n.
            &0 < r /\ &0 < th /\ th < pi /\
            v' = Cx(measure_value muC cbd_real_box_c / n) *
                 twisted_elliptic_transform ph r th / Cx(&8 * sin th pow 2) /\
            v = Cx(measure_value muR cbd_real_box_r / n) *
                elliptic_transform f r th / Cx(&4 * sin th pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `c:real^2^2` CR_NORM_REAL_NORMAL_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `a1:real` (X_CHOOSE_THEN `a2:real` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `th:real` STRIP_ASSUME_TAC)))
  THENL
   [DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`a1:real`; `a2:real`] THEN
    MP_TAC(SPECL
     [`muR:(real^2^2)measure_space`; `muC:(complex^2^2)measure_space`;
      `ph:complex^2^2->complex`; `f:real^2^2->complex`;
      `d:complex^2^2`; `c:real^2^2`; `y:complex^2^2`; `g:real^2^2`;
      `nu1:(real^2^2)measure_space`; `nu2:(complex^2^2)measure_space`;
      `v:complex`; `v':complex`; `a1:real`; `a2:real`]
     CR_MATCHING_VALUES_DIAG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `n:real` THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`r:real`; `th:real`] THEN
    SUBGOAL_THEN `~(sin th = &0)` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
      MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`muR:(real^2^2)measure_space`; `muC:(complex^2^2)measure_space`;
      `ph:complex^2^2->complex`; `f:real^2^2->complex`;
      `d:complex^2^2`; `c:real^2^2`; `y:complex^2^2`; `g:real^2^2`;
      `nu1:(real^2^2)measure_space`; `nu2:(complex^2^2)measure_space`;
      `v:complex`; `v':complex`; `r:real`; `th:real`]
     CR_MATCHING_VALUES_ROT) THEN
    ASM_REWRITE_TAC[]]);;

(* The second clause: an orbital integral at a regular element that is not   *)
(* conjugate to a norm is one at a diagonal element with a negative entry.   *)

let CR_MATCHING_VALUES_NOT_NORM = prove
 (`!(muR:(real^2^2)measure_space) (f:real^2^2->complex) (c:real^2^2)
    (nu1:(real^2^2)measure_space) (v:complex).
     haar_measure (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) muR /\
     continuous_map (general_linear_topology real_ring euclideanreal,euclidean)
       f /\
     compact_in (general_linear_topology real_ring euclideanreal)
       (general_linear_topology real_ring euclideanreal closure_of
        {x | ~(f x = vec 0)}) /\
     c IN group_carrier (general_linear_group real_ring) /\
     gl2_regular_semisimple real_ring c /\
     ~(?d y. d IN group_carrier (general_linear_group complex_ring) /\
             y IN group_carrier (general_linear_group complex_ring) /\
             ring_matrix_map Cx c =
             group_mul (general_linear_group complex_ring)
               (group_inv (general_linear_group complex_ring) y)
               (group_mul (general_linear_group complex_ring)
                  (sigma_norm_pow (general_linear_group complex_ring)
                     (ring_matrix_map cnj) 2 d) y)) /\
     haar_measure
       (subgroup_generated (general_linear_group real_ring)
          (group_centralizer (general_linear_group real_ring) {c}))
       (subtopology (general_linear_topology real_ring euclideanreal)
          (group_centralizer (general_linear_group real_ring) {c})) nu1 /\
     is_orbital_integral_on (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) c muR nu1 f v
     ==> ?a1 a2 n.
           ~(a1 * a2 = &0) /\ ~(a1 = a2) /\ (a1 < &0 \/ a2 < &0) /\
           v = Cx(measure_value muR cbd_real_box_r / n) *
               split_transform f a1 a2 / Cx(&2 * abs(a1 - a2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `c:real^2^2` CR_NORM_NOT_NORM_NORMAL_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^2^2` (X_CHOOSE_THEN `a1:real`
   (X_CHOOSE_THEN `a2:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group real_ring:(real^2^2)group)
      (general_linear_topology real_ring euclideanreal) /\
    left_invariant_measure (general_linear_group real_ring)
      (muR:(real^2^2)measure_space)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (general_linear_group real_ring)
        (general_linear_topology real_ring euclideanreal)
        (muR:(real^2^2)measure_space)` THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group real_ring:(real^2^2)group`;
    `general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
    `muR:(real^2^2)measure_space`; `nu1:(real^2^2)measure_space`;
    `vector[vector[a1; &0]; vector[&0; a2]]:real^2^2`; `c:real^2^2`;
    `group_inv (general_linear_group real_ring) (g:real^2^2)`]
   (INST_TYPE [`:2`,`:N`] IS_ORBITAL_INTEGRAL_ON_CONJUGATE_HAAR)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> t = `matrix_inv (g:real^2^2)`))
          (concl th))) THEN
    ASM_SIMP_TAC[GSYM CR_NORM_REAL_CONJ_GROUP] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    GROUP_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`a1:real`; `a2:real`;
    `measure_value
      (pushforward_measure
        (group_conjugation (general_linear_group real_ring)
           (group_inv (general_linear_group real_ring) (g:real^2^2)))
        (group_centralizer (general_linear_group real_ring)
           {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2}) nu1)
      {t:real^2^2 | t IN group_centralizer (general_linear_group real_ring)
                         {vector[vector[a1; &0]; vector[&0; a2]]} /\
                    t$1$1 IN real_interval[&1,exp(&1)] /\
                    t$2$2 IN real_interval[&1,exp(&1)]}`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `muR:(real^2^2)measure_space`]
    (REWRITE_RULE[GSYM cbd_real_box_r]
       GL2_REAL_ORBITAL_INTEGRAL_SPLIT_HALF)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* J. The two interface theorems.                                            *)
(* ------------------------------------------------------------------------- *)

(* The constant kap = mu_C(box_c) / (2 mu_R(box_r)) in the two values.       *)

let CR_MATCHING_KAPPA = prove
 (`!(muR:(real^2^2)measure_space) (muC:(complex^2^2)measure_space)
    (n:real) (z:complex) (a:real) (b:real).
     &0 < measure_value muR cbd_real_box_r /\ ~(b = &0) /\ a = &2 * b
     ==> Cx(measure_value muC cbd_real_box_c / n) * z / Cx a =
         Cx(cbd_real_kappa muR muC) *
         (Cx(measure_value muR cbd_real_box_r / n) * z / Cx b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[cbd_real_kappa; real_div] THEN
  SPEC_TAC(`inv(n:real)`,`i:real`) THEN GEN_TAC THEN
  REWRITE_TAC[CX_MUL; CX_INV] THEN
  SUBGOAL_THEN `~(Cx(measure_value (muR:(real^2^2)measure_space)
                       cbd_real_box_r) = Cx(&0)) /\ ~(Cx b = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
    CONV_TAC COMPLEX_FIELD]);;

let CR_MATCHING_LOCAL = prove
 (`!(muR:(real^2^2)measure_space) (muC:(complex^2^2)measure_space)
    (ph:complex^2^2->complex).
     haar_measure (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) muR /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) muC /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> are_matching_on real_ring euclideanreal complex_ring euclidean
           Cx cnj 2 muC muR ph
           (\x. Cx(cbd_real_kappa muR muC) *
                (cbd_real_bc 0 ph x + cbd_real_bc 1 ph x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `su2_bi_invariant (ph:complex^2^2->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC CR_U2_IMP_SU2_BI_INVARIANT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`0`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  MP_TAC(SPECL [`1`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`cbd_real_bc 0 (ph:complex^2^2->complex)`;
                 `cbd_real_bc 1 (ph:complex^2^2->complex)`]
    SMOOTH_COMPACT_GL2R_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE o MATCH_MP
    CR_SMOOTH_COMPACT_GL2R_CONTINUOUS_MAP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_MAP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_MATCHING_BOX_R_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    (INST_TYPE [`:1`,`:N`] CR_GL2C_HAAR_IWASAWA)) THEN
  SUBGOAL_THEN `~(Cx(cbd_real_kappa muR muC) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; cbd_real_kappa] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[are_matching_on] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group real_ring:(real^2^2)group`;
      `general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
      `c:real^2^2`; `muR:(real^2^2)measure_space`;
      `nu1:(real^2^2)measure_space`;
      `\x:real^2^2. cbd_real_bc 0 (ph:complex^2^2->complex) x +
                    cbd_real_bc 1 ph x`;
      `Cx(cbd_real_kappa muR muC)`; `v:complex`]
     IS_ORBITAL_INTEGRAL_ON_COMPLEX_LMUL) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v0:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(SPECL
     [`muR:(real^2^2)measure_space`; `muC:(complex^2^2)measure_space`;
      `ph:complex^2^2->complex`;
      `\x:real^2^2. cbd_real_bc 0 (ph:complex^2^2->complex) x +
                    cbd_real_bc 1 ph x`;
      `d:complex^2^2`; `c:real^2^2`; `y:complex^2^2`;
      `nu1:(real^2^2)measure_space`; `nu2:(complex^2^2)measure_space`;
      `v0:complex`; `v':complex`] CR_MATCHING_VALUES) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `a1:real` (X_CHOOSE_THEN `a2:real`
       (X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC)))
     (X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `th:real`
       (X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `~(a1 * a2 = &0)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ]; ALL_TAC] THEN
      MP_TAC(SPEC `ph:complex^2^2->complex` CR_BC_SPLIT_SUM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`a1:real`; `a2:real`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC CR_MATCHING_KAPPA THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(a1:real = a2)` THEN REAL_ARITH_TAC;
      MP_TAC(SPEC `ph:complex^2^2->complex` CR_BC_ELLIPTIC) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`r:real`; `th:real`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `&0 < sin th pow 2` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC SIN_POS_PI THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC CR_MATCHING_KAPPA THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < sin th pow 2` THEN REAL_ARITH_TAC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group real_ring:(real^2^2)group`;
      `general_linear_topology real_ring euclideanreal:(real^2^2)topology`;
      `c:real^2^2`; `muR:(real^2^2)measure_space`;
      `nu1:(real^2^2)measure_space`;
      `\x:real^2^2. cbd_real_bc 0 (ph:complex^2^2->complex) x +
                    cbd_real_bc 1 ph x`;
      `Cx(cbd_real_kappa muR muC)`; `v:complex`]
     IS_ORBITAL_INTEGRAL_ON_COMPLEX_LMUL) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v0:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(SPECL
     [`muR:(real^2^2)measure_space`;
      `\x:real^2^2. cbd_real_bc 0 (ph:complex^2^2->complex) x +
                    cbd_real_bc 1 ph x`;
      `c:real^2^2`; `nu1:(real^2^2)measure_space`; `v0:complex`]
     CR_MATCHING_VALUES_NOT_NORM) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:real` (X_CHOOSE_THEN `a2:real`
     (X_CHOOSE_THEN `n:real` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         ASSUME_TAC)))))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `ph:complex^2^2->complex` CR_BC_SPLIT_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`a1:real`; `a2:real`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~(&0 < a1 /\ &0 < a2)` ASSUME_TAC THENL
     [UNDISCH_TAC `a1 < &0 \/ a2 < &0` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[twisted_split_transform] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; complex_div; COMPLEX_MUL_LZERO]]);;

the_interface := cbd_real_matching_saved_interface;;
