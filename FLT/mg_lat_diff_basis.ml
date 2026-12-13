(* ========================================================================= *)
(* A basis of the regular differentials of X_1(M) over the complex numbers   *)
(* whose q-expansions have real coefficients.                                *)
(*                                                                           *)
(* A real structure on a vector space V over the complex numbers is an       *)
(* additive map sg of V with sg(c x) = cnj(c) sg(x) and sg(sg x) = x. Its    *)
(* fixed vectors span V over the complex numbers, since                      *)
(*   x = (x + sg x)/2 + i ((x - sg x)/(2i)),                                 *)
(* and so V has a basis of fixed vectors                                     *)
(* (COMPLEX_MODULE_REAL_STRUCTURE_SPAN, _BASIS: for modules over             *)
(* complex_ring, no finiteness).                                             *)
(*                                                                           *)
(* The regular differentials of the function field of X_1(M) over the        *)
(* complex numbers form a complex vector space of finite dimension. The      *)
(* q-expansion om = f dj |-> f * theta(j) (modular_diff_qexp) is linear and  *)
(* injective, and with a regular differential the series with the complex    *)
(* conjugate coefficients is again the q-expansion of a regular differential *)
(* (REGULAR_DIFFERENTIALS_X1_COMPLEX_CONJUGATE). So "conjugate the           *)
(* q-coefficients" is a real structure on the regular differentials          *)
(* (REGULAR_DIFFERENTIALS_X1_COMPLEX_REAL_STRUCTURE), its fixed vectors are  *)
(* the regular differentials with real q-coefficients, and there is a finite *)
(* basis of such differentials (REGULAR_DIFFERENTIALS_X1_COMPLEX_REAL_BASIS; *)
(* indexed by the numbers below its size:                                    *)
(* REGULAR_DIFFERENTIALS_X1_REAL_BASIS).                                     *)
(*                                                                           *)
(*   COMPLEX_MODULE_CLAUSES                       modules over complex_ring  *)
(*   COMPLEX_MODULE_REAL_STRUCTURE_SPAN, _BASIS   real structures            *)
(*   LAURENT_COEFFMAP_CNJ_CNJ, _CNJ_CLAUSES       conjugation of series      *)
(*   CURVE_REGULAR_DIFFERENTIALS_SUBMODULE        general function fields    *)
(*   X1_FUNCTION_FIELD_BAR_DIFF_QEXP_RULES        rules of the q-expansion   *)
(*   X1_FUNCTION_FIELD_BAR_COMPLEX_SETTING        j is separating            *)
(*   REGULAR_DIFFERENTIALS_X1_COMPLEX_MODULE      the vector space           *)
(*   REGULAR_DIFFERENTIALS_X1_COMPLEX_REAL_STRUCTURE                         *)
(*   REGULAR_DIFFERENTIALS_X1_COMPLEX_REAL_BASIS, .._X1_REAL_BASIS           *)
(* ========================================================================= *)

let mg_lat_diff_basis_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_diff_tensor.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvedifflifts.ml";;
type_invention_error := false;;
needs "FLT/curvebcliesover.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/heckelocal.ml";;
type_invention_error := false;;
needs "FLT/heckereduced.ml";;
type_invention_error := false;;
needs "FLT/tensorreduced.ml";;
type_invention_error := false;;
needs "FLT/curveconstfieldext.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvepic0diff.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_lat_real.ml";;
type_invention_error := true;;

let mg_lat_diff_basis_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgld_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mgld_lc",
 `:((1->num)->complex)#((1->num)->complex)->bool`);;
new_type_abbrev("mgld_dc",`:(mgld_lc->mgld_lc)->bool`);;
new_type_abbrev("mgld_km",
 `:(mgld_dc group)#(mgld_lc->mgld_dc->mgld_dc)`);;

(* ------------------------------------------------------------------------- *)
(* Modules over the complex numbers. The module laws with the operations of  *)
(* the complex numbers written out, the two laws on sums and products of     *)
(* scalars oriented so that they collect scalars.                            *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_MODULE_CLAUSES = prove
 (`!(G:A group) (e:complex->A->A).
        module complex_ring (G,e)
        ==> abelian_group G /\
            (!a x. x IN group_carrier G ==> e a x IN group_carrier G) /\
            (!a x y. x IN group_carrier G /\ y IN group_carrier G
                     ==> e a (group_mul G x y) =
                         group_mul G (e a x) (e a y)) /\
            (!a b x. x IN group_carrier G
                     ==> group_mul G (e a x) (e b x) = e (a + b) x) /\
            (!a b x. x IN group_carrier G ==> e a (e b x) = e (a * b) x) /\
            (!x. x IN group_carrier G ==> e (Cx(&1)) x = x) /\
            (!x. x IN group_carrier G ==> e (Cx(&0)) x = group_id G)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_0_SMUL) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_def]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Complex vector spaces. A real structure sg on a module over the complex   *)
(* numbers: sg is additive, sg(c x) = cnj(c) sg(x) and sg(sg x) = x. The     *)
(* fixed vectors of sg span the module: with y = sg x and h = 1/2, the       *)
(* vectors h x + h y and -(i h) x + (i h) y are fixed, and x is the first    *)
(* plus i times the second.                                                  *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_MODULE_REAL_STRUCTURE_SPAN = prove
 (`!(G:A group) (e:complex->A->A) sg.
        module complex_ring (G,e) /\
        (!x. x IN group_carrier G ==> sg x IN group_carrier G) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> sg (group_mul G x y) = group_mul G (sg x) (sg y)) /\
        (!c x. x IN group_carrier G ==> sg (e c x) = e (cnj c) (sg x)) /\
        (!x. x IN group_carrier G ==> sg (sg x) = x)
        ==> module_span complex_ring (G,e)
              {x | x IN group_carrier G /\ sg x = x} =
            group_carrier G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `(G:A group,(e:complex->A->A))`;
                 `{x:A | x IN group_carrier G /\ sg x = x}`]
    SUBMODULE_MODULE_SPAN) THEN
  MP_TAC(ISPECL [`complex_ring`; `G:A group`; `e:complex->A->A`;
                 `{x:A | x IN group_carrier G /\ sg x = x}`]
    MODULE_SPAN_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`module_span complex_ring (G:A group,(e:complex->A->A))
              {x | x IN group_carrier G /\ sg x = x}`,`sp:A->bool`) THEN
  GEN_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "fix") THEN
  REWRITE_TAC[submodule; subgroup_of; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "mul" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
   (LABEL_TAC "smul")) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_MODULE_CLAUSES) THEN
  DISCH_THEN(fun cl ->
    let cls = CONJUNCTS cl in
    let ab = el 0 cls and sm = el 1 cls and sadd = el 2 cls
    and addS = el 3 cls and mulS = el 4 cls and oneS = el 5 cls
    and zeroS = el 6 cls in
    SUBGOAL_THEN `?y:A. y IN group_carrier G /\ sg x = y /\ sg y = x`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `(sg:A->A) x` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. group_mul G ((e:complex->A->A) (cnj b) x) (e b y) IN sp`
    (LABEL_TAC "mem") THENL
     [GEN_TAC THEN USE_THEN "fix" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; sm; CNJ_CNJ] THEN
      MATCH_MP_TAC(REWRITE_RULE[abelian_group] ab) THEN ASM_SIMP_TAC[sm];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `x:A =
      group_mul G
       (group_mul G (e (cnj(Cx(&1 / &2))) x) (e (Cx(&1 / &2)) y))
       (e ii (group_mul G (e (cnj(ii * Cx(&1 / &2))) x)
                          (e (ii * Cx(&1 / &2)) y)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[sadd; sm; mulS] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_MUL_MUL_SWAP o
        lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[sm; ab]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[addS] THEN
      SUBGOAL_THEN
       `cnj(Cx(&1 / &2)) + ii * cnj(ii * Cx(&1 / &2)) = Cx(&1) /\
        Cx(&1 / &2) + ii * ii * Cx(&1 / &2) = Cx(&0)`
       (fun th -> REWRITE_TAC[th])
      THENL
       [REWRITE_TAC[CNJ_MUL; CNJ_II; CNJ_CX] THEN CONV_TAC COMPLEX_RING;
        ASM_SIMP_TAC[oneS; zeroS; GROUP_MUL_RID]];
      USE_THEN "mul" MATCH_MP_TAC THEN CONJ_TAC THENL
       [ALL_TAC; USE_THEN "smul" MATCH_MP_TAC] THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th])]));;

let COMPLEX_MODULE_REAL_STRUCTURE_BASIS = prove
 (`!(G:A group) (e:complex->A->A) sg.
        module complex_ring (G,e) /\
        (!x. x IN group_carrier G ==> sg x IN group_carrier G) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> sg (group_mul G x y) = group_mul G (sg x) (sg y)) /\
        (!c x. x IN group_carrier G ==> sg (e c x) = e (cnj c) (sg x)) /\
        (!x. x IN group_carrier G ==> sg (sg x) = x)
        ==> ?b. b SUBSET {x | x IN group_carrier G /\ sg x = x} /\
                module_basis complex_ring (G,e) b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPANNING_CONTAINS_BASIS THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_MODULE_REAL_STRUCTURE_SPAN THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Conjugating the coefficients of a complex Laurent series twice gives the  *)
(* series back.                                                              *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_CNJ_CNJ = prove
 (`!z. z IN ring_carrier(laurent_field complex_ring)
       ==> laurent_coeffmap (complex_ring,complex_ring) cnj
            (laurent_coeffmap (complex_ring,complex_ring) cnj z) = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `complex_ring` THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_COMPLEX_RING; RING_HOMOMORPHISM_CNJ;
               CNJ_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* General function fields (CURVE_REGULAR_DIFFS_SUBMODULE of                 *)
(* FLT/curvekahler.ml in terms of the set curve_regular_differentials):      *)
(* the regular differentials are a subspace over the field of constants.     *)
(* ------------------------------------------------------------------------- *)

let CURVE_REGULAR_DIFFERENTIALS_SUBMODULE = prove
 (`!k l (h:A->B).
        field_extension (k,l) h
        ==> submodule k
             (FST(kahler_module (k,l) h),
              \c y. SND(kahler_module (k,l) h) (h c) y)
             (curve_regular_differentials (k,l) h)`,
  REWRITE_TAC[curve_regular_differentials; CURVE_REGULAR_DIFFS_SUBMODULE]);;

(* ------------------------------------------------------------------------- *)
(* The function field of X_1(M) over the complex numbers: the instance of    *)
(* X1_FUNCTION_FIELD_BAR_JQ_SETTING (it is a field extension of the complex  *)
(* numbers by the constants and a subfield of the Laurent series; j lies in  *)
(* it, is transcendental, and the field is separable over C(j)).             *)
(* ------------------------------------------------------------------------- *)

let X1_FUNCTION_FIELD_BAR_COMPLEX_SETTING = prove
 (`!M. ~(M = 0)
       ==> field_extension
            (complex_ring,x1_function_field_bar complex_ring Cx M)
            (laurent_const complex_ring) /\
           ring_homomorphism
            (x1_function_field_bar complex_ring Cx M,
             laurent_field complex_ring) I /\
           modular_jq complex_ring IN
           ring_carrier(x1_function_field_bar complex_ring Cx M) /\
           transcendental_over
            (complex_ring,x1_function_field_bar complex_ring Cx M)
            (laurent_const complex_ring) (modular_jq complex_ring) /\
           separable_extension
            (subfield_generated (x1_function_field_bar complex_ring Cx M)
              (modular_jq complex_ring INSERT
               IMAGE (laurent_const complex_ring)
                     (ring_carrier complex_ring)),
             x1_function_field_bar complex_ring Cx M) I`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC X1_FUNCTION_FIELD_BAR_JQ_SETTING THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING;
                  RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX]);;

(* ------------------------------------------------------------------------- *)
(* The regular differentials of X_1(M) over the complex numbers as a vector  *)
(* space: the differentials are a module over the complex numbers through    *)
(* the constants, the regular ones are a subspace, the module they generate  *)
(* is that subspace with the same operations, and it is finitely generated   *)
(* (CURVE_REGULAR_DIFFERENTIALS_DIMENSION of FLT/curvekahlerrr.ml).          *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_COMPLEX_MODULE = prove
 (`!M. ~(M = 0)
       ==> module complex_ring
            (FST(kahler_module
                  (complex_ring,x1_function_field_bar complex_ring Cx M)
                  (laurent_const complex_ring)),
             \c y. SND(kahler_module
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring))
                      (laurent_const complex_ring c) y) /\
           submodule complex_ring
            (FST(kahler_module
                  (complex_ring,x1_function_field_bar complex_ring Cx M)
                  (laurent_const complex_ring)),
             \c y. SND(kahler_module
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring))
                      (laurent_const complex_ring c) y)
            (curve_regular_differentials
              (complex_ring,x1_function_field_bar complex_ring Cx M)
              (laurent_const complex_ring)) /\
           submodule_generated complex_ring
            (FST(kahler_module
                  (complex_ring,x1_function_field_bar complex_ring Cx M)
                  (laurent_const complex_ring)),
             \c y. SND(kahler_module
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring))
                      (laurent_const complex_ring c) y)
            (curve_regular_differentials
              (complex_ring,x1_function_field_bar complex_ring Cx M)
              (laurent_const complex_ring)) =
           (subgroup_generated
             (FST(kahler_module
                   (complex_ring,x1_function_field_bar complex_ring Cx M)
                   (laurent_const complex_ring)))
             (curve_regular_differentials
               (complex_ring,x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring)),
            \c y. SND(kahler_module
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring))
                     (laurent_const complex_ring c) y) /\
           module complex_ring
            (subgroup_generated
              (FST(kahler_module
                    (complex_ring,x1_function_field_bar complex_ring Cx M)
                    (laurent_const complex_ring)))
              (curve_regular_differentials
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring)),
             \c y. SND(kahler_module
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring))
                      (laurent_const complex_ring c) y) /\
           group_carrier
            (subgroup_generated
              (FST(kahler_module
                    (complex_ring,x1_function_field_bar complex_ring Cx M)
                    (laurent_const complex_ring)))
              (curve_regular_differentials
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))) =
           curve_regular_differentials
            (complex_ring,x1_function_field_bar complex_ring Cx M)
            (laurent_const complex_ring) /\
           finitely_generated_module complex_ring
            (subgroup_generated
              (FST(kahler_module
                    (complex_ring,x1_function_field_bar complex_ring Cx M)
                    (laurent_const complex_ring)))
              (curve_regular_differentials
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring)),
             \c y. SND(kahler_module
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring))
                      (laurent_const complex_ring c) y)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `M:num` X1_FUNCTION_FIELD_BAR_COMPLEX_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `x1_function_field_bar complex_ring Cx M`;
    `laurent_const complex_ring`] CURVE_REGULAR_DIFFERENTIALS_DIMENSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                 ESS_FINITE_TYPE_X1_FUNCTION_FIELD_BAR;
                 IS_CURVE_OVER_X1_FUNCTION_FIELD_BAR;
                 HAS_CANONICAL_DIVISOR_X1_FUNCTION_FIELD_BAR;
                 FIELD_COMPLEX_RING; RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[GSYM curve_regular_differentials] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `x1_function_field_bar complex_ring Cx M`;
    `laurent_const complex_ring`] CURVE_REGULAR_DIFFERENTIALS_SUBMODULE) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `x1_function_field_bar complex_ring Cx M`;
    `laurent_const complex_ring`] KAHLER_MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `KG = FST(kahler_module
              (complex_ring,x1_function_field_bar complex_ring Cx M)
              (laurent_const complex_ring))` THEN
  ABBREV_TAC
   `e = \c y. SND(kahler_module
                   (complex_ring,x1_function_field_bar complex_ring Cx M)
                   (laurent_const complex_ring))
                 (laurent_const complex_ring c) y` THEN
  ABBREV_TAC
   `Om = curve_regular_differentials
          (complex_ring,x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module_span complex_ring (KG:mgld_dc group,e) Om = Om`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule_generated complex_ring (KG:mgld_dc group,e) Om =
    (subgroup_generated KG Om,e)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
  THENL [ASM_REWRITE_TAC[submodule_generated]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]]);;

(* ------------------------------------------------------------------------- *)
(* The rules of the q-expansion of differentials of X_1(M) over every field  *)
(* k with a homomorphism from the rationals: values in the Laurent series,   *)
(* additive, linear over the constants, zero at zero, injective (the rules   *)
(* MODULAR_DIFF_QEXP_IN_CARRIER, _ADD, _SMUL, _ZERO, _INJECTIVE at the field *)
(* of X_1(M), by X1_FUNCTION_FIELD_BAR_JQ_SETTING).                          *)
(* ------------------------------------------------------------------------- *)

let X1_FUNCTION_FIELD_BAR_DIFF_QEXP_RULES = prove
 (`!(k:B ring) (h:real->B) M.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0)
        ==> (!om. om IN group_carrier
                         (FST(kahler_module (k,x1_function_field_bar k h M)
                                            (laurent_const k)))
                  ==> modular_diff_qexp k (x1_function_field_bar k h M) om IN
                      ring_carrier(laurent_field k)) /\
            (!om om'.
                  om IN group_carrier
                         (FST(kahler_module (k,x1_function_field_bar k h M)
                                            (laurent_const k))) /\
                  om' IN group_carrier
                          (FST(kahler_module (k,x1_function_field_bar k h M)
                                             (laurent_const k)))
                  ==> modular_diff_qexp k (x1_function_field_bar k h M)
                       (group_mul
                         (FST(kahler_module (k,x1_function_field_bar k h M)
                                            (laurent_const k))) om om') =
                      ring_add (laurent_field k)
                       (modular_diff_qexp k (x1_function_field_bar k h M) om)
                       (modular_diff_qexp k (x1_function_field_bar k h M)
                         om')) /\
            (!c om.
                  c IN ring_carrier k /\
                  om IN group_carrier
                         (FST(kahler_module (k,x1_function_field_bar k h M)
                                            (laurent_const k)))
                  ==> modular_diff_qexp k (x1_function_field_bar k h M)
                       (SND(kahler_module (k,x1_function_field_bar k h M)
                                          (laurent_const k))
                           (laurent_const k c) om) =
                      ring_mul (laurent_field k) (laurent_const k c)
                       (modular_diff_qexp k (x1_function_field_bar k h M)
                         om)) /\
            modular_diff_qexp k (x1_function_field_bar k h M)
             (group_id
               (FST(kahler_module (k,x1_function_field_bar k h M)
                                  (laurent_const k)))) =
            ring_0 (laurent_field k) /\
            (!om om'.
                  om IN group_carrier
                         (FST(kahler_module (k,x1_function_field_bar k h M)
                                            (laurent_const k))) /\
                  om' IN group_carrier
                          (FST(kahler_module (k,x1_function_field_bar k h M)
                                             (laurent_const k))) /\
                  modular_diff_qexp k (x1_function_field_bar k h M) om =
                  modular_diff_qexp k (x1_function_field_bar k h M) om'
                  ==> om = om')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_JQ_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `fl = x1_function_field_bar (k:B ring) h M` THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_DIFF_QEXP_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_DIFF_QEXP_ADD THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_DIFF_QEXP_SMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:B ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    MATCH_MP_TAC MODULAR_DIFF_QEXP_ZERO THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_DIFF_QEXP_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`k:B ring`; `fl:mgld_lb ring`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The conjugation of the coefficients of complex Laurent series is a ring   *)
(* homomorphism, conjugates the constants, is an involution and acts on the  *)
(* coefficients by cnj.                                                      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_CNJ_CLAUSES = prove
 (`ring_homomorphism
    (laurent_field complex_ring,laurent_field complex_ring)
    (laurent_coeffmap (complex_ring,complex_ring) cnj) /\
   (!c. laurent_const complex_ring c IN
        ring_carrier(laurent_field complex_ring) /\
        laurent_coeffmap (complex_ring,complex_ring) cnj
         (laurent_const complex_ring c) =
        laurent_const complex_ring (cnj c)) /\
   (!z. z IN ring_carrier(laurent_field complex_ring)
        ==> laurent_coeffmap (complex_ring,complex_ring) cnj z IN
            ring_carrier(laurent_field complex_ring) /\
            laurent_coeffmap (complex_ring,complex_ring) cnj
             (laurent_coeffmap (complex_ring,complex_ring) cnj z) = z /\
            (!i. laurent_coeff complex_ring i
                  (laurent_coeffmap (complex_ring,complex_ring) cnj z) =
                 cnj(laurent_coeff complex_ring i z)))`,
  SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; FIELD_COMPLEX_RING;
           RING_HOMOMORPHISM_CNJ; LAURENT_COEFFMAP_CONST; LAURENT_CONST;
           COMPLEX_RING_CLAUSES; IN_UNIV; LAURENT_COEFFMAP;
           LAURENT_COEFFMAP_CNJ_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* The real structure of the regular differentials of X_1(M) over the        *)
(* complex numbers: a map sg of the regular differentials that conjugates    *)
(* the coefficients of the q-expansion; it is additive, semilinear over the  *)
(* complex conjugation and an involution. (It is determined by its           *)
(* q-expansions, the q-expansion being injective, and its properties are     *)
(* those of the conjugation of the coefficients of Laurent series.)          *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_COMPLEX_REAL_STRUCTURE = prove
 (`!M. ~(M = 0)
       ==> ?sg. (!om. om IN curve_regular_differentials
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring)
                      ==> sg om IN curve_regular_differentials
                                    (complex_ring,
                                     x1_function_field_bar complex_ring Cx M)
                                    (laurent_const complex_ring) /\
                          modular_diff_qexp complex_ring
                           (x1_function_field_bar complex_ring Cx M) (sg om) =
                          laurent_coeffmap (complex_ring,complex_ring) cnj
                           (modular_diff_qexp complex_ring
                             (x1_function_field_bar complex_ring Cx M) om)) /\
                (!om om'.
                      om IN curve_regular_differentials
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring) /\
                      om' IN curve_regular_differentials
                              (complex_ring,
                               x1_function_field_bar complex_ring Cx M)
                              (laurent_const complex_ring)
                      ==> sg (group_mul
                               (FST(kahler_module
                                 (complex_ring,
                                  x1_function_field_bar complex_ring Cx M)
                                 (laurent_const complex_ring))) om om') =
                          group_mul
                           (FST(kahler_module
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring)))
                           (sg om) (sg om')) /\
                (!c om.
                      om IN curve_regular_differentials
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring)
                      ==> sg (SND(kahler_module
                                (complex_ring,
                                 x1_function_field_bar complex_ring Cx M)
                                (laurent_const complex_ring))
                               (laurent_const complex_ring c) om) =
                          SND(kahler_module
                               (complex_ring,
                                x1_function_field_bar complex_ring Cx M)
                               (laurent_const complex_ring))
                             (laurent_const complex_ring (cnj c)) (sg om)) /\
                (!om. om IN curve_regular_differentials
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring)
                      ==> sg (sg om) = om)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC LAURENT_COEFFMAP_CNJ_CLAUSES THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    X1_FUNCTION_FIELD_BAR_DIFF_QEXP_RULES) THEN
  MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_COMPLEX_MODULE) THEN
  MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_COMPLEX_CONJUGATE) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX;
                  COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ABBREV_TAC `FC = x1_function_field_bar complex_ring Cx M` THEN
  ABBREV_TAC
   `KM = kahler_module (complex_ring,FC:mgld_lc ring)
                       (laurent_const complex_ring)` THEN
  ABBREV_TAC
   `Om = curve_regular_differentials (complex_ring,FC:mgld_lc ring)
                                     (laurent_const complex_ring)` THEN
  ABBREV_TAC `qe = modular_diff_qexp complex_ring (FC:mgld_lc ring)` THEN
  ABBREV_TAC `cj = laurent_coeffmap (complex_ring,complex_ring) cnj` THEN
  ABBREV_TAC `Lf = laurent_field complex_ring` THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `sg:mgld_dc->mgld_dc` THEN DISCH_THEN(LABEL_TAC "sg") THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[submodule; subgroup_of; COMPLEX_RING_CLAUSES; IN_UNIV;
              SUBSET] THEN
  STRIP_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l] THEN MP_TAC(el 4 l)) THEN
  DISCH_THEN(fun qinj ->
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `sg:mgld_dc->mgld_dc` THEN
    SUBGOAL_THEN
     `!om:mgld_dc.
          om IN Om
          ==> om IN group_carrier(FST(KM:mgld_km)) /\
              sg om IN Om /\ sg om IN group_carrier(FST KM) /\
              qe om IN ring_carrier(Lf:mgld_lc ring) /\
              qe (sg om) = cj (qe om)`
    (LABEL_TAC "basic") THENL
     [X_GEN_TAC `om:mgld_dc` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`om:mgld_dc`; `om':mgld_dc`] THEN STRIP_TAC THEN
      MATCH_MP_TAC qinj THEN
      USE_THEN "basic" (fun th ->
        MP_TAC(SPEC `om:mgld_dc` th) THEN MP_TAC(SPEC `om':mgld_dc` th) THEN
        MP_TAC(SPEC `group_mul (FST(KM:mgld_km)) om om'` th)) THEN
      ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GROUP_MUL; MATCH_MP RING_HOMOMORPHISM_ADD th]);
      MAP_EVERY X_GEN_TAC [`c:complex`; `om:mgld_dc`] THEN DISCH_TAC THEN
      MATCH_MP_TAC qinj THEN
      USE_THEN "basic" (fun th ->
        MP_TAC(SPEC `om:mgld_dc` th) THEN
        MP_TAC(SPEC `SND(KM:mgld_km) (laurent_const complex_ring c) om`
                    th) THEN
        MP_TAC(SPEC `SND(KM:mgld_km) (laurent_const complex_ring (cnj c))
                        ((sg:mgld_dc->mgld_dc) om)` th)) THEN
      ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
      X_GEN_TAC `om:mgld_dc` THEN DISCH_TAC THEN MATCH_MP_TAC qinj THEN
      USE_THEN "basic" (fun th ->
        MP_TAC(SPEC `om:mgld_dc` th) THEN
        MP_TAC(SPEC `(sg:mgld_dc->mgld_dc) om` th)) THEN
      ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* A finite basis of the regular differentials of X_1(M) over the complex    *)
(* numbers that consists of differentials with real q-coefficients: a basis  *)
(* of fixed vectors of the real structure. It is finite because the space is *)
(* finitely generated.                                                       *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_COMPLEX_REAL_BASIS = prove
 (`!M. ~(M = 0)
       ==> ?bs. FINITE bs /\
                (!om. om IN bs
                      ==> om IN curve_regular_differentials
                                 (complex_ring,
                                  x1_function_field_bar complex_ring Cx M)
                                 (laurent_const complex_ring) /\
                          laurent_coeffmap (complex_ring,complex_ring) cnj
                           (modular_diff_qexp complex_ring
                             (x1_function_field_bar complex_ring Cx M) om) =
                          modular_diff_qexp complex_ring
                           (x1_function_field_bar complex_ring Cx M) om) /\
                module_basis complex_ring
                 (submodule_generated complex_ring
                   (FST(kahler_module
                         (complex_ring,
                          x1_function_field_bar complex_ring Cx M)
                         (laurent_const complex_ring)),
                    \c y. SND(kahler_module
                               (complex_ring,
                                x1_function_field_bar complex_ring Cx M)
                               (laurent_const complex_ring))
                             (laurent_const complex_ring c) y)
                   (curve_regular_differentials
                     (complex_ring,x1_function_field_bar complex_ring Cx M)
                     (laurent_const complex_ring)))
                 bs`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_COMPLEX_REAL_STRUCTURE) THEN
  MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_COMPLEX_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `FC = x1_function_field_bar complex_ring Cx M` THEN
  ABBREV_TAC
   `KM = kahler_module (complex_ring,FC:mgld_lc ring)
                       (laurent_const complex_ring)` THEN
  ABBREV_TAC
   `Om = curve_regular_differentials (complex_ring,FC:mgld_lc ring)
                                     (laurent_const complex_ring)` THEN
  STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:mgld_dc->mgld_dc` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (FST(KM:mgld_km)) Om`;
    `\c y. SND(KM:mgld_km) (laurent_const complex_ring c) y`;
    `sg:mgld_dc->mgld_dc`] COMPLEX_MODULE_REAL_STRUCTURE_BASIS) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:mgld_dc->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `bs:mgld_dc->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `subgroup_generated (FST(KM:mgld_km)) Om`;
      `\c y. SND(KM:mgld_km) (laurent_const complex_ring c) y`]
     FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(X_CHOOSE_THEN `bs':mgld_dc->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`complex_ring`; `subgroup_generated (FST(KM:mgld_km)) Om`;
      `\c y. SND(KM:mgld_km) (laurent_const complex_ring c) y`;
      `bs:mgld_dc->bool`; `bs':mgld_dc->bool`] MODULE_BASES_CARD_EQ) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CARD_FINITE_CONG) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `om:mgld_dc` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `om:mgld_dc` o
      GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same basis indexed by the numbers below its size, in the form in      *)
(* which the period theorems of FLT/curveperiods.ml take a basis of the      *)
(* regular differentials (CURVE_PERIOD_LATTICE_REAL_SPAN).                   *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_REAL_BASIS = prove
 (`!M. ~(M = 0)
      ==> ?n (b:num->((((1->num)->complex)#((1->num)->complex)->bool)->
                 (((1->num)->complex)#((1->num)->complex)->bool))->bool).
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring)),
            \c y. SND(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))
                    (laurent_const complex_ring c) y)
           (curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)))
         (IMAGE b {i | i < n}) /\
        (!i. i < n
             ==> laurent_coeffmap (complex_ring,complex_ring) cnj
                  (modular_diff_qexp complex_ring
                (x1_function_field_bar complex_ring Cx M) (b i)) =
                 modular_diff_qexp complex_ring
                (x1_function_field_bar complex_ring Cx M) (b i))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    REGULAR_DIFFERENTIALS_X1_COMPLEX_REAL_BASIS) THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:mgld_dc->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`bs:mgld_dc->bool`; `CARD(bs:mgld_dc->bool)`]
    HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
  ABBREV_TAC `n = CARD(bs:mgld_dc->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->mgld_dc`
   (CONJUNCTS_THEN2 (LABEL_TAC "in") (LABEL_TAC "uniq"))) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `b:num->mgld_dc`] THEN
  SUBGOAL_THEN `IMAGE (b:num->mgld_dc) {i | i < n} = bs` SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:mgld_dc` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN USE_THEN "uniq" (MP_TAC o SPEC `x:mgld_dc`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "uniq" (MP_TAC o SPEC `(b:num->mgld_dc) j`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

remove_type_abbrev "mgld_lb";;
remove_type_abbrev "mgld_lc";;
remove_type_abbrev "mgld_dc";;
remove_type_abbrev "mgld_km";;
the_interface := mg_lat_diff_basis_saved_interface;;
type_invention_error := mg_lat_diff_basis_saved_tie;;
