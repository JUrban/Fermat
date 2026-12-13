(* ========================================================================= *)
(* The Hecke correspondences of X_1(M) over the complex numbers on the real  *)
(* torus of the degree 0 divisor classes.                                    *)
(*                                                                           *)
(* A regular differential of a curve has coordinates in a basis of the       *)
(* regular differentials (CURVE_REGULAR_DIFFERENTIALS_COORDINATES, from      *)
(* MODULE_BASIS_SUBMODULE_COORDINATES). For a prime l (any nonzero l) the    *)
(* two maps hecke_beta_one_bar and hecke_alpha_one_bar from the function     *)
(* field of X_1(M) to the one of the upper curve satisfy over the complex    *)
(* numbers the hypotheses of the theorems on correspondences                 *)
(* (X1_COMPLEX_HECKE_FIELDS). So the correspondence has a matrix sm on a     *)
(* basis b of the regular differentials (X1_COMPLEX_HECKE_DIFFERENTIAL_      *)
(* MATRIX), and the Hecke map on the classes acts on the torus by an integer *)
(* matrix N with lb x * sm = sum_y N x y * lb y                              *)
(* (X1_COMPLEX_HECKE_INTEGER_MATRIX).                                        *)
(* ========================================================================= *)

let mg_lat_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_xone.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/curveconstlspace.ml";;
needs "FLT/curveconstgenus.ml";;
needs "FLT/curveconstdiff.ml";;
needs "FLT/curvecorrdiff.ml";;
needs "FLT/curvecorrabel.ml";;
needs "FLT/mg_lat_corr.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ecjinv.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/jonediamondcomm.ml";;
needs "FLT/modcurve_basechangediv.ml";;
needs "FLT/modcurve_laurentindep.ml";;
needs "FLT/modcurve_laurentfamily.ml";;
needs "FLT/modcurve_basechangeauto.ml";;
needs "FLT/mf_levelaut.ml";;
needs "FLT/modcurve_relrank.ml";;
needs "FLT/modcurve_degreebc.ml";;
needs "FLT/cohlevel.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_gamma0counts.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/fibreproducts.ml";;
needs "FLT/exterior.ml";;
needs "FLT/twochart.ml";;
needs "FLT/mf_levelhgauss.ml";;
needs "FLT/mf_gammahhecke.ml";;
needs "FLT/modcurve_hauptmodul.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_zcyclo.ml";;
needs "FLT/mf_wpqexp.ml";;
needs "FLT/mf_levelnstruct.ml";;
needs "FLT/mf_wptorsqn.ml";;
needs "FLT/mf_frickeint.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_levelfraction.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_heckeintegral.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/mf_wptorspkg.ml";;
needs "FLT/mf_frickeorbit.ml";;
needs "FLT/mf_qcoeffwidth.ml";;
needs "FLT/holomorphic_monicrel.ml";;
needs "FLT/uhp_monicrel.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_gamma0funfield.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/mf_levelfracstable.ml";;
needs "FLT/mf_sigmatransport.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/mf_hextheta.ml";;
needs "FLT/mf_hextheta2.ml";;
needs "FLT/mf_levelonesmall.ml";;
needs "FLT/mf_ratslash.ml";;
needs "FLT/algclosedautomorphism.ml";;
needs "FLT/mf_twistflat.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "FLT/mf_xhqexpratio.ml";;
needs "FLT/jonehecke_comm.ml";;
needs "FLT/jonediamondaut.ml";;
needs "FLT/ecdivpoly.ml";;
needs "FLT/ecedsnet.ml";;
needs "FLT/ecdivmul.ml";;
needs "FLT/ecdivtors.ml";;
needs "FLT/ecdivdeg.ml";;
needs "FLT/ecsupersingj.ml";;
needs "FLT/mf_fldefs.ml";;
needs "FLT/curvebifibre.ml";;
needs "FLT/curvecorrdegree.ml";;
needs "FLT/jonehecke_opcomm.ml";;
needs "FLT/xhhecke.ml";;
needs "FLT/xhoperators.ml";;
needs "FLT/xhdiamondcomm.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ops_inputs.ml";;
type_invention_error := true;;

let mg_lat_hecke_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mghk_lc",`:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* Coordinates in a basis of a submodule.                                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_SUBMODULE_COORDINATES = prove
 (`!r (G:B group) (e:A->B->B) s (b:K->B) u z.
        module r (G,e) /\ submodule r (G,e) s /\ FINITE u /\
        module_basis r (submodule_generated r (G,e) s) (IMAGE b u) /\
        z IN s
        ==> ?c. z = group_sum G u (\i. e (c i) (b i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let md,t1 = CONJ_PAIR th in
  let sm,t2 = CONJ_PAIR t1 in
  let fu,t3 = CONJ_PAIR t2 in
  let bas,zs = CONJ_PAIR t3 in
  let eq = REWRITE_RULE[FST; SND]
   (MATCH_MP SUBMODULE_GENERATED_OF_SUBMODULE (CONJ md sm)) in
  let md' = REWRITE_RULE[eq]
   (SPEC `s:B->bool` (MATCH_MP MODULE_SUBMODULE_GENERATED md)) in
  let bas' = REWRITE_RULE[eq] bas in
  let sg,smul = CONJ_PAIR(REWRITE_RULE[submodule] sm) in
  let car = MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP sg in
  let spn = CONJUNCT2(REWRITE_RULE[module_basis] bas') in
  let bs = REWRITE_RULE[car; SUBSET; FORALL_IN_IMAGE]
   (MATCH_MP MODULE_BASIS_SUBSET bas') in
  let ab = MATCH_MP MODULE_IMP_ABELIAN_GROUP md in
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated G (s:B->bool)`; `e:A->B->B`;
    `b:K->B`; `u:K->bool`; `z:B`] MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL) THEN
  ANTS_TAC THENL [REWRITE_TAC[md'; spn; car; zs; bs]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:K->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  EXISTS_TAC `c:K->A` THEN
  MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN
  REWRITE_TAC[fu; sg; ab] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  MATCH_MP_TAC smul THEN ASM_SIMP_TAC[bs]));;

(* ------------------------------------------------------------------------- *)
(* Coordinates of a regular differential in a basis of the regular           *)
(* differentials.                                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_REGULAR_DIFFERENTIALS_COORDINATES = prove
 (`!k l (h:A->B) (n:num) (b:num->(B->B)->bool) z.
        field_extension (k,l) h /\
        module_basis k
         (submodule_generated k
           (FST(kahler_module (k,l) h),
            \c y. SND(kahler_module (k,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (k,l) h)) /\
                 !w. curve_place (k,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (k,l) h) f
                                   (kahler_d (k,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        z IN {om | om IN group_carrier(FST(kahler_module (k,l) h)) /\
                   !w. curve_place (k,l) h w
                       ==> ?f. f IN w /\
                               om = SND(kahler_module (k,l) h) f
                                     (kahler_d (k,l) h
                                       (curve_uniformizer l w))}
        ==> ?c. z = group_sum (FST(kahler_module (k,l) h)) {i | i < n}
                     (\i. SND(kahler_module (k,l) h) (h (c i)) (b i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let fe,t1 = CONJ_PAIR th in
  let bas,zs = CONJ_PAIR t1 in
  let fu = prove(`FINITE {i:num | i < n}`, REWRITE_TAC[FINITE_NUMSEG_LT]) in
  MP_TAC(MATCH_MP MODULE_BASIS_SUBMODULE_COORDINATES
   (end_itlist CONJ
     [MATCH_MP KAHLER_MODULE_RESTRICT_SCALARS fe;
      MATCH_MP CURVE_REGULAR_DIFFS_SUBMODULE fe; fu; bas; zs])) THEN
  REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence at l over the complex numbers: the inputs, the   *)
(* two maps on the constants, the upper field as a curve, and the inclusion  *)
(* as a finite map.                                                          *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_HECKE_FIELDS = prove
 (`!M l. ~(M = 0) /\ ~(l = 0)
         ==> hecke_inputs_one_along complex_ring Cx M l /\
             hecke_beta_one_bar complex_ring M l o
             laurent_const complex_ring = laurent_const complex_ring /\
             hecke_alpha_one_bar complex_ring M l o
             laurent_const complex_ring = laurent_const complex_ring /\
             field_extension
              (complex_ring,
               laurent_base_change (rational_field,complex_ring) Cx
                (x1x0_function_field_c rational_field M (M * l)))
              (laurent_const complex_ring) /\
             curve_over
              (complex_ring,
               laurent_base_change (rational_field,complex_ring) Cx
                (x1x0_function_field_c rational_field M (M * l)))
              (laurent_const complex_ring) /\
             finite_extension
              (x1_function_field_bar complex_ring Cx M,
               laurent_base_change (rational_field,complex_ring) Cx
                (x1x0_function_field_c rational_field M (M * l)))
              (hecke_alpha_one_bar complex_ring M l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field complex_ring /\ ring_homomorphism(rational_field,complex_ring) Cx`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_beta_one_defined M l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_BETA_ONE_DEFINED_OF_NE_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_alpha_one_bar complex_ring M l = I /\
    hecke_beta_one_bar complex_ring M l = laurent_qexpand complex_ring l`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; hecke_alpha_one_bar; hecke_beta_one_bar;
                    hecke_beta_one_bar_of; hecke_beta_one_bar_ring_hom_of;
                    I_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_INPUTS_ONE_ALONG_FIELD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[I_O_ID] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[o_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[x1_function_field_bar; x1_function_field;
              x1_function_field_c; x1x0_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  SUBGOAL_THEN
   `field_extension
     (complex_ring,
      qexp_function_field_c complex_ring
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)))
     (laurent_const complex_ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `Cx`; `congruence_subgroup_1 M INTER
      congruence_subgroup_0 (M * l)`; `M * l:num`]
     QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0; MULT_EQ_0; IN_INTER;
                 GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                 CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:mghk_lc` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `x:mghk_lc` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MATCH_MP PERFECT_FIELD_CHAR_0 RING_CHAR_COMPLEX_RING;
                FIELD_COMPLEX_RING];
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FINITE_INCLUSION THEN
    MAP_EVERY EXISTS_TAC [`Cx`; `M:num`; `M * l:num`] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 GAMMAN_SUBSET_GAMMA1; GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0;
                 MULT_EQ_0; IN_INTER; GSYM MAT2_TPOW_1;
                 CONGRUENCE_SUBGROUP_1_TRANSLATION;
                 CONGRUENCE_SUBGROUP_0_TRANSLATION; INTER_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* A map dd of differentials that sends the elements of a basis b of the     *)
(* regular differentials to regular differentials has a matrix on b.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_REGULAR_DIFFERENTIALS_MATRIX_EXISTS = prove
 (`!k l (h:A->B) (n:num) (b:num->(B->B)->bool)
    (dd:((B->B)->bool)->(B->B)->bool).
        field_extension (k,l) h /\
        module_basis k
         (submodule_generated k
           (FST(kahler_module (k,l) h),
            \c y. SND(kahler_module (k,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (k,l) h)) /\
                 !w. curve_place (k,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (k,l) h) f
                                   (kahler_d (k,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        (!j. j < n
             ==> dd (b j) IN
                 {om | om IN group_carrier(FST(kahler_module (k,l) h)) /\
                       !w. curve_place (k,l) h w
                           ==> ?f. f IN w /\
                                   om = SND(kahler_module (k,l) h) f
                                         (kahler_d (k,l) h
                                           (curve_uniformizer l w))})
        ==> ?sm. !j. j < n
                     ==> dd (b j) =
                         group_sum (FST(kahler_module (k,l) h)) {i | i < n}
                          (\i. SND(kahler_module (k,l) h) (h (sm i j))
                                (b i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let fe,t1 = CONJ_PAIR th in
  let bas,reg = CONJ_PAIR t1 in
  SUBGOAL_THEN
   `?cc:num->num->A.
        !j. j < n
            ==> (dd:((B->B)->bool)->(B->B)->bool) (b j) =
                group_sum (FST(kahler_module (k,l) (h:A->B))) {i | i < n}
                 (\i. SND(kahler_module (k,l) h) (h (cc j i)) (b i))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `j < n` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_REGULAR_DIFFERENTIALS_COORDINATES THEN
    REWRITE_TAC[fe; bas] THEN MATCH_MP_TAC reg THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `cc:num->num->A`) THEN
    EXISTS_TAC `\i j. (cc:num->num->A) j i` THEN ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence at l of a regular differential of X_1(M) over    *)
(* the complex numbers is regular.                                           *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_HECKE_DIFFERENTIAL_REGULAR = prove
 (`!M l om.
        ~(M = 0) /\ ~(l = 0) /\
        om IN curve_regular_differentials
               (complex_ring,x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring)
        ==> curve_differential_correspondence
             (complex_ring,x1_function_field_bar complex_ring Cx M,
              laurent_base_change (rational_field,complex_ring) Cx
               (x1x0_function_field_c rational_field M (M * l)))
             (laurent_const complex_ring) (laurent_const complex_ring)
             (hecke_beta_one_bar complex_ring M l)
             (hecke_alpha_one_bar complex_ring M l) om IN
            curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_regular_differentials;
              curve_differential_correspondence; restrict_scalars] THEN
  DISCH_THEN(fun th ->
  let mnz,t0 = CONJ_PAIR th in
  let lnz,omr = CONJ_PAIR t0 in
  let st = MATCH_MP X1_COMPLEX_FUNCTION_FIELD_CURVE mnz in
  let fe,t1 = CONJ_PAIR st in
  let ex,t2 = CONJ_PAIR t1 in
  let co = CONJUNCT1 t2 in
  let hf = MATCH_MP X1_COMPLEX_HECKE_FIELDS (CONJ mnz lnz) in
  let inp,h1 = CONJ_PAIR hf in
  let eb,h2 = CONJ_PAIR h1 in
  let ea,h3 = CONJ_PAIR h2 in
  let fe2,h4 = CONJ_PAIR h3 in
  let co2,fina = CONJ_PAIR h4 in
  let ins = CONJUNCTS(REWRITE_RULE[hecke_inputs_one_along] inp) in
  let finb = el 2 ins and alga = el 3 ins in
  let algb = MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION finb in
  let eb' = REWRITE_RULE[o_THM] (GEN_REWRITE_RULE I [FUN_EQ_THM] eb)
  and ea' = REWRITE_RULE[o_THM] (GEN_REWRITE_RULE I [FUN_EQ_THM] ea) in
  MP_TAC(REWRITE_RULE[eb; ETA_AX] (ISPECL
   [`complex_ring`; `x1_function_field_bar complex_ring Cx M`;
    `laurent_base_change (rational_field,complex_ring) Cx
      (x1x0_function_field_c rational_field M (M * l))`;
    `laurent_const complex_ring`; `hecke_beta_one_bar complex_ring M l`;
    `hecke_alpha_one_bar complex_ring M l`;
    `om:(mghk_lc->mghk_lc)->bool`] CURVE_CORRESPONDENCE_DIFF_REGULAR)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                RING_CHAR_COMPLEX_RING; fe; fe2; co; co2; algb; alga; fina;
                omr; ea'; eb'; ex];
    DISCH_THEN ACCEPT_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The matrix of the Hecke correspondence at l on a basis of the regular     *)
(* differentials of X_1(M) over the complex numbers.                         *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_HECKE_DIFFERENTIAL_MATRIX = prove
 (`!M l n b.
        ~(M = 0) /\ ~(l = 0) /\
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
         (IMAGE b {i | i < n})
        ==> ?sm. !j. j < n
                     ==> curve_differential_correspondence
                          (complex_ring,
                           x1_function_field_bar complex_ring Cx M,
                           laurent_base_change (rational_field,complex_ring)
                            Cx
                            (x1x0_function_field_c rational_field M (M * l)))
                          (laurent_const complex_ring)
                          (laurent_const complex_ring)
                          (hecke_beta_one_bar complex_ring M l)
                          (hecke_alpha_one_bar complex_ring M l) (b j) =
                         group_sum
                          (FST(kahler_module
                                (complex_ring,
                                 x1_function_field_bar complex_ring Cx M)
                                (laurent_const complex_ring)))
                          {k | k < n}
                          (\k. SND(kahler_module
                                    (complex_ring,
                                     x1_function_field_bar complex_ring Cx M)
                                    (laurent_const complex_ring))
                                 (laurent_const complex_ring (sm k j))
                                 (b k))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let mnz,t0 = CONJ_PAIR th in
  let lnz,bas0 = CONJ_PAIR t0 in
  let bas = REWRITE_RULE[curve_regular_differentials] bas0 in
  let st = MATCH_MP X1_COMPLEX_FUNCTION_FIELD_CURVE mnz in
  let fe = CONJUNCT1 st in
  let ex = CONJUNCT1(CONJUNCT2 st) in
  let reg = REWRITE_RULE[curve_regular_differentials]
   X1_COMPLEX_HECKE_DIFFERENTIAL_REGULAR in
  X_CHOOSE_THEN `x:mghk_lc` (fun xth ->
  let be = MATCH_MP CURVE_REGULAR_DIFFERENTIALS_BASIS_ELEMENTS
   (end_itlist CONJ [fe; CONJUNCT1 xth; CONJUNCT2 xth; bas]) in
  let bf,br = CONJ_PAIR be in
  MATCH_MP_TAC CURVE_REGULAR_DIFFERENTIALS_MATRIX_EXISTS THEN
  REWRITE_TAC[fe; bas] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC reg THEN REWRITE_TAC[mnz; lnz; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun jn -> ACCEPT_TAC(CONJUNCT1(MATCH_MP bf jn)));
    X_GEN_TAC `w:mghk_lc->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC br THEN ASM_REWRITE_TAC[]]) ex));;

(* ------------------------------------------------------------------------- *)
(* The Hecke map at l on the classes of X_1(M) over the complex numbers:     *)
(* with the matrix sm of the correspondence on the basis b it acts on the    *)
(* torus by an integer matrix N with lb x * sm = sum_y N x y * lb y.         *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_HECKE_INTEGER_MATRIX = prove
 (`!M l n b tp src cmap cinv p0 (lb:num->num->complex) ee
    (sm:num->num->complex).
        ~(M = 0) /\ ~(l = 0) /\
        (curve_complex_charts
          (x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring) (tp,src,cmap,cinv) /\
         complex_manifold (tp,src,cmap,cinv) /\
         compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
         curve_charts_meromorphic
          (x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring) (tp,src,cmap,cinv)) /\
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
        curve_place
         (complex_ring,x1_function_field_bar complex_ring Cx M)
         (laurent_const complex_ring) p0 /\
        (!j. j < n
             ==> curve_differential_correspondence
                  (complex_ring,
                   x1_function_field_bar complex_ring Cx M,
                   laurent_base_change (rational_field,complex_ring) Cx
                    (x1x0_function_field_c rational_field M (M * l)))
                  (laurent_const complex_ring)
                  (laurent_const complex_ring)
                  (hecke_beta_one_bar complex_ring M l)
                  (hecke_alpha_one_bar complex_ring M l) (b j) =
                 group_sum
                  (FST(kahler_module
                        (complex_ring,
                         x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring)))
                  {k | k < n}
                  (\k. SND(kahler_module
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring))
                         (laurent_const complex_ring (sm k j))
                         (b k))) /\
        (!u. u IN curve_period_lattice
                   (x1_function_field_bar complex_ring Cx M)
                   (laurent_const complex_ring) (tp,src,cmap,cinv) n b <=>
             ?m:num->int.
                 u = RESTRICTION {i | i < n}
                      (\i. vsum {k | k < 2 * n}
                            (\k. Cx(real_of_int(m k)) * lb k i))) /\
        (!r. ee r IN
             group_carrier
              (curve_pic0
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))) /\
        (!r d. d IN group_carrier
                     (free_abelian_group
                       {w | curve_place
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring) w}) /\
               curve_divisor_degree
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring) d = &0
               ==> (right_coset
                     (free_abelian_group
                       {w | curve_place
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring) w})
                     (curve_principal_divisors
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring) INTER
                      {d | curve_divisor_degree
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring) d = &0})
                     d = ee r <=>
                    RESTRICTION {i | i < n}
                     (\i. curve_abel_jacobi_div
                           (x1_function_field_bar complex_ring Cx M)
                           (laurent_const complex_ring)
                           (tp,src,cmap,cinv) n b p0 d i -
                          vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i)) IN
                    curve_period_lattice
                     (x1_function_field_bar complex_ring Cx M)
                     (laurent_const complex_ring) (tp,src,cmap,cinv) n b))
        ==> ?N:num->num->int.
              (!x j. x < 2 * n /\ j < n
                     ==> vsum {a | a < n} (\a. lb x a * sm a j) =
                         vsum {y | y < 2 * n}
                          (\y. Cx(real_of_int(N x y)) * lb y j)) /\
              (!r. hecke_pic0_one_bar complex_ring Cx M l (ee r) =
                   ee (\y. sum {x | x < 2 * n}
                            (\x. r x * real_of_int (N x y))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let mnz,t0 = CONJ_PAIR th in
  let lnz,t1 = CONJ_PAIR t0 in
  let cth,t2 = CONJ_PAIR t1 in
  let bas0,t3 = CONJ_PAIR t2 in
  let pth,t4 = CONJ_PAIR t3 in
  let tie0,t5 = CONJ_PAIR t4 in
  let l3,t6 = CONJ_PAIR t5 in
  let e1,e5 = CONJ_PAIR t6 in
  let bas = REWRITE_RULE[curve_regular_differentials] bas0 in
  let tie = REWRITE_RULE
   [curve_differential_correspondence; restrict_scalars] tie0 in
  let st = MATCH_MP X1_COMPLEX_FUNCTION_FIELD_CURVE mnz in
  let fe,s1 = CONJ_PAIR st in
  let ex,s2 = CONJ_PAIR s1 in
  let co = CONJUNCT1 s2 in
  let hf = MATCH_MP X1_COMPLEX_HECKE_FIELDS (CONJ mnz lnz) in
  let inp,h1 = CONJ_PAIR hf in
  let eb,h2 = CONJ_PAIR h1 in
  let ea,h3 = CONJ_PAIR h2 in
  let fe2,h4 = CONJ_PAIR h3 in
  let co2,fina = CONJ_PAIR h4 in
  let ins = CONJUNCTS(REWRITE_RULE[hecke_inputs_one_along; eb; ea] inp) in
  let finb = el 2 ins and alga = el 3 ins in
  let ident = el 6 ins and princ = el 7 ins in
  let algb = MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION finb in
  let eb' = REWRITE_RULE[o_THM] (GEN_REWRITE_RULE I [FUN_EQ_THM] eb)
  and ea' = REWRITE_RULE[o_THM] (GEN_REWRITE_RULE I [FUN_EQ_THM] ea) in
  X_CHOOSE_THEN `x:mghk_lc` (fun xth ->
  let be = MATCH_MP CURVE_REGULAR_DIFFERENTIALS_BASIS_ELEMENTS
   (end_itlist CONJ [fe; CONJUNCT1 xth; CONJUNCT2 xth; bas]) in
  let bf,br = CONJ_PAIR be in
  MP_TAC(REWRITE_RULE[eb; ea; ETA_AX] (ISPECL
   [`x1_function_field_bar complex_ring Cx M`;
    `laurent_const complex_ring`; `x:mghk_lc`;
    `tp:(mghk_lc->bool)topology`;
    `src:(mghk_lc->bool)->(mghk_lc->bool)->bool`;
    `cmap:(mghk_lc->bool)->(mghk_lc->bool)->complex`;
    `cinv:(mghk_lc->bool)->complex->(mghk_lc->bool)`;
    `laurent_base_change (rational_field,complex_ring) Cx
      (x1x0_function_field_c rational_field M (M * l))`;
    `hecke_beta_one_bar complex_ring M l`;
    `hecke_alpha_one_bar complex_ring M l`; `n:num`;
    `b:num->(mghk_lc->mghk_lc)->bool`; `p0:mghk_lc->bool`;
    `sm:num->num->complex`; `lb:num->num->complex`;
    `ee:(num->real)->(mghk_lc->bool)frag->bool`]
   CURVE_PIC0_CORRESPONDENCE_INTEGER_MATRIX)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[fe; xth; co; cth; fe2; co2; algb; alga; fina; finb; ident;
                princ; pth; tie; l3; e1; e5; ea'; eb'] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun jn -> ACCEPT_TAC(CONJUNCT1(MATCH_MP bf jn)));
      X_GEN_TAC `w:mghk_lc->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC br THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `N:num->num->int` (fun nth ->
      EXISTS_TAC `N:num->num->int` THEN
      REWRITE_TAC[hecke_pic0_one_bar; hecke_div_one_bar;
                  x1_function_field_bar] THEN
      ACCEPT_TAC(REWRITE_RULE[x1_function_field_bar] nth)))]) ex));;

remove_type_abbrev "mghk_lc";;
the_interface := mg_lat_hecke_saved_interface;;
type_invention_error := mg_lat_hecke_saved_tie;;
