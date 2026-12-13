(* ========================================================================= *)
(* Langlands-Tunnell at 3: the class spaces of GL2 over the adeles of a      *)
(* number field (cbd_class_space, FLT/cbd_defs.ml) as linear spaces:         *)
(* they are subspaces, their                                                 *)
(* members decay rapidly on Siegel sets, they have a finite basis as soon as *)
(* the archimedean algebra does not act by 0, and the scalar by which an     *)
(* element of the algebra acts is bounded uniformly over the classes.        *)
(*                                                                           *)
(* GENERAL STATEMENTS:                                                       *)
(*   COMPLEX_FUNCTION_SUBSPACE_VSUM, COMPLEX_FUNCTION_MODULE_BASIS_FINITE:   *)
(*   in the module of all complex functions on a type (IPS_PRODUCT_MODULE    *)
(*   and its lemmas, FLT/cbd_hs_findim.ml) a finite set of functions         *)
(*   that is pointwise independent and spans a set v pointwise is a basis of *)
(*   the module that v generates (the guard of trace_on)                     *)
(*   Under GPSC names, of general use: GPSC_FINITE_ADELIC_GL_SUBGROUP (=     *)
(*   LTST_FINITE_ADELIC_GL_SUBGROUP of FLT/ltstar.ml and                     *)
(*   STA_FINITE_ADELIC_GL_SUBGROUP of FLT/cbd_stf_action.ml, which this      *)
(*   file does not load), GPSC_SIEGEL_UNION_HEIGHT, GPSC_SIEGEL_UNIT_DET,    *)
(*   GPSC_RPOW_NEG_ANTIMONO, GPSC_RPOW_SQUARE_HALF                           *)
(*                                                                           *)
(* THE INTERFACE (GPS_ARCH_FACTOR_BOUND is a statement that                  *)
(* FLT/cbd_cmp_tables.ml uses):                                              *)
(*   GPS_CLASS_MEMBER       a member is a continuous member that vanishes    *)
(*                          off GL2 of the adeles, cuspidal, right invariant *)
(*                          under the level (unfolding)                      *)
(*   GPS_CLASS_LEVEL_UNIT   the level unit of fa acts on a class space by    *)
(*                          c * cht fa (from STF_LEVEL_UNIT)                 *)
(*   GPS_CLASS_SUBSPACE     a class space contains 0 and is closed under     *)
(*                          sums and scalar multiples: the twelve clauses    *)
(*                          one by one (GPSC_CLASS_SPACE_LINEAR); the Hecke  *)
(*                          clause with the representatives of one member    *)
(*                          (HECKE_COSET_SYSTEM_SUM_EQ); the zero function   *)
(*                          needs a system of representatives at every       *)
(*                          prime outside s: GPS_COSET_SYSTEM (only this     *)
(*                          conjunct needs it)                               *)
(*   GPS_FINDIM             a member is a scalar times its image under the   *)
(*                          level unit of fa, so the sup bound on            *)
(*                          the slab domain (GPS_SUP_DOMAIN) bounds it by    *)
(*                          its L2 norm; Godement's lemma (measurelp2.ml)    *)
(*                          gives a finite set that is independent and       *)
(*                          spans almost everywhere; GPS_DEFINITE            *)
(*                          makes it a basis                                 *)
(*   GPS_DECAY              from GPS_UNIT (an fa with ch fa not 0), the      *)
(*                          level unit and GPS_SUP_CUSPIDAL; for negative    *)
(*                          exponents the height is bounded below on a       *)
(*                          Siegel union                                     *)
(*   GPS_ARCH_FACTOR_BOUND  norm(ch fa) is at most the integral of           *)
(*                          norm(fa y) times the power md / 2 of the idele   *)
(*                          norm of det y. Pointwise: norm(v x) divided by   *)
(*                          that power of the idele norm of det x is         *)
(*                          bounded on GL2 of the adeles (a covering Siegel  *)
(*                          union, invariance under GL2(k) and the centre),  *)
(*                          and the convolution with fa improves a bound mb  *)
(*                          to mb * C / norm(ch fa)                          *)
(* GPS_SUP_CUSPIDAL and GPS_SUP_DOMAIN are theorems of                       *)
(* FLT/cbd_gps_decay.ml, GPS_DEFINITE and GPS_COSET_SYSTEM of                *)
(* FLT/cbd_gps_domain.ml, GPS_UNIT of FLT/cbd_gps_unit.ml,                   *)
(* STF_LEVEL_UNIT, STF_LEVEL_UNIT_TEST_FN, STF_TEST_FN_FACTORIZABLE,         *)
(* STF_ARCH_ALGEBRA_TEST_FACTOR, STF_HAAR_FUBINI of                          *)
(* FLT/cbd_stf_testfn.ml. The file uses ORB_DATA, ORB_VOLUME                 *)
(* (FLT/cbd_orb_characters.ml).                                              *)
(*                                                                           *)
(* Names: the statements have their names; all other theorems of the file    *)
(* begin with GPSC_. No definition. The file pins the numeral priorities     *)
(* after its needs lines and restores the interface at its end.              *)
(* ========================================================================= *)

let cbd_gps_class_saved_tie = !type_invention_error;;
(* The 17 needs lines of FLT/cbd_defs.ml that come before its Fourier        *)
(* file, in its order, then FLT/adele_glhaar.ml (it must be loaded           *)
(* BEFORE Autoformalization/fourier_transform.ml: it uses eta as a           *)
(* variable), then the definitions and the other files.                      *)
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
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "FLT/funspanbasis.ml";;
needs "FLT/archsplitk3.ml";;
needs "FLT/adelicprincipalunit.ml";;
needs "FLT/spectralcuspintegral.ml";;
needs "FLT/cuspcyclic.ml";;
needs "FLT/spectralcuspliftconv.ml";;
needs "FLT/convbiisotypic.ml";;
needs "FLT/convlevelcore.ml";;
needs "FLT/convcomm.ml";;
type_invention_error := false;;
(* FLT/cbd_stf_testfn.ml: STF_LEVEL_UNIT, STF_LEVEL_UNIT_TEST_FN,            *)
(* STF_TEST_FN_FACTORIZABLE, STF_ARCH_ALGEBRA_TEST_FACTOR and its lemmas on  *)
(* Haar measures, continuity, compact support.                               *)
needs "FLT/cbd_stf_testfn.ml";;
(* IPS_PRODUCT_MODULE, IPS_PRODUCT_MODULE_GROUP_SUM,                         *)
(* IPS_PRODUCT_MODULE_SUBMODULE (the module of all complex functions on a    *)
(* type).                                                                    *)
type_invention_error := false;;
needs "FLT/cbd_hs_findim.ml";;
(* GPS_DEFINITE, GPS_COSET_SYSTEM, GPSD_GLOBAL_POINTS_IN_GL.                 *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* GPS_SUP_CUSPIDAL, GPS_SUP_DOMAIN.                                         *)
type_invention_error := false;;
needs "FLT/cbd_gps_decay.ml";;
(* GPS_UNIT, GPSU_CONTINUOUS_ARCH_GL_EMBEDDING.                              *)
type_invention_error := false;;
needs "FLT/cbd_gps_unit.ml";;
(* ORB_DATA, ORB_VOLUME.                                                     *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
type_invention_error := true;;

let cbd_gps_class_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Types of the adeles and of the infinite adeles of k:A ring (parsing only; *)
(* removed at the end of the file).                                          *)
new_type_abbrev("gpsc_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("gpsc_ia",`:(A->complex)->complex`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The module of all complex functions on a type X (IPS_PRODUCT_MODULE of    *)
(* FLT/cbd_hs_findim.ml; its operations are the pointwise ones, its          *)
(* finite sums are pointwise sums: IPS_PRODUCT_MODULE_GROUP_SUM; its         *)
(* submodules are the linear subspaces: IPS_PRODUCT_MODULE_SUBMODULE): a     *)
(* finite subset of a subspace that is linearly independent and spans it     *)
(* pointwise is a basis of the module that the subspace generates (the guard *)
(* of trace_on, FLT/cuttrace.ml).                                            *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SUBSPACE_VSUM = prove
 (`!(w:(X->complex)->bool) (t:K->bool) (gf:K->X->complex).
        (\a. Cx(&0)) IN w /\
        (!x y. x IN w /\ y IN w ==> (\a. x a + y a) IN w) /\
        FINITE t /\ (!i. i IN t ==> gf i IN w)
        ==> (\a. vsum t (\i. gf i a)) IN w`,
  GEN_TAC THEN GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c ==> d ==> e`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; NOT_IN_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `t:K->bool`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`(gf:K->X->complex) j`;
    `\a:X. vsum t (\i:K. (gf:K->X->complex) i a)`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let COMPLEX_FUNCTION_MODULE_BASIS_FINITE = prove
 (`!(v:(X->complex)->bool) (b:(X->complex)->bool).
        FINITE b /\ b SUBSET v /\
        (!u. (!a. vsum b (\f. u f * f a) = Cx(&0))
             ==> !f. f IN b ==> u f = Cx(&0)) /\
        (!f. f IN v ==> ?u. !a. f a = vsum b (\h. u h * h a))
        ==> module_basis complex_ring
              (submodule_generated complex_ring
                 (product_module (:X) (\i:X. ring_module complex_ring)) v) b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "spn")))) THEN
  SUBST1_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`complex_ring`;
    `FST(product_module (:X) (\i:X. ring_module complex_ring))`;
    `v:(X->complex)->bool`;
    `SND(product_module (:X) (\i:X. ring_module complex_ring))`]
   submodule_generated)) THEN
  (* the spans of v and of b are subspaces *)
  SUBGOAL_THEN
   `!t:(X->complex)->bool.
      submodule complex_ring
        (product_module (:X) (\i:X. ring_module complex_ring))
        (module_span complex_ring
          (product_module (:X) (\i:X. ring_module complex_ring)) t) /\
      t SUBSET
      module_span complex_ring
        (product_module (:X) (\i:X. ring_module complex_ring)) t`
  (LABEL_TAC "sp") THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
      REWRITE_TAC[IPS_PRODUCT_MODULE];
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`complex_ring`;
        `FST(product_module (:X) (\i:X. ring_module complex_ring))`;
        `SND(product_module (:X) (\i:X. ring_module complex_ring))`;
        `t:(X->complex)->bool`] MODULE_SPAN_SUPERSET)) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[COMPLEX_FUNCTION_MODULE_CLAUSES; SUBSET_UNIV]];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`complex_ring`;
    `FST(product_module (:X) (\i:X. ring_module complex_ring))`;
    `SND(product_module (:X) (\i:X. ring_module complex_ring))`;
    `module_span complex_ring
       (product_module (:X) (\i:X. ring_module complex_ring))
       (v:(X->complex)->bool)`;
    `b:(X->complex)->bool`] MODULE_BASIS_SUBMODULE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IPS_PRODUCT_MODULE]; DISCH_THEN SUBST1_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* b is inside the span of v *)
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `v:(X->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    (* independence *)
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[module_independent; COMPLEX_FUNCTION_MODULE_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_UNIV; SUBSET_UNIV] THEN
    MAP_EVERY X_GEN_TAC
     [`t:(X->complex)->bool`; `c:(X->complex)->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[IPS_PRODUCT_MODULE_GROUP_SUM] THEN
    REWRITE_TAC[COMPLEX_FUNCTION_MODULE_CLAUSES] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(LABEL_TAC "sum0") THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\f:X->complex. if f IN t then (c:(X->complex)->complex) f
                     else Cx(&0)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `a:X` THEN
      USE_THEN "sum0" (fun th ->
        GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `a:X` th)]) THEN
      TRANS_TAC EQ_TRANS
       `vsum t (\f:X->complex.
           (if f IN t then (c:(X->complex)->complex) f else Cx(&0)) * f a)`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
        MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[]];
      DISCH_THEN(LABEL_TAC "u0") THEN X_GEN_TAC `f:X->complex` THEN
      DISCH_TAC THEN
      REMOVE_THEN "u0" (MP_TAC o SPEC `f:X->complex`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM SET_TAC[]];
    (* the span of b is the span of v *)
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`complex_ring`;
        `FST(product_module (:X) (\i:X. ring_module complex_ring))`;
        `SND(product_module (:X) (\i:X. ring_module complex_ring))`;
        `b:(X->complex)->bool`;
        `module_span complex_ring
           (product_module (:X) (\i:X. ring_module complex_ring))
           (v:(X->complex)->bool)`]
       MODULE_SPAN_MINIMAL)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sp" (MP_TAC o CONJUNCT2 o SPEC `v:(X->complex)->bool`) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`complex_ring`;
      `FST(product_module (:X) (\i:X. ring_module complex_ring))`;
      `SND(product_module (:X) (\i:X. ring_module complex_ring))`;
      `v:(X->complex)->bool`;
      `module_span complex_ring
         (product_module (:X) (\i:X. ring_module complex_ring))
         (b:(X->complex)->bool)`]
     MODULE_SPAN_MINIMAL)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sp" (MP_TAC o SPEC `b:(X->complex)->bool`) THEN
    REWRITE_TAC[IPS_PRODUCT_MODULE_SUBMODULE] THEN STRIP_TAC THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `f:X->complex` THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    USE_THEN "spn" (MP_TAC o SPEC `f:X->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `u:(X->complex)->complex`) THEN
    SUBGOAL_THEN
     `(f:X->complex) =
      (\a. vsum b (\i. (\h:X->complex. \a:X.
              (u:(X->complex)->complex) h * h a) i a))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_FUNCTION_SUBSPACE_VSUM THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `h:X->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]]);;

(* ========================================================================= *)
(* The members of a class space (GPS_CLASS_MEMBER, GPS_CLASS_LEVEL_UNIT).    *)
(* ========================================================================= *)

(* The members of a class space are continuous members, cuspidal and right   *)
(* invariant under the level: unfolding.                                     *)

let GPS_CLASS_MEMBER = prove
 (`!(k:A ring) s0 xc lev s chis tb v.
   v IN cbd_class_space k s0 xc lev s chis tb
   ==> v IN (cbd_cont_members k s0 xc) /\
       cuspidal_fn (general_linear_group(adele_ring k))
         (measure_scale
           (inv(measure_value
                 (@m. haar_measure (ring_additive_group(adele_ring k))
                        (adele_topology k) m)
                 (adelic_box k
                   (@w. free_basis (integer_ring,ring_of_integers k)
                          (ring_of_int k)
                          (extension_degree (subfield_generated k {},k) I)
                          w))))
           (restrict_measure
             (@m. haar_measure (ring_additive_group(adele_ring k))
                    (adele_topology k) m)
             (adelic_box k
               (@w. free_basis (integer_ring,ring_of_integers k)
                      (ring_of_int k)
                      (extension_degree (subfield_generated k {},k) I) w))))
         (\t. (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                         (ring_1(adele_ring k)))) v /\
       (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
              y IN lev
              ==> v((ring_matrix_mul (adele_ring k) x y)) = v x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              adelic_cusp_form; cuspidal_fn; cbd_cont_members;
              cont_member_submodule; member_submodule; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The level unit acts on a class space through the character of the         *)
(* archimedean algebra (from STF_LEVEL_UNIT).                                *)

let GPS_CLASS_LEVEL_UNIT = prove
 (`!(k:A ring) s lev.
   number_field k /\ cbd_level k s lev
   ==> ?c. &0 < c /\
           !s0 xc ev chi cht fa v.
              fa IN cbd_arch_algebra k (cbd_ktypes k) /\
              v IN (cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,cht))
              ==> conv_op k (cbd_level_unit k lev fa) v =
                  (\x. Cx c * cht fa * v x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
    `lev:gpsc_ad^2^2->bool`] STF_LEVEL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `s0:gpsc_ad^2^2->bool`;
    `xc:gpsc_ad->complex`;
    `lev:gpsc_ad^2^2->bool`;
    `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
    `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
     (chi:(A->real)->complex^2^2->complex),
     (cht:(gpsc_ia^2^2->complex)->complex)`;
    `v:gpsc_ad^2^2->complex`]
    GPS_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[cbd_cont_members; cont_member_submodule; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `(v:gpsc_ad^2^2->complex) IN
    cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,cht)` THEN
  REWRITE_TAC[cbd_class_space; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
    `fa:gpsc_ia^2^2->complex` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:gpsc_ad^2^2` THEN
  ASM_CASES_TAC
   `(x:gpsc_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))` THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[conv_op; COMPLEX_MUL_RZERO]]);;

(* The facts about a member of a class space in the forms in which the       *)
(* statements on kernels take them: left invariance under GL2(k) and the     *)
(* central character, continuity, square integrability on the slab domain,   *)
(* vanishing off GL2 of the adeles.                                          *)

let GPSC_CLASS_FACTS = prove
 (`!(k:A ring) s0 xc lev s chis tb v.
     v IN cbd_class_space k s0 xc lev s chis tb
     ==> is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
         continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) v /\
         v IN measure_lp
                (restrict_measure
                  (@m. haar_measure (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                                                  (adele_topology k)) m)
                  s0) (&2) /\
         (!x. ~(x IN group_carrier(general_linear_group(adele_ring k)))
              ==> v x = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP GPS_CLASS_MEMBER) THEN
  REWRITE_TAC[cbd_cont_members; cont_member_submodule; member_submodule;
              automorphic_function; is_ls_xi_function; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Class spaces are linear subspaces (GPS_CLASS_SUBSPACE).                   *)
(* ========================================================================= *)

(* The finite adelic subgroup is the set of the smoothness clause of         *)
(* isotypic_cusp_form_at (the statement LTST_FINITE_ADELIC_GL_SUBGROUP of    *)
(* FLT/ltstar.ml, which is not in the closure of this file).                 *)

let GPSC_FINITE_ADELIC_GL_SUBGROUP = prove
 (`!k:A ring.
        finite_adelic_gl_subgroup k =
        {gx:gpsc_ad^2^2 |
             gx IN group_carrier(general_linear_group(adele_ring k)) /\
             ((lambda i j. FST(gx$i$j)):gpsc_ia^2^2) =
             ring_mat2 (ring_1(infinite_adele_ring k))
                       (ring_0(infinite_adele_ring k))
                       (ring_0(infinite_adele_ring k))
                       (ring_1(infinite_adele_ring k))}`,
  GEN_TAC THEN
  REWRITE_TAC[finite_adelic_gl_subgroup; EXTENSION; IN_ELIM_THM] THEN
  GEN_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_mat2; DIMINDEX_2] THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c /\ d ==> e`;
              RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[FORALL_2; ARITH_EQ]);;

(* The integrand of cbd_arch_conv is continuous with compact support, hence  *)
(* integrable, for a continuous function and an archimedean test factor.     *)

let GPSC_ARCH_CONV_INTEGRAND = prove
 (`!(k:A ring) (v:gpsc_ad^2^2->complex) (fa:gpsc_ia^2^2->complex) gx.
     number_field k /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       v /\
     is_arch_test_factor k fa /\
     gx IN group_carrier(general_linear_group(adele_ring k))
     ==> continuous_map
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k),euclidean)
           (\y. v(ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k y)) *
                fa y) /\
         measure_integrable (arch_haar_gl2 k)
           (\y. v(ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k y)) *
                fa y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_HAAR_FUBINI) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:gpsc_ia^2^2->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group(adele_ring (k:A ring)))
      (general_linear_topology (adele_ring k) (adele_topology k)
       :(gpsc_ad^2^2)topology)`
  ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `(\y:gpsc_ia^2^2. (v:gpsc_ad^2^2->complex)
          (ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k y))) =
      (\z. v(group_mul (general_linear_group(adele_ring k)) gx z)) o
      (arch_gl_embedding k)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(gpsc_ad^2^2)topology` THEN
    ASM_SIMP_TAC[GPSU_CONTINUOUS_ARCH_GL_EMBEDDING] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(gpsc_ad^2^2)group`;
      `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
       :(gpsc_ad^2^2)topology`;
      `euclidean:complex topology`; `v:gpsc_ad^2^2->complex`;
      `gx:gpsc_ad^2^2`] CONTINUOUS_MAP_GROUP_TRANSLATES_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_group(infinite_adele_ring (k:A ring))
       :(gpsc_ia^2^2)group`;
      `general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(gpsc_ia^2^2)topology`;
      `cpt:gpsc_ia^2^2->bool`] THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

(* cbd_arch_conv is linear in the function, on continuous functions.         *)

let GPSC_ARCH_CONV_LINEAR = prove
 (`!(k:A ring) (fa:gpsc_ia^2^2->complex) (x:gpsc_ad^2^2->complex) y c d.
     number_field k /\ is_arch_test_factor k fa /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       x /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       y
     ==> cbd_arch_conv k fa (\a. c * x a + d * y a) =
         (\gx. c * cbd_arch_conv k fa x gx + d * cbd_arch_conv k fa y gx)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_arch_conv; FUN_EQ_THM] THEN
  X_GEN_TAC `gx:gpsc_ad^2^2` THEN
  ASM_CASES_TAC
   `(gx:gpsc_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
  ASM_REWRITE_TAC[] THENL [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:gpsc_ad^2^2->complex`;
    `fa:gpsc_ia^2^2->complex`; `gx:gpsc_ad^2^2`] GPSC_ARCH_CONV_INTEGRAND) THEN
  MP_TAC(ISPECL [`k:A ring`; `y:gpsc_ad^2^2->complex`;
    `fa:gpsc_ia^2^2->complex`; `gx:gpsc_ad^2^2`] GPSC_ARCH_CONV_INTEGRAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(\z:gpsc_ia^2^2.
        (c * (x:gpsc_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k z)) +
         d * (y:gpsc_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k z))) *
        (fa:gpsc_ia^2^2->complex) z) =
    (\z. c * x(ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k z)) *
             fa z +
         d * y(ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k z)) *
             fa z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\z:gpsc_ia^2^2. (x:gpsc_ad^2^2->complex)
        (ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k z)) *
        (fa:gpsc_ia^2^2->complex) z`; `c:complex`]
   MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\z:gpsc_ia^2^2. (y:gpsc_ad^2^2->complex)
        (ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k z)) *
        (fa:gpsc_ia^2^2->complex) z`; `d:complex`]
   MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\z:gpsc_ia^2^2. c * (x:gpsc_ad^2^2->complex)
        (ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k z)) *
        (fa:gpsc_ia^2^2->complex) z`;
    `\z:gpsc_ia^2^2. d * (y:gpsc_ad^2^2->complex)
        (ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k z)) *
        (fa:gpsc_ia^2^2->complex) z`]
   MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]));;

(* Linear combinations of continuous cusp forms at the production pins.      *)

let GPSC_CUSP_FORM_LINEAR = prove
 (`!(k:A ring) s0 xc (x:gpsc_ad^2^2->complex) y c d.
     number_field k /\
     adelic_cusp_form k
       (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       s0 {z | ring_unit (adele_ring k) z} xc
       (measure_scale
         (inv(measure_value
               (@m. haar_measure (ring_additive_group(adele_ring k))
                      (adele_topology k) m)
               (adelic_box k
                 (@w. free_basis (integer_ring,ring_of_integers k)
                        (ring_of_int k)
                        (extension_degree (subfield_generated k {},k) I) w))))
         (restrict_measure
           (@m. haar_measure (ring_additive_group(adele_ring k))
                  (adele_topology k) m)
           (adelic_box k
             (@w. free_basis (integer_ring,ring_of_integers k)
                    (ring_of_int k)
                    (extension_degree (subfield_generated k {},k) I) w))))
       x /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       x /\
     adelic_cusp_form k
       (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       s0 {z | ring_unit (adele_ring k) z} xc
       (measure_scale
         (inv(measure_value
               (@m. haar_measure (ring_additive_group(adele_ring k))
                      (adele_topology k) m)
               (adelic_box k
                 (@w. free_basis (integer_ring,ring_of_integers k)
                        (ring_of_int k)
                        (extension_degree (subfield_generated k {},k) I) w))))
         (restrict_measure
           (@m. haar_measure (ring_additive_group(adele_ring k))
                  (adele_topology k) m)
           (adelic_box k
             (@w. free_basis (integer_ring,ring_of_integers k)
                    (ring_of_int k)
                    (extension_degree (subfield_generated k {},k) I) w))))
       y /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       y
     ==> adelic_cusp_form k
           (@m. haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  m)
           s0 {z | ring_unit (adele_ring k) z} xc
           (measure_scale
             (inv(measure_value
                   (@m. haar_measure (ring_additive_group(adele_ring k))
                          (adele_topology k) m)
                   (adelic_box k
                     (@w. free_basis (integer_ring,ring_of_integers k)
                            (ring_of_int k)
                            (extension_degree (subfield_generated k {},k) I)
                            w))))
             (restrict_measure
               (@m. haar_measure (ring_additive_group(adele_ring k))
                      (adele_topology k) m)
               (adelic_box k
                 (@w. free_basis (integer_ring,ring_of_integers k)
                        (ring_of_int k)
                        (extension_degree (subfield_generated k {},k) I)
                        w))))
           (\a. c * x a + d * y a) /\
         continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) (\a. c * x a + d * y a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adelic_cusp_form] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xc0")) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yc0"))
        ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `(x:gpsc_ad^2^2->complex) IN cont_member_submodule k s0 xc /\
    (y:gpsc_ad^2^2->complex) IN cont_member_submodule k s0 xc`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cont_member_submodule; member_submodule; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`]
    CONT_MEMBER_SUBMODULE_ZERO_ADD_CMUL) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "mul"))) THEN
  SUBGOAL_THEN
   `(\a. c * (x:gpsc_ad^2^2->complex) a) IN cont_member_submodule k s0 xc /\
    (\a. d * (y:gpsc_ad^2^2->complex) a) IN cont_member_submodule k s0 xc`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a. c * (x:gpsc_ad^2^2->complex) a + d * y a) IN
    cont_member_submodule k s0 xc`
  MP_TAC THENL
   [USE_THEN "add" (MP_TAC o SPECL
     [`\a. c * (x:gpsc_ad^2^2->complex) a`;
      `\a. d * (y:gpsc_ad^2^2->complex) a`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[cont_member_submodule; member_submodule; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsc_ad^2^2)group`;
    `(measure_scale
       (inv(measure_value
             (@m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
                    (adele_topology k) m)
             (adelic_box k
               (@w. free_basis (integer_ring,ring_of_integers k)
                      (ring_of_int k)
                      (extension_degree (subfield_generated k {},k) I) w))))
       (restrict_measure
         (@m. haar_measure (ring_additive_group(adele_ring k))
                (adele_topology k) m)
         (adelic_box k
           (@w. free_basis (integer_ring,ring_of_integers k)
                  (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w))))`;
    `(\t:gpsc_ad. ring_mat2 (ring_1(adele_ring (k:A ring))) t
                     (ring_0(adele_ring k)) (ring_1(adele_ring k)))`;
    `\a. c * (x:gpsc_ad^2^2->complex) a`;
    `\a. d * (y:gpsc_ad^2^2->complex) a`] CUSPIDAL_FN_ADD) THEN
  REWRITE_TAC[cuspidal_fn] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(gpsc_ad^2^2)group`;
      `(measure_scale
       (inv(measure_value
             (@m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
                    (adele_topology k) m)
             (adelic_box k
               (@w. free_basis (integer_ring,ring_of_integers k)
                      (ring_of_int k)
                      (extension_degree (subfield_generated k {},k) I) w))))
       (restrict_measure
         (@m. haar_measure (ring_additive_group(adele_ring k))
                (adele_topology k) m)
         (adelic_box k
           (@w. free_basis (integer_ring,ring_of_integers k)
                  (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w))))`;
      `(\t:gpsc_ad. ring_mat2 (ring_1(adele_ring (k:A ring))) t
                     (ring_0(adele_ring k)) (ring_1(adele_ring k)))`;
      `x:gpsc_ad^2^2->complex`; `c:complex`] CUSPIDAL_FN_COMPLEX_LMUL) THEN
    REWRITE_TAC[cuspidal_fn] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "xc0" ACCEPT_TAC;
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(gpsc_ad^2^2)group`;
      `(measure_scale
       (inv(measure_value
             (@m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
                    (adele_topology k) m)
             (adelic_box k
               (@w. free_basis (integer_ring,ring_of_integers k)
                      (ring_of_int k)
                      (extension_degree (subfield_generated k {},k) I) w))))
       (restrict_measure
         (@m. haar_measure (ring_additive_group(adele_ring k))
                (adele_topology k) m)
         (adelic_box k
           (@w. free_basis (integer_ring,ring_of_integers k)
                  (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w))))`;
      `(\t:gpsc_ad. ring_mat2 (ring_1(adele_ring (k:A ring))) t
                     (ring_0(adele_ring k)) (ring_1(adele_ring k)))`;
      `y:gpsc_ad^2^2->complex`; `d:complex`] CUSPIDAL_FN_COMPLEX_LMUL) THEN
    REWRITE_TAC[cuspidal_fn] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "yc0" ACCEPT_TAC;
    X_GEN_TAC `gx:gpsc_ad^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:gpsc_ad^2^2->complex`; `gx:gpsc_ad^2^2`]
      MEASURE_INTEGRABLE_ADELIC_BOX_UNIPOTENT_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `c:complex` o
      MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `gx:gpsc_ad^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `y:gpsc_ad^2^2->complex`; `gx:gpsc_ad^2^2`]
      MEASURE_INTEGRABLE_ADELIC_BOX_UNIPOTENT_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `d:complex` o
      MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* An instance of a labelled assumption, with its antecedent discharged      *)
(* from the assumptions and the resulting equation substituted in the goal.  *)

let gpsc_subst_tac lab args =
  USE_THEN lab (MP_TAC o SPECL args) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC ORELSE ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC];;

(* A linear combination of two members of a class space is a member.         *)

let GPSC_CLASS_SPACE_LINEAR = prove
 (`!(k:A ring) s0 xc s lev tb (x:gpsc_ad^2^2->complex) y c d.
     number_field k /\ cbd_level k s lev /\
     x IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
     y IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
     ==> (\a. c * x a + d * y a) IN
         cbd_class_space k s0 xc lev s (cbd_ktypes k) tb`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
    `s:(A->bool)->bool`; `lev:gpsc_ad^2^2->bool`; `nn:A->bool`;
    `av:(A->bool)->complex`; `bv:(A->bool)->complex`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(gpsc_ia^2^2->complex)->complex`;
    `x:gpsc_ad^2^2->complex`; `y:gpsc_ad^2^2->complex`; `c:complex`;
    `d:complex`] THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    EVERY (map2 LABEL_TAC
     ["nf"; "lv";
      "x1"; "x2"; "x3"; "x4"; "x5"; "x6"; "x7"; "x8"; "x9"; "x10"; "x11";
      "x12";
      "y1"; "y2"; "y3"; "y4"; "y5"; "y6"; "y7"; "y8"; "y9"; "y10"; "y11";
      "y12"]
     (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
    `x:gpsc_ad^2^2->complex`; `y:gpsc_ad^2^2->complex`; `c:complex`;
    `d:complex`] GPSC_CUSP_FORM_LINEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z5") (LABEL_TAC "z7"))] THEN
  USE_THEN "lv" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[cbd_level] th) in
    LABEL_TAC "sg" (el 0 ths) THEN LABEL_TAC "op" (el 2 ths)) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "x1" ACCEPT_TAC;
    USE_THEN "x2" ACCEPT_TAC;
    USE_THEN "x3" ACCEPT_TAC;
    (* 4: zero off the group *)
    X_GEN_TAC `gx:gpsc_ad^2^2` THEN DISCH_TAC THEN
    gpsc_subst_tac "x4" [`gx:gpsc_ad^2^2`] THEN
    gpsc_subst_tac "y4" [`gx:gpsc_ad^2^2`] THEN CONV_TAC COMPLEX_RING;
    (* 5: cusp form *)
    USE_THEN "z5" ACCEPT_TAC;
    (* 6: invariance under an open subgroup: the level *)
    EXISTS_TAC `lev:gpsc_ad^2^2->bool` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM GPSC_FINITE_ADELIC_GL_SUBGROUP] THEN
      USE_THEN "op" ACCEPT_TAC;
      MATCH_MP_TAC IN_SUBGROUP_ID THEN USE_THEN "sg" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`gx:gpsc_ad^2^2`; `ux:gpsc_ad^2^2`] THEN
      DISCH_TAC THEN
      gpsc_subst_tac "x8" [`gx:gpsc_ad^2^2`; `ux:gpsc_ad^2^2`] THEN
      gpsc_subst_tac "y8" [`gx:gpsc_ad^2^2`; `ux:gpsc_ad^2^2`] THEN
      REFL_TAC];
    (* 7: continuity *)
    USE_THEN "z7" ACCEPT_TAC;
    (* 8: invariance under the level *)
    MAP_EVERY X_GEN_TAC [`gx:gpsc_ad^2^2`; `ux:gpsc_ad^2^2`] THEN
    DISCH_TAC THEN
    gpsc_subst_tac "x8" [`gx:gpsc_ad^2^2`; `ux:gpsc_ad^2^2`] THEN
    gpsc_subst_tac "y8" [`gx:gpsc_ad^2^2`; `ux:gpsc_ad^2^2`] THEN REFL_TAC;
    (* 9: the Hecke clause, with the representatives of x *)
    X_GEN_TAC `pr:A->bool` THEN DISCH_TAC THEN
    USE_THEN "x9" (MP_TAC o SPEC `pr:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `rx:num->gpsc_ad^2^2`
     (CONJUNCTS_THEN2 (LABEL_TAC "rx1") (CONJUNCTS_THEN2 (LABEL_TAC "rx2")
       (CONJUNCTS_THEN2 (LABEL_TAC "rx3") (LABEL_TAC "rx4"))))) THEN
    USE_THEN "y9" (MP_TAC o SPEC `pr:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ry:num->gpsc_ad^2^2`
     (CONJUNCTS_THEN2 (LABEL_TAC "ry1") (CONJUNCTS_THEN2 (LABEL_TAC "ry2")
       (CONJUNCTS_THEN2 (LABEL_TAC "ry3") (LABEL_TAC "ry4"))))) THEN
    EXISTS_TAC `rx:num->gpsc_ad^2^2` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "rx1" ACCEPT_TAC; USE_THEN "rx2" ACCEPT_TAC;
      USE_THEN "rx3" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `gx:gpsc_ad^2^2` THEN DISCH_TAC THEN
    SIMP_TAC[VSUM_ADD; VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    gpsc_subst_tac "rx4" [`gx:gpsc_ad^2^2`] THEN
    SUBGOAL_THEN
     `hecke_generator (k:A ring) pr IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] HECKE_GENERATOR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum (0..ideal_norm (ring_of_integers (k:A ring)) pr)
        (\i. (y:gpsc_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k) (gx:gpsc_ad^2^2)
                                (rx i:gpsc_ad^2^2))) =
      vsum (0..ideal_norm (ring_of_integers k) pr)
        (\i. y(ring_matrix_mul (adele_ring k) gx (ry i:gpsc_ad^2^2)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(adele_ring (k:A ring)):(gpsc_ad^2^2)group`;
        `lev:gpsc_ad^2^2->bool`; `hecke_generator (k:A ring) pr`;
        `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
        `ry:num->gpsc_ad^2^2`;
        `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
        `rx:num->gpsc_ad^2^2`; `y:gpsc_ad^2^2->complex`; `gx:gpsc_ad^2^2`]
       HECKE_COSET_SYSTEM_SUM_EQ) THEN
      REWRITE_TAC[hecke_coset_system;
                  el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    gpsc_subst_tac "ry4" [`gx:gpsc_ad^2^2`] THEN CONV_TAC COMPLEX_RING;
    (* 10: the central clause *)
    MAP_EVERY X_GEN_TAC [`pr:A->bool`; `gx:gpsc_ad^2^2`] THEN DISCH_TAC THEN
    gpsc_subst_tac "x10" [`pr:A->bool`; `gx:gpsc_ad^2^2`] THEN
    gpsc_subst_tac "y10" [`pr:A->bool`; `gx:gpsc_ad^2^2`] THEN
    CONV_TAC COMPLEX_RING;
    (* 11: the K-type *)
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    USE_THEN "x11" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "y11" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[has_arch_character_at0] THEN
    DISCH_THEN(LABEL_TAC "yk") THEN DISCH_THEN(LABEL_TAC "xk") THEN
    MAP_EVERY X_GEN_TAC [`m:complex^2^2`; `gx:gpsc_ad^2^2`] THEN
    DISCH_TAC THEN
    gpsc_subst_tac "xk" [`m:complex^2^2`; `gx:gpsc_ad^2^2`] THEN
    gpsc_subst_tac "yk" [`m:complex^2^2`; `gx:gpsc_ad^2^2`] THEN
    CONV_TAC COMPLEX_RING;
    (* 12: the character of the archimedean algebra *)
    X_GEN_TAC `fa:gpsc_ia^2^2->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `fa:gpsc_ia^2^2->complex`; `x:gpsc_ad^2^2->complex`;
      `y:gpsc_ad^2^2->complex`; `c:complex`; `d:complex`]
     GPSC_ARCH_CONV_LINEAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
      EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    gpsc_subst_tac "x12" [`fa:gpsc_ia^2^2->complex`] THEN
    gpsc_subst_tac "y12" [`fa:gpsc_ia^2^2->complex`] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING]);;

(* The zero function is a member: the Hecke clause asks for a system of      *)
(* representatives of the cosets of the level at every prime outside s,      *)
(* which is GPS_COSET_SYSTEM of FLT/cbd_gps_domain.ml.                       *)

let GPSC_CLASS_SPACE_ZERO = prove
 (`!(k:A ring) s0 xc s lev tb.
     number_field k /\ hecke_character k xc /\ cbd_level k s lev
     ==> (\a:gpsc_ad^2^2. Cx(&0)) IN
         cbd_class_space k s0 xc lev s (cbd_ktypes k) tb`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
    `s:(A->bool)->bool`; `lev:gpsc_ad^2^2->bool`; `nn:A->bool`;
    `av:(A->bool)->complex`; `bv:(A->bool)->complex`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(gpsc_ia^2^2->complex)->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nf")
   (CONJUNCTS_THEN2 (LABEL_TAC "hc") (LABEL_TAC "lv"))) THEN
  SUBGOAL_THEN
   `!z:gpsc_ad^2^2->complex.
      (!gx. z gx = Cx(&0))
      ==> z IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                 ((nn,av,bv),chi,cht)`
   (fun th -> MATCH_MP_TAC th THEN REWRITE_TAC[]) THEN
  X_GEN_TAC `z:gpsc_ad^2^2->complex` THEN DISCH_THEN(LABEL_TAC "z0") THEN
  SUBGOAL_THEN `(z:gpsc_ad^2^2->complex) = (\a. Cx(&0))`
   (LABEL_TAC "zeq") THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  USE_THEN "lv" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[cbd_level] th) in
    LABEL_TAC "sg" (el 0 ths) THEN LABEL_TAC "op" (el 2 ths) THEN
    LABEL_TAC "fs" (el 3 ths)) THEN
  USE_THEN "hc" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[HECKE_CHARACTER; UNIT_GROUP;
                                     IN_ELIM_THM] th) in
    LABEL_TAC "h1" (el 0 ths) THEN LABEL_TAC "h2" (el 1 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`]
    CONT_MEMBER_SUBMODULE_ZERO_ADD_CMUL) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[cont_member_submodule; member_submodule; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "za") (LABEL_TAC "zc")) THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "h2" ACCEPT_TAC;
    USE_THEN "h1" ACCEPT_TAC;
    USE_THEN "fs" ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN USE_THEN "z0" (fun th -> REWRITE_TAC[th]);
    (* 5 *)
    USE_THEN "zeq" SUBST1_TAC THEN
    REWRITE_TAC[adelic_cusp_form; constant_term] THEN CONJ_TAC THENL
     [USE_THEN "za" ACCEPT_TAC;
      REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]];
    (* 6 *)
    EXISTS_TAC `lev:gpsc_ad^2^2->bool` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM GPSC_FINITE_ADELIC_GL_SUBGROUP] THEN
      USE_THEN "op" ACCEPT_TAC;
      MATCH_MP_TAC IN_SUBGROUP_ID THEN USE_THEN "sg" ACCEPT_TAC;
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "z0" (fun th -> REWRITE_TAC[th])];
    (* 7 *)
    USE_THEN "zeq" SUBST1_TAC THEN USE_THEN "zc" ACCEPT_TAC;
    (* 8 *)
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "z0" (fun th -> REWRITE_TAC[th]);
    (* 9 *)
    X_GEN_TAC `pr:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] GPS_COSET_SYSTEM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `reps:num->gpsc_ad^2^2`
     (MP_TAC o SPECL [`s:(A->bool)->bool`; `lev:gpsc_ad^2^2->bool`] o
      CONJUNCT2)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[hecke_coset_system] THEN STRIP_TAC THEN
    EXISTS_TAC `reps:num->gpsc_ad^2^2` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "z0" (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    (* 10 *)
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "z0" (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]);
    (* 11 *)
    USE_THEN "zeq" SUBST1_TAC THEN
    REWRITE_TAC[has_arch_character_at0; COMPLEX_MUL_RZERO];
    (* 12 *)
    USE_THEN "zeq" SUBST1_TAC THEN
    REWRITE_TAC[cbd_arch_conv; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0; COND_ID]]);;

(* GPS_CLASS_SUBSPACE: a class space contains 0 and is closed under sums     *)
(* and scalar multiples. The first conjunct rests on GPS_COSET_SYSTEM.       *)

let GPS_CLASS_SUBSPACE = prove
 (`!(k:A ring) s0 xc s lev tb.
   number_field k /\ hecke_character k xc /\ cbd_level k s lev
   ==> (\a. Cx(&0)) IN (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb) /\
       (!x y. x IN (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb) /\
              y IN (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
              ==> (\a. x a + y a) IN
                  (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)) /\
       (!c x. x IN (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
              ==> (\a. c * x a) IN
                  (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPSC_CLASS_SPACE_ZERO THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:gpsc_ad^2^2->complex`; `y:gpsc_ad^2^2->complex`]
    THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
      `s:(A->bool)->bool`; `lev:gpsc_ad^2^2->bool`;
      `tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
          ((A->real)->complex^2^2->complex)#
          ((gpsc_ia^2^2->complex)->complex)`;
      `x:gpsc_ad^2^2->complex`; `y:gpsc_ad^2^2->complex`;
      `Cx(&1)`; `Cx(&1)`] GPSC_CLASS_SPACE_LINEAR) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID];
    MAP_EVERY X_GEN_TAC [`c:complex`; `x:gpsc_ad^2^2->complex`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
      `s:(A->bool)->bool`; `lev:gpsc_ad^2^2->bool`;
      `tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
          ((A->real)->complex^2^2->complex)#
          ((gpsc_ia^2^2->complex)->complex)`;
      `x:gpsc_ad^2^2->complex`; `x:gpsc_ad^2^2->complex`;
      `c:complex`; `Cx(&0)`] GPSC_CLASS_SPACE_LINEAR) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]]);;

(* ========================================================================= *)
(* Class spaces on which the archimedean algebra does not act by 0 have a    *)
(* finite basis (GPS_FINDIM): the level unit, the sup bound GPS_SUP_DOMAIN   *)
(* on the slab domain, Godement's lemma, definiteness.                       *)
(* ========================================================================= *)

(* A slab domain is the carrier of the restricted Haar measure and has       *)
(* finite measure (ADELE_GL2_HAAR_FUNDAMENTAL_DOMAIN_DET_BAND_FINITE).       *)

let GPSC_SLAB_DOMAIN_FINITE = prove
 (`!(k:A ring) alpha beta (s0:gpsc_ad^2^2->bool).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==> measure_carrier
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) = s0 /\
            measure_carrier
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) IN
            measure_finite
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  SUBGOAL_THEN
   `(s0:gpsc_ad^2^2->bool) IN
    measure_finite
      (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring k) (adele_topology k)) m)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                   `s0:gpsc_ad^2^2->bool`]
      GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       :(gpsc_ad^2^2)measure_space`;
      `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`]
      ADELE_GL2_HAAR_FUNDAMENTAL_DOMAIN_DET_BAND_FINITE) THEN
    REWRITE_TAC[IN_REAL_INTERVAL; GSYM det_norm_slab] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SET_RULE `(s:B->bool) SUBSET t ==> s INTER t = s`];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL]);;

(* The continuous members that vanish off the group are a linear subspace    *)
(* (CONT_MEMBER_SUBMODULE_ZERO_ADD_CMUL of the tree).                        *)

let GPSC_CONT_MEMBERS_SUBSPACE = prove
 (`!(k:A ring) s0 xc.
      (\a. Cx(&0)) IN cbd_cont_members k s0 xc /\
      (!x y. x IN cbd_cont_members k s0 xc /\ y IN cbd_cont_members k s0 xc
             ==> (\a. x a + y a) IN cbd_cont_members k s0 xc) /\
      (!c x. x IN cbd_cont_members k s0 xc
             ==> (\a. c * x a) IN cbd_cont_members k s0 xc)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cont_members; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`]
    CONT_MEMBER_SUBMODULE_ZERO_ADD_CMUL) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "mul"))) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:gpsc_ad^2^2->complex`; `y:gpsc_ad^2^2->complex`]
    THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `gx:gpsc_ad^2^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_ADD_LID]];
    MAP_EVERY X_GEN_TAC [`c:complex`; `x:gpsc_ad^2^2->complex`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `gx:gpsc_ad^2^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]]);;

(* On a class space the level unit of fa acts by the scalar c * ch fa, so a  *)
(* bound for the values of its convolution operator is one for the members.  *)

let GPSC_LEVEL_UNIT_NORM = prove
 (`!(k:A ring) s lev.
     number_field k /\ cbd_level k s lev
     ==> ?c. &0 < c /\
             !s0 xc ev chi cht fa v gx.
                fa IN cbd_arch_algebra k (cbd_ktypes k) /\
                v IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                       (ev,chi,cht)
                ==> norm(conv_op k (cbd_level_unit k lev fa) v gx) =
                    (c * norm(cht fa)) * norm(v gx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GPS_CLASS_LEVEL_UNIT) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lu")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  USE_THEN "lu" (MP_TAC o SPECL
   [`s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(gpsc_ia^2^2->complex)->complex`; `fa:gpsc_ia^2^2->complex`;
    `v:gpsc_ad^2^2->complex`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < c ==> abs c = c`]);;

let GPSC_REAL_LE_DIV_MUL = prove
 (`!n p b l. &0 < p /\ p * n <= b * l ==> n <= (b / p) * l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(b / p) * l = (b * l) / p` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let GPS_FINDIM = prove
 (`!(k:A ring) alpha beta s0 xi md U s ev chi ch fa.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xi /\ has_modulus k xi md /\ cbd_level k s U /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\ ~(ch fa = Cx(&0))
     ==> ?bs. FINITE bs /\
              module_basis complex_ring
                (submodule_generated complex_ring
                   (product_module
                      (:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                      (\i. ring_module complex_ring))
                   (cbd_class_space k s0 xi U s (cbd_ktypes k) (ev,chi,ch)))
                bs`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`;
    `xc:gpsc_ad->complex`; `md:real`; `lev:gpsc_ad^2^2->bool`;
    `s:(A->bool)->bool`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(gpsc_ia^2^2->complex)->complex`; `fa:gpsc_ia^2^2->complex`] THEN
  STRIP_TAC THEN
  (* measure data of the ideles (ORB_DATA) and the volume (ORB_VOLUME) *)
  MP_TAC(ISPEC `k:A ring` ORB_DATA) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cbd_measure_data; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`al:real`; `be:real`; `sd:gpsc_ad^2^2->bool`;
    `nuz:(gpsc_ad)measure_space`; `omega:gpsc_ad->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `cbd_measure_data (k:A ring) alpha beta s0 nuz omega`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[cbd_measure_data]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`;
    `nuz:(gpsc_ad)measure_space`; `omega:gpsc_ad->bool`] ORB_VOLUME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the level unit of fa is a finite sum of factorizable test functions *)
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsc_ad^2^2->bool`;
    `fa:gpsc_ia^2^2->complex`] STF_LEVEL_UNIT_TEST_FN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_ktypes (k:A ring)`; `lev:gpsc_ad^2^2->bool`;
    `s:(A->bool)->bool`; `cbd_level_unit (k:A ring) lev fa`]
   STF_TEST_FN_FACTORIZABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`;
    `nuz:(gpsc_ad)measure_space`; `omega:gpsc_ad->bool`;
    `xc:gpsc_ad->complex`; `cbd_level_unit (k:A ring) lev fa`]
   GPS_SUP_DOMAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` (LABEL_TAC "sup")) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsc_ad^2^2->bool`]
    GPSC_LEVEL_UNIT_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lun"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsc_ad^2^2->bool`] GPSC_SLAB_DOMAIN_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (LABEL_TAC "fin")) THEN
  SUBGOAL_THEN
   `&0 < c0 * norm((cht:(gpsc_ia^2^2->complex)->complex) fa)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ];
    ALL_TAC] THEN
  (* the sup bound on the slab domain for the members *)
  SUBGOAL_THEN
   `!(v:gpsc_ad^2^2->complex) gx.
       v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,cht) /\
       gx IN s0
       ==> norm(v gx) <=
           (bd / (c0 * norm((cht:(gpsc_ia^2^2->complex)->complex) fa))) *
           measure_lnorm
             (restrict_measure
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               s0) (&2) v`
  (LABEL_TAC "bnd") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
      `lev:gpsc_ad^2^2->bool`; `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
      `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
       (chi:(A->real)->complex^2^2->complex),
       (cht:(gpsc_ia^2^2->complex)->complex)`;
      `v:gpsc_ad^2^2->complex`] GPSC_CLASS_FACTS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
      `lev:gpsc_ad^2^2->bool`; `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
      `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
       (chi:(A->real)->complex^2^2->complex),
       (cht:(gpsc_ia^2^2->complex)->complex)`;
      `v:gpsc_ad^2^2->complex`] GPS_CLASS_MEMBER) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    MATCH_MP_TAC GPSC_REAL_LE_DIV_MUL THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lun" (MP_TAC o SPECL
     [`s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
      `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
      `chi:(A->real)->complex^2^2->complex`;
      `cht:(gpsc_ia^2^2->complex)->complex`; `fa:gpsc_ia^2^2->complex`;
      `v:gpsc_ad^2^2->complex`; `gx:gpsc_ad^2^2`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "sup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Godement's lemma on the class space inside L2 of the slab domain *)
  MP_TAC(ISPECL
   [`restrict_measure
      (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring k) (adele_topology k)) m)
      (s0:gpsc_ad^2^2->bool)`;
    `cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k)
       ((ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
        (chi:(A->real)->complex^2^2->complex),
        (cht:(gpsc_ia^2^2->complex)->complex))`;
    `bd / (c0 * norm((cht:(gpsc_ia^2^2->complex)->complex) fa))`]
   LP_FINITE_DIMENSIONAL_AND_FINRANK_LE_OF_FORALL_AE_NORM_LE_MUL_NORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fin" ACCEPT_TAC;
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `v:gpsc_ad^2^2->complex` THEN
      DISCH_THEN(MP_TAC o MATCH_MP GPSC_CLASS_FACTS) THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`x:gpsc_ad^2^2->complex`; `y:gpsc_ad^2^2->complex`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
        `s:(A->bool)->bool`; `lev:gpsc_ad^2^2->bool`;
        `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
         (chi:(A->real)->complex^2^2->complex),
         (cht:(gpsc_ia^2^2->complex)->complex)`;
        `x:gpsc_ad^2^2->complex`; `y:gpsc_ad^2^2->complex`;
        `Cx(&1)`; `Cx(&1)`] GPSC_CLASS_SPACE_LINEAR) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID];
      MAP_EVERY X_GEN_TAC [`c:complex`; `x:gpsc_ad^2^2->complex`] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
        `s:(A->bool)->bool`; `lev:gpsc_ad^2^2->bool`;
        `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
         (chi:(A->real)->complex^2^2->complex),
         (cht:(gpsc_ia^2^2->complex)->complex)`;
        `x:gpsc_ad^2^2->complex`; `x:gpsc_ad^2^2->complex`;
        `c:complex`; `Cx(&0)`] GPSC_CLASS_SPACE_LINEAR) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
      X_GEN_TAC `v:gpsc_ad^2^2->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `gx:gpsc_ad^2^2` THEN DISCH_TAC THEN
      USE_THEN "bnd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:(gpsc_ad^2^2->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "gi")
       (CONJUNCTS_THEN2 (LABEL_TAC "gs") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `!h:gpsc_ad^2^2->complex.
       h IN bs
       ==> h IN cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,cht)`
  (LABEL_TAC "bsw") THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `bs:(gpsc_ad^2^2->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_MODULE_BASIS_FINITE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* independence: an everywhere relation is one almost everywhere *)
    X_GEN_TAC `u:(gpsc_ad^2^2->complex)->complex` THEN DISCH_TAC THEN
    USE_THEN "gi" MATCH_MP_TAC THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* spanning: equality almost everywhere on the slab domain is equality,   *)
  (* for continuous members (GPS_DEFINITE)                                  *)
  X_GEN_TAC `f:gpsc_ad^2^2->complex` THEN DISCH_TAC THEN
  USE_THEN "gs" (MP_TAC o SPEC `f:gpsc_ad^2^2->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `u:(gpsc_ad^2^2->complex)->complex` THEN
  DISCH_THEN(LABEL_TAC "ae") THEN
  MP_TAC(ISPECL [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`]
    GPSC_CONT_MEMBERS_SUBSPACE) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m0")
   (CONJUNCTS_THEN2 (LABEL_TAC "madd") (LABEL_TAC "mmul"))) THEN
  SUBGOAL_THEN
   `!h:gpsc_ad^2^2->complex.
       h IN cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,cht)
       ==> h IN cbd_cont_members k s0 xc`
  (LABEL_TAC "wm") THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP GPS_CLASS_MEMBER) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a. vsum bs (\i. (\h:gpsc_ad^2^2->complex. \a:gpsc_ad^2^2.
        (u:(gpsc_ad^2^2->complex)->complex) h * h a) i a)) IN
    cbd_cont_members (k:A ring) s0 xc`
  MP_TAC THENL
   [MATCH_MP_TAC COMPLEX_FUNCTION_SUBSPACE_VSUM THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "m0" ACCEPT_TAC; USE_THEN "madd" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `h:gpsc_ad^2^2->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "mmul" MATCH_MP_TAC THEN USE_THEN "wm" MATCH_MP_TAC THEN
    USE_THEN "bsw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\a. (f:gpsc_ad^2^2->complex) a +
         --Cx(&1) * vsum bs (\h. (u:(gpsc_ad^2^2->complex)->complex) h * h a))
    IN cbd_cont_members (k:A ring) s0 xc`
  ASSUME_TAC THENL
   [USE_THEN "madd" (MP_TAC o SPECL
     [`f:gpsc_ad^2^2->complex`;
      `\a. --Cx(&1) *
           vsum bs (\h:gpsc_ad^2^2->complex.
              (u:(gpsc_ad^2^2->complex)->complex) h * h a)`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "wm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "mmul" (MP_TAC o SPECL
       [`--Cx(&1)`;
        `\a. vsum bs (\h:gpsc_ad^2^2->complex.
              (u:(gpsc_ad^2^2->complex)->complex) h * h a)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`;
    `xc:gpsc_ad->complex`;
    `\a. (f:gpsc_ad^2^2->complex) a +
         --Cx(&1) * vsum bs (\h. (u:(gpsc_ad^2^2->complex)->complex) h * h a)`]
   GPS_DEFINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. (f:gpsc_ad^2^2->complex) x =
          vsum bs (\h. (u:(gpsc_ad^2^2->complex)->complex) h * h x)` THEN
    CONJ_TAC THENL [USE_THEN "ae" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN(fun th ->
      X_GEN_TAC `a:gpsc_ad^2^2` THEN
      MP_TAC(AP_THM th `a:gpsc_ad^2^2`)) THEN
    REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ========================================================================= *)
(* Rapid decay of the members of a class space on Siegel sets (GPS_DECAY):   *)
(* a member is, up to a nonzero scalar, the image of itself under the level  *)
(* unit of an fa with ch fa not 0 (GPS_UNIT of FLT/cbd_gps_unit.ml),         *)
(* and the sup bound of FLT/cbd_gps_decay.ml on Siegel sets applies.         *)
(* ========================================================================= *)

(* The adelic height is bounded below on a Siegel union (for the negative    *)
(* exponents): on the centre cut Siegel set it is at least c to the number   *)
(* of the embeddings, and a right translation changes it by a factor.        *)

let GPSC_SIEGEL_UNION_HEIGHT = prove
 (`!(k:A ring) (t:gpsc_ad^2^2->bool) c u d1 d2.
     number_field k /\ FINITE t /\
     t SUBSET group_carrier(general_linear_group(adele_ring k)) /\ &0 < c
     ==> ?hlow. &0 < hlow /\
                !x. x IN siegel_union k t c u d1 d2
                    ==> x IN group_carrier
                               (general_linear_group(adele_ring k)) /\
                        hlow <= adelic_height k x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:gpsc_ad^2^2->bool`]
    ADELIC_HEIGHT_MUL_COMPACT_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_COMPACT_IN THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap:real` (X_CHOOSE_THEN `bup:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "hb"))))) THEN
  EXISTS_TAC `kap * c pow CARD(complex_embeddings (k:A ring))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  REWRITE_TAC[siegel_union; UNIONS_GSPEC; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `x:gpsc_ad^2^2` THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:gpsc_ad^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `gx:gpsc_ad^2^2` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)))) THEN
  REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lz") (LABEL_TAC "loc")) THEN
  SUBGOAL_THEN
   `(gx:gpsc_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (x0:gpsc_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "lz" (MP_TAC o REWRITE_RULE[adelic_level_zero; IN_ELIM_THM])
      THEN SIMP_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `kap * adelic_height (k:A ring) gx` THEN CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "hb" (MP_TAC o SPECL [`gx:gpsc_ad^2^2`; `x0:gpsc_ad^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN
  SUBGOAL_THEN `ring_matrix (adele_ring (k:A ring)) (gx:gpsc_ad^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(gx:gpsc_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `gx:gpsc_ad^2^2`; `ring_1 (adele_ring (k:A ring))`]
   ADELIC_HEIGHT_LEVEL_ZERO_MUL_SCALAR) THEN
  ASM_SIMP_TAC[RING_UNIT_1; RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_RID] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[arch_height] THEN
  SUBGOAL_THEN
   `c pow CARD(complex_embeddings (k:A ring)) =
    product (complex_embeddings k) (\e:A->complex. c)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_CONST; FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  MATCH_MP_TAC PRODUCT_LE THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; REAL_LT_IMP_LE] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((lambda i j. ((ring_matrix_map FST (gx:gpsc_ad^2^2):gpsc_ia^2^2)$i$j) e)
     :complex^2^2) =
    (lambda i j. FST(gx$i$j) e)`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map]; ALL_TAC] THEN
  USE_THEN "loc" (MP_TAC o SPEC `e:A->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

(* The power with a negative exponent is antitone on the positive reals.     *)

let GPSC_RPOW_NEG_ANTIMONO = prove
 (`!a b m. &0 < a /\ a <= b /\ m <= &0 ==> b rpow m <= a rpow m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m = --(--m)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC BINOP_CONV [RPOW_NEG] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[RPOW_POS_LT] THEN
  MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC);;

(* The sup bound on a Siegel union for the members of the class spaces of a  *)
(* level, uniformly in the class: norm(cht fa) * norm(v x) decays like any   *)
(* power of 1 + height, with a constant times the L2 norm of v on the slab   *)
(* domain (GPS_SUP_CUSPIDAL for the level unit of fa).                       *)

let GPSC_CLASS_SUP_SIEGEL = prove
 (`!(k:A ring) alpha beta s0 xc lev s fa (t:gpsc_ad^2^2->bool) c u d1 d2 m.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s lev /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\ FINITE t /\
     t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1
     ==> ?bd. !ev chi cht v x.
           v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,cht) /\
           x IN siegel_union k t c u d1 d2
           ==> norm(cht fa) * norm(v x) * (&1 + adelic_height k x) rpow m <=
               bd *
               measure_lnorm
                 (restrict_measure
                   (@m. haar_measure (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                                                   (adele_topology k)) m)
                   s0) (&2) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ORB_DATA) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cbd_measure_data; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`al:real`; `be:real`; `sd:gpsc_ad^2^2->bool`;
    `nuz:(gpsc_ad)measure_space`; `omega:gpsc_ad->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `cbd_measure_data (k:A ring) alpha beta s0 nuz omega`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[cbd_measure_data]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`;
    `nuz:(gpsc_ad)measure_space`; `omega:gpsc_ad->bool`] ORB_VOLUME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsc_ad^2^2->bool`;
    `fa:gpsc_ia^2^2->complex`] STF_LEVEL_UNIT_TEST_FN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_ktypes (k:A ring)`; `lev:gpsc_ad^2^2->bool`;
    `s:(A->bool)->bool`; `cbd_level_unit (k:A ring) lev fa`]
   STF_TEST_FN_FACTORIZABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`;
    `nuz:(gpsc_ad)measure_space`; `omega:gpsc_ad->bool`;
    `xc:gpsc_ad->complex`; `cbd_level_unit (k:A ring) lev fa`;
    `t:gpsc_ad^2^2->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`;
    `m:real`] GPS_SUP_CUSPIDAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` (LABEL_TAC "sup")) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsc_ad^2^2->bool`]
    GPSC_LEVEL_UNIT_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lun"))) THEN
  EXISTS_TAC `bd / c0` THEN
  MAP_EVERY X_GEN_TAC
   [`ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(gpsc_ia^2^2->complex)->complex`; `v:gpsc_ad^2^2->complex`;
    `x:gpsc_ad^2^2`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
    `lev:gpsc_ad^2^2->bool`; `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
    `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
     (chi:(A->real)->complex^2^2->complex),
     (cht:(gpsc_ia^2^2->complex)->complex)`;
    `v:gpsc_ad^2^2->complex`] GPSC_CLASS_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
    `lev:gpsc_ad^2^2->bool`; `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
    `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
     (chi:(A->real)->complex^2^2->complex),
     (cht:(gpsc_ia^2^2->complex)->complex)`;
    `v:gpsc_ad^2^2->complex`] GPS_CLASS_MEMBER) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  MATCH_MP_TAC GPSC_REAL_LE_DIV_MUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `c0 * norm((cht:(gpsc_ia^2^2->complex)->complex) fa) *
         norm((v:gpsc_ad^2^2->complex) x) *
         (&1 + adelic_height (k:A ring) x) rpow m =
    norm(conv_op k (cbd_level_unit k lev fa) v x) *
    (&1 + adelic_height k x) rpow m`
  SUBST1_TAC THENL
   [USE_THEN "lun" (MP_TAC o SPECL
     [`s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
      `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
      `chi:(A->real)->complex^2^2->complex`;
      `cht:(gpsc_ia^2^2->complex)->complex`; `fa:gpsc_ia^2^2->complex`;
      `v:gpsc_ad^2^2->complex`; `x:gpsc_ad^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC;
    USE_THEN "sup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* GPS_DECAY. GPS_UNIT: FLT/cbd_gps_unit.ml.                                 *)

let GPS_DECAY = prove
 (`!(k:A ring) alpha beta s0 xi md U s ev chi ch f t c u d1 d2 m.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xi /\ has_modulus k xi md /\ cbd_level k s U /\
     chi IN cbd_ktypes k /\
     f IN cbd_class_space k s0 xi U s (cbd_ktypes k) (ev,chi,ch) /\
     FINITE t /\
     t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     &0 < c /\ &0 < d1
     ==> ?C. !g. g IN siegel_union k t c u d1 d2
                 ==> norm(f g) * adelic_height k g rpow m <= C`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`;
    `xc:gpsc_ad->complex`; `md:real`; `lev:gpsc_ad^2^2->bool`;
    `s:(A->bool)->bool`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(gpsc_ia^2^2->complex)->complex`; `f:gpsc_ad^2^2->complex`;
    `t:gpsc_ad^2^2->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`;
    `m:real`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(f:gpsc_ad^2^2->complex) = (\gx. Cx(&0))` THENL
   [EXISTS_TAC `&0` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_0; REAL_MUL_LZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`;
    `xc:gpsc_ad->complex`; `md:real`; `lev:gpsc_ad^2^2->bool`;
    `s:(A->bool)->bool`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(gpsc_ia^2^2->complex)->complex`; `f:gpsc_ad^2^2->complex`]
   GPS_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:gpsc_ia^2^2->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < norm((cht:(gpsc_ia^2^2->complex)->complex) fa)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `t:gpsc_ad^2^2->bool`; `c:real`; `u:real`; `d1:real`;
    `d2:real`] GPSC_SIEGEL_UNION_HEIGHT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hlow:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hh"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`;
    `xc:gpsc_ad->complex`; `lev:gpsc_ad^2^2->bool`; `s:(A->bool)->bool`;
    `fa:gpsc_ia^2^2->complex`; `t:gpsc_ad^2^2->bool`; `c:real`; `u:real`;
    `d1:real`; `d2:real`; `max m (&0)`] GPSC_CLASS_SUP_SIEGEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` (LABEL_TAC "sb")) THEN
  EXISTS_TAC
   `((bd / norm((cht:(gpsc_ia^2^2->complex)->complex) fa)) *
     measure_lnorm
       (restrict_measure
         (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
                (general_linear_topology (adele_ring k) (adele_topology k)) m)
         s0) (&2) (f:gpsc_ad^2^2->complex)) *
    hlow rpow (min m (&0))` THEN
  X_GEN_TAC `gx:gpsc_ad^2^2` THEN DISCH_TAC THEN
  USE_THEN "hh" (MP_TAC o SPEC `gx:gpsc_ad^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "sb" (MP_TAC o SPECL
   [`ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(gpsc_ia^2^2->complex)->complex`; `f:gpsc_ad^2^2->complex`;
    `gx:gpsc_ad^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ABBREV_TAC `hx = adelic_height (k:A ring) gx` THEN
  SUBGOAL_THEN `&0 < hx` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* norm(f gx) * (1 + hx)^(max m 0) <= (bd / norm(cht fa)) * lnorm f *)
  SUBGOAL_THEN
   `norm((f:gpsc_ad^2^2->complex) gx) * (&1 + hx) rpow (max m (&0)) <=
    (bd / norm((cht:(gpsc_ia^2^2->complex)->complex) fa)) *
    measure_lnorm
      (restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring k) (adele_topology k)) m)
        s0) (&2) f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSC_REAL_LE_DIV_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* hx^m <= (1 + hx)^(max m 0) * hlow^(min m 0) *)
  SUBGOAL_THEN
   `hx rpow m <= (&1 + hx) rpow (max m (&0)) * hlow rpow (min m (&0))`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `&0 <= m` THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 <= m ==> max m (&0) = m /\ min m (&0) = &0`;
                   RPOW_0; REAL_MUL_RID] THEN
      MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ARITH
        `~(&0 <= m) ==> max m (&0) = &0 /\ min m (&0) = m`;
                   RPOW_0; REAL_MUL_LID] THEN
      MATCH_MP_TAC GPSC_RPOW_NEG_ANTIMONO THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `norm((f:gpsc_ad^2^2->complex) gx) *
    (&1 + hx) rpow (max m (&0)) * hlow rpow (min m (&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* A uniform bound of the archimedean coordinate over the classes            *)
(* (GPS_ARCH_FACTOR_BOUND): norm(ch fa) is at most the integral of           *)
(* norm(fa y) times the idele norm of det y to the power md / 2, on every    *)
(* nonzero class space of a central character of modulus md. Pointwise       *)
(* route: for a member v the function norm(v x) / (idele norm of det x) to   *)
(* the power md / 2 is invariant under GL2(k) and the centre and bounded     *)
(* (sup bound on a covering Siegel union); the convolution with fa improves  *)
(* a bound M to M * C / norm(ch fa), so C < norm(ch fa) would give v = 0.    *)
(* ========================================================================= *)

let GPSC_REAL_BOUND_TRANSFER = prove
 (`!nx am dt b1 b2.
        &0 < am /\ &0 < dt /\ &0 <= nx /\ am * nx <= b1 /\
        inv(dt * am) <= b2
        ==> nx <= (b1 * b2) * dt`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `nx = ((am * nx) * inv(dt * am)) * dt` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < am` THEN UNDISCH_TAC `&0 < dt` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let GPSC_RPOW_SQUARE_HALF = prove
 (`!a md. &0 < a ==> (a pow 2) rpow (md / &2) = a rpow md`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN
  ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

let GPSC_REAL_STEP = prove
 (`!n1 nx mb p cwt dt.
        &0 < n1 /\ n1 * nx <= ((mb * p) * cwt) * dt
        ==> nx <= (mb * (cwt / n1) * p) * dt`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(mb * (cwt / n1) * p) * dt = (((mb * p) * cwt) * dt) / n1`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

(* Left translation by a rational point and multiplication by a central      *)
(* idele: the value of an automorphic function with central character xc of  *)
(* modulus md and the power md / 2 of the idele norm of the determinant are  *)
(* multiplied by the same factor.                                            *)

let GPSC_CENTRAL_TRANSLATE = prove
 (`!(k:A ring) xc md (v:gpsc_ad^2^2->complex) (q:A^2^2) x z.
     number_field k /\ has_modulus k xc md /\
     is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
     q IN group_carrier(general_linear_group k) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     ring_unit (adele_ring k) z
     ==> ring_matrix_mul (adele_ring k)
           (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) q) x)
           (ring_matrix_scalar (adele_ring k) z) IN
         group_carrier(general_linear_group(adele_ring k)) /\
         norm(v(ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                    (ring_matrix_map (adele_map k) q) x)
                 (ring_matrix_scalar (adele_ring k) z))) =
         idele_norm k z rpow md * norm(v x) /\
         idele_norm k
           (ring_matrix_det (adele_ring k)
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k)
                  (ring_matrix_map (adele_map k) q) x)
               (ring_matrix_scalar (adele_ring k) z))) rpow (md / &2) =
         idele_norm k (ring_matrix_det (adele_ring k) x) rpow (md / &2) *
         idele_norm k z rpow md`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_ls_xi_function; has_modulus; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mod")
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "cen"))
     STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC
   `qx:gpsc_ad^2^2 =
    ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k) (q:A^2^2)) x` THEN
  ABBREV_TAC
   `sz:gpsc_ad^2^2 = ring_matrix_scalar (adele_ring (k:A ring)) z` THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_GLOBAL_POINTS_IN_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(qx:gpsc_ad^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
    (sz:gpsc_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["qx"; "sz"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (qx:gpsc_ad^2^2) sz =
    ring_matrix_mul (adele_ring k) sz qx`
  ASSUME_TAC THENL
   [EXPAND_TAC "sz" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    UNDISCH_TAC
     `(qx:gpsc_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "sz" THEN
    USE_THEN "cen" (MP_TAC o SPECL [`z:gpsc_ad`; `qx:gpsc_ad^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "qx" THEN
    USE_THEN "inv" (MP_TAC o SPECL [`q:A^2^2`; `x:gpsc_ad^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `idele_norm (k:A ring)
        (ring_matrix_det (adele_ring k)
          (ring_matrix_mul (adele_ring k) (qx:gpsc_ad^2^2) sz)) =
      idele_norm k (ring_matrix_det (adele_ring k) (x:gpsc_ad^2^2)) *
      idele_norm k z pow 2`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `qx:gpsc_ad^2^2`; `sz:gpsc_ad^2^2`]
        IDELE_NORM_DET_RING_MATRIX_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MAP_EVERY EXPAND_TAC ["qx"; "sz"] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)`;
        `x:gpsc_ad^2^2`] IDELE_NORM_DET_RING_MATRIX_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[IDELE_NORM_DET_GLOBAL_POINTS;
                   IDELE_NORM_RING_MATRIX_DET_SCALAR; REAL_MUL_LID];
      ALL_TAC] THEN
    REWRITE_TAC[RPOW_MUL] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GPSC_RPOW_SQUARE_HALF THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]]);;

(* On a Siegel union with the determinant bounds d1 = d2 = 1 the idele norm  *)
(* of the determinant takes the values of the finitely many translating      *)
(* elements only.                                                            *)

let GPSC_SIEGEL_UNIT_DET = prove
 (`!(k:A ring) (t:gpsc_ad^2^2->bool) c u y.
     number_field k /\
     t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
     y IN siegel_union k t c u (&1) (&1)
     ==> ?x0. x0 IN t /\
              idele_norm k (ring_matrix_det (adele_ring k) y) =
              idele_norm k (ring_matrix_det (adele_ring k) x0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[siegel_union; UNIONS_GSPEC; IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x0:gpsc_ad^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `gx:gpsc_ad^2^2`
       (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)))))) THEN
  REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lz") (LABEL_TAC "loc")) THEN
  EXISTS_TAC `x0:gpsc_ad^2^2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(gx:gpsc_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (x0:gpsc_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "lz" (MP_TAC o REWRITE_RULE[adelic_level_zero; IN_ELIM_THM])
      THEN SIMP_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gx:gpsc_ad^2^2`; `x0:gpsc_ad^2^2`]
    IDELE_NORM_DET_RING_MATRIX_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(MESON[REAL_MUL_LID] `a = &1 ==> a * b = b`) THEN
  MP_TAC(ISPECL [`k:A ring`; `gx:gpsc_ad^2^2`]
    IDELE_NORM_DET_ADELIC_LEVEL_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "lz" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC PRODUCT_EQ_1 THEN X_GEN_TAC `e:A->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "loc" (MP_TAC o SPEC `e:A->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REAL_ARITH_TAC]);;

(* A member of a class space on which fa acts by a nonzero scalar is         *)
(* bounded by a constant times the power md / 2 of the idele norm of the     *)
(* determinant, on all of GL2 of the adeles: the sup bound on a Siegel       *)
(* union that covers modulo GL2(k) and the centre (CENTRE_CUT_SIEGEL_SET_    *)
(* FINITE_COVER of the tree), and the invariances.                           *)

let GPSC_CLASS_MODULUS_BOUND = prove
 (`!(k:A ring) alpha beta s0 xc md lev s ev chi cht fa
    (v:gpsc_ad^2^2->complex).
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\ ~(cht fa = Cx(&0)) /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,cht)
     ==> ?mb. &0 < mb /\
              !x. x IN group_carrier(general_linear_group(adele_ring k))
                  ==> norm(v x) <=
                      mb * idele_norm k (ring_matrix_det (adele_ring k) x)
                           rpow (md / &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
    `lev:gpsc_ad^2^2->bool`; `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
    `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
     (chi:(A->real)->complex^2^2->complex),
     (cht:(gpsc_ia^2^2->complex)->complex)`;
    `v:gpsc_ad^2^2->complex`] GPSC_CLASS_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPEC `k:A ring` CENTRE_CUT_SIEGEL_SET_FINITE_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:gpsc_ad^2^2->bool` (X_CHOOSE_THEN `c:real`
   (X_CHOOSE_THEN `u:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (MP_TAC o SPECL [`&1`; `&1`]))))))) THEN
  REWRITE_TAC[REAL_LT_01; REAL_LE_REFL] THEN
  SUBGOAL_THEN
   `UNIONS (IMAGE (\x. IMAGE (\h. ring_matrix_mul (adele_ring (k:A ring)) h x)
                             (centre_cut_siegel_set k c u (&1) (&1)))
                  (t:gpsc_ad^2^2->bool)) =
    siegel_union k t c u (&1) (&1)`
  SUBST1_TAC THENL [REWRITE_TAC[siegel_union; SIMPLE_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[covers_mod_centre] THEN DISCH_THEN(LABEL_TAC "cov") THEN
  (* the sup bound on the union *)
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`;
    `xc:gpsc_ad->complex`; `lev:gpsc_ad^2^2->bool`; `s:(A->bool)->bool`;
    `fa:gpsc_ia^2^2->complex`; `t:gpsc_ad^2^2->bool`; `c:real`; `u:real`;
    `&1`; `&1`; `&0`] GPSC_CLASS_SUP_SIEGEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  REWRITE_TAC[RPOW_0; REAL_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` (MP_TAC o SPECL
   [`ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(gpsc_ia^2^2->complex)->complex`; `v:gpsc_ad^2^2->complex`])) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sb") THEN
  SUBGOAL_THEN `&0 < norm((cht:(gpsc_ia^2^2->complex)->complex) fa)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  ABBREV_TAC
   `b1 = (bd / norm((cht:(gpsc_ia^2^2->complex)->complex) fa)) *
         measure_lnorm
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             s0) (&2) (v:gpsc_ad^2^2->complex)` THEN
  SUBGOAL_THEN
   `!y. y IN siegel_union (k:A ring) t c u (&1) (&1)
        ==> norm((v:gpsc_ad^2^2->complex) y) <= b1`
  (LABEL_TAC "b1") THENL
   [X_GEN_TAC `y:gpsc_ad^2^2` THEN DISCH_TAC THEN EXPAND_TAC "b1" THEN
    MATCH_MP_TAC GPSC_REAL_LE_DIV_MUL THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "sb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* the inverse power of the determinant on the union *)
  MP_TAC(ISPECL
   [`\x0:gpsc_ad^2^2.
       inv(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x0)
           rpow (md / &2))`;
    `t:gpsc_ad^2^2->bool`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:real` (LABEL_TAC "b2")) THEN
  EXISTS_TAC `abs(b1 * b2) + &1` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:gpsc_ad^2^2` THEN DISCH_TAC THEN
  USE_THEN "cov" (MP_TAC o SPEC `x:gpsc_ad^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A^2^2` (X_CHOOSE_THEN `z:gpsc_ad`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `xc:gpsc_ad->complex`; `md:real`; `v:gpsc_ad^2^2->complex`;
    `q:A^2^2`; `x:gpsc_ad^2^2`; `z:gpsc_ad`] GPSC_CENTRAL_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `y:gpsc_ad^2^2 =
    ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
         (ring_matrix_map (adele_map k) (q:A^2^2)) x)
      (ring_matrix_scalar (adele_ring k) z)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2"))) THEN
  DISCH_TAC THEN
  USE_THEN "b1" (MP_TAC o SPEC `y:gpsc_ad^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "i1")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `t:gpsc_ad^2^2->bool`; `c:real`; `u:real`; `y:gpsc_ad^2^2`]
   GPSC_SIEGEL_UNIT_DET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:gpsc_ad^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e3"))) THEN
  USE_THEN "b2" (MP_TAC o SPEC `x0:gpsc_ad^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "i2")] THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring) z rpow md /\
    &0 < idele_norm k (ring_matrix_det (adele_ring k) (x:gpsc_ad^2^2))
         rpow (md / &2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LT THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(x:gpsc_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `(b1 * b2) *
    idele_norm (k:A ring) (ring_matrix_det (adele_ring k) (x:gpsc_ad^2^2))
    rpow (md / &2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GPSC_REAL_BOUND_TRANSFER THEN
    EXISTS_TAC `idele_norm (k:A ring) z rpow md` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[NORM_POS_LE];
      USE_THEN "e1" (SUBST1_TAC o SYM) THEN USE_THEN "i1" ACCEPT_TAC;
      USE_THEN "e2" (SUBST1_TAC o SYM) THEN USE_THEN "e3" SUBST1_TAC THEN
      USE_THEN "i2" ACCEPT_TAC];
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* The weight of the bound: norm(fa y) times the power md / 2 of the idele   *)
(* norm of det y is integrable on GL2 of the infinite adeles (a continuous   *)
(* function with compact support).                                           *)

let GPSC_ARCH_WEIGHT_INTEGRABLE = prove
 (`!(k:A ring) md (fa:gpsc_ia^2^2->complex).
     number_field k /\ is_arch_test_factor k fa
     ==> measure_real_integrable (arch_haar_gl2 k)
           (\y. norm(fa y *
                     Cx(idele_norm k
                          (ring_matrix_det (adele_ring k)
                             (arch_gl_embedding k y)) rpow (md / &2))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_HAAR_FUBINI) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:gpsc_ia^2^2->bool` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(infinite_adele_ring (k:A ring))
     :(gpsc_ia^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(gpsc_ia^2^2)topology`;
    `cpt:gpsc_ia^2^2->bool`] THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `(\y:gpsc_ia^2^2.
         Cx(idele_norm (k:A ring)
              (ring_matrix_det (adele_ring k) (arch_gl_embedding k y))
            rpow (md / &2))) =
      (\gx:gpsc_ad^2^2.
         Cx(idele_norm k (ring_matrix_det (adele_ring k) gx)
            rpow (md / &2))) o
      (arch_gl_embedding k)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(gpsc_ad^2^2)topology` THEN
    ASM_SIMP_TAC[GPSU_CONTINUOUS_ARCH_GL_EMBEDDING;
                 CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO]]);;

(* The step: if fa acts on v by the scalar cf (through cbd_arch_conv) and    *)
(* norm(v x) is at most mb times the power md / 2 of the idele norm of       *)
(* det x, then norm(cf) * norm(v x) is at most mb times the integral of the  *)
(* weight times that power.                                                  *)

let GPSC_ARCH_CONV_BOUND_STEP = prove
 (`!(k:A ring) md (fa:gpsc_ia^2^2->complex) (v:gpsc_ad^2^2->complex) cf mb.
     number_field k /\ is_arch_test_factor k fa /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       v /\
     cbd_arch_conv k fa v = (\gx. cf * v gx) /\
     (!x. x IN group_carrier(general_linear_group(adele_ring k))
          ==> norm(v x) <=
              mb * idele_norm k (ring_matrix_det (adele_ring k) x)
                   rpow (md / &2))
     ==> !x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> norm(cf) * norm(v x) <=
                 (mb *
                  measure_real_integral (arch_haar_gl2 k)
                    (\y. norm(fa y *
                              Cx(idele_norm k
                                   (ring_matrix_det (adele_ring k)
                                      (arch_gl_embedding k y))
                                 rpow (md / &2))))) *
                 idele_norm k (ring_matrix_det (adele_ring k) x)
                 rpow (md / &2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eig")
     (LABEL_TAC "bnd"))))) THEN
  X_GEN_TAC `x:gpsc_ad^2^2` THEN DISCH_THEN(LABEL_TAC "xg") THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_HAAR_FUBINI) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `md:real`; `fa:gpsc_ia^2^2->complex`]
    GPSC_ARCH_WEIGHT_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "wi")] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:gpsc_ad^2^2->complex`;
    `fa:gpsc_ia^2^2->complex`; `x:gpsc_ad^2^2`] GPSC_ARCH_CONV_INTEGRAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ci" o CONJUNCT2)] THEN
  ABBREV_TAC
   `dt = idele_norm (k:A ring)
           (ring_matrix_det (adele_ring k) (x:gpsc_ad^2^2))
         rpow (md / &2)` THEN
  (* the value of the convolution at x *)
  SUBGOAL_THEN
   `norm(cf:complex) * norm((v:gpsc_ad^2^2->complex) x) =
    norm(measure_integral (arch_haar_gl2 (k:A ring))
          (\y. v(ring_matrix_mul (adele_ring k) x (arch_gl_embedding k y)) *
               (fa:gpsc_ia^2^2->complex) y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN AP_TERM_TAC THEN
    USE_THEN "eig" (MP_TAC o C AP_THM `x:gpsc_ad^2^2`) THEN
    REWRITE_TAC[cbd_arch_conv] THEN
    USE_THEN "xg" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `measure_real_integral (arch_haar_gl2 (k:A ring))
      (\y. norm((v:gpsc_ad^2^2->complex)
                  (ring_matrix_mul (adele_ring k) x (arch_gl_embedding k y)) *
                (fa:gpsc_ia^2^2->complex) y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NORM_MEASURE_INTEGRAL_LE_INTEGRAL_NORM THEN
    USE_THEN "ci" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\y. norm((fa:gpsc_ia^2^2->complex) y *
              Cx(idele_norm (k:A ring)
                   (ring_matrix_det (adele_ring k) (arch_gl_embedding k y))
                 rpow (md / &2)))`;
    `mb * dt:real`] MEASURE_REAL_INTEGRAL_LMUL) THEN
  ANTS_TAC THENL [USE_THEN "wi" ACCEPT_TAC; REWRITE_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ri") (LABEL_TAC "rv")) THEN
  SUBGOAL_THEN
   `(mb *
     measure_real_integral (arch_haar_gl2 (k:A ring))
       (\y. norm((fa:gpsc_ia^2^2->complex) y *
                 Cx(idele_norm k
                      (ring_matrix_det (adele_ring k) (arch_gl_embedding k y))
                    rpow (md / &2))))) * dt =
    (mb * dt) *
    measure_real_integral (arch_haar_gl2 k)
       (\y. norm(fa y *
                 Cx(idele_norm k
                      (ring_matrix_det (adele_ring k) (arch_gl_embedding k y))
                    rpow (md / &2))))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "rv" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE THEN
    USE_THEN "ci" ACCEPT_TAC;
    USE_THEN "ri" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
  USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `y:gpsc_ia^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `arch_gl_embedding (k:A ring) (y:gpsc_ia^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ADELE_GL2_EMBEDDINGS_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (x:gpsc_ad^2^2)
      (arch_gl_embedding k (y:gpsc_ia^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "bnd" (MP_TAC o SPEC
   `ring_matrix_mul (adele_ring (k:A ring)) (x:gpsc_ad^2^2)
      (arch_gl_embedding k (y:gpsc_ia^2^2))`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:gpsc_ad^2^2`;
    `arch_gl_embedding (k:A ring) (y:gpsc_ia^2^2)`]
   IDELE_NORM_DET_RING_MATRIX_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[RPOW_MUL] THEN
  ABBREV_TAC
   `wr = idele_norm (k:A ring)
           (ring_matrix_det (adele_ring k)
              (arch_gl_embedding k (y:gpsc_ia^2^2))) rpow (md / &2)` THEN
  SUBGOAL_THEN `&0 < wr` ASSUME_TAC THENL
   [EXPAND_TAC "wr" THEN MATCH_MP_TAC RPOW_POS_LT THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `arch_gl_embedding (k:A ring) (y:gpsc_ia^2^2) IN
      group_carrier(general_linear_group(adele_ring k))` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < w ==> abs w = w`] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(mb * dt * wr) * norm((fa:gpsc_ia^2^2->complex) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]);;

(* GPS_ARCH_FACTOR_BOUND (a statement that FLT/cbd_cmp_tables.ml uses):      *)
(* the constant is the integral of the weight.                               *)

let GPS_ARCH_FACTOR_BOUND = prove
 (`!(k:A ring) md fa.
     number_field k /\ fa IN cbd_arch_algebra k (cbd_ktypes k)
     ==> ?C. !alpha beta s0 xi U s ev chi ch.
               is_slab_fundamental_domain k alpha beta s0 /\
               hecke_character k xi /\ has_modulus k xi md /\
               cbd_level k s U /\
               ~(cbd_class_space k s0 xi U s (cbd_ktypes k) (ev,chi,ch)
                 SUBSET {(\g. Cx(&0))})
               ==> norm(ch fa) <= C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `is_arch_test_factor (k:A ring) (fa:gpsc_ia^2^2->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `md:real`; `fa:gpsc_ia^2^2->complex`]
    GPSC_ARCH_WEIGHT_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "wi")] THEN
  ABBREV_TAC
   `cwt = measure_real_integral (arch_haar_gl2 (k:A ring))
           (\y. norm((fa:gpsc_ia^2^2->complex) y *
                     Cx(idele_norm k
                          (ring_matrix_det (adele_ring k)
                             (arch_gl_embedding k y)) rpow (md / &2))))` THEN
  SUBGOAL_THEN `&0 <= cwt` ASSUME_TAC THENL
   [EXPAND_TAC "cwt" THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
    CONJ_TAC THENL [USE_THEN "wi" ACCEPT_TAC; REWRITE_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  EXISTS_TAC `cwt:real` THEN
  MAP_EVERY X_GEN_TAC
   [`alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
    `lev:gpsc_ad^2^2->bool`; `s:(A->bool)->bool`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(gpsc_ia^2^2->complex)->complex`] THEN
  REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `v:gpsc_ad^2^2->complex` STRIP_ASSUME_TAC))))) THEN
  ASM_CASES_TAC `(cht:(gpsc_ia^2^2->complex)->complex) fa = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_0]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm((cht:(gpsc_ia^2^2->complex)->complex) fa)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  (* the facts on the member v *)
  MP_TAC(ISPECL
   [`k:A ring`; `s0:gpsc_ad^2^2->bool`; `xc:gpsc_ad->complex`;
    `lev:gpsc_ad^2^2->bool`; `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
    `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
     (chi:(A->real)->complex^2^2->complex),
     (cht:(gpsc_ia^2^2->complex)->complex)`;
    `v:gpsc_ad^2^2->complex`] GPSC_CLASS_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "off")))) THEN
  SUBGOAL_THEN
   `cbd_arch_conv (k:A ring) fa (v:gpsc_ad^2^2->complex) =
    (\gx. (cht:(gpsc_ia^2^2->complex)->complex) fa * v gx)`
  (LABEL_TAC "eig") THENL
   [UNDISCH_TAC
     `(v:gpsc_ad^2^2->complex) IN
      cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,cht)` THEN
    REWRITE_TAC[cbd_class_space; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `fa:gpsc_ia^2^2->complex` o
      CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  (* a point where v is not 0 *)
  SUBGOAL_THEN
   `?x0. x0 IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
         ~((v:gpsc_ad^2^2->complex) x0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((v:gpsc_ad^2^2->complex) = (\gx. Cx(&0)))` THEN
    REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x0:gpsc_ad^2^2` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `(x0:gpsc_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "off" (MP_TAC o SPEC `x0:gpsc_ad^2^2`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsc_ad^2^2->bool`;
    `xc:gpsc_ad->complex`; `md:real`; `lev:gpsc_ad^2^2->bool`;
    `s:(A->bool)->bool`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `cht:(gpsc_ia^2^2->complex)->complex`; `fa:gpsc_ia^2^2->complex`;
    `v:gpsc_ad^2^2->complex`] GPSC_CLASS_MODULUS_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mb:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b0"))) THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `qr = cwt / norm((cht:(gpsc_ia^2^2->complex)->complex) fa)` THEN
  SUBGOAL_THEN `&0 <= qr /\ qr < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "qr" THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LT_LDIV_EQ;
                 REAL_MUL_LID];
    ALL_TAC] THEN
  (* the bound improves by the factor qr at every step *)
  SUBGOAL_THEN
   `!n x. x IN group_carrier(general_linear_group(adele_ring (k:A ring)))
          ==> norm((v:gpsc_ad^2^2->complex) x) <=
              (mb * qr pow n) *
              idele_norm k (ring_matrix_det (adele_ring k) x)
              rpow (md / &2)`
  (LABEL_TAC "it") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[real_pow; REAL_MUL_RID] THEN USE_THEN "b0" ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `md:real`; `fa:gpsc_ia^2^2->complex`;
      `v:gpsc_ad^2^2->complex`;
      `(cht:(gpsc_ia^2^2->complex)->complex) fa`; `mb * qr pow n`]
     GPSC_ARCH_CONV_BOUND_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      fst(dest_var(rand(concl th))) = "cwt")) THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:gpsc_ad^2^2` THEN
    DISCH_THEN(fun th -> DISCH_THEN(fun xg -> MP_TAC(MP th xg))) THEN
    REWRITE_TAC[real_pow] THEN EXPAND_TAC "qr" THEN DISCH_TAC THEN
    MATCH_MP_TAC GPSC_REAL_STEP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* at a point where v is not 0 the bounds tend to 0 *)
  ABBREV_TAC
   `d0 = idele_norm (k:A ring)
           (ring_matrix_det (adele_ring k) (x0:gpsc_ad^2^2))
         rpow (md / &2)` THEN
  SUBGOAL_THEN `&0 < d0` ASSUME_TAC THENL
   [EXPAND_TAC "d0" THEN MATCH_MP_TAC RPOW_POS_LT THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(x0:gpsc_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm((v:gpsc_ad^2^2->complex) x0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qr:real`; `norm((v:gpsc_ad^2^2->complex) x0) / (mb * d0)`]
   REAL_ARCH_POW_INV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC) THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LT_MUL] THEN
  USE_THEN "it" (MP_TAC o SPECL [`n:num`; `x0:gpsc_ad^2^2`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    fst(dest_var(rand(concl th))) = "d0")) THEN
  REAL_ARITH_TAC);;


remove_type_abbrev "gpsc_ad";;
remove_type_abbrev "gpsc_ia";;
the_interface := cbd_gps_class_saved_interface;;
type_invention_error := cbd_gps_class_saved_tie;;
