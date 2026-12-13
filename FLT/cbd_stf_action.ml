(* ========================================================================= *)
(* Langlands-Tunnell at 3: the action of test functions on GL2 of the adeles *)
(* of a number field k on functions on that group: the bridge between        *)
(* conv_op (right convolution with a test function) and the local Hecke      *)
(* algebra at a prime, and commutation of the Hecke operators cbd_hecke_op   *)
(* and of the archimedean convolutions cbd_arch_conv.                        *)
(*                                                                           *)
(* Notation: G = GL2 of the adeles, haar = the Haar measure of conv_op,      *)
(* emb x = finite_gl_embedding k (local_gl_embedding (ring_of_integers k) p  *)
(* x) for x in GL2 of the completion at a prime p, K = local_integral_set k  *)
(* p, R(f) = conv_op k f, so that R(f) v g is the integral of v(g y) f(y),   *)
(* T = cbd_hecke_op k pr reps, T v x = the sum of the v(x * reps i).         *)
(*                                                                           *)
(* PART 1, GENERAL STATEMENTS (standard form; they stand                     *)
(* where they are first used):                                               *)
(*   RIGHT_INVARIANT_MEASURE_INTEGRABLE, LEFT_INVARIANT_MEASURE_INTEGRABLE   *)
(*                             integrability is invariant under translation  *)
(*   HECKE_FUNCTIONS_FINITE_RIGHT_COSETS  the support of a Hecke function    *)
(*                             consists of finitely many RIGHT cosets when   *)
(*                             every double coset has finitely many left     *)
(*                             cosets (by inversion)                         *)
(*   LEFT_INVARIANT_EXPAND_RIGHT_COSETS, RIGHT_INVARIANT_EXPAND_LEFT_COSETS  *)
(*                             an invariant function is the sum over the     *)
(*                             cosets of its support of its values times     *)
(*                             the indicators                                *)
(*   HECKE_COSET_SYSTEM_IN_CARRIER, HECKE_COSET_SYSTEM_LMUL,                 *)
(*   HECKE_COSET_SYSTEM_MEETS, HECKE_COSET_SYSTEM_INDICATOR_SUM,             *)
(*   LEFT_COSET_SELECT, IN_DOUBLE_COSET_RMUL   Hecke coset systems           *)
(*   HECKE_FUNCTIONS_COMPLEX, HECKE_CONVOLUTION_INDICATOR_LEFT,              *)
(*   HECKE_CONVOLUTION_AS_VSUM   the convolution of the Hecke algebra over   *)
(*                             the complex numbers as finite sums            *)
(*   LEFT_COSET_SUM_EXPAND, HECKE_ACTION_LEFT, HECKE_ACTION_RIGHT,           *)
(*   HECKE_ACTION_COMM         a Hecke coset system acting on the two sides  *)
(*                             of a right invariant function, paired with a  *)
(*                             Hecke function that commutes with the         *)
(*                             indicator of the double coset                 *)
(*                                                                           *)
(* PART 2, THE BRIDGE:                                                       *)
(*   STF_HECKE_BRIDGE          for unit factorizations (fa,ff,fs) of f and   *)
(*                             (fa,ff0,fs with the indicator of K at p) of   *)
(*                             f0 over a FINITE set s' of nonzero primes, p  *)
(*                             in s', fs p spherical, v continuous, g in G:  *)
(*                             R(f) v g = the sum over the RIGHT cosets c =  *)
(*                             K x of the support of fs p of fs p x_c *      *)
(*                             R(f0) (\y. v(y * emb x_c)) g, x_c the chosen  *)
(*                             element of c. Proof: for y in G, f y = the    *)
(*                             sum of fs p x_c * f0(y * emb(x_c)^-1)         *)
(*                             (STA_BRIDGE_POINTWISE: the components of a    *)
(*                             product with an embedded element,             *)
(*                             STA_MUL_EMBED_COMPONENTS, CPRODUCT_DELETE_GEN *)
(*                             and the expansion over right cosets); the     *)
(*                             index set is finite                           *)
(*                             (STA_LOCAL_SUPPORT_FINITE, from               *)
(*                             GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_       *)
(*                             SINGLETON of FLT/localgl2.ml at the           *)
(*                             completion); linearity of the integral and    *)
(*                             the right invariance of haar                  *)
(*                             (STA_TRANSLATE_INTEGRAL, with integrability;  *)
(*                             ADELE_GL2_HAAR_RIGHT_INVARIANT of             *)
(*                             FLT/gl2_unimodular.ml). The level and the     *)
(*                             invariance of v in the statement are          *)
(*                             not used.                                     *)
(*   STA_HECKE_BRIDGE_LEFT     the mirror image: R(f) w g = the sum over     *)
(*                             the LEFT cosets c = x K of fs p x_c *         *)
(*                             (R(f0) w)(g * emb x_c) (left invariance of    *)
(*                             haar; STA_EMBED_CONJ: emb r * y = y *         *)
(*                             emb(yp^-1 r yp), yp the component of y at p)  *)
(*                                                                           *)
(* PART 3, COMMUTATION:                                                      *)
(*   STF_HECKE_HECKE_COMMUTE   two Hecke operators commute on right          *)
(*                             invariant functions: for one prime they are   *)
(*                             equal (STA_HECKE_OP_SYSTEM_EQ,                *)
(*                             STA_HECKE_OP_RINV), for two primes the        *)
(*                             embedded systems of GPS_COSET_SYSTEM commute  *)
(*   STF_ARCH_CONV_HECKE_COMMUTE   cbd_arch_conv commutes with a Hecke       *)
(*                             operator on continuous functions: the         *)
(*                             archimedean inclusion commutes with the       *)
(*                             finite adelic group                           *)
(*                             (GL2_ADELE_ARCH_FIN_MUL_COMM), the integrand  *)
(*                             is integrable (STA_ARCH_INTEGRABLE)           *)
(*   STF_HECKE_COMMUTE         T R(f) v = R(f) T v for a test function f and *)
(*                             v continuous and right invariant under the    *)
(*                             level (with GPS_COSET_SYSTEM and, of          *)
(*                             FLT/cbd_stf_testfn.ml, GPS_LEVEL_LOCAL,       *)
(*                             STF_TEST_FN_BI_INVARIANT,                     *)
(*                             STF_CONV_OP_INVARIANT, STF_CONV_OP_VSUM,      *)
(*                             STF_UNIT_FACT_EXTEND, STF_PURE_COMPONENTS,    *)
(*                             STF_PURE_REPLACE). Steps:                     *)
(*                             STA_HECKE_OP_CONV_UNIT (T commutes with R(f0) *)
(*                             when f0 has the unit at pr: pointwise, by the *)
(*                             conjugation identity); the left bridge;       *)
(*                             STA_COSET_SYSTEM_LOCAL (an embedded coset     *)
(*                             system of the level is a coset system of K);  *)
(*                             HECKE_ACTION_COMM with the commutativity of   *)
(*                             the local Hecke algebra                       *)
(*                             (GL2_LOCAL_HECKE_MUL_COMM of                  *)
(*                             FLT/localgl2.ml); STA_HECKE_COMMUTE_CORE      *)
(*                             (unit factorizations),                        *)
(*                             STA_COMPONENT_SPHERICAL (the component at pr  *)
(*                             is spherical after the cut-off outside the    *)
(*                             local group: compact support and K open),     *)
(*                             STA_HECKE_COMMUTE_PURE (pure test functions), *)
(*                             finite sums.                                  *)
(*   STF_ARCH_CONV_COMMUTE     cbd_arch_conv k fa commutes with R(f) on      *)
(*                             continuous right invariant functions: by      *)
(*                             STF_LEVEL_UNIT it is R of the level unit of   *)
(*                             fa up to a constant; a factor of the type of  *)
(*                             a character of cbd_ktypes has translation     *)
(*                             laws under the row isometries at the infinite *)
(*                             places (STA_TYPE_RIGHT_EQUIV, _LEFT_EQUIV,    *)
(*                             from FLT/convbiisotypic.ml), is invariant     *)
(*                             under their conjugations, and its type is     *)
(*                             irreducible (STA_TYPE_IRREDUCIBLE); so its    *)
(*                             level unit is level spherical and commutes    *)
(*                             with a typed tensor of the SAME type by       *)
(*                             CONV_OP_CONV_OP_COMM_OF_LEVEL_SPHERICAL_      *)
(*                             COMPACT of FLT/convcomm.ml                    *)
(*                             (STA_LEVEL_UNIT_COMM_TYPED); for DIFFERENT    *)
(*                             types both composites vanish (translation by  *)
(*                             -1 at a real place: STA_TYPED_COMP_ZERO);     *)
(*                             then sums over typed factors, typed tensors   *)
(*                             and pure summands (STA_LEVEL_UNIT_COMM).      *)
(*   STF_STABLE                for a test function f of the level (any       *)
(*                             factorization set) conv_op k f maps a class   *)
(*                             space of the level into itself: the clauses   *)
(*                             of cbd_class_space one by one. Cusp form: the *)
(*                             automorphic part is STF_CONV_OP_CONT_MEMBER,  *)
(*                             the constant terms are                        *)
(*                             IS_CUSPIDAL_FN_RIGHT_CONV of                  *)
(*                             FLT/spectralcore.ml on the pure summands      *)
(*                             (STA_CONV_OP_CUSPIDAL); invariance and        *)
(*                             continuity: STF_CONV_OP_INVARIANT,            *)
(*                             STA_CONV_OP_CONTINUOUS; the Hecke             *)
(*                             eigenvalues: STF_HECKE_COMMUTE                *)
(*                             (STA_STABLE_HECKE); the centre: conv_op       *)
(*                             commutes with left translations               *)
(*                             (STA_STABLE_CENTRAL); the archimedean         *)
(*                             characters: a test function is invariant      *)
(*                             under conjugation by the row isometries at    *)
(*                             the infinite places (STA_TEST_FN_CONJ) and    *)
(*                             haar is left and right invariant              *)
(*                             (STA_CONV_OP_ARCH_CHARACTER); the character   *)
(*                             of the archimedean algebra:                   *)
(*                             STF_ARCH_CONV_COMMUTE.                        *)
(*                                                                           *)
(* The statements of other files that are used are theorems of               *)
(* FLT/cbd_stf_testfn.ml (GPS_LEVEL_LOCAL is one of them) and                *)
(* GPS_COSET_SYSTEM of FLT/cbd_gps_domain.ml; every use is MP_TAC(ISPECL     *)
(* [..] NAME). Five small lemmas of these two files are used too             *)
(* (STF_LOCAL_INTEGRAL_SET_SUBGROUP, STF_UNIT_FACT_FACTORIZABLE,             *)
(* MEASURE_INTEGRAL_EQ_ON_CARRIER; GPSD_LOCAL_AT, GPSD_EMBED_HOMOMORPHISM).  *)
(* The other names of the file begin with STA_. Loading: the block of        *)
(* FLT/cbd_defs.ml with FLT/adele_glhaar.ml before the Fourier file, the     *)
(* definitions of FLT/cbd_gps_defs.ml, four more files,                      *)
(* FLT/orbscalar.ml (the facts on local_integral_set) and                    *)
(* FLT/localhaar.ml, then the two files above. The file pins the numeral     *)
(* priorities after them and restores the interface at its end;              *)
(* type_invention_error is on for its text.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 126 of 138 theorems of this file are kept.    *)


let cbd_stf_action_saved_tie = !type_invention_error;;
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
needs "FLT/spectralcuspcosetsum.ml";;
type_invention_error := false;;
needs "FLT/convcomm.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/adelicheckecoset.ml";;
type_invention_error := false;;
needs "FLT/orbscalar.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
(* The test functions of a level: STF_TEST_FN_BI_INVARIANT,                  *)
(* STF_CONV_OP_INVARIANT, STF_CONV_OP_VSUM, STF_UNIT_FACT_EXTEND,            *)
(* STF_PURE_COMPONENTS, STF_PURE_REPLACE, GPS_LEVEL_LOCAL, STF_LEVEL_UNIT,   *)
(* STF_CONV_OP_CONT_MEMBER, the lemmas on levels,                            *)
(* STF_LOCAL_INTEGRAL_SET_SUBGROUP, STF_UNIT_FACT_FACTORIZABLE,              *)
(* MEASURE_INTEGRAL_EQ_ON_CARRIER.                                           *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* GPS_COSET_SYSTEM and the lemmas GPSD_LOCAL_AT, GPSD_EMBED_HOMOMORPHISM.   *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
type_invention_error := true;;

let cbd_stf_action_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Integrability is invariant under right translation for a right            *)
(* invariant measure.                                                        *)
(* ------------------------------------------------------------------------- *)

let RIGHT_INVARIANT_MEASURE_INTEGRABLE = prove
 (`!G (m:A measure_space) a (f:A->real^N).
        right_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. f(group_mul G x a)) <=>
             measure_integrable m f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
  MP_TAC(GEN `i:num` (ISPECL
   [`G:A group`; `m:A measure_space`; `a:A`; `\x:A. (f:A->real^N) x$i`]
   RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The local group at a prime: the integral units are a subgroup, every      *)
(* double coset consists of finitely many left cosets, and the support of a  *)
(* spherical function consists of finitely many right cosets.                *)
(* ------------------------------------------------------------------------- *)

let STA_GL_MUL = prove
 (`!r:A ring. group_mul(general_linear_group r:(A^N^N)group) =
              ring_matrix_mul r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let STA_GL_ID = prove
 (`!r:A ring. group_id(general_linear_group r:(A^N^N)group) =
              ring_matrix_1 r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let STA_LOCAL_FINITE_LEFT_COSETS = prove
 (`!(k:A ring) (p:A->bool) (g:((num->A->bool)#(num->A->bool)->bool)^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ g IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        ==> FINITE
          {left_coset
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) x
          (local_integral_set k p) | x |
                    x IN right_coset
                      (general_linear_group
                      (fraction_ring(adic_completion_ring
                      (ring_of_integers (k:A ring)) p)):
                      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                      (local_integral_set k p) g}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  SUBGOAL_THEN
   `dedekind_domain(ring_of_integers(k:A ring)) /\
    ~(p = {ring_0(ring_of_integers k)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `pw:num->A->bool` o
    MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  MATCH_MP_TAC GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON THEN
  EXISTS_TAC `pw:num->A->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (adic_completion_ring (ring_of_integers(k:A ring)) p)
      {pw:num->A->bool} =
    ideal_generated (adic_completion_ring (ring_of_integers k) p)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers(k:A ring)) p`;
      `ideal_generated (adic_completion_ring (ring_of_integers(k:A ring)) p)
         {pw:num->A->bool}`] LOCAL_RING_SELECT_MAXIMAL_IDEAL) THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers(k:A ring)) p`;
      `ideal_generated (adic_completion_ring (ring_of_integers(k:A ring)) p)
         (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p)`]
      LOCAL_RING_SELECT_MAXIMAL_IDEAL) THEN
    SUBGOAL_THEN
     `local_ring(adic_completion_ring (ring_of_integers(k:A ring)) p) /\
      maximal_ideal (adic_completion_ring (ring_of_integers k) p)
        (ideal_generated (adic_completion_ring (ring_of_integers k) p)
           {pw:num->A->bool})`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[DVR; RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2]);;

(* ------------------------------------------------------------------------- *)
(* The embedding of the local group at p into GL2 of the adeles, and the     *)
(* components of a product with an embedded element.                         *)
(* ------------------------------------------------------------------------- *)

let STA_MUL_EMBED_COMPONENTS = prove
 (`!(k:A ring) (p:A->bool)
   (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
   (z:((num->A->bool)# (num->A->bool)->bool)^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ y IN
          group_carrier(general_linear_group(adele_ring k)) /\
        z IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        ==> ring_matrix_mul (adele_ring k) y
          (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) p z))
          IN group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_map FST
              (ring_matrix_mul (adele_ring k) y
              (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) p z))) =
            ring_matrix_map FST y /\
            (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
                 ==> ring_matrix_map (\x. x q)
                       (ring_matrix_map SND
                         (ring_matrix_mul (adele_ring k) y
                         (finite_gl_embedding k
                         (local_gl_embedding (ring_of_integers k) p z)))) =
                     if q = p
                     then ring_matrix_mul
                       (fraction_ring(adic_completion_ring (ring_of_integers k)
                       p))
                            (ring_matrix_map (\x. x p)
                               (ring_matrix_map SND y)) z
                     else ring_matrix_map (\x. x q)
                            (ring_matrix_map SND y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
    `e:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 =
    finite_gl_embedding k
    (local_gl_embedding (ring_of_integers k) p
    (z:((num->A->bool)# (num->A->bool)->bool)^2^2))` THEN
  SUBGOAL_THEN
    `(e:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k)
     (y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) /\
    ring_matrix (adele_ring k)
      (e:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k))` THEN UNDISCH_TAC
     `(e:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map FST
     (e:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) = ring_matrix_1
     (infinite_adele_ring k) /\
    ring_matrix_map SND e =
    local_gl_embedding (ring_of_integers k) p
      (z:((num->A->bool)# (num->A->bool)->bool)^2^2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring k)
     (ring_matrix_map FST
     (y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers k))
      (ring_matrix_map SND
        (y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)) /\
    ring_matrix (finite_adele_ring(ring_of_integers k))
      (local_gl_embedding (ring_of_integers k) p
        (z:((num->A->bool)# (num->A->bool)->bool)^2^2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`;
       `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
       ADELICGL2_SND_GL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      MATCH_MP_TAC ADELICGL2_LGE_RING_MATRIX THEN
      UNDISCH_TAC `(z:((num->A->bool)# (num->A->bool)->bool)^2^2) IN
        group_carrier
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
     `e:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[STA_GL_MUL];
    ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX; RING_MATRIX_MUL_RID];
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q = {ring_0(ring_of_integers (k:A ring))})`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX; ADELICGL2_EVAL_MATRIX;
                 LOCAL_GL_EMBEDDING_COMPONENT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `finite_adele_ring(ring_of_integers (k:A ring))` THEN
    ASM_SIMP_TAC[ADELICGL2_RING_HOMOMORPHISM_EVAL]]);;

(* ------------------------------------------------------------------------- *)
(* Unit factorizations: the clauses in the notation ring_matrix_map, the     *)
(* cut-off to the group is a factorizable test function, and the finite      *)
(* factor at a product with an element embedded at a prime p of the set.     *)
(* ------------------------------------------------------------------------- *)

let STA_UNIT_FACT = prove
 (`!(k:A ring) s f fa ff fs.
        is_unit_factorization k s f fa ff fs
        ==> is_arch_test_factor k fa /\ is_fin_test_factor k ff /\
            (!g. g IN group_carrier
              (general_linear_group(finite_adele_ring(ring_of_integers
              (k:A ring))):
              (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
                 (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
                   /\ ~(q IN s)
                      ==> ring_matrix_map (\x. x q) g IN
                          local_integral_set k q)
                 ==> ff g =
                     cproduct s (\q. fs q (ring_matrix_map (\x. x q) g))) /\
            (!g q. g IN group_carrier
              (general_linear_group(finite_adele_ring(ring_of_integers
              (k:A ring))):
              (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
              prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
              ~(q IN s) /\
                   ~(ring_matrix_map (\x. x q) g IN local_integral_set k q)
                   ==> ff g = Cx(&0)) /\
            (!g. g IN group_carrier(general_linear_group(adele_ring k))
                 ==> f g = fa(ring_matrix_map FST g) *
                           ff(ring_matrix_map SND g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_unit_factorization; ring_matrix_map; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `q:A->bool` THEN ASM_REWRITE_TAC[]);;

let STA_LOCAL_COMPONENT = prove
 (`!(k:A ring) (p:A->bool)
   (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ y IN
          group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_map (\x. x p) (ring_matrix_map SND y) IN
            group_carrier
              (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    GROUP_HOMOMORPHISM_GL2_ADELE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA]);;

let STA_BRIDGE_FACTOR = prove
 (`!(k:A ring) s' p f fa ff fs f0 ff0
   (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ p IN s' /\ FINITE s' /\
        (!q. q IN s' ==> prime_ideal (ring_of_integers k) q /\
          ~(q = {ring_0 k})) /\
        is_unit_factorization k s' f fa ff fs /\
        is_unit_factorization k s' f0 fa ff0
          (\q. if q = p
               then (\x. if x IN local_integral_set k p then Cx(&1)
                         else Cx(&0))
               else fs q) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ?t. ff(ring_matrix_map SND y) =
                fs p (ring_matrix_map (\x. x p) (ring_matrix_map SND y)) * t /\
                !z. z IN group_carrier
                  (general_linear_group
                  (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)):
                  (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                    ==>
                      ff0(ring_matrix_map SND
                      (ring_matrix_mul (adele_ring k) y
                      (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) p z)))) =
                        (if ring_matrix_mul
                          (fraction_ring(adic_completion_ring
                          (ring_of_integers k) p))
                              (ring_matrix_map (\x. x p)
                                 (ring_matrix_map SND y)) z IN
                            local_integral_set k p
                         then Cx(&1) else Cx(&0)) * t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP STA_UNIT_FACT)
   (CONJUNCTS_THEN2 (MP_TAC o BETA_RULE o MATCH_MP STA_UNIT_FACT)
      ASSUME_TAC)))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "g4") (CONJUNCTS_THEN2 (LABEL_TAC "g5")
      (K ALL_TAC))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "f4") (CONJUNCTS_THEN2 (LABEL_TAC "f5")
      (K ALL_TAC))))) THEN
  ABBREV_TAC `h:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 =
    ring_matrix_map SND
    (y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)` THEN
  SUBGOAL_THEN `(h:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) IN
    group_carrier
    (general_linear_group(finite_adele_ring(ring_of_integers (k:A ring))):
    (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group)`
    ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN MATCH_MP_TAC ADELICGL2_SND_GL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        ==> ring_matrix_map SND
          (ring_matrix_mul (adele_ring k) y
          (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) p z))) IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers
          (k:A ring))):
          (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
            !q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
                ==> ring_matrix_map (\x. x q)
                      (ring_matrix_map SND
                        (ring_matrix_mul (adele_ring k) y
                        (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) p z)))) =
                    if q = p
                    then ring_matrix_mul
                      (fraction_ring(adic_completion_ring (ring_of_integers k)
                      p))
                           (ring_matrix_map (\x. x p)
                             (h:((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool)^2^2)) z
                    else ring_matrix_map (\x. x q) h`
  (LABEL_TAC "tr") THENL
   [X_GEN_TAC `z:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
      [`k:A ring`; `p:A->bool`;
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `z:((num->A->bool)# (num->A->bool)->bool)^2^2`]
      STA_MUL_EMBED_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ADELICGL2_SND_GL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `hp:((num->A->bool)# (num->A->bool)->bool)^2^2 = ring_matrix_map
    (\x. x p) (h:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)` THEN
  ASM_CASES_TAC
   `!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\ ~(q IN s')
        ==> ring_matrix_map (\x. x q)
          (h:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) IN
            local_integral_set (k:A ring) q`
  THENL
   [EXISTS_TAC
     `cproduct (s' DELETE p)
        (\q.
          (fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex) q
               (ring_matrix_map (\x. x q)
                 (h:((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool)^2^2)))` THEN
    CONJ_TAC THENL
     [USE_THEN "f4"
       (MP_TAC o SPEC
       `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`\q.
         (fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex) q
               (ring_matrix_map (\x. x q)
                 (h:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2))`;
        `s':(A->bool)->bool`; `p:A->bool`] CPRODUCT_DELETE_GEN) THEN
      ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    X_GEN_TAC `z:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
    USE_THEN "tr"
      (MP_TAC o SPEC `z:((num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `hz:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 =
       ring_matrix_map SND
       (ring_matrix_mul (adele_ring k) y
       (finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) p
       (z:((num->A->bool)# (num->A->bool)->bool)^2^2))))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cmp")) THEN
    USE_THEN "g4"
      (MP_TAC o SPEC
      `hz:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
      USE_THEN "cmp" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `~(q:A->bool = p)` (fun th -> REWRITE_TAC[th]) THENL
       [UNDISCH_TAC `~((q:A->bool) IN s')` THEN
        UNDISCH_TAC `(p:A->bool) IN s'` THEN MESON_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`\q. (if q = p
            then (\x. if x IN local_integral_set (k:A ring) p then Cx(&1)
                      else Cx(&0))
            else
              (fs:(A->bool)->((num->A->bool)#
              (num->A->bool)->bool)^2^2->complex) q)
           (ring_matrix_map (\x. x q)
             (hz:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2))`;
      `s':(A->bool)->bool`; `p:A->bool`] CPRODUCT_DELETE_GEN) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    USE_THEN "cmp" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `q:A->bool` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    USE_THEN "cmp" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(q0:A->bool = p)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((q0:A->bool) IN s')` THEN
    UNDISCH_TAC `(p:A->bool) IN s'` THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `Cx(&0)` THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN CONJ_TAC THENL
   [USE_THEN "f5" MATCH_MP_TAC THEN EXISTS_TAC `q0:A->bool` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
    USE_THEN "tr"
      (MP_TAC o SPEC `z:((num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `q0:A->bool`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "g5" MATCH_MP_TAC THEN EXISTS_TAC `q0:A->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Right translation in the integral of conv_op: the integral of             *)
(* v(g x) f0(x a^-1) over x is the integral of v(g x a) f0(x) (the Haar      *)
(* measure of GL2 of the adeles is right invariant), and the first           *)
(* integrand is integrable.                                                  *)
(* ------------------------------------------------------------------------- *)

let STA_CONTINUOUS_RIGHT_TRANSLATE = prove
 (`!(k:A ring)
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (a:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        number_field k /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\ a IN
          group_carrier(general_linear_group(adele_ring k))
        ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) (\z. v(ring_matrix_mul (adele_ring k) z a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (ring_matrix_mul (adele_ring k) z a)) =
    v o
      (\z. group_mul
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) z a)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF; STA_GL_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
    `(general_linear_topology (adele_ring k)
    (adele_topology k)):((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)topology` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_ID;
               CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

let STA_TRANSLATE_INTEGRAL = prove
 (`!(k:A ring)
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (f0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g a.
        number_field k /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        is_factorizable_test_fn k
          (\x. if x IN group_carrier(general_linear_group(adele_ring k)) then
          f0 x else Cx(&0)) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\ a IN
          group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable
          (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
              (\x.
                v(group_mul
                (general_linear_group(adele_ring (k:A ring)):
                ((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g
                x) *
                   f0(group_mul
                     (general_linear_group(adele_ring (k:A ring)):
                     ((((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)group) x
                     (group_inv
                     (general_linear_group(adele_ring (k:A ring)):
                     ((((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)group) a))) /\
            measure_integral
              (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
              (\x.
                v(group_mul
                (general_linear_group(adele_ring (k:A ring)):
                ((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g
                x) *
                   f0(group_mul
                     (general_linear_group(adele_ring (k:A ring)):
                     ((((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)group) x
                     (group_inv
                     (general_linear_group(adele_ring (k:A ring)):
                     ((((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2)group) a))) =
            measure_integral
              (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
              (\x.
                v(ring_matrix_mul (adele_ring k)
                (group_mul
                (general_linear_group(adele_ring (k:A ring)):
                ((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g
                x) a) * f0 x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `haar_measure
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     (general_linear_topology (adele_ring k) (adele_topology k))
     ((@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space)`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_GL2_HAAR_RIGHT_INVARIANT o
    CONJ (ASSUME `number_field (k:A ring)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [left_invariant_measure]) THEN
  ABBREV_TAC
    `mh:((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space =
    (@m. haar_measure (general_linear_group(adele_ring k))
    (general_linear_topology (adele_ring k) (adele_topology k)) m)` THEN
  ABBREV_TAC
   `fr =
     \x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (group_mul
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g x) *
                 f0(group_mul
                   (general_linear_group(adele_ring (k:A ring)):
                   ((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)group) x
                   (group_inv
                   (general_linear_group(adele_ring (k:A ring)):
                   ((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)group) a))` THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `mh:((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
     `a:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
     `fr:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   RIGHT_INVARIANT_MEASURE_INTEGRAL) THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `mh:((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
     `a:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
     `fr:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   RIGHT_INVARIANT_MEASURE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`mh:((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
    `\x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
      (fr:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (group_mul
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) x a)`;
    `\x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (ring_matrix_mul (adele_ring k)
      (group_mul
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g x) a) *
      f0 x`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC
     `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
     DISCH_TAC THEN
    EXPAND_TAC "fr" THEN REWRITE_TAC[GSYM STA_GL_MUL] THEN
    SUBGOAL_THEN
     `group_mul
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
       (group_mul
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) x a)
       (group_inv
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) a) = x`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      ASM_SIMP_TAC[GROUP_MUL_ASSOC]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `\z:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (ring_matrix_mul (adele_ring k) z a)`;
    `\x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. if x IN
      group_carrier(general_linear_group(adele_ring k)) then
      (f0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) x else
      Cx(&0)`;
      `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
   CONV_OP_INTEGRAND_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC STA_CONTINUOUS_RIGHT_TRANSLATE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mh:((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
    `\y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (ring_matrix_mul (adele_ring k)
      (group_mul
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g y) a) *
             (if y IN group_carrier(general_linear_group(adele_ring k)) then
               (f0:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
               y else Cx(&0))`;
    `\x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (ring_matrix_mul (adele_ring k)
      (group_mul
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g x) a) *
      f0 x`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The members of a Hecke coset system lie in the group, and a system        *)
(* multiplied on the left by an element of the subgroup is again a           *)
(* system.                                                                   *)
(* ------------------------------------------------------------------------- *)

let HECKE_COSET_SYSTEM_IN_CARRIER = prove
 (`!(G:A group) (u:A->bool) (g:A) (s:K->bool) (reps:K->A) i.
        u subgroup_of G /\ g IN group_carrier G /\
        hecke_coset_system G u g s reps /\ i IN s
        ==> reps i IN group_carrier G`,
  REWRITE_TAC[hecke_coset_system] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `right_coset G u (g:A)`; `u:A->bool`]
    GROUP_SETMUL) THEN
  ASM_SIMP_TAC[RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let HECKE_COSET_SYSTEM_LMUL = prove
 (`!(G:A group) (u:A->bool) (g:A) (s:K->bool) (reps:K->A) a.
        u subgroup_of G /\ g IN group_carrier G /\
        hecke_coset_system G u g s reps /\ a IN u
        ==> hecke_coset_system G u g s (\i. group_mul G a (reps i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!z:A. z IN u ==> z IN group_carrier G` (LABEL_TAC "sub") THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:K. i IN s ==> (reps i:A) IN group_carrier G`
  (LABEL_TAC "rc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_COSET_SYSTEM_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`u:A->bool`; `g:A`; `s:K->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `hecke_coset_system G (u:A->bool) (g:A) (s:K->bool) reps` THEN
  REWRITE_TAC[hecke_coset_system; IN_DOUBLE_COSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1")
   (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "c3"))) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "c1" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `c:A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`group_mul G a b:A`; `c:A`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL; GROUP_MUL_ASSOC; GROUP_MUL];
    X_GEN_TAC `x:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `c:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    USE_THEN "c2" (MP_TAC o SPEC `group_mul G (group_inv G a) (x:A)`) THEN
    ANTS_TAC THENL
     [MAP_EVERY EXISTS_TAC [`group_mul G (group_inv G a) b:A`; `c:A`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; GROUP_MUL_ASSOC;
                   GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i:K` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(reps:K->A) i IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:A group`; `u:A->bool`; `x:A`; `group_mul G a ((reps:K->A) i)`]
     LEFT_COSET_EQ) THEN
    MP_TAC(ISPECL
     [`G:A group`; `u:A->bool`; `group_mul G (group_inv G a) (x:A)`;
      `(reps:K->A) i`] LEFT_COSET_EQ) THEN
    MP_TAC(ISPECL [`G:A group`; `a:A`; `(reps:K->A) i`; `x:A`]
     (GROUP_RULE
       `group_mul G (group_inv G (group_mul G (group_inv G a) x)) r =
        group_mul G (group_inv G x) (group_mul G a r):A`)) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
    USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:A group`; `u:A->bool`; `group_mul G a ((reps:K->A) i)`;
      `group_mul G a ((reps:K->A) j)`] LEFT_COSET_EQ) THEN
    MP_TAC(ISPECL
     [`G:A group`; `u:A->bool`; `(reps:K->A) i`; `(reps:K->A) j`]
     LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_RULE
     `group_mul G (group_inv G (group_mul G a r)) (group_mul G a r') =
      group_mul G (group_inv G r) r':A`]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators cbd_hecke_op of two coset systems of the same double  *)
(* coset agree on right invariant functions; they keep right invariance.     *)
(* ------------------------------------------------------------------------- *)

let STA_HECKE_OP_SYSTEM_EQ = prove
 (`!(k:A ring) lev pr reps reps'
   (w:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) pr /\
          ~(pr = {ring_0 k}) /\ lev subgroup_of
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) /\
        hecke_coset_system
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
          (hecke_generator k pr)
          (0..ideal_norm (ring_of_integers k) pr) reps /\
        hecke_coset_system
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
          (hecke_generator k pr)
          (0..ideal_norm (ring_of_integers k) pr) reps' /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> w(ring_matrix_mul (adele_ring k) x y) = w x)
        ==> cbd_hecke_op k pr reps w = cbd_hecke_op k pr reps' w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_hecke_op; FUN_EQ_THM] THEN
  X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN COND_CASES_TAC
    THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `hecke_generator (k:A ring) pr`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
      `reps':num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `w:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      HECKE_COSET_SYSTEM_SUM_EQ) THEN
  ASM_SIMP_TAC[HECKE_GENERATOR; STA_GL_MUL]);;

let STA_HECKE_OP_RINV = prove
 (`!(k:A ring) lev pr reps
   (w:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) pr /\
          ~(pr = {ring_0 k}) /\ lev subgroup_of
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) /\
        hecke_coset_system
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
          (hecke_generator k pr)
          (0..ideal_norm (ring_of_integers k) pr) reps /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> w(ring_matrix_mul (adele_ring k) x y) = w x)
        ==>
          (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> (cbd_hecke_op k pr reps w)
          (ring_matrix_mul (adele_ring k) x y) = (cbd_hecke_op k pr reps w)
          x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `(y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring k) x
    (y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
     `y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[STA_GL_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN 0..ideal_norm (ring_of_integers (k:A ring)) pr
        ==>
          (reps:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i IN
          group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_COSET_SYSTEM_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC
     [`lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
       `hecke_generator (k:A ring) pr`;
      `0..ideal_norm (ring_of_integers (k:A ring)) pr`] THEN
    ASM_SIMP_TAC[HECKE_GENERATOR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `hecke_generator (k:A ring) pr`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      HECKE_COSET_SYSTEM_LMUL) THEN
  ASM_SIMP_TAC[HECKE_GENERATOR] THEN REWRITE_TAC[STA_GL_MUL] THEN
  DISCH_TAC THEN REWRITE_TAC[cbd_hecke_op] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `hecke_generator (k:A ring) pr`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
    `\i. ring_matrix_mul (adele_ring k)
      (y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
      ((reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i)`;
    `w:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      HECKE_COSET_SYSTEM_SUM_EQ) THEN
  ASM_SIMP_TAC[HECKE_GENERATOR; STA_GL_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM STA_GL_MUL] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* STF_HECKE_HECKE_COMMUTE. For the same prime the two operators are equal   *)
(* on right invariant functions; for different primes the systems of         *)
(* GPS_COSET_SYSTEM (elements embedded at the two primes) commute.           *)
(* ------------------------------------------------------------------------- *)

let STF_HECKE_HECKE_COMMUTE = prove
 (`!(k:A ring) s lev pr reps pr' reps'
   (v:((((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)).
   number_field k /\ cbd_level k s lev /\
   prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\ ~(pr IN s) /\
   hecke_coset_system (general_linear_group(adele_ring k)) lev
     (hecke_generator k pr) (0..ideal_norm (ring_of_integers k) pr)
     reps /\
   prime_ideal (ring_of_integers k) pr' /\ ~(pr' = {ring_0 k}) /\
     ~(pr' IN s) /\
   hecke_coset_system (general_linear_group(adele_ring k)) lev
     (hecke_generator k pr') (0..ideal_norm (ring_of_integers k) pr')
     reps' /\
   (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN lev
     ==> v((ring_matrix_mul (adele_ring k) x y)) = v x)
   ==> cbd_hecke_op k pr reps (cbd_hecke_op k pr' reps' v) =
       cbd_hecke_op k pr' reps' (cbd_hecke_op k pr reps v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `(lev:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool) subgroup_of
    (general_linear_group(adele_ring (k:A ring)):
    ((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s lev` THEN SIMP_TAC[cbd_level];
    ALL_TAC] THEN
  ASM_CASES_TAC `pr':A->bool = pr` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
       `pr:A->bool`;
       `reps':num->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `reps:num->(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
        `v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
        STA_HECKE_OP_SYSTEM_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC STA_HECKE_OP_SYSTEM_EQ THEN
    EXISTS_TAC
      `lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
       `pr:A->bool`;
       `reps:num->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
        STA_HECKE_OP_RINV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] GPS_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `r0:num->(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
    (CONJUNCTS_THEN2 (LABEL_TAC "e0")
   (MP_TAC o SPECL
     [`s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `pr':A->bool`] GPS_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `r1:num->(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
    (CONJUNCTS_THEN2 (LABEL_TAC "e1")
   (MP_TAC o SPECL
     [`s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr':A->bool`;
     `reps':num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `r1:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_HECKE_OP_SYSTEM_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr:A->bool`;
     `reps:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `r0:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_HECKE_OP_SYSTEM_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr':A->bool`;
     `r1:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_HECKE_OP_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr:A->bool`;
     `r0:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_HECKE_OP_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr:A->bool`;
     `reps:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `r0:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`; `cbd_hecke_op
      (k:A ring) pr' r1 v`]
   STA_HECKE_OP_SYSTEM_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr':A->bool`;
     `reps':num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `r1:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`; `cbd_hecke_op
      (k:A ring) pr r0 v`]
   STA_HECKE_OP_SYSTEM_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(!i. i IN 0..ideal_norm (ring_of_integers (k:A ring)) pr
         ==>
           (r0:num->(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i IN
           group_carrier(general_linear_group(adele_ring k))) /\
    (!j. j IN 0..ideal_norm (ring_of_integers k) pr'
         ==>
           (r1:num->(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) j IN
           group_carrier(general_linear_group(adele_ring k)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THENL
     [USE_THEN "e0" (MP_TAC o SPEC `i:num`);
      USE_THEN "e1" (MP_TAC o SPEC `i:num`)] THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `ra:((num->A->bool)#(num->A->bool)->bool)^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_hecke_op; FUN_EQ_THM] THEN X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum (0..ideal_norm (ring_of_integers (k:A ring)) pr)
      (\i. vsum (0..ideal_norm (ring_of_integers k) pr')
        (\j.
          (v:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
               (ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                 (x:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
                 ((r0:num->(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i))
                 ((r1:num->(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) j))))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
      (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
      ((r0:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i) IN
      group_carrier(general_linear_group(adele_ring k))`
     (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
      [`(general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `(r0:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i`]
      GROUP_MUL) THEN
    ASM_SIMP_TAC[STA_GL_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum (0..ideal_norm (ring_of_integers (k:A ring)) pr')
      (\j. vsum (0..ideal_norm (ring_of_integers k) pr)
        (\i.
          (v:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
               (ring_matrix_mul (adele_ring k)
                 (ring_matrix_mul (adele_ring k)
                 (x:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
                 ((r1:num->(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) j))
                 ((r0:num->(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i))))`
  THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
      (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
      ((r1:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) j) IN
      group_carrier(general_linear_group(adele_ring k))`
     (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
      [`(general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `(r1:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) j`]
      GROUP_MUL) THEN
    ASM_SIMP_TAC[STA_GL_MUL]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  USE_THEN "e0" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ra:((num->A->bool)#(num->A->bool)->bool)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  USE_THEN "e1" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rb:((num->A->bool)#(num->A->bool)->bool)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `pr:A->bool`; `pr':A->bool`;
     `ra:((num->A->bool)# (num->A->bool)->bool)^2^2`;
     `rb:((num->A->bool)# (num->A->bool)->bool)^2^2`]
   FINITE_GL_EMBEDDING_LOCAL_COMM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `pr:A->bool`; `ra:((num->A->bool)# (num->A->bool)->bool)^2^2`]
    ADELICGL2_FGE_LGE_GL) THEN
  MP_TAC(ISPECL
    [`k:A ring`; `pr':A->bool`;
    `rb:((num->A->bool)# (num->A->bool)->bool)^2^2`]
    ADELICGL2_FGE_LGE_GL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
    `ea:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 =
    finite_gl_embedding k
    (local_gl_embedding (ring_of_integers k) pr
    (ra:((num->A->bool)# (num->A->bool)->bool)^2^2))` THEN
  ABBREV_TAC
    `eb:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 =
    finite_gl_embedding k
    (local_gl_embedding (ring_of_integers k) pr'
    (rb:((num->A->bool)# (num->A->bool)->bool)^2^2))` THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM STA_GL_MUL] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[STA_GL_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The inclusion of GL2 of the infinite adeles (arch_gl_embedding): a group  *)
(* homomorphism into GL2 of the adeles with trivial finite part, continuous  *)
(* slices, the Haar measure arch_haar_gl2, and the integrability of the      *)
(* integrand of cbd_arch_conv for a member of the archimedean algebra.       *)
(* ------------------------------------------------------------------------- *)

let STA_ARCH_EMBED_EQ = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
        arch_gl_embedding k y =
        ((lambda i j.
            (y$i$j,
             (ring_matrix_1 (finite_adele_ring(ring_of_integers k)):
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)$i$j)):
         (((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`,
  SIMP_TAC[arch_gl_embedding; CART_EQ; LAMBDA_BETA;
           RING_MATRIX_1_COMPONENT]);;

let STA_ARCH_EMBED_HOM = prove
 (`!(k:A ring).
        group_homomorphism
         ((general_linear_group(infinite_adele_ring
           k):(((A->complex)->complex)^2^2)group),
           (general_linear_group(adele_ring (k:A ring)):
           ((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group))
         (arch_gl_embedding k)`,
  GEN_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`]
   GROUP_FRAME_GENERAL_LINEAR_PROD_RING)) THEN
  REWRITE_TAC[group_frame; GSYM adele_ring] THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; STA_ARCH_EMBED_EQ]);;

let STA_ARCH_EMBED = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> arch_gl_embedding k y IN
          group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_map SND (arch_gl_embedding k y) =
            ring_matrix_1 (finite_adele_ring(ring_of_integers k))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPEC `k:A ring` STA_ARCH_EMBED_HOM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[CART_EQ; ring_matrix_map; arch_gl_embedding; LAMBDA_BETA;
             ring_matrix_1]]);;

(* ------------------------------------------------------------------------- *)
(* A level is a subgroup inside the finite adelic group; the members of a    *)
(* coset system of the level lie in the finite adelic group.                 *)
(* ------------------------------------------------------------------------- *)

let STA_LEVEL_FACTS = prove
 (`!(k:A ring) s lev.
        cbd_level k s lev
        ==> lev subgroup_of
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) /\
            lev SUBSET finite_adelic_gl_subgroup k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP OPEN_IN_SUBSET) (K ALL_TAC)))) THEN
  ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Towards STF_HECKE_COMMUTE. The component local_at of an embedded local    *)
(* element; the integral units at a prime outside the bad set, embedded,     *)
(* lie in the level.                                                         *)
(* ------------------------------------------------------------------------- *)

let STA_EMBED_LOCAL_AT = prove
 (`!(k:A ring) (p:A->bool) (q:A->bool)
   (x:((num->A->bool)# (num->A->bool)->bool)^2^2).
        prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
        ==> local_at k q
          (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) p x))
          =
            if q = p then x
            else ring_matrix_1
              (fraction_ring(adic_completion_ring (ring_of_integers k) q))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GPSD_LOCAL_AT; FINITE_GL_EMBEDDING_COMPONENTS] THEN
  MATCH_MP_TAC LOCAL_GL_EMBEDDING_COMPONENT THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let STA_EMBED_INTEGRAL_IN_LEVEL = prove
 (`!(k:A ring) s lev pr (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers k)
          pr /\ ~(pr = {ring_0 k}) /\ ~(pr IN s) /\
        x IN local_integral_set k pr
        ==> finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) pr x) IN lev`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_domain(ring_of_integers(k:A ring)) /\
    ~(pr = {ring_0(ring_of_integers k)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `pr:A->bool`;
    `ring_carrier(ring_of_integers(k:A ring))`] LOCAL_LEVEL_ONE_COPRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_CARRIER] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[proper_ideal; PSUBSET] THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC `(x:((num->A->bool)# (num->A->bool)->bool)^2^2) IN
      local_integral_set (k:A ring) pr` THEN
    REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[local_level_one; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[cbd_level] th) in
    ASSUME_TAC(el 4 cs) THEN MATCH_MP_TAC(el 5 cs)) THEN
  ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL] THEN CONJ_TAC THENL
   [REWRITE_TAC[adelic_level_zero; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL] THEN
    REWRITE_TAC[GSYM ring_matrix_map; FINITE_GL_EMBEDDING_COMPONENTS] THEN
    MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`; `ring_carrier(ring_of_integers(k:A ring))`]
     FINITE_LEVEL_ONE_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[STA_EMBED_LOCAL_AT; STA_GL_ID] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `(q:A->bool) IN s` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The components of a product emb z * y (mirror of                          *)
(* STA_MUL_EMBED_COMPONENTS), equality of adelic matrices by components,     *)
(* and the conjugation rule emb r * y = y * emb(yp^-1 * r * yp), yp the      *)
(* component of y at p.                                                      *)
(* ------------------------------------------------------------------------- *)

let STA_EMBED_MUL_COMPONENTS = prove
 (`!(k:A ring) (p:A->bool)
   (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
   (z:((num->A->bool)# (num->A->bool)->bool)^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ y IN
          group_carrier(general_linear_group(adele_ring k)) /\
        z IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        ==> ring_matrix_mul (adele_ring k)
          (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) p z))
          y IN group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_map FST
              (ring_matrix_mul (adele_ring k)
              (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) p z)) y) =
            ring_matrix_map FST y /\
            (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
                 ==> ring_matrix_map (\x. x q)
                       (ring_matrix_map SND
                         (ring_matrix_mul (adele_ring k)
                         (finite_gl_embedding k
                         (local_gl_embedding (ring_of_integers k) p z)) y)) =
                     if q = p
                     then ring_matrix_mul
                       (fraction_ring(adic_completion_ring (ring_of_integers k)
                       p)) z
                            (ring_matrix_map (\x. x p)
                               (ring_matrix_map SND y))
                     else ring_matrix_map (\x. x q)
                            (ring_matrix_map SND y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
    `e:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 =
    finite_gl_embedding k
    (local_gl_embedding (ring_of_integers k) p
    (z:((num->A->bool)# (num->A->bool)->bool)^2^2))` THEN
  SUBGOAL_THEN
    `(e:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k)
     (y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) /\
    ring_matrix (adele_ring k)
      (e:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k))` THEN UNDISCH_TAC
     `(e:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map FST
     (e:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) = ring_matrix_1
     (infinite_adele_ring k) /\
    ring_matrix_map SND e =
    local_gl_embedding (ring_of_integers k) p
      (z:((num->A->bool)# (num->A->bool)->bool)^2^2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring k)
     (ring_matrix_map FST
     (y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers k))
      (ring_matrix_map SND
        (y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)) /\
    ring_matrix (finite_adele_ring(ring_of_integers k))
      (local_gl_embedding (ring_of_integers k) p
        (z:((num->A->bool)# (num->A->bool)->bool)^2^2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`;
       `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
       ADELICGL2_SND_GL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      MATCH_MP_TAC ADELICGL2_LGE_RING_MATRIX THEN
      UNDISCH_TAC `(z:((num->A->bool)# (num->A->bool)->bool)^2^2) IN
        group_carrier
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `e:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
     `y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[STA_GL_MUL];
    ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX; RING_MATRIX_MUL_LID];
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q = {ring_0(ring_of_integers (k:A ring))})`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX; ADELICGL2_EVAL_MATRIX;
                 LOCAL_GL_EMBEDDING_COMPONENT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `finite_adele_ring(ring_of_integers (k:A ring))` THEN
    ASM_SIMP_TAC[ADELICGL2_RING_HOMOMORPHISM_EVAL]]);;

let STA_ADELE_MATRIX_EQ = prove
 (`!(k:A ring)
   (y1:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
   (y2:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        y1 IN group_carrier(general_linear_group(adele_ring k)) /\ y2 IN
          group_carrier(general_linear_group(adele_ring k)) /\
        ring_matrix_map FST y1 = ring_matrix_map FST y2 /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
             ==> ring_matrix_map (\x. x q) (ring_matrix_map SND y1) =
                 ring_matrix_map (\x. x q) (ring_matrix_map SND y2))
        ==> y1 = y2`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP THEN
  EXISTS_TAC `ring_of_integers (k:A ring)` THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
     `y1:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
     ADELICGL2_SND_GL);
    MP_TAC(ISPECL
      [`k:A ring`;
      `y2:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      ADELICGL2_SND_GL)] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let STA_EMBED_CONJ = prove
 (`!(k:A ring) (p:A->bool)
   (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
   (r:((num->A->bool)# (num->A->bool)->bool)^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ y IN
          group_carrier(general_linear_group(adele_ring k)) /\
        r IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        ==> ring_matrix_mul (adele_ring k)
          (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) p r))
          y =
            ring_matrix_mul (adele_ring k) y
              (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) p
              (group_mul
              (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                              (group_inv
                                (general_linear_group
                                (fraction_ring(adic_completion_ring
                                (ring_of_integers (k:A ring)) p)):
                                (((num->A->bool)#
                                (num->A->bool)->bool)^2^2)group)
                                (local_at k p y))
                              (group_mul
                                (general_linear_group
                                (fraction_ring(adic_completion_ring
                                (ring_of_integers (k:A ring)) p)):
                                (((num->A->bool)#
                                (num->A->bool)->bool)^2^2)group) r
                                (local_at k p y)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`; `p:A->bool`;
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    STA_LOCAL_COMPONENT) THEN
  ASM_REWRITE_TAC[GSYM(ISPEC `k:A ring` GPSD_LOCAL_AT)] THEN
  ABBREV_TAC `yp:((num->A->bool)# (num->A->bool)->bool)^2^2 = local_at
    (k:A ring) p
    (y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)` THEN
    DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
     (group_inv
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
     (yp:((num->A->bool)# (num->A->bool)->bool)^2^2))
     (group_mul
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group) r yp) IN
    group_carrier
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `p:A->bool`;
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `r:((num->A->bool)# (num->A->bool)->bool)^2^2`]
    STA_EMBED_MUL_COMPONENTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:A->bool`;
     `y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `group_mul
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
      (group_inv
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
      (yp:((num->A->bool)# (num->A->bool)->bool)^2^2))
       (group_mul
         (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
         (((num->A->bool)# (num->A->bool)->bool)^2^2)group) r yp)`]
         STA_MUL_EMBED_COMPONENTS) THEN
  ASM_REWRITE_TAC[GSYM(ISPEC `k:A ring` GPSD_LOCAL_AT)] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC STA_ADELE_MATRIX_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[GSYM(ISPEC `k:A ring` GPSD_LOCAL_AT)] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM STA_GL_MUL] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul G yp (group_mul G (group_inv G yp) (group_mul G r yp)) =
    group_mul G r yp:A`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Small lemmas on the Haar measure of conv_op and on coset sums.            *)
(* ------------------------------------------------------------------------- *)

let STA_HAAR_CARRIER = prove
 (`!(k:A ring).
        number_field k
        ==> measure_carrier
          ((@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k))
          m):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space)
          = group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `haar_measure
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     (general_linear_topology (adele_ring k) (adele_topology k))
     ((@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space)`
  MP_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[]]);;

let STA_INTEGRABLE_EQ_ON = prove
 (`!m (f:A->real^N) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> (measure_integrable m f <=> measure_integrable m g)`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

let STA_CONV_INTEGRABLE = prove
 (`!(k:A ring)
   (w:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (f0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) z.
        number_field k /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) w /\
        is_factorizable_test_fn k
          (\x. if x IN group_carrier(general_linear_group(adele_ring k)) then
          f0 x else Cx(&0)) /\
        z IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable
          (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
          (\y. w(ring_matrix_mul (adele_ring k) z y) * f0 y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `w:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
    `\x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. if x IN
      group_carrier(general_linear_group(adele_ring k)) then
      (f0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) x else
      Cx(&0)`;
      `z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
   CONV_OP_INTEGRAND_INTEGRABLE) THEN
  ASM_REWRITE_TAC[STA_GL_MUL] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC STA_INTEGRABLE_EQ_ON THEN
  ASM_SIMP_TAC[STA_HAAR_CARRIER]);;

let STA_COSET_SUM_LMUL = prove
 (`!(k:A ring) lev pr reps
   (w:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) a z.
        number_field k /\ prime_ideal (ring_of_integers k) pr /\
          ~(pr = {ring_0 k}) /\ lev subgroup_of
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) /\
        hecke_coset_system
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
          (hecke_generator k pr)
          (0..ideal_norm (ring_of_integers k) pr) reps /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> w(ring_matrix_mul (adele_ring k) x y) = w x) /\ a IN lev /\ z
          IN group_carrier(general_linear_group(adele_ring k))
        ==> vsum (0..ideal_norm (ring_of_integers k) pr)
              (\i.
                w(ring_matrix_mul (adele_ring k) z
                (ring_matrix_mul (adele_ring k) a (reps i)))) =
            vsum (0..ideal_norm (ring_of_integers k) pr)
              (\i. w(ring_matrix_mul (adele_ring k) z (reps i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `hecke_generator (k:A ring) pr`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `a:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      HECKE_COSET_SYSTEM_LMUL) THEN
  ASM_SIMP_TAC[HECKE_GENERATOR] THEN REWRITE_TAC[STA_GL_MUL] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `hecke_generator (k:A ring) pr`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
    `\i. ring_matrix_mul (adele_ring k)
      (a:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
      ((reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i)`;
    `w:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      HECKE_COSET_SYSTEM_SUM_EQ) THEN
  ASM_SIMP_TAC[HECKE_GENERATOR; STA_GL_MUL]);;

(* ------------------------------------------------------------------------- *)
(* x * emb r * y = ((x * y) * (k^-1 * emb r)) * k with k = emb(yp), yp the   *)
(* component of y at p; a Hecke operator of an embedded coset system         *)
(* commutes with conv_op of a function that vanishes where the component at  *)
(* the prime is not integral ("the unit at the prime").                      *)
(* ------------------------------------------------------------------------- *)

let STA_EMBED_CONJ_LEVEL = prove
 (`!(k:A ring) (p:A->bool)
   (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
   (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
   (r:((num->A->bool)# (num->A->bool)->bool)^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ x IN
          group_carrier(general_linear_group(adele_ring k)) /\ y IN
          group_carrier(general_linear_group(adele_ring k)) /\
        r IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        ==> ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k) x
          (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) p r))) y =
            ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) x y)
              (ring_matrix_mul (adele_ring k)
              (group_inv
              (general_linear_group(adele_ring (k:A ring)):
              ((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
              (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) p (local_at k p y))))
              (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) p r))))
              (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) p (local_at k p y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`; `p:A->bool`;
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    STA_LOCAL_COMPONENT) THEN
  ASM_REWRITE_TAC[GSYM(ISPEC `k:A ring` GPSD_LOCAL_AT)] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `p:A->bool`;
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `r:((num->A->bool)# (num->A->bool)->bool)^2^2`]
    STA_EMBED_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `yp:((num->A->bool)# (num->A->bool)->bool)^2^2 = local_at
    (k:A ring) p
    (y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] GPSD_EMBED_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hc") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "hi") (LABEL_TAC "hm")))) THEN
  SUBGOAL_THEN
   `finite_gl_embedding k
     (local_gl_embedding (ring_of_integers k) p
     (group_mul
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
     (group_inv
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
     (yp:((num->A->bool)# (num->A->bool)->bool)^2^2))
                      (group_mul
                        (general_linear_group
                        (fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) p)):
                        (((num->A->bool)# (num->A->bool)->bool)^2^2)group) r
                        yp))) =
    group_mul
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
      (group_inv
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
      (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) p yp)))
                  (group_mul
                    (general_linear_group(adele_ring (k:A ring)):
                    ((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)group)
                    (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) p r))
                    (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) p yp)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_gl_embedding k
    (local_gl_embedding (ring_of_integers k) p
    (yp:((num->A->bool)# (num->A->bool)->bool)^2^2)) IN
    group_carrier(general_linear_group(adele_ring k)) /\ finite_gl_embedding k
    (local_gl_embedding (ring_of_integers k) p
    (r:((num->A->bool)# (num->A->bool)->bool)^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
     (ring_matrix_mul (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (finite_gl_embedding k
     (local_gl_embedding (ring_of_integers k) p
     (r:((num->A->bool)# (num->A->bool)->bool)^2^2))))
     (y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) =
    ring_matrix_mul (adele_ring k) x
      (ring_matrix_mul (adele_ring k)
      (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) p r)) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM STA_GL_MUL] THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul G x (group_mul G y
      (group_mul G (group_inv G kk) (group_mul G e kk))) =
    group_mul G (group_mul G (group_mul G x y)
                             (group_mul G (group_inv G kk) e)) kk:A`) THEN
  ASM_REWRITE_TAC[]);;

let STA_HECKE_OP_CONV_UNIT = prove
 (`!(k:A ring) s lev pr reps f0
   (w:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers k)
          pr /\ ~(pr = {ring_0 k}) /\ ~(pr IN s) /\
        hecke_coset_system
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
          (hecke_generator k pr)
          (0..ideal_norm (ring_of_integers k) pr) reps /\
        (!i. i IN 0..ideal_norm (ring_of_integers k) pr
             ==> ?r. r IN group_carrier
               (general_linear_group
               (fraction_ring(adic_completion_ring
               (ring_of_integers (k:A ring)) pr)):
               (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\ reps i =
               finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) pr r)) /\
        is_factorizable_test_fn k
          (\x. if x IN group_carrier(general_linear_group(adele_ring k)) then
          f0 x else Cx(&0)) /\
        (!y. y IN group_carrier(general_linear_group(adele_ring k)) /\
          ~(f0 y = Cx(&0))
             ==> local_at k pr y IN local_integral_set k pr) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) w /\
          (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> w(ring_matrix_mul (adele_ring k) x y) = w x)
        ==> cbd_hecke_op k pr reps (conv_op k f0 w) =
            conv_op k f0 (cbd_hecke_op k pr reps w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "emb") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "unit") (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "rinv"))))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STA_LEVEL_FACTS) THEN
  SUBGOAL_THEN
   `!i. i IN 0..ideal_norm (ring_of_integers (k:A ring)) pr
        ==>
          (reps:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i IN
          group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "rg") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "emb" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:((num->A->bool)#(num->A->bool)->bool)^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP STA_HAAR_CARRIER) THEN
  REWRITE_TAC[FUN_EQ_THM; cbd_hecke_op; conv_op; right_convolution;
              STA_GL_MUL] THEN
  X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN COND_CASES_TAC
    THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. z IN
     group_carrier(general_linear_group(adele_ring k)) ==> ring_matrix_mul
     (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) z IN
     group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "xm") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
      [`(general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[STA_GL_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral
     ((@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space)
      (\y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. vsum
        (0..ideal_norm (ring_of_integers k) pr)
         (\i.
           (w:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
           (ring_matrix_mul (adele_ring k)
           (ring_matrix_mul (adele_ring k)
           (x:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
           ((reps:num->(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i)) y) *
              (f0:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))^2^2->complex) y))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k))
       m):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
      `\(i:num)
        (y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
          (w:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
            (ring_matrix_mul (adele_ring k)
            (ring_matrix_mul (adele_ring k)
            (x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
            ((reps:num->(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i)) y) *
          (f0:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
            y`;
      `0..ideal_norm (ring_of_integers (k:A ring)) pr`]
     MEASURE_INTEGRAL_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC STA_CONV_INTEGRABLE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC
    `(f0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) y =
    Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    ALL_TAC] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "unit"
    (MP_TAC o SPEC
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `pr:A->bool`;
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    STA_LOCAL_COMPONENT) THEN
  ASM_REWRITE_TAC[GSYM(ISPEC `k:A ring` GPSD_LOCAL_AT)] THEN
  ABBREV_TAC `yp:((num->A->bool)# (num->A->bool)->bool)^2^2 = local_at
    (k:A ring) pr
    (y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr:A->bool`;
    `yp:((num->A->bool)# (num->A->bool)->bool)^2^2`]
      STA_EMBED_INTEGRAL_IN_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
    `kk:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 =
    finite_gl_embedding k
    (local_gl_embedding (ring_of_integers k) pr
    (yp:((num->A->bool)# (num->A->bool)->bool)^2^2))` THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_inv
    (general_linear_group(adele_ring (k:A ring)):
    ((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
    (kk:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN lev`
    ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
    `ak:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 = group_inv
    (general_linear_group(adele_ring (k:A ring)):
    ((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
    (kk:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)` THEN
  SUBGOAL_THEN
    `(ak:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    (kk:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool) subgroup_of
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr:A->bool`;
     `reps:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `w:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `ak:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`; `ring_matrix_mul
      (adele_ring k)
      (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
      (y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`]
   STA_COSET_SUM_LMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "emb" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((num->A->bool)#(num->A->bool)->bool)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `pr:A->bool`;
     `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
     `y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
     `r:((num->A->bool)# (num->A->bool)->bool)^2^2`]
   STA_EMBED_CONJ_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "rinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM STA_GL_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
  ASM_SIMP_TAC[STA_GL_MUL] THEN
  REWRITE_TAC[GSYM STA_GL_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
  ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL]);;

(* ------------------------------------------------------------------------- *)
(* The mirror images of RIGHT_INVARIANT_MEASURE_INTEGRABLE and of            *)
(* LEFT_INVARIANT_EXPAND_RIGHT_COSETS.                                       *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_INTEGRABLE = prove
 (`!G (m:A measure_space) a (f:A->real^N).
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. f(group_mul G a x)) <=>
             measure_integrable m f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
  MP_TAC(GEN `i:num` (ISPECL
   [`G:A group`; `m:A measure_space`; `a:A`; `\x:A. (f:A->real^N) x$i`]
   LEFT_INVARIANT_MEASURE_REAL_INTEGRAL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let RIGHT_INVARIANT_EXPAND_LEFT_COSETS = prove
 (`!(G:A group) (u:A->bool) (f:A->complex) (w:A).
        u subgroup_of G /\
        (!y x. y IN u /\ x IN group_carrier G
               ==> f(group_mul G x y) = f x) /\
        w IN group_carrier G
        ==> vsum {c | ?x. x IN group_carrier G /\ ~(f x = Cx(&0)) /\
                          c = left_coset G x u}
                 (\c. f(@x. x IN c) *
                      (if group_mul G (group_inv G (@x. x IN c)) w IN u
                       then Cx(&1) else Cx(&0))) =
            f w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {c | ?x:A. x IN group_carrier G /\ ~(f x = Cx(&0)) /\
                    c = left_coset G x u}
         (\c. if c = left_coset G (w:A) u then (f:A->complex) w
              else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    ABBREV_TAC `xc:A = @x. x IN left_coset G (x0:A) (u:A->bool)` THEN
    SUBGOAL_THEN `(xc:A) IN left_coset G (x0:A) u` ASSUME_TAC THENL
     [EXPAND_TAC "xc" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `x0:A` THEN
      ASM_SIMP_TAC[IN_LEFT_COSET_SELF];
      ALL_TAC] THEN
    SUBGOAL_THEN `(xc:A) IN group_carrier G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `x0:A`] LEFT_COSET) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `left_coset G (x0:A) u = left_coset G (xc:A) u`
    (ASSUME_TAC o SYM) THENL
     [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `x0:A`; `xc:A`]
        LEFT_COSET_EQ) THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `xc:A`; `x0:A`]
        IN_LEFT_COSET) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G xc) (w:A) IN u <=>
      left_coset G (x0:A) u = left_coset G w u`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `xc:A`; `w:A`]
        LEFT_COSET_EQ) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0; COMPLEX_MUL_RID] THEN
    UNDISCH_TAC `(xc:A) IN left_coset G (x0:A) u` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:A` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:A` o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The left cosets of the support of a spherical function are finitely many; *)
(* their chosen elements lie in the local group.                             *)
(* ------------------------------------------------------------------------- *)

let STA_LOCAL_SUPPORT_FINITE_LEFT = prove
 (`!(k:A ring) (p:A->bool)
   (fp:((num->A->bool)# (num->A->bool)->bool)^2^2->complex).
        fp IN cbd_local_spherical k p
        ==> FINITE
          {c | ?x. x IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
                            ~(fp x = Cx(&0)) /\
                            c = left_coset
                              (general_linear_group
                              (fraction_ring(adic_completion_ring
                              (ring_of_integers (k:A ring)) p)):
                              (((num->A->bool)#
                              (num->A->bool)->bool)^2^2)group) x
                                  (local_integral_set k p)}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_local_spherical; hecke_functions; IN_ELIM_THM;
              COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN SMT_TAC[]);;

let STA_COSET_REP_LEFT = prove
 (`!(k:A ring) (p:A->bool)
   (fp:((num->A->bool)# (num->A->bool)->bool)^2^2->complex) c.
        c IN
          {c | ?x. x IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
          ~(fp x = Cx(&0)) /\
                      c = left_coset
                        (general_linear_group
                        (fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) p)):
                        (((num->A->bool)# (num->A->bool)->bool)^2^2)group) x
                        (local_integral_set k p)}
        ==> (@x. x IN c) IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:((num->A->bool)# (num->A->bool)->bool)^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL
    [`(general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
    (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`; `local_integral_set
    (k:A ring) p`; `x0:((num->A->bool)# (num->A->bool)->bool)^2^2`]
    LEFT_COSET) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; STF_LOCAL_INTEGRAL_SET_SUBGROUP] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONV_TAC SELECT_CONV THEN EXISTS_TAC
    `x0:((num->A->bool)# (num->A->bool)->bool)^2^2` THEN
  MATCH_MP_TAC IN_LEFT_COSET_SELF THEN
  ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The mirror images of STA_BRIDGE_FACTOR (by the conjugation identity) and  *)
(* of the pointwise bridge: f y is the sum over the LEFT cosets c = x K of   *)
(* the support of fs p of fs p x_c * f0(emb(x_c)^-1 * y).                    *)
(* ------------------------------------------------------------------------- *)

let STA_BRIDGE_FACTOR_LEFT = prove
 (`!(k:A ring) s' p f fa ff fs f0 ff0
   (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ p IN s' /\ FINITE s' /\
        (!q. q IN s' ==> prime_ideal (ring_of_integers k) q /\
          ~(q = {ring_0 k})) /\
        is_unit_factorization k s' f fa ff fs /\
        is_unit_factorization k s' f0 fa ff0
          (\q. if q = p
               then (\x. if x IN local_integral_set k p then Cx(&1)
                         else Cx(&0))
               else fs q) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ?t. ff(ring_matrix_map SND y) =
                fs p (ring_matrix_map (\x. x p) (ring_matrix_map SND y)) *
                t /\
                !z. z IN group_carrier
                  (general_linear_group
                  (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) p)):
                  (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                    ==>
                      ff0(ring_matrix_map SND
                      (ring_matrix_mul (adele_ring k)
                      (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) p z)) y)) =
                        (if ring_matrix_mul
                          (fraction_ring(adic_completion_ring
                          (ring_of_integers k) p)) z
                              (ring_matrix_map (\x. x p)
                                 (ring_matrix_map SND y)) IN
                            local_integral_set k p
                         then Cx(&1) else Cx(&0)) * t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s':(A->bool)->bool`; `p:A->bool`;
     `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
      `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `f0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `ff0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      STA_BRIDGE_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `p:A->bool`;
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    STA_LOCAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `hp:((num->A->bool)# (num->A->bool)->bool)^2^2 = ring_matrix_map (\x. x p)
     (ring_matrix_map SND
     (y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))` THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `t:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tz"))) THEN
  EXISTS_TAC `t:complex` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`; `p:A->bool`;
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `z:((num->A->bool)# (num->A->bool)->bool)^2^2`]
    STA_EMBED_CONJ) THEN
  ASM_REWRITE_TAC[GPSD_LOCAL_AT] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "tz" (MP_TAC o SPEC
   `group_mul
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
     (group_inv
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
     (hp:((num->A->bool)# (num->A->bool)->bool)^2^2))
                      (group_mul
                        (general_linear_group
                        (fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) p)):
                        (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                        (z:((num->A->bool)# (num->A->bool)->bool)^2^2)
                        hp)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM STA_GL_MUL] THEN
  SUBGOAL_THEN
   `group_mul
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
     (hp:((num->A->bool)# (num->A->bool)->bool)^2^2)
      (group_mul
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        (group_inv
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group) hp)
                         (group_mul
                           (general_linear_group
                           (fraction_ring(adic_completion_ring
                           (ring_of_integers (k:A ring)) p)):
                           (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                           (z:((num->A->bool)# (num->A->bool)->bool)^2^2) hp))
                           =
    group_mul
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group) z hp`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `group_mul G h (group_mul G (group_inv G h) (group_mul G z h)) =
      group_mul G z h:A`) THEN
    ASM_REWRITE_TAC[];
    REFL_TAC]);;

let STA_BRIDGE_POINTWISE_LEFT = prove
 (`!(k:A ring) s' p f fa ff fs f0 ff0
   (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ p IN s' /\ FINITE s' /\
        (!q. q IN s' ==> prime_ideal (ring_of_integers k) q /\
          ~(q = {ring_0 k})) /\
        is_unit_factorization k s' f fa ff fs /\
        fs p IN cbd_local_spherical k p /\
        is_unit_factorization k s' f0 fa ff0
          (\q. if q = p
               then (\x. if x IN local_integral_set k p then Cx(&1)
                         else Cx(&0))
               else fs q) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> f y =
            vsum
              {c | ?x. x IN group_carrier
              (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
                          ~(fs p x = Cx(&0)) /\
                          c = left_coset
                            (general_linear_group
                            (fraction_ring(adic_completion_ring
                            (ring_of_integers (k:A ring)) p)):
                            (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                            x
                                (local_integral_set k p)}
                 (\c. fs p (@x. x IN c) *
                      f0(ring_matrix_mul (adele_ring k)
                        (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) p
                        (group_inv
                        (general_linear_group
                        (fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) p)):
                        (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                        (@x. x IN c)))) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s':(A->bool)->bool`; `p:A->bool`;
     `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
      `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `f0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `ff0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
   STA_BRIDGE_FACTOR_LEFT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `p:A->bool`;
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    STA_LOCAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `hp:((num->A->bool)# (num->A->bool)->bool)^2^2 = ring_matrix_map (\x. x p)
     (ring_matrix_map SND
     (y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))` THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `t:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tz"))) THEN
  UNDISCH_TAC `is_unit_factorization (k:A ring) s' f fa ff fs` THEN
  DISCH_THEN(LABEL_TAC "f6" o last o CONJUNCTS o MATCH_MP STA_UNIT_FACT) THEN
  UNDISCH_TAC
   `is_unit_factorization (k:A ring) s' f0 fa ff0
     (\q. if q = p
          then (\x. if x IN local_integral_set k p then Cx(&1) else Cx(&0))
          else fs q)` THEN
  DISCH_THEN(LABEL_TAC "g6" o last o CONJUNCTS o MATCH_MP STA_UNIT_FACT) THEN
  ABBREV_TAC
   `cs =
     {c | ?x. x IN group_carrier
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
                  ~((fs:(A->bool)->((num->A->bool)#
                    (num->A->bool)->bool)^2^2->complex) p x = Cx(&0)) /\
                  c = left_coset
                    (general_linear_group
                    (fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) p)):
                    (((num->A->bool)# (num->A->bool)->bool)^2^2)group) x
                    (local_integral_set k p)}` THEN
  SUBGOAL_THEN `FINITE
    (cs:(((num->A->bool)# (num->A->bool)->bool)^2^2->bool)->bool)`
    ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN MATCH_MP_TAC STA_LOCAL_SUPPORT_FINITE_LEFT THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN cs
        ==>
          (f0:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
              (ring_matrix_mul (adele_ring k)
                (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) p
                (group_inv
                (general_linear_group
                (fraction_ring(adic_completion_ring
                (ring_of_integers (k:A ring)) p)):
                (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                (@x. x IN c)))) y) =
            fa(ring_matrix_map FST
              (y:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)) *
            ((if ring_matrix_mul
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
              (group_inv
              (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
              (@x. x IN c)) hp IN
                 local_integral_set k p
              then Cx(&1) else Cx(&0)) * t)`
  (LABEL_TAC "sm") THENL
   [X_GEN_TAC `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool` THEN
     EXPAND_TAC "cs" THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP STA_COSET_REP_LEFT) THEN
    ABBREV_TAC `xc:((num->A->bool)# (num->A->bool)->bool)^2^2 = @x. x IN
      (c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool)` THEN
    SUBGOAL_THEN `group_inv
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
      (xc:((num->A->bool)# (num->A->bool)->bool)^2^2) IN group_carrier
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `p:A->bool`;
       `y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`; `group_inv
       (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
       (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
       (xc:((num->A->bool)# (num->A->bool)->bool)^2^2)`]
     STA_EMBED_MUL_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    USE_THEN "g6" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_TERM_TAC THEN USE_THEN "tz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "f6"
    (MP_TAC o SPEC
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum cs
      (\c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool.
         (fa(ring_matrix_map FST
           (y:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)) * t) *
         ((fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex) p
           (@x. x IN c) *
          (if ring_matrix_mul
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))
            (group_inv
            (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
            (@x. x IN c)) hp IN
              local_integral_set k p
           then Cx(&1) else Cx(&0))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
    MP_TAC(ISPECL
     [`(general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
       (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`; `local_integral_set
       (k:A ring) p`;
      `(fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex) p`;
        `hp:((num->A->bool)# (num->A->bool)->bool)^2^2`]
     RIGHT_INVARIANT_EXPAND_LEFT_COSETS) THEN
    ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; STA_GL_MUL] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `(fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex) p
         IN cbd_local_spherical k p` THEN
      REWRITE_TAC[cbd_local_spherical; hecke_functions; IN_ELIM_THM;
                  STA_GL_MUL] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC
      `c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "sm" (fun th -> ASM_SIMP_TAC[th]) THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Left translation under the integral of conv_op, and the LEFT bridge:      *)
(* R(f) w g is the sum over the left cosets c = x K of the support of fs p   *)
(* of fs p x_c * (R(f0) w)(g * emb x_c).                                     *)
(* ------------------------------------------------------------------------- *)

let STA_LEFT_TRANSLATE_INTEGRAL = prove
 (`!(k:A ring)
   (w:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (f0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g a.
        number_field k /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) w /\
        is_factorizable_test_fn k
          (\x. if x IN group_carrier(general_linear_group(adele_ring k)) then
          f0 x else Cx(&0)) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\ a IN
          group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable
          (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
              (\y. w(ring_matrix_mul (adele_ring k) g y) *
                f0(ring_matrix_mul (adele_ring k)
                (group_inv
                (general_linear_group(adele_ring (k:A ring)):
                ((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
                a) y)) /\
            measure_integral
              (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
              (\y. w(ring_matrix_mul (adele_ring k) g y) *
                f0(ring_matrix_mul (adele_ring k)
                (group_inv
                (general_linear_group(adele_ring (k:A ring)):
                ((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
                a) y)) =
            measure_integral
              (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
              (\y.
                w(ring_matrix_mul (adele_ring k)
                (ring_matrix_mul (adele_ring k) g a) y) * f0 y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `haar_measure
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     (general_linear_topology (adele_ring k) (adele_topology k))
     ((@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space)`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP STA_HAAR_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
     (g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (a:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k)) /\ group_inv
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     (a:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
       `w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
       `f0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `ring_matrix_mul (adele_ring k)
        (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
        (a:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`]
        STA_CONV_INTEGRABLE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
       `(@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k))
       m):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
       `group_inv
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
       (a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`;
      `\y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
        (w:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
        (ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring k)
        (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
        (a:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)) y) *
               (f0:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2->complex) y`]
     LEFT_INVARIANT_MEASURE_INTEGRABLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC STA_INTEGRABLE_EQ_ON THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
      DISCH_TAC THEN
    REWRITE_TAC[STA_GL_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM STA_GL_MUL] THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul G (group_mul G g a) (group_mul G (group_inv G a) y) =
      group_mul G g y:A`) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
       `(@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k))
       m):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
       `w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `f0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
        `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
        `a:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
     RIGHT_CONVOLUTION_MUL_TRANSLATE) THEN
    ASM_REWRITE_TAC[right_convolution; STA_GL_MUL] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let STA_HECKE_BRIDGE_LEFT = prove
 (`!(k:A ring) s' p f fa ff fs f0 ff0
   (w:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
       /\ p IN s' /\ FINITE s' /\
     (!q. q IN s' ==> prime_ideal (ring_of_integers k) q /\
       ~(q = {ring_0 k})) /\
     is_unit_factorization k s' f fa ff fs /\
     fs p IN cbd_local_spherical k p /\
     is_unit_factorization k s' f0 fa ff0
       (\q. if q = p
            then (\x. if x IN local_integral_set k p then Cx(&1) else Cx(&0))
            else fs q) /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k), euclidean) w
       /\ g IN group_carrier(general_linear_group(adele_ring k))
     ==> conv_op k f w g =
         vsum
           {c | ?x. x IN group_carrier
           (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
           ~(fs p x = Cx(&0)) /\
                       c = left_coset
                         (general_linear_group
                         (fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) p)):
                         (((num->A->bool)# (num->A->bool)->bool)^2^2)group) x
                         (local_integral_set k p)}
              (\c. fs p (@x. x IN c) *
                   conv_op k f0 w
                     (ring_matrix_mul (adele_ring k) g
                     (finite_gl_embedding k
                     (local_gl_embedding (ring_of_integers k) p
                     (@x. x IN c)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `cs =
     {c | ?x. x IN group_carrier
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
                  ~((fs:(A->bool)->((num->A->bool)#
                    (num->A->bool)->bool)^2^2->complex) p x = Cx(&0)) /\
                  c = left_coset
                    (general_linear_group
                    (fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) p)):
                    (((num->A->bool)# (num->A->bool)->bool)^2^2)group) x
                    (local_integral_set k p)}` THEN
  SUBGOAL_THEN `FINITE
    (cs:(((num->A->bool)# (num->A->bool)->bool)^2^2->bool)->bool)`
    ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN MATCH_MP_TAC STA_LOCAL_SUPPORT_FINITE_LEFT THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_factorizable_test_fn k
      (\x. if x IN group_carrier(general_linear_group(adele_ring k)) then
        (f0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) x else
        Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STF_UNIT_FACT_FACTORIZABLE THEN
    MAP_EVERY EXISTS_TAC
     [`s':(A->bool)->bool`; `fa:((A->complex)->complex)^2^2->complex`;
       `ff0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `\q. if q = p
           then (\x. if x IN local_integral_set (k:A ring) p then Cx(&1)
                     else Cx(&0))
           else
             (fs:(A->bool)->((num->A->bool)#
             (num->A->bool)->bool)^2^2->complex) q`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP STA_HAAR_CARRIER) THEN
  SUBGOAL_THEN
   `!c. c IN cs
        ==> ring_matrix_mul (adele_ring k)
          (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
          (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) p (@x. x IN c))) IN
          group_carrier(general_linear_group(adele_ring k)) /\
            measure_integrable
              (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
              (\y:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
                (w:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))^2^2->complex)
                (ring_matrix_mul (adele_ring k) g y) *
                   (f0:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2->complex)
                     (ring_matrix_mul (adele_ring k)
                       (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) p
                       (group_inv
                       (general_linear_group
                       (fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) p)):
                       (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                       (@x. x IN c)))) y)) /\
            measure_integral
              (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
              (\y:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
                w(ring_matrix_mul (adele_ring k) g y) *
                   f0(ring_matrix_mul (adele_ring k)
                     (finite_gl_embedding k
                     (local_gl_embedding (ring_of_integers k) p
                     (group_inv
                     (general_linear_group
                     (fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) p)):
                     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                     (@x. x IN c)))) y)) =
            measure_integral
              (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
              (\y:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
                w(ring_matrix_mul (adele_ring k)
                (ring_matrix_mul (adele_ring k) g
                (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) p (@x. x IN c)))) y) *
                f0 y)`
  (LABEL_TAC "tc") THENL
   [X_GEN_TAC `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool` THEN
     EXPAND_TAC "cs" THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP STA_COSET_REP_LEFT) THEN
    ABBREV_TAC `xc:((num->A->bool)# (num->A->bool)->bool)^2^2 = @x. x IN
      (c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool)` THEN
    SUBGOAL_THEN `finite_gl_embedding k
      (local_gl_embedding (ring_of_integers k) p
      (xc:((num->A->bool)# (num->A->bool)->bool)^2^2)) IN
      group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM STA_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
       `w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
       `f0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
       `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) p
        (xc:((num->A->bool)# (num->A->bool)->bool)^2^2))`]
        STA_LEFT_TRANSLATE_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV
     (ISPECL [`k:A ring`; `p:A->bool`] GPSD_EMBED_HOMOMORPHISM)) THEN
    DISCH_THEN(MP_TAC o SPEC
      `xc:((num->A->bool)# (num->A->bool)->bool)^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum cs (\c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool.
      (fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex) p
        (@x. x IN c) *
      measure_integral
        (@m. haar_measure (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m)
        (\y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
          (w:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
                   (ring_matrix_mul (adele_ring k)
                     (ring_matrix_mul (adele_ring k)
                     (g:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
                     (finite_gl_embedding k
                     (local_gl_embedding (ring_of_integers k) p (@x. x IN c))))
                     y) *
                 (f0:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2->complex) y))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[conv_op; right_convolution] THEN
    ASM_REWRITE_TAC[STA_GL_MUL] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum cs
       (\c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool. measure_integral
       (@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k)) m)
        (\y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
          (fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex) p
          (@x. x IN c) *
                 ((w:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2->complex)
                   (ring_matrix_mul (adele_ring k) g y) *
                  (f0:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2->complex)
                   (ring_matrix_mul (adele_ring k)
                     (finite_gl_embedding k
                     (local_gl_embedding (ring_of_integers k) p
                     (group_inv
                     (general_linear_group
                     (fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) p)):
                     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                     (@x. x IN c)))) y))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`(@m. haar_measure (general_linear_group(adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k))
         m):((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
        `\(c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool)
          (y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
            (fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex)
              p (@x. x IN c) *
            ((w:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
              (ring_matrix_mul (adele_ring k) g y) *
             (f0:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
               (ring_matrix_mul (adele_ring k)
                 (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) p
                 (group_inv
                 (general_linear_group
                 (fraction_ring(adic_completion_ring
                 (ring_of_integers (k:A ring)) p)):
                 (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                 (@x. x IN c)))) y))`;
        `cs:(((num->A->bool)# (num->A->bool)->bool)^2^2->bool)->bool`]
          MEASURE_INTEGRAL_VSUM) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [X_GEN_TAC `c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool` THEN
         DISCH_TAC THEN
        USE_THEN "tc"
          (MP_TAC o SPEC
          `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o
          SPEC
            `(fs:(A->bool)->((num->A->bool)#
            (num->A->bool)->bool)^2^2->complex) p (@x. x IN c)` o
          MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL o CONJUNCT1 o CONJUNCT2) THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC
        `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
        DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `s':(A->bool)->bool`; `p:A->bool`;
         `f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
        `fa:((A->complex)->complex)^2^2->complex`;
          `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
          `fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
        `f0:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
          `ff0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
          `y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
       STA_BRIDGE_POINTWISE_LEFT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC
        `c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool` THEN
        DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC
        `c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool` THEN
        DISCH_TAC THEN
      REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN AP_TERM_TAC THEN
      USE_THEN "tc"
        (MP_TAC o SPEC
        `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC
      `c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "tc"
      (MP_TAC o SPEC `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[conv_op; right_convolution; STA_GL_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the complex ring; the chosen element of a left coset; a double  *)
(* coset is stable under right multiplication by the subgroup; a Hecke       *)
(* coset system meets exactly the left cosets of the double coset, each      *)
(* once.                                                                     *)
(* ------------------------------------------------------------------------- *)

let STA_RING_SUM_COMPLEX = prove
 (`!(h:A->complex) s. FINITE s ==> ring_sum complex_ring s h = vsum s h`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; VSUM_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV;
           COMPLEX_VEC_0]);;

let LEFT_COSET_SELECT = prove
 (`!(G:A group) u y.
        u subgroup_of G /\ y IN group_carrier G
        ==> (@x. x IN left_coset G y u) IN group_carrier G /\
            left_coset G (@x. x IN left_coset G y u) u = left_coset G y u /\
            ?m. m IN u /\ (@x. x IN left_coset G y u) = group_mul G y m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ABBREV_TAC `xc:A = @x. x IN left_coset G (y:A) (u:A->bool)` THEN
  SUBGOAL_THEN `(xc:A) IN left_coset G (y:A) u` ASSUME_TAC THENL
   [EXPAND_TAC "xc" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `y:A` THEN
    ASM_SIMP_TAC[IN_LEFT_COSET_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN `(xc:A) IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y:A`] LEFT_COSET) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y:A`; `xc:A`]
    LEFT_COSET_EQ_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(xc:A) IN left_coset G (y:A) u` THEN
  REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN MESON_TAC[]);;

let IN_DOUBLE_COSET_RMUL = prove
 (`!(G:A group) u g z m.
        u subgroup_of G /\ g IN group_carrier G /\
        z IN group_setmul G (right_coset G u g) u /\ m IN u
        ==> group_mul G z m IN group_setmul G (right_coset G u g) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DOUBLE_COSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `(a:A) IN group_carrier G /\ b IN group_carrier G /\
    m IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G b m:A`] THEN
  ASM_SIMP_TAC[IN_SUBGROUP_MUL; GROUP_MUL_ASSOC; GROUP_MUL]);;

let HECKE_COSET_SYSTEM_MEETS = prove
 (`!(G:A group) u g (s:K->bool) reps z.
        u subgroup_of G /\ g IN group_carrier G /\
        hecke_coset_system G u g s reps /\ z IN group_carrier G
        ==> ((?i. i IN s /\ left_coset G (reps i) u = left_coset G z u) <=>
             z IN group_setmul G (right_coset G u g) u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_coset_system]) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`G:A group`; `u:A->bool`; `g:A`; `s:K->bool`; `reps:K->A`; `i:K`]
     HECKE_COSET_SYSTEM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `(reps:K->A) i`; `z:A`]
      LEFT_COSET_EQ_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC IN_DOUBLE_COSET_RMUL THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

let HECKE_COSET_SYSTEM_INDICATOR_SUM = prove
 (`!(G:A group) u g (s:K->bool) reps z.
        u subgroup_of G /\ g IN group_carrier G /\ FINITE s /\
        hecke_coset_system G u g s reps /\ z IN group_carrier G
        ==> vsum s (\i. if left_coset G (reps i) u = left_coset G z u
                        then Cx(&1) else Cx(&0)) =
            hecke_indicator G u complex_ring g z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_indicator; COMPLEX_RING_CLAUSES] THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `g:A`; `s:K->bool`; `reps:K->A`; `z:A`]
   HECKE_COSET_SYSTEM_MEETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i0:K` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `vsum s (\i:K. if i = i0 then Cx(&1) else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`i:K`; `i0:K`] o el 2 o CONJUNCTS o
        GEN_REWRITE_RULE I [hecke_coset_system]) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `i:K = i0` THEN ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[VSUM_DELTA] THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `vsum s (\i:K. (vec 0:complex))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[VSUM_0; COMPLEX_VEC_0]]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution of the Hecke algebra over the complex numbers as finite   *)
(* sums: with the indicator of a double coset on the left it is the sum      *)
(* over a Hecke coset system; in general it is the sum over the left cosets  *)
(* of the support of the left factor.                                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_CONVOLUTION_INDICATOR_LEFT = prove
 (`!(G:A group) u d (s:K->bool) reps (f:A->complex) w.
        u subgroup_of G /\ d IN group_carrier G /\ FINITE s /\
        hecke_coset_system G u d s reps /\
        (!y x. y IN u /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x) /\
        w IN group_carrier G
        ==> hecke_convolution G u complex_ring
              (hecke_indicator G u complex_ring d) f w =
            vsum s (\i. f(group_mul G (group_inv G (reps i)) w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!i:K. i IN s ==> (reps i:A) IN group_carrier G`
  (LABEL_TAC "rg") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_COSET_SYSTEM_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`u:A->bool`; `d:A`; `s:K->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hecke_convolution; COMPLEX_RING_CLAUSES] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum complex_ring (IMAGE (\i:K. left_coset G (reps i:A) u) s)
      (\c. hecke_indicator G u complex_ring d (@y. y IN c) *
           (f:A->complex)(group_mul G (group_inv G (@y. y IN c)) w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN EXISTS_TAC `(reps:K->A) i` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `c:A->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `y0:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y0:A`] LEFT_COSET_SELECT) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `xc:A = @x. x IN left_coset G (y0:A) (u:A->bool)` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
      REWRITE_TAC[hecke_indicator; COMPLEX_RING_CLAUSES] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      MP_TAC(ISPECL
       [`G:A group`; `u:A->bool`; `d:A`; `s:K->bool`; `reps:K->A`; `xc:A`]
       HECKE_COSET_SYSTEM_MEETS) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[STA_RING_SUM_COMPLEX; FINITE_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [hecke_coset_system]);
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `(reps:K->A) i`]
    LEFT_COSET_SELECT) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `xc:A = @x. x IN left_coset G ((reps:K->A) i) (u:A->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN `(m:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G ((reps:K->A) i) m IN group_setmul G (right_coset G u d) u`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_DOUBLE_COSET_RMUL THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 0 o CONJUNCTS o
      GEN_REWRITE_RULE I [hecke_coset_system]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hecke_indicator; COMPLEX_RING_CLAUSES; COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (group_mul G ((reps:K->A) i) m)) (w:A) =
    group_mul G (group_inv G m) (group_mul G (group_inv G (reps i)) w)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `group_mul G (group_inv G (group_mul G r m)) w =
      group_mul G (group_inv G m) (group_mul G (group_inv G r) w):A`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_MUL; GROUP_INV]);;

let HECKE_CONVOLUTION_AS_VSUM = prove
 (`!(G:A group) u (f1:A->complex) f2 w.
        u subgroup_of G /\ f1 IN hecke_functions G u complex_ring /\
        w IN group_carrier G
        ==> hecke_convolution G u complex_ring f1 f2 w =
            vsum {c | ?x. x IN group_carrier G /\ ~(f1 x = Cx(&0)) /\
                          c = left_coset G x u}
                 (\c. f1(@x. x IN c) *
                      f2(group_mul G (group_inv G (@x. x IN c)) w))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[hecke_convolution; COMPLEX_RING_CLAUSES] THEN
  ABBREV_TAC
   `cs = {c | ?x:A. x IN group_carrier G /\ ~(f1 x = Cx(&0)) /\
                    c = left_coset G x u}` THEN
  SUBGOAL_THEN `FINITE (cs:(A->bool)->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `(f1:A->complex) IN hecke_functions G u complex_ring` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN EXPAND_TAC "cs" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum complex_ring cs
      (\c:A->bool. (f1:A->complex)(@y. y IN c) *
           (f2:A->complex)(group_mul G (group_inv G (@y. y IN c)) w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN EXPAND_TAC "cs" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y0:A`] LEFT_COSET_SELECT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `xc:A = @x. x IN left_coset G (y0:A) (u:A->bool)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    ASM_CASES_TAC `(f1:A->complex) xc = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[STA_RING_SUM_COMPLEX]]);;

(* ------------------------------------------------------------------------- *)
(* The clauses of a Hecke function over the complex numbers; a finite sum    *)
(* of values of a right invariant function, grouped by the left cosets of    *)
(* the points.                                                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_FUNCTIONS_COMPLEX = prove
 (`!(G:A group) u (f:A->complex).
        f IN hecke_functions G u complex_ring
        ==> (!y x. y IN u /\ x IN group_carrier G
                   ==> f(group_mul G y x) = f x) /\
            (!y x. y IN u /\ x IN group_carrier G
                   ==> f(group_mul G x y) = f x) /\
            FINITE {c | ?x. x IN group_carrier G /\ ~(f x = Cx(&0)) /\
                            c = left_coset G x u}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN SMT_TAC[]);;

let LEFT_COSET_SUM_EXPAND = prove
 (`!(G:A group) u (U:A->complex) W (t:J->bool) z a.
        u subgroup_of G /\ FINITE W /\ FINITE t /\
        (!x y. x IN group_carrier G /\ y IN u
               ==> U(group_mul G x y) = U x) /\
        (!j. j IN t
             ==> z j IN group_carrier G /\ left_coset G (z j) u IN W)
        ==> vsum t (\j. a j * U(z j)) =
            vsum W (\w. U(@x. x IN w) *
                        vsum t (\j. if w = left_coset G (z j) u then a j
                                    else Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum t (\j:J. vsum W (\w:A->bool.
       if w = left_coset G (z j:A) u then a j * (U:A->complex)(z j)
       else vec 0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:J` THEN DISCH_TAC THEN
    REWRITE_TAC[VSUM_DELTA] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(j:J) (w:A->bool).
       if w = left_coset G (z j:A) u then a j * (U:A->complex)(z j)
       else vec 0`;
    `t:J->bool`; `W:(A->bool)->bool`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:J` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:J`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `(z:J->A) j`]
    LEFT_COSET_SELECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `m:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The action of a Hecke coset system on the LEFT of a right invariant       *)
(* function U, paired with a Hecke function fh, is the pairing of U with     *)
(* the convolution of the indicator of the double coset and fh (over a       *)
(* finite set W of left cosets that contains the cosets of all the           *)
(* points).                                                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_ACTION_LEFT = prove
 (`!(G:A group) u d (s:K->bool) reps fh (U:A->complex) W.
        u subgroup_of G /\ d IN group_carrier G /\ FINITE s /\
        hecke_coset_system G u d s reps /\
        fh IN hecke_functions G u complex_ring /\
        (!x y. x IN group_carrier G /\ y IN u
               ==> U(group_mul G x y) = U x) /\
        FINITE W /\
        (!w. w IN W ==> ?y. y IN group_carrier G /\ w = left_coset G y u) /\
        (!i c. i IN s /\
               c IN {c | ?x. x IN group_carrier G /\ ~(fh x = Cx(&0)) /\
                             c = left_coset G x u}
               ==> left_coset G (group_mul G (reps i) (@x. x IN c)) u IN W)
        ==> vsum s (\i. vsum {c | ?x. x IN group_carrier G /\
                                      ~(fh x = Cx(&0)) /\
                                      c = left_coset G x u}
                          (\c. fh(@x. x IN c) *
                               U(group_mul G (reps i) (@x. x IN c)))) =
            vsum W (\w. U(@x. x IN w) *
                        hecke_convolution G u complex_ring
                          (hecke_indicator G u complex_ring d) fh
                          (@x. x IN w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ui")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wc")
     (LABEL_TAC "wm"))))))))) THEN
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP HECKE_FUNCTIONS_COMPLEX th in
    LABEL_TAC "pl" (CONJUNCT1 th') THEN
    LABEL_TAC "pr" (CONJUNCT1(CONJUNCT2 th')) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th'))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ABBREV_TAC
   `cs = {c | ?x:A. x IN group_carrier G /\ ~(fh x = Cx(&0)) /\
                    c = left_coset G x u}` THEN
  SUBGOAL_THEN `!i:K. i IN s ==> (reps i:A) IN group_carrier G`
  (LABEL_TAC "rg") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_COSET_SYSTEM_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`u:A->bool`; `d:A`; `s:K->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN cs
        ==> (@x:A. x IN c) IN group_carrier G /\
            left_coset G (@x. x IN c) u = c`
  (LABEL_TAC "xc") THENL
   [X_GEN_TAC `c:A->bool` THEN EXPAND_TAC "cs" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC))) THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y0:A`] LEFT_COSET_SELECT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum s (\i:K. vsum W (\w:A->bool. (U:A->complex)(@x. x IN w) *
        vsum cs (\c. if w = left_coset G
                             (group_mul G (reps i) (@x. x IN c)) u
                     then (fh:A->complex)(@x. x IN c) else Cx(&0))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:A group`; `u:A->bool`; `U:A->complex`; `W:(A->bool)->bool`;
      `cs:(A->bool)->bool`;
      `\c:A->bool. group_mul G ((reps:K->A) i) (@x. x IN c)`;
      `\c:A->bool. (fh:A->complex)(@x. x IN c)`]
     LEFT_COSET_SUM_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(i:K) (w:A->bool). (U:A->complex)(@x. x IN w) *
        vsum cs (\c. if w = left_coset G
                             (group_mul G (reps i) (@x. x IN c)) u
                     then (fh:A->complex)(@x. x IN c) else Cx(&0))`;
    `s:K->bool`; `W:(A->bool)->bool`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
  USE_THEN "wc" (MP_TAC o SPEC `w:A->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y0:A`] LEFT_COSET_SELECT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w0:A = @x. x IN left_coset G (y0:A) (u:A->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `d:A`; `s:K->bool`; `reps:K->A`;
    `fh:A->complex`; `w0:A`] HECKE_CONVOLUTION_INDICATOR_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "rg" (MP_TAC o SPEC `i:K`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `fh:A->complex`;
    `group_mul G (group_inv G ((reps:K->A) i)) (w0:A)`]
   RIGHT_INVARIANT_EXPAND_LEFT_COSETS) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "xc" (MP_TAC o SPEC `c:A->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `x0:A = @x. x IN (c:A->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `left_coset G (w0:A) u =
    left_coset G (group_mul G ((reps:K->A) i) x0) u <=>
    group_mul G (group_inv G x0)
                (group_mul G (group_inv G (reps i)) w0) IN u`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN
    MP_TAC(ISPECL
     [`G:A group`; `u:A->bool`; `group_mul G ((reps:K->A) i) (x0:A)`;
      `w0:A`] LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul G (group_inv G (group_mul G r x)) w =
      group_mul G (group_inv G x) (group_mul G (group_inv G r) w):A`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The same on the RIGHT: the pairing of U with the convolution of fh and    *)
(* the indicator of the double coset.                                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_ACTION_RIGHT = prove
 (`!(G:A group) u d (s:K->bool) reps fh (U:A->complex) W.
        u subgroup_of G /\ d IN group_carrier G /\ FINITE s /\
        hecke_coset_system G u d s reps /\
        fh IN hecke_functions G u complex_ring /\
        (!x y. x IN group_carrier G /\ y IN u
               ==> U(group_mul G x y) = U x) /\
        FINITE W /\
        (!w. w IN W ==> ?y. y IN group_carrier G /\ w = left_coset G y u) /\
        (!i c. i IN s /\
               c IN {c | ?x. x IN group_carrier G /\ ~(fh x = Cx(&0)) /\
                             c = left_coset G x u}
               ==> left_coset G (group_mul G (@x. x IN c) (reps i)) u IN W)
        ==> vsum {c | ?x. x IN group_carrier G /\ ~(fh x = Cx(&0)) /\
                          c = left_coset G x u}
                 (\c. fh(@x. x IN c) *
                      vsum s (\i. U(group_mul G (@x. x IN c) (reps i)))) =
            vsum W (\w. U(@x. x IN w) *
                        hecke_convolution G u complex_ring fh
                          (hecke_indicator G u complex_ring d)
                          (@x. x IN w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ui")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wc")
     (LABEL_TAC "wm"))))))))) THEN
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP HECKE_FUNCTIONS_COMPLEX th in
    LABEL_TAC "pl" (CONJUNCT1 th') THEN
    LABEL_TAC "pr" (CONJUNCT1(CONJUNCT2 th')) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th'))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ABBREV_TAC
   `cs = {c | ?x:A. x IN group_carrier G /\ ~(fh x = Cx(&0)) /\
                    c = left_coset G x u}` THEN
  SUBGOAL_THEN `!i:K. i IN s ==> (reps i:A) IN group_carrier G`
  (LABEL_TAC "rg") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_COSET_SYSTEM_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`u:A->bool`; `d:A`; `s:K->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN cs
        ==> (@x:A. x IN c) IN group_carrier G /\
            left_coset G (@x. x IN c) u = c`
  (LABEL_TAC "xc") THENL
   [X_GEN_TAC `c:A->bool` THEN EXPAND_TAC "cs" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC))) THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y0:A`] LEFT_COSET_SELECT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum cs (\c:A->bool. vsum W (\w:A->bool. (U:A->complex)(@x. x IN w) *
        vsum s (\i:K. if w = left_coset G
                               (group_mul G (@x. x IN c) (reps i)) u
                      then (fh:A->complex)(@x. x IN c) else Cx(&0))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`(fh:A->complex)(@x. x IN (c:A->bool))`;
      `\i:K. (U:A->complex)(group_mul G (@x. x IN (c:A->bool)) (reps i))`;
      `s:K->bool`] VSUM_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`G:A group`; `u:A->bool`; `U:A->complex`; `W:(A->bool)->bool`;
      `s:K->bool`;
      `\i:K. group_mul G (@x. x IN (c:A->bool)) ((reps:K->A) i)`;
      `\i:K. (fh:A->complex)(@x. x IN (c:A->bool))`]
     LEFT_COSET_SUM_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(c:A->bool) (w:A->bool). (U:A->complex)(@x. x IN w) *
        vsum s (\i:K. if w = left_coset G
                               (group_mul G (@x. x IN c) (reps i)) u
                      then (fh:A->complex)(@x. x IN c) else Cx(&0))`;
    `cs:(A->bool)->bool`; `W:(A->bool)->bool`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
  USE_THEN "wc" (MP_TAC o SPEC `w:A->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y0:A`] LEFT_COSET_SELECT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w0:A = @x. x IN left_coset G (y0:A) (u:A->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `fh:A->complex`;
    `hecke_indicator G (u:A->bool) complex_ring (d:A)`; `w0:A`]
   HECKE_CONVOLUTION_AS_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "xc" (MP_TAC o SPEC `c:A->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `x0:A = @x. x IN (c:A->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN `group_mul G (group_inv G x0) (w0:A) IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `d:A`; `s:K->bool`; `reps:K->A`;
    `group_mul G (group_inv G x0) (w0:A)`]
   HECKE_COSET_SYSTEM_INDICATOR_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`(fh:A->complex) x0`;
    `\i:K. if left_coset G ((reps:K->A) i) u =
              left_coset G (group_mul G (group_inv G x0) (w0:A)) u
           then Cx(&1) else Cx(&0)`;
    `s:K->bool`] VSUM_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "rg" (MP_TAC o SPEC `i:K`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `left_coset G (w0:A) u =
    left_coset G (group_mul G x0 ((reps:K->A) i)) u <=>
    left_coset G (reps i) u =
    left_coset G (group_mul G (group_inv G x0) w0) u`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN
    MP_TAC(ISPECL
     [`G:A group`; `u:A->bool`; `group_mul G (x0:A) ((reps:K->A) i)`;
      `w0:A`] LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`G:A group`; `u:A->bool`; `(reps:K->A) i`;
      `group_mul G (group_inv G x0) (w0:A)`] LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul G (group_inv G (group_mul G x r)) w =
      group_mul G (group_inv G r) (group_mul G (group_inv G x) w):A`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Hence: if the indicator of the double coset commutes with fh in the       *)
(* Hecke algebra, then the coset system acts on the two sides of a right     *)
(* invariant function with the same result after pairing with fh.            *)
(* ------------------------------------------------------------------------- *)

let HECKE_ACTION_COMM = prove
 (`!(G:A group) u d (s:K->bool) reps fh (U:A->complex).
        u subgroup_of G /\ d IN group_carrier G /\ FINITE s /\
        hecke_coset_system G u d s reps /\
        fh IN hecke_functions G u complex_ring /\
        hecke_convolution G u complex_ring
          (hecke_indicator G u complex_ring d) fh =
        hecke_convolution G u complex_ring fh
          (hecke_indicator G u complex_ring d) /\
        (!x y. x IN group_carrier G /\ y IN u
               ==> U(group_mul G x y) = U x)
        ==> vsum s (\i. vsum {c | ?x. x IN group_carrier G /\
                                      ~(fh x = Cx(&0)) /\
                                      c = left_coset G x u}
                          (\c. fh(@x. x IN c) *
                               U(group_mul G (reps i) (@x. x IN c)))) =
            vsum {c | ?x. x IN group_carrier G /\ ~(fh x = Cx(&0)) /\
                          c = left_coset G x u}
                 (\c. fh(@x. x IN c) *
                      vsum s (\i. U(group_mul G (@x. x IN c) (reps i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP HECKE_FUNCTIONS_COMPLEX) THEN
  ABBREV_TAC
   `cs = {c | ?x:A. x IN group_carrier G /\ ~(fh x = Cx(&0)) /\
                    c = left_coset G x u}` THEN
  ABBREV_TAC
   `W = {left_coset G (group_mul G ((reps:K->A) i) (@x. x IN c)) u |
         i IN s /\ c IN cs} UNION
        {left_coset G (group_mul G (@x. x IN c) ((reps:K->A) i)) u |
         c IN cs /\ i IN s}` THEN
  SUBGOAL_THEN `FINITE (W:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN cs ==> (@x:A. x IN c) IN group_carrier G`
  (LABEL_TAC "xc") THENL
   [X_GEN_TAC `c:A->bool` THEN EXPAND_TAC "cs" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC))) THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y0:A`] LEFT_COSET_SELECT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:K. i IN s ==> (reps i:A) IN group_carrier G`
  (LABEL_TAC "rg") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_COSET_SYSTEM_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`u:A->bool`; `d:A`; `s:K->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A->bool. w IN W ==> ?y. y IN group_carrier G /\ w = left_coset G y u`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `group_mul G ((reps:K->A) i) (@x. x IN (c:A->bool))`;
      EXISTS_TAC `group_mul G (@x. x IN (c:A->bool)) ((reps:K->A) i)`] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `d:A`; `s:K->bool`; `reps:K->A`;
    `fh:A->complex`; `U:A->complex`; `W:(A->bool)->bool`]
   HECKE_ACTION_LEFT) THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `d:A`; `s:K->bool`; `reps:K->A`;
    `fh:A->complex`; `U:A->complex`; `W:(A->bool)->bool`]
   HECKE_ACTION_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`c:A->bool`; `i:K`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`i:K`; `c:A->bool`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Localization at a prime outside the bad set of a level: the components    *)
(* of the level are integral (GPS_LEVEL_LOCAL), local_at is a homomorphism,  *)
(* the Hecke generator is the embedding of its component.                    *)
(* ------------------------------------------------------------------------- *)

let STA_LEVEL_LOCAL_IN = prove
 (`!(k:A ring) s lev pr
   (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers k)
          pr /\ ~(pr = {ring_0 k}) /\ ~(pr IN s) /\
        y IN lev
        ==> local_at k pr y IN local_integral_set k pr`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr:A->bool`]
   GPS_LEVEL_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

let STA_LOCAL_AT_HOM = prove
 (`!(k:A ring) (p:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k})
        ==> group_homomorphism
          ((general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group),
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group))
          (local_at k p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    GROUP_HOMOMORPHISM_GL2_ADELE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  SIMP_TAC[local_at; ring_matrix_map; CART_EQ; LAMBDA_BETA]);;

let STA_HECKE_GENERATOR_LOCAL = prove
 (`!(k:A ring) (pr:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) pr /\
          ~(pr = {ring_0 k})
        ==> local_at k pr (hecke_generator k pr) IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          pr)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
            finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) pr
              (local_at k pr (hecke_generator k pr))) =
            hecke_generator k pr`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`; `hecke_generator (k:A ring) pr`]
      STA_LOCAL_COMPONENT) THEN
    ASM_SIMP_TAC[HECKE_GENERATOR; GPSD_LOCAL_AT];
    REWRITE_TAC[hecke_generator] THEN ASM_SIMP_TAC[STA_EMBED_LOCAL_AT]]);;

(* ------------------------------------------------------------------------- *)
(* An embedded Hecke coset system of a level at a prime outside its bad set  *)
(* comes from a Hecke coset system of the local integral group.              *)
(* ------------------------------------------------------------------------- *)

let STA_COSET_SYSTEM_LOCAL = prove
 (`!(k:A ring) s lev pr (t:K->bool) reps rl
   (dl:((num->A->bool)# (num->A->bool)->bool)^2^2).
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers k)
          pr /\ ~(pr = {ring_0 k}) /\ ~(pr IN s) /\
        dl IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          pr)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
        hecke_coset_system
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
          (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) pr dl)) t reps /\
        (!i. i IN t
             ==> rl i IN group_carrier
               (general_linear_group
               (fraction_ring(adic_completion_ring
               (ring_of_integers (k:A ring)) pr)):
               (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\ reps i =
               finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) pr (rl i)))
        ==> hecke_coset_system
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          pr)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
          (local_integral_set k pr) dl t rl`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rl")))))))) THEN
  REWRITE_TAC[hecke_coset_system] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1")
   (CONJUNCTS_THEN2 (LABEL_TAC "a2") (LABEL_TAC "a3"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STA_LEVEL_FACTS) THEN
  SUBGOAL_THEN
    `!y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. y IN lev ==> y IN
    group_carrier(general_linear_group(adele_ring k))` (LABEL_TAC "lg") THENL
   [UNDISCH_TAC
     `(lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool) subgroup_of
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `pr:A->bool`]
    STF_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
  SUBGOAL_THEN
   `!x:((num->A->bool)# (num->A->bool)->bool)^2^2. x IN local_integral_set k pr
     ==> x IN group_carrier
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`
  (LABEL_TAC "kg") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] GPSD_EMBED_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hc") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "hi") (LABEL_TAC "hm")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] STA_LOCAL_AT_HOM) THEN
  ASM_REWRITE_TAC[group_homomorphism] THEN
  DISCH_THEN(LABEL_TAC "lm" o last o CONJUNCTS) THEN
  SUBGOAL_THEN `!x:((num->A->bool)#(num->A->bool)->bool)^2^2. local_at k pr
    (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) pr x)) = x`
    (LABEL_TAC "le") THENL
   [ASM_SIMP_TAC[STA_EMBED_LOCAL_AT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. y IN lev ==>
     local_at k pr y IN local_integral_set k pr`
  (LABEL_TAC "ll") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC STA_LEVEL_LOCAL_IN THEN
    MAP_EVERY EXISTS_TAC
      [`s:(A->bool)->bool`;
      `lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:((num->A->bool)# (num->A->bool)->bool)^2^2. x IN local_integral_set k pr
     ==> finite_gl_embedding k (local_gl_embedding (ring_of_integers k) pr x)
     IN lev`
  (LABEL_TAC "el") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC STA_EMBED_INTEGRAL_IN_LEVEL THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_gl_embedding k
    (local_gl_embedding (ring_of_integers k) pr
    (dl:((num->A->bool)# (num->A->bool)->bool)^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "a1" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_DOUBLE_COSET] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `a:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`
      (X_CHOOSE_THEN
      `b:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    USE_THEN "rl" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    DISCH_THEN(MP_TAC o AP_TERM `local_at (k:A ring) pr`) THEN
    SUBGOAL_THEN
     `(a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
       group_carrier(general_linear_group(adele_ring k)) /\
       (b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
       group_carrier(general_linear_group(adele_ring k)) /\
      group_mul
        (general_linear_group(adele_ring (k:A ring)):
        ((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) a
        (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) pr
        (dl:((num->A->bool)# (num->A->bool)->bool)^2^2))) IN
        group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`local_at (k:A ring) pr
       (a:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`; `local_at
       (k:A ring) pr
       (b:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x0:((num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      REWRITE_TAC[IN_DOUBLE_COSET] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:((num->A->bool)# (num->A->bool)->bool)^2^2`
      (X_CHOOSE_THEN `b:((num->A->bool)# (num->A->bool)->bool)^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    SUBGOAL_THEN
     `(a:((num->A->bool)# (num->A->bool)->bool)^2^2) IN group_carrier
       (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
       (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
       (b:((num->A->bool)# (num->A->bool)->bool)^2^2) IN group_carrier
       (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
       (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul
       (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
       (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
       (group_mul
       (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
       (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
       (a:((num->A->bool)# (num->A->bool)->bool)^2^2) dl) b IN
      group_carrier
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
      finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) pr
        (group_mul
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        (group_mul
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        (a:((num->A->bool)# (num->A->bool)->bool)^2^2) dl) b)) IN
      group_setmul
        (general_linear_group(adele_ring (k:A ring)):
        ((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
        (right_coset
        (general_linear_group(adele_ring (k:A ring)):
        ((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
        (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) pr dl))) lev`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      REWRITE_TAC[IN_DOUBLE_COSET] THEN
      MAP_EVERY EXISTS_TAC
        [`finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) pr
        (a:((num->A->bool)# (num->A->bool)->bool)^2^2))`; `finite_gl_embedding
        k
        (local_gl_embedding (ring_of_integers k) pr
        (b:((num->A->bool)# (num->A->bool)->bool)^2^2))`] THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    ABBREV_TAC
     `xx:((num->A->bool)# (num->A->bool)->bool)^2^2 = group_mul
       (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
       (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
       (group_mul
       (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
       (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
       (a:((num->A->bool)# (num->A->bool)->bool)^2^2) dl) b` THEN
    USE_THEN "a2"
      (MP_TAC o SPEC `finite_gl_embedding k
      (local_gl_embedding (ring_of_integers k) pr
      (xx:((num->A->bool)#(num->A->bool)->bool)^2^2))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `i:K` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rl" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
       `finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) pr
       (xx:((num->A->bool)# (num->A->bool)->bool)^2^2))`;
      `finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) pr
        ((rl:K->((num->A->bool)# (num->A->bool)->bool)^2^2) i))`]
        LEFT_COSET_EQ) THEN
    MP_TAC(ISPECL
     [`(general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
       (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`; `local_integral_set
       (k:A ring) pr`; `xx:((num->A->bool)# (num->A->bool)->bool)^2^2`;
      `(rl:K->((num->A->bool)# (num->A->bool)->bool)^2^2) i`]
        LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    USE_THEN "ll" (MP_TAC o SPEC
     `group_mul
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
       (group_inv
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
       (finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) pr
       (xx:((num->A->bool)# (num->A->bool)->bool)^2^2))))
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) pr
                      ((rl:K->((num->A->bool)# (num->A->bool)->bool)^2^2)
                      i)))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
       (group_inv
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
       (finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) pr
       (xx:((num->A->bool)# (num->A->bool)->bool)^2^2))))
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) pr
                      ((rl:K->((num->A->bool)# (num->A->bool)->bool)^2^2) i)))
                      =
      finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) pr
        (group_mul
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        (group_inv
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group) xx) (rl i)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV];
      USE_THEN "le" (fun th -> REWRITE_TAC[th])];
    MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
    USE_THEN "a3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rl" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    USE_THEN "rl" (MP_TAC o SPEC `j:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
       `finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) pr
       ((rl:K->((num->A->bool)# (num->A->bool)->bool)^2^2) i))`;
      `finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) pr
        ((rl:K->((num->A->bool)# (num->A->bool)->bool)^2^2) j))`]
        LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `group_mul
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
       (group_inv
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
       (finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) pr
       ((rl:K->((num->A->bool)# (num->A->bool)->bool)^2^2) i))))
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) pr
                      ((rl:K->((num->A->bool)# (num->A->bool)->bool)^2^2) j)))
                      =
      finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) pr
        (group_mul
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        (group_inv
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group) (rl i)) (rl j)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    USE_THEN "el" MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`(general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
       (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`; `local_integral_set
       (k:A ring) pr`; `(rl:K->((num->A->bool)# (num->A->bool)->bool)^2^2) i`;
      `(rl:K->((num->A->bool)# (num->A->bool)->bool)^2^2) j`]
        LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The local Hecke algebra at a prime is commutative (GL2_LOCAL_HECKE_MUL_   *)
(* COMM of FLT/localgl2.ml at the completion); the indicator of a double     *)
(* coset is spherical; a Hecke operator keeps continuity; a function with    *)
(* the unit at p vanishes where the component at p is not integral.          *)
(* ------------------------------------------------------------------------- *)

let STA_LOCAL_HECKE_COMM = prove
 (`!(k:A ring) (p:A->bool)
   (f1:((num->A->bool)# (num->A->bool)->bool)^2^2->complex) f2.
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\
        f1 IN cbd_local_spherical k p /\ f2 IN cbd_local_spherical k p
        ==> hecke_convolution
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
          (local_integral_set k p) complex_ring
              f1 f2 =
            hecke_convolution
              (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
              (local_integral_set k p) complex_ring
              f2 f1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_local_spherical; LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_domain(ring_of_integers(k:A ring)) /\
    ~(p = {ring_0(ring_of_integers k)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GL2_LOCAL_HECKE_MUL_COMM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
  ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]);;

let STA_LOCAL_INDICATOR_SPHERICAL = prove
 (`!(k:A ring) (p:A->bool) (dl:((num->A->bool)#(num->A->bool)->bool)^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ dl IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        ==> hecke_indicator
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
          (local_integral_set k p) complex_ring dl
            IN cbd_local_spherical k p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_local_spherical] THEN
  MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
  ASM_SIMP_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP;
    STA_LOCAL_FINITE_LEFT_COSETS]);;

let STA_HECKE_OP_CONTINUOUS = prove
 (`!(k:A ring) pr reps
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\
        (!i. i IN 0..ideal_norm (ring_of_integers k) pr ==> reps i IN
          group_carrier(general_linear_group(adele_ring k))) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v
        ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) (cbd_hecke_op k pr reps v)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. vsum
     (0..ideal_norm (ring_of_integers (k:A ring)) pr)
                 (\i.
                   (v:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2->complex)
                   (ring_matrix_mul (adele_ring k) x
                   ((reps:num->(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
                   i)))` THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; cbd_hecke_op] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC STA_CONTINUOUS_RIGHT_TRANSLATE THEN ASM_SIMP_TAC[]);;

let STA_UNIT_AT_PRIME = prove
 (`!(k:A ring) s' p f fa ff fs f0 ff0
   (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ p IN s' /\ FINITE s' /\
        (!q. q IN s' ==> prime_ideal (ring_of_integers k) q /\
          ~(q = {ring_0 k})) /\
        is_unit_factorization k s' f fa ff fs /\
        is_unit_factorization k s' f0 fa ff0
          (\q. if q = p
               then (\x. if x IN local_integral_set k p then Cx(&1)
                         else Cx(&0))
               else fs q) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
          ~(f0 y = Cx(&0))
        ==> local_at k p y IN local_integral_set k p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s':(A->bool)->bool`; `p:A->bool`;
     `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
      `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `f0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `ff0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
   STA_BRIDGE_FACTOR_LEFT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `p:A->bool`;
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    STA_LOCAL_COMPONENT) THEN
  ASM_REWRITE_TAC[GPSD_LOCAL_AT] THEN
  ABBREV_TAC
   `hp:((num->A->bool)# (num->A->bool)->bool)^2^2 = ring_matrix_map (\x. x p)
     (ring_matrix_map SND
     (y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))` THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `t:complex`
   (MP_TAC o SPEC `group_id
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)` o CONJUNCT2)) THEN
  REWRITE_TAC[GROUP_ID] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] GPSD_EMBED_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM STA_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL_LID] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  DISCH_TAC THEN
  UNDISCH_TAC
    `~((f0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) y =
    Cx(&0))` THEN REWRITE_TAC[] THEN
  UNDISCH_TAC
   `is_unit_factorization (k:A ring) s' f0 fa ff0
     (\q. if q = p
          then (\x. if x IN local_integral_set k p then Cx(&1) else Cx(&0))
          else fs q)` THEN
  DISCH_THEN(MP_TAC o SPEC
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` o last o CONJUNCTS
    o
    MATCH_MP STA_UNIT_FACT) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The core of STF_HECKE_COMMUTE: for a unit factorization of f over a       *)
(* finite set s' that contains pr, with a spherical component at pr, for f0  *)
(* with the unit at pr and R(f0) v right invariant under the level, and for  *)
(* an EMBEDDED coset system: T R(f) v = R(f) T v. Both sides are brought to  *)
(* sums of U z = R(f0) v (x * emb z) by the left bridge (and by              *)
(* STA_HECKE_OP_CONV_UNIT on the right); they agree by HECKE_ACTION_COMM     *)
(* and the commutativity of the local Hecke algebra.                         *)
(* ------------------------------------------------------------------------- *)

let STA_HECKE_COMMUTE_CORE = prove
 (`!(k:A ring) s lev s' pr reps f fa ff fs f0 ff0
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers k)
          pr /\ ~(pr = {ring_0 k}) /\ ~(pr IN s) /\
        hecke_coset_system
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
          (hecke_generator k pr)
          (0..ideal_norm (ring_of_integers k) pr) reps /\
        (!i. i IN 0..ideal_norm (ring_of_integers k) pr
             ==> ?r. r IN group_carrier
               (general_linear_group
               (fraction_ring(adic_completion_ring
               (ring_of_integers (k:A ring)) pr)):
               (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\ reps i =
               finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) pr r)) /\
        pr IN s' /\ FINITE s' /\
          (!q. q IN s' ==> prime_ideal (ring_of_integers k) q /\
          ~(q = {ring_0 k})) /\
        is_unit_factorization k s' f fa ff fs /\
        fs pr IN cbd_local_spherical k pr /\
        is_unit_factorization k s' f0 fa ff0
          (\q. if q = pr
               then (\x. if x IN local_integral_set k pr then Cx(&1)
                         else Cx(&0))
               else fs q) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> (conv_op k f0 v) (ring_matrix_mul (adele_ring k) x y) =
          (conv_op k f0 v) x) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
          (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> v(ring_matrix_mul (adele_ring k) x y) = v x)
        ==> cbd_hecke_op k pr reps (conv_op k f v) =
            conv_op k f (cbd_hecke_op k pr reps v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i l) [0;1;2;3;4;5;7;8;9;10;11;12;14]) THEN
    LABEL_TAC "emb" (el 6 l) THEN LABEL_TAC "cinv" (el 13 l) THEN
    LABEL_TAC "vinv" (el 15 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STA_LEVEL_FACTS) THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `pr:A->bool`]
    STF_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
  USE_THEN "emb" (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `rl:num->((num->A->bool)#(num->A->bool)->bool)^2^2`
    (LABEL_TAC "rl")) THEN
  SUBGOAL_THEN
   `!i. i IN 0..ideal_norm (ring_of_integers (k:A ring)) pr
        ==>
          (reps:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i IN
          group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "rg") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "rl" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] STA_HECKE_GENERATOR_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `dl:((num->A->bool)# (num->A->bool)->bool)^2^2 = local_at
    (k:A ring) pr (hecke_generator k pr)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr:A->bool`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `rl:num->((num->A->bool)# (num->A->bool)->bool)^2^2`;
      `dl:((num->A->bool)# (num->A->bool)->bool)^2^2`]
      STA_COSET_SYSTEM_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `cs =
     {c | ?x. x IN group_carrier
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
                  ~((fs:(A->bool)->((num->A->bool)#
                    (num->A->bool)->bool)^2^2->complex) pr x = Cx(&0)) /\
                  c = left_coset
                    (general_linear_group
                    (fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) pr)):
                    (((num->A->bool)# (num->A->bool)->bool)^2^2)group) x
                    (local_integral_set k pr)}` THEN
  SUBGOAL_THEN
   `!c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool. c IN cs ==>
     (@x. x IN c) IN group_carrier
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`
  (LABEL_TAC "xc") THENL
   [GEN_TAC THEN EXPAND_TAC "cs" THEN MATCH_ACCEPT_TAC STA_COSET_REP_LEFT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(w:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g.
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) w /\ g IN
          group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k f w g =
            vsum cs
              (\c.
              (fs:(A->bool)->((num->A->bool)#
              (num->A->bool)->bool)^2^2->complex) pr (@x. x IN c) *
                         conv_op k f0 w
                           (ring_matrix_mul (adele_ring k) g
                           (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) pr
                           (@x. x IN c)))))`
  (LABEL_TAC "lb") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s':(A->bool)->bool`; `pr:A->bool`;
       `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
        `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
        `fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `f0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
        `ff0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
        `w:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
        `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
     STA_HECKE_BRIDGE_LEFT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
    `tv:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex =
    cbd_hecke_op k pr reps v` THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
  REWRITE_TAC[cbd_hecke_op] THEN
  ASM_CASES_TAC
    `(x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` THEN
    ASM_REWRITE_TAC[] THENL
   [ALL_TAC; REWRITE_TAC[conv_op] THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
    `!z:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. z IN
    group_carrier(general_linear_group(adele_ring k)) ==> ring_matrix_mul
    (adele_ring k)
    (x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) z IN
    group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "xm") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
      [`(general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[STA_GL_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] GPSD_EMBED_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hc") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "hm")))) THEN
  SUBGOAL_THEN
   `!(a:((num->A->bool)# (num->A->bool)->bool)^2^2)
     (b:((num->A->bool)# (num->A->bool)->bool)^2^2).
        a IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          pr)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\ b IN
          group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          pr)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
        ==> ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k)
          (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
          (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) pr a)))
          (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) pr b)) =
            ring_matrix_mul (adele_ring k) x
              (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) pr
              (group_mul
              (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              pr)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) a b)))`
  (LABEL_TAC "al") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM STA_GL_MUL] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `U = \z:((num->A->bool)# (num->A->bool)->bool)^2^2. conv_op k f0
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
                  (ring_matrix_mul (adele_ring k)
                    (x:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
                    (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) pr z)))` THEN
  SUBGOAL_THEN
   `!z:((num->A->bool)# (num->A->bool)->bool)^2^2. conv_op k f0
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (ring_matrix_mul (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) pr z))) =
            U z`
  (LABEL_TAC "ud") THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:((num->A->bool)# (num->A->bool)->bool)^2^2)
     (m:((num->A->bool)# (num->A->bool)->bool)^2^2).
        z IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          pr)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\ m IN
          local_integral_set k pr
        ==> (U:((num->A->bool)# (num->A->bool)->bool)^2^2->complex)
          (group_mul
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          pr)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) z m) = U z`
  (LABEL_TAC "ui") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(m:((num->A->bool)# (num->A->bool)->bool)^2^2) IN
      group_carrier
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    USE_THEN "ud" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "al"
      (MP_TAC o SPECL
      [`z:((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `m:((num->A->bool)#(num->A->bool)->bool)^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "cinv" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "xm" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC STA_EMBED_INTEGRAL_IN_LEVEL THEN
      EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum (0..ideal_norm (ring_of_integers (k:A ring)) pr)
      (\i. vsum cs (\c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool.
              (fs:(A->bool)->((num->A->bool)#
                (num->A->bool)->bool)^2^2->complex) pr (@x. x IN c) *
              (U:((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
                (group_mul
                  (general_linear_group
                  (fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) pr)):
                  (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                  ((rl:num->((num->A->bool)# (num->A->bool)->bool)^2^2) i)
                  (@x. x IN c))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "rl" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    USE_THEN "lb" (MP_TAC o SPECL
     [`v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
       `ring_matrix_mul (adele_ring k)
       (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
       (finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) pr
       ((rl:num->((num->A->bool)# (num->A->bool)->bool)^2^2) i)))`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "xm" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC
      `c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "xc"
      (MP_TAC o SPEC `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "al" (MP_TAC o SPECL
     [`(rl:num->((num->A->bool)# (num->A->bool)->bool)^2^2) i`; `@x. x IN
       (c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ud" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum cs (\c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool.
        (fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex) pr
          (@x. x IN c) *
        vsum (0..ideal_norm (ring_of_integers (k:A ring)) pr)
             (\i. (U:((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
                    (group_mul
                      (general_linear_group
                      (fraction_ring(adic_completion_ring
                      (ring_of_integers (k:A ring)) pr)):
                      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                      (@x. x IN c)
                      ((rl:num->((num->A->bool)# (num->A->bool)->bool)^2^2)
                      i))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)):
       (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`; `local_integral_set
       (k:A ring) pr`; `dl:((num->A->bool)# (num->A->bool)->bool)^2^2`;
      `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
        `rl:num->((num->A->bool)# (num->A->bool)->bool)^2^2`;
      `(fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex) pr`;
        `U:((num->A->bool)# (num->A->bool)->bool)^2^2->complex`]
     HECKE_ACTION_COMM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; GSYM cbd_local_spherical] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC STA_LOCAL_HECKE_COMM THEN
    ASM_SIMP_TAC[STA_LOCAL_INDICATOR_SPHERICAL];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  USE_THEN "lb"
    (MP_TAC o SPECL
    [`tv:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "tv" THEN
    MATCH_MP_TAC STA_HECKE_OP_CONTINUOUS THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr:A->bool`;
    `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `f0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   STA_HECKE_OP_CONV_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC STF_UNIT_FACT_FACTORIZABLE THEN
      MAP_EVERY EXISTS_TAC
       [`s':(A->bool)->bool`; `fa:((A->complex)->complex)^2^2->complex`;
         `ff0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
        `\q. if q = pr
             then (\x. if x IN local_integral_set (k:A ring) pr then Cx(&1)
                       else Cx(&0))
             else
               (fs:(A->bool)->((num->A->bool)#
               (num->A->bool)->bool)^2^2->complex) q`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC STA_UNIT_AT_PRIME THEN
      MAP_EVERY EXISTS_TAC
       [`s':(A->bool)->bool`;
         `f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
         `fa:((A->complex)->complex)^2^2->complex`;
        `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
          `fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
          `f0:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
        `ff0:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2->complex`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC
    `c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  USE_THEN "xc"
    (MP_TAC o SPEC `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ABBREV_TAC `x0:((num->A->bool)# (num->A->bool)->bool)^2^2 = @x. x IN
    (c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool)` THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
    (x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
    (finite_gl_embedding k
    (local_gl_embedding (ring_of_integers k) pr
    (x0:((num->A->bool)# (num->A->bool)->bool)^2^2))) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [USE_THEN "xm" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_hecke_op] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "rl" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  USE_THEN "al"
    (MP_TAC o SPECL
    [`x0:((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `(rl:num->((num->A->bool)#(num->A->bool)->bool)^2^2) i`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ud" (fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Degenerate cases: conv_op of a function that vanishes on the group; a     *)
(* unit factorization with a component that vanishes on the local group.     *)
(* ------------------------------------------------------------------------- *)

let STA_CONV_OP_ZERO = prove
 (`!(k:A ring)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (w:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\
          (!g. g IN group_carrier(general_linear_group(adele_ring k)) ==> f g =
          Cx(&0))
        ==> conv_op k f w = (\g. Cx(&0))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; conv_op; right_convolution] THEN
  X_GEN_TAC
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN COND_CASES_TAC
    THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_ZERO_ON]
   `!m (f:B->real^N). (!x. x IN measure_carrier m ==> f x = vec 0)
                      ==> measure_integral m f = vec 0`) THEN
  ASM_SIMP_TAC[STA_HAAR_CARRIER; COMPLEX_MUL_RZERO; COMPLEX_VEC_0]);;

let STA_UNIT_FACT_ZERO = prove
 (`!(k:A ring) s' p f fa ff fs.
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ p IN s' /\ FINITE s' /\
        is_unit_factorization k s' f fa ff fs /\
        (!x. x IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) ==> fs p x =
          Cx(&0))
        ==> !g. g IN group_carrier(general_linear_group(adele_ring k)) ==> f g
          = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(MATCH_MP STA_UNIT_FACT th) in
    LABEL_TAC "u3" (el 2 l) THEN LABEL_TAC "u4" (el 3 l) THEN
    LABEL_TAC "u5" (el 4 l)) THEN
  USE_THEN "u5"
    (MP_TAC o SPEC
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
    `(ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
    (ring_matrix_map SND
    (g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)) = Cx(&0)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
  SUBGOAL_THEN
   `ring_matrix_map (\x. x p)
     (ring_matrix_map SND
     (g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)) IN
    group_carrier
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STA_LOCAL_COMPONENT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `h:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 =
    ring_matrix_map SND
    (g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)` THEN
  SUBGOAL_THEN `(h:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) IN
    group_carrier
    (general_linear_group(finite_adele_ring(ring_of_integers (k:A ring))):
    (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group)`
    ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN MATCH_MP_TAC ADELICGL2_SND_GL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 (k:A ring)}) /\
        ~(q IN s')
        ==> ring_matrix_map (\x. x q)
          (h:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) IN
          local_integral_set k q`
  THENL
   [USE_THEN "u3"
     (MP_TAC o SPEC
     `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN EXISTS_TAC `p:A->bool` THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "u4" MATCH_MP_TAC THEN EXISTS_TAC `q:A->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The component at p of a finite adelic matrix lies in the local group; a   *)
(* local test function is one by its values on the local group; in a unit    *)
(* factorization the component at p may be cut off outside the local group.  *)
(* ------------------------------------------------------------------------- *)

let STA_FINITE_LOCAL_COMPONENT = prove
 (`!(k:A ring) (p:A->bool)
   (g:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ g IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers
          (k:A ring))):
          (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group)
        ==> ring_matrix_map (\x. x p) g IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
            (lambda i j. (g$i$j) p):((num->A->bool)# (num->A->bool)->bool)^2^2
              = ring_matrix_map (\x. x p) g`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
      ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o INST_TYPE [`:2`,`:N`] o
      MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA]]);;

let STA_LOCAL_TEST_FN_EQ = prove
 (`!(k:A ring) (p:A->bool)
   (fv:((num->A->bool)# (num->A->bool)->bool)^2^2->complex) fv'.
        is_local_test_fn k p fv /\
        (!x. x IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) ==> fv' x =
          fv x)
        ==> is_local_test_fn k p fv'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ABBREV_TAC
   `tg:(((num->A->bool)#(num->A->bool)->bool)^2^2)topology =
    general_linear_topology
      (fraction_ring(adic_completion_ring (ring_of_integers k) p))
      (adic_completion_field_topology (ring_of_integers (k:A ring)) p)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "lc")
   (X_CHOOSE_THEN `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
     STRIP_ASSUME_TAC)) (LABEL_TAC "eq")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
    USE_THEN "lc"
      (MP_TAC o SPEC `g:((num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `vv:((num->A->bool)# (num->A->bool)->bool)^2^2->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `vv:((num->A->bool)# (num->A->bool)->bool)^2^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g':((num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      DISCH_TAC THEN
    SUBGOAL_THEN `(g':((num->A->bool)# (num->A->bool)->bool)^2^2) IN
      group_carrier
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN EXPAND_TAC "tg" THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "eq"
      (MP_TAC o SPEC `g':((num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "eq"
      (MP_TAC o SPEC `g:((num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `c:((num->A->bool)# (num->A->bool)->bool)^2^2->bool` THEN
      ASM_SIMP_TAC[]]);;

let STA_UNIT_FACT_CUTOFF = prove
 (`!(k:A ring) s' p f fa ff fs.
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\
        is_unit_factorization k s' f fa ff fs
        ==> is_unit_factorization k s' f fa ff
              (\q. if q = p
                   then
                     (\x. if x IN group_carrier
                     (general_linear_group
                     (fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) p)):
                     (((num->A->bool)# (num->A->bool)->bool)^2^2)group) then fs
                     p x
                             else Cx(&0))
                   else fs q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;7;8]) THEN
    LABEL_TAC "lt" (el 5 l) THEN LABEL_TAC "pc" (el 6 l)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MATCH_MP_TAC STA_LOCAL_TEST_FN_EQ THEN
      EXISTS_TAC
        `(fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex)
        p` THEN
      USE_THEN "lt" (fun th -> ASM_SIMP_TAC[th]);
      USE_THEN "lt" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `g:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      STRIP_TAC THEN
    USE_THEN "pc"
      (MP_TAC o SPEC
      `g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
      [`k:A ring`; `p:A->bool`;
      `g:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
      STA_FINITE_LOCAL_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GL2 of the completion at a prime is a topological group; the support of   *)
(* a local test function meets finitely many left cosets of the (open)       *)
(* local integral group.                                                     *)
(* ------------------------------------------------------------------------- *)

let STA_LOCAL_TOPOLOGICAL_GROUP = prove
 (`!(k:A ring) (p:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k})
        ==> topological_group
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
              (general_linear_topology
                (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                 (adic_completion_field_topology (ring_of_integers k) p))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  REWRITE_TAC[topological_ring] THEN SIMP_TAC[]);;

let STA_LOCAL_TEST_FN_FINITE_COSETS = prove
 (`!(k:A ring) (p:A->bool)
   (fv:((num->A->bool)# (num->A->bool)->bool)^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ is_local_test_fn k p fv
        ==> FINITE
          {left_coset
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) x
          (local_integral_set k p) | x |
                    x IN group_carrier
                      (general_linear_group
                      (fraction_ring(adic_completion_ring
                      (ring_of_integers (k:A ring)) p)):
                      (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
                      ~(fv x = Cx(&0))}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "zc"))))))) THEN
  REWRITE_TAC[compact_in; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cp")) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STA_LOCAL_TOPOLOGICAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    STF_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "cp" (MP_TAC o SPEC
   `{left_coset
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group) x
     (local_integral_set (k:A ring) p) | x |
     x IN (c:((num->A->bool)#(num->A->bool)->bool)^2^2->bool)}`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC
       `x:((num->A->bool)# (num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`(general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
         (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`;
        `general_linear_topology
          (fraction_ring(adic_completion_ring (ring_of_integers k) p))
           (adic_completion_field_topology (ring_of_integers (k:A ring)) p)
         :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
        `x:((num->A->bool)# (num->A->bool)->bool)^2^2`; `local_integral_set
          (k:A ring) p`]
       OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_GSPEC] THEN
      X_GEN_TAC `x:((num->A->bool)# (num->A->bool)->bool)^2^2` THEN DISCH_TAC
        THEN EXISTS_TAC `x:((num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_LEFT_COSET_SELF THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `V:(((num->A->bool)# (num->A->bool)->bool)^2^2->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "vs") (LABEL_TAC "vc")))) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
    `V:(((num->A->bool)# (num->A->bool)->bool)^2^2->bool)->bool` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:((num->A->bool)# (num->A->bool)->bool)^2^2) IN c`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  USE_THEN "vc"
    (MP_TAC o SPEC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` o
    REWRITE_RULE[SUBSET; IN_UNIONS]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((num->A->bool)# (num->A->bool)->bool)^2^2->bool`
    STRIP_ASSUME_TAC) THEN
  USE_THEN "vs"
    (MP_TAC o SPEC `w:((num->A->bool)#(num->A->bool)->bool)^2^2->bool` o
    REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((num->A->bool)#(num->A->bool)->bool)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `(y:((num->A->bool)# (num->A->bool)->bool)^2^2) IN group_carrier
    (general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
    (((num->A->bool)# (num->A->bool)->bool)^2^2)group)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `left_coset
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
     (x:((num->A->bool)# (num->A->bool)->bool)^2^2) (local_integral_set k p) =
    left_coset
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group) y
      (local_integral_set k p)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`; `local_integral_set
     (k:A ring) p`; `y:((num->A->bool)# (num->A->bool)->bool)^2^2`;
     `x:((num->A->bool)# (num->A->bool)->bool)^2^2`]
   LEFT_COSET_EQ) THEN
  MP_TAC(ISPECL
   [`(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`; `local_integral_set
     (k:A ring) p`; `x:((num->A->bool)# (num->A->bool)->bool)^2^2`;
     `y:((num->A->bool)# (num->A->bool)->bool)^2^2`]
   IN_LEFT_COSET) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A local test function that is bi-invariant under the local integral       *)
(* group is spherical once it is cut off outside the local group; the        *)
(* indicator of the local integral group is spherical.                       *)
(* ------------------------------------------------------------------------- *)

let STA_COMPONENT_SPHERICAL = prove
 (`!(k:A ring) (p:A->bool)
   (fv:((num->A->bool)# (num->A->bool)->bool)^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k}) /\ is_local_test_fn k p fv /\
        (!x y z. x IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
                 y IN local_integral_set k p /\ z IN local_integral_set k p
                 ==>
                   fv(group_mul
                   (general_linear_group
                   (fraction_ring(adic_completion_ring
                   (ring_of_integers (k:A ring)) p)):
                   (((num->A->bool)# (num->A->bool)->bool)^2^2)group) y
                   (group_mul
                   (general_linear_group
                   (fraction_ring(adic_completion_ring
                   (ring_of_integers (k:A ring)) p)):
                   (((num->A->bool)# (num->A->bool)->bool)^2^2)group) x z)) =
                   fv x)
        ==>
          (\x. if x IN group_carrier
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) then fv x
          else Cx(&0)) IN
            cbd_local_spherical k p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "bi"))))) THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    STF_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
  SUBGOAL_THEN
   `!x:((num->A->bool)# (num->A->bool)->bool)^2^2. x IN local_integral_set k p
     ==> x IN group_carrier
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`
  (LABEL_TAC "kg") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_local_spherical; hecke_functions; IN_ELIM_THM;
              COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
      [`y:((num->A->bool)# (num->A->bool)->bool)^2^2`;
      `x:((num->A->bool)# (num->A->bool)->bool)^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:((num->A->bool)# (num->A->bool)->bool)^2^2) IN
      group_carrier
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MP_TAC(ISPECL
      [`(general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`; `local_integral_set
      (k:A ring) p`]
      IN_SUBGROUP_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_mul
         (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
         (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
         (y:((num->A->bool)# (num->A->bool)->bool)^2^2) x =
        group_mul
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) y
          (group_mul
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) x
          (group_id
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_RID]; ALL_TAC] THEN
      USE_THEN "bi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `group_mul
         (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
         (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
         (x:((num->A->bool)# (num->A->bool)->bool)^2^2) y =
        group_mul
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
          (group_id
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group))
          (group_mul
          (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          p)): (((num->A->bool)# (num->A->bool)->bool)^2^2)group) x y)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL]; ALL_TAC] THEN
      USE_THEN "bi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[MESON[]
     `(q /\ ~((if q then (a:complex) else b) = c)) <=> (q /\ ~(a = c))`] THEN
    MATCH_MP_TAC STA_LOCAL_TEST_FN_FINITE_COSETS THEN ASM_REWRITE_TAC[]]);;

let STA_UNIT_SPHERICAL = prove
 (`!(k:A ring) (p:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0 k})
        ==> (\x. if x IN local_integral_set k p then Cx(&1) else Cx(&0)) IN
            cbd_local_spherical k p`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    STF_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
  SUBGOAL_THEN
   `!x:((num->A->bool)# (num->A->bool)->bool)^2^2. x IN local_integral_set k p
     ==> x IN group_carrier
     (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
     (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`
  (LABEL_TAC "kg") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`(general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
    (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`; `local_integral_set
    (k:A ring) p`]
    IN_SUBGROUP_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x:((num->A->bool)# (num->A->bool)->bool)^2^2. if x IN local_integral_set
     k p then Cx(&1) else Cx(&0)) =
    hecke_indicator
      (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
      (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
      (local_integral_set k p) complex_ring
      (group_id
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group))`
  SUBST1_TAC THENL
   [REWRITE_TAC[hecke_indicator; FUN_EQ_THM; COMPLEX_RING_CLAUSES;
                IN_DOUBLE_COSET] THEN
    X_GEN_TAC `x:((num->A->bool)# (num->A->bool)->bool)^2^2` THEN AP_THM_TAC
      THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
        [`x:((num->A->bool)# (num->A->bool)->bool)^2^2`; `group_id
        (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)):
        (((num->A->bool)# (num->A->bool)->bool)^2^2)group)`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ID];
      DISCH_THEN(X_CHOOSE_THEN `a:((num->A->bool)# (num->A->bool)->bool)^2^2`
        (X_CHOOSE_THEN `b:((num->A->bool)# (num->A->bool)->bool)^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          SUBST1_TAC)))) THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; IN_SUBGROUP_MUL]];
    MATCH_MP_TAC STA_LOCAL_INDICATOR_SPHERICAL THEN
    ASM_REWRITE_TAC[GROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* STF_HECKE_COMMUTE for a pure test function and an embedded coset system.  *)
(* If f vanishes on the group both sides are 0. Otherwise the unit           *)
(* factorization is extended to s2 = pr INSERT s1 (STF_UNIT_FACT_EXTEND),    *)
(* its component at pr is bi-invariant under the local integral group        *)
(* (STF_PURE_COMPONENTS, GPS_LEVEL_LOCAL), so spherical after the cut-off;   *)
(* f0 with the unit at pr comes from STF_PURE_REPLACE and R(f0) v is right   *)
(* invariant by STF_CONV_OP_INVARIANT; then the core applies.                *)
(* ------------------------------------------------------------------------- *)

let STA_HECKE_COMMUTE_PURE = prove
 (`!(k:A ring) s lev s1 pr reps f
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers k)
          pr /\ ~(pr = {ring_0 k}) /\ ~(pr IN s) /\
        hecke_coset_system
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
          (hecke_generator k pr)
          (0..ideal_norm (ring_of_integers k) pr) reps /\
        (!i. i IN 0..ideal_norm (ring_of_integers k) pr
             ==> ?r. r IN group_carrier
               (general_linear_group
               (fraction_ring(adic_completion_ring
               (ring_of_integers (k:A ring)) pr)):
               (((num->A->bool)# (num->A->bool)->bool)^2^2)group) /\ reps i =
               finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) pr r)) /\
        cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
          (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> v(ring_matrix_mul (adele_ring k) x y) = v x)
        ==> cbd_hecke_op k pr reps (conv_op k f v) =
            conv_op k f (cbd_hecke_op k pr reps v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5;7;8]) THEN
    LABEL_TAC "emb" (el 6 l) THEN LABEL_TAC "vinv" (el 9 l)) THEN
  ASM_CASES_TAC `!g. g IN group_carrier(general_linear_group(adele_ring k)) ==>
    (f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g =
    Cx(&0)` THENL
   [ASM_SIMP_TAC[STA_CONV_OP_ZERO] THEN
    REWRITE_TAC[cbd_hecke_op; FUN_EQ_THM] THEN GEN_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; COND_ID];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STA_LEVEL_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  ABBREV_TAC `s2 = (pr:A->bool) INSERT s1` THEN
  ABBREV_TAC
   `fs1 = \q. if q IN s1 then
     (fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex) q
              else (\x. if x IN local_integral_set (k:A ring) q then Cx(&1)
                        else Cx(&0))` THEN
  SUBGOAL_THEN
   `FINITE (s2:(A->bool)->bool) /\ pr IN s2 /\ s1 SUBSET s2 /\
    (!p. p IN s2 ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s2" THEN REWRITE_TAC[FINITE_INSERT; IN_INSERT] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      SET_TAC[];
      GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `s2:(A->bool)->bool`;
     `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
      `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `fs1:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`]
      STF_UNIT_FACT_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [EXPAND_TAC "fs1" THEN SIMP_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `pr:A->bool` o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `cbd_pure_test_fn k (cbd_ktypes k) lev s2
    (f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)`
  ASSUME_TAC THENL
   [REWRITE_TAC[cbd_pure_test_fn] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXISTS_TAC
       `c:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool` THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`fa:((A->complex)->complex)^2^2->complex`;
       `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `s2:(A->bool)->bool`;
    `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `fs1:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `pr:A->bool`] STF_PURE_COMPONENTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr:A->bool`]
   GPS_LEVEL_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "bi") THEN
  ABBREV_TAC
   `fs2 = \q. if q = pr
              then
                (\x. if x IN group_carrier
                (general_linear_group
                (fraction_ring(adic_completion_ring
                (ring_of_integers (k:A ring)) pr)):
                (((num->A->bool)# (num->A->bool)->bool)^2^2)group)
                        then
                          (fs1:(A->bool)->((num->A->bool)#
                          (num->A->bool)->bool)^2^2->complex) pr x else Cx(&0))
              else fs1 q` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s2:(A->bool)->bool`; `pr:A->bool`;
     `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
      `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs1:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`]
   STA_UNIT_FACT_CUTOFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `(fs2:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex) pr IN
    cbd_local_spherical k pr`
  ASSUME_TAC THENL
   [EXPAND_TAC "fs2" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC STA_COMPONENT_SPHERICAL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `s2:(A->bool)->bool`;
    `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `fs2:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
    `\q. if q = pr
         then (\x. if x IN local_integral_set (k:A ring) pr then Cx(&1)
                   else Cx(&0))
         else
           (fs2:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex)
           q`] STF_PURE_REPLACE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q:A->bool = pr` THENL
     [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[STA_UNIT_SPHERICAL] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `s2:(A->bool)->bool`; `pr:A->bool`;
         `f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
        `fa:((A->complex)->complex)^2^2->complex`;
          `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
        `fs2:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`]
          STA_UNIT_FACT_ZERO) THEN
      ASM_REWRITE_TAC[];
      DISJ1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN
     `ff0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`
     STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o el 4 o CONJUNCTS o
    GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `f0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
     `v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   STF_CONV_OP_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `s2:(A->bool)->bool`;
    `pr:A->bool`;
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
    `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs2:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `f0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
    `ff0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_HECKE_COMMUTE_CORE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* STF_HECKE_COMMUTE. The coset system is replaced by the embedded one of    *)
(* GPS_COSET_SYSTEM (both sides are right invariant:                         *)
(* STF_TEST_FN_BI_INVARIANT, STF_CONV_OP_INVARIANT); a test function is a    *)
(* finite sum of pure ones and conv_op is additive in it                     *)
(* (STF_CONV_OP_VSUM); the pure case is STA_HECKE_COMMUTE_PURE.              *)
(* ------------------------------------------------------------------------- *)

let STF_HECKE_COMMUTE = prove
 (`!(k:A ring) s lev s1 pr reps f
   (v:((((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)).
   number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers k) pr
     /\ ~(pr = {ring_0 k}) /\ ~(pr IN s) /\
   hecke_coset_system (general_linear_group(adele_ring k)) lev
     (hecke_generator k pr) (0..ideal_norm (ring_of_integers k) pr)
     reps /\
   cbd_test_fn k (cbd_ktypes k) lev s1 f /\ continuous_map
     (general_linear_topology (adele_ring k) (adele_topology k), euclidean) v
     /\
     (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN lev
     ==> v((ring_matrix_mul (adele_ring k) x y)) = v x)
   ==> cbd_hecke_op k pr reps (conv_op k f v) =
       conv_op k f (cbd_hecke_op k pr reps v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5;6;7]) THEN
    LABEL_TAC "vinv" (el 8 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STA_LEVEL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] GPS_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `reps0:num->(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "emb")
     (MP_TAC o SPECL
       [`s:(A->bool)->bool`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_ktypes (k:A ring)`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
    `s1:(A->bool)->bool`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STF_TEST_FN_BI_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
     `v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   STF_CONV_OP_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cinv") THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr:A->bool`;
     `reps:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `reps0:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_HECKE_OP_SYSTEM_EQ) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `pr:A->bool`;
     `reps:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `reps0:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`; `conv_op k
      (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)`]
   STA_HECKE_OP_SYSTEM_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!i. i IN 0..ideal_norm (ring_of_integers (k:A ring)) pr
        ==>
          (reps0:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i IN
          group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "rg") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "emb" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:((num->A->bool)#(num->A->bool)->bool)^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
    ALL_TAC] THEN
  ABBREV_TAC
    `tv:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex =
    cbd_hecke_op k pr reps0 v` THEN
  SUBGOAL_THEN `continuous_map
    (general_linear_topology (adele_ring k) (adele_topology k), euclidean)
    (tv:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)`
    ASSUME_TAC THENL
   [EXPAND_TAC "tv" THEN MATCH_MP_TAC STA_HECKE_OP_CONTINUOUS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_test_fn]) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN
    `fj:num->(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "pj") SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean)
          ((fj:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
          j) /\
            (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k)) cpt
              /\ !pt. ~(pt IN cpt) ==>
              ((fj:num->(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
              j) pt = Cx(&0))`
  (LABEL_TAC "cj") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pj" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`;
     `fj:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
     `v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   STF_CONV_OP_VSUM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`;
     `fj:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
     `tv:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   STF_CONV_OP_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; cbd_hecke_op] THEN X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[conv_op] THEN ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]] THEN
  MP_TAC(ISPECL
   [`\(i:num) (j:num). conv_op k
     ((fj:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) j)
        (v:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
          (ring_matrix_mul (adele_ring k)
          (x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
          ((reps0:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) i))`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`; `{j:num | j < m}`]
   VSUM_SWAP) THEN
  REWRITE_TAC[FINITE_NUMSEG; FINITE_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  USE_THEN "pj" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `s1:(A->bool)->bool`;
    `pr:A->bool`;
      `reps0:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `(fj:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) j`;
    `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_HECKE_COMMUTE_PURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[cbd_hecke_op]);;

(* ------------------------------------------------------------------------- *)
(* Archimedean factors of the type of a character chi (one type per place):  *)
(* pointwise translation laws under the row isometries at a place, on the    *)
(* right and on the left (from the type submodules of                        *)
(* FLT/convbiisotypic.ml; adj m is the adjugate, the inverse of m).          *)
(* ------------------------------------------------------------------------- *)

let STA_TYPE_RIGHT_EQUIV = prove
 (`!(k:A ring) (chi:(A->real)->complex^2^2->complex)
   (fa:((A->complex)->complex)^2^2->complex) w.
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa /\
        w IN infinite_places k
        ==> !m x. m IN arch_row_isometry0 k w /\ x IN
          group_carrier(general_linear_group(infinite_adele_ring k))
                  ==>
                    fa(ring_matrix_mul (infinite_adele_ring k) x
                    (arch_inf_gl_incl_at k w m)) = chi w
                    (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)) * fa
                    x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_type_of_char] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\w:A->real. 1,(\(m:complex^2^2) (r:num) (s:num).
                      (chi:(A->real)->complex^2^2->complex) w m)`;
    `fa:((A->complex)->complex)^2^2->complex`; `w:A->real`]
      ARCH_FACTOR_BI_FINITE_TYPE_ONE_DUAL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[arch_rep_dual; arch_factor_type_submodule_at; LET_DEF;
              LET_END_DEF] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [rand(rand(concl th));
      `{f:((A->complex)->complex)^2^2->complex |
        !m x. m IN arch_row_isometry0 k w /\ x IN
          group_carrier(general_linear_group(infinite_adele_ring k))
              ==>
                f(ring_matrix_mul (infinite_adele_ring k) x
                (arch_inf_gl_incl_at k w m)) =
                  (chi:(A->real)->complex^2^2->complex) w
                    (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)) * f
                    x}`]
     COMPLEX_FUNCTION_SPAN_SUBSET_SUBSPACE) THEN
    ASSUME_TAC th) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC
       `f:((A->complex)->complex)^2^2->complex` THEN
      DISCH_THEN(X_CHOOSE_THEN `t:num->((A->complex)->complex)^2^2->complex`
       (X_CHOOSE_THEN `c:num->complex`
         (CONJUNCTS_THEN2 (K ALL_TAC)
           (CONJUNCTS_THEN2 (LABEL_TAC "e") SUBST1_TAC)))) THEN
      MAP_EVERY X_GEN_TAC [`m:complex^2^2`; `x:((A->complex)->complex)^2^2`]
        THEN STRIP_TAC THEN
      REWRITE_TAC[NUMSEG_SING; VSUM_SING] THEN
      USE_THEN "e"
        (MP_TAC o SPECL
        [`1`; `m:complex^2^2`; `x:((A->complex)->complex)^2^2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[NUMSEG_SING; IN_SING]; ALL_TAC] THEN
      REWRITE_TAC[NUMSEG_SING; VSUM_SING] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[IN_ELIM_THM; COMPLEX_MUL_RZERO];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      CONV_TAC COMPLEX_RING];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `fa:((A->complex)->complex)^2^2->complex`) THEN
      ASM_REWRITE_TAC[]]);;

let STA_TYPE_LEFT_EQUIV = prove
 (`!(k:A ring) (chi:(A->real)->complex^2^2->complex)
   (fa:((A->complex)->complex)^2^2->complex) w.
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa /\
        w IN infinite_places k
        ==> !m y. m IN arch_row_isometry0 k w /\ y IN
          group_carrier(general_linear_group(infinite_adele_ring k))
                  ==>
                    fa(ring_matrix_mul (infinite_adele_ring k)
                    (arch_inf_gl_incl_at k w m) y) = chi w
                    (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)) * fa
                    y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_type_of_char] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\w:A->real. 1,(\(m:complex^2^2) (r:num) (s:num).
                      (chi:(A->real)->complex^2^2->complex) w m)`;
    `fa:((A->complex)->complex)^2^2->complex`; `w:A->real`]
      ARCH_FACTOR_BI_FINITE_TYPE_ONE_INV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[arch_factor_type_submodule_at; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th ->
    let gt = rand(rator(concl th)) and st = rand(rand(concl th)) in
    MP_TAC(ISPECL
     [st;
      `{f:((A->complex)->complex)^2^2->complex |
        !m x. m IN arch_row_isometry0 k w /\ x IN
          group_carrier(general_linear_group(infinite_adele_ring k))
              ==>
                f(ring_matrix_mul (infinite_adele_ring k) x
                (arch_inf_gl_incl_at k w m)) =
                  (chi:(A->real)->complex^2^2->complex) w m * f x}`]
     COMPLEX_FUNCTION_SPAN_SUBSET_SUBSPACE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `f:((A->complex)->complex)^2^2->complex` THEN
        DISCH_THEN(X_CHOOSE_THEN `t:num->((A->complex)->complex)^2^2->complex`
         (X_CHOOSE_THEN `c:num->complex`
           (CONJUNCTS_THEN2 (K ALL_TAC)
             (CONJUNCTS_THEN2 (LABEL_TAC "e") SUBST1_TAC)))) THEN
        MAP_EVERY X_GEN_TAC [`m:complex^2^2`; `x:((A->complex)->complex)^2^2`]
          THEN STRIP_TAC THEN
        REWRITE_TAC[NUMSEG_SING; VSUM_SING] THEN
        USE_THEN "e"
          (MP_TAC o SPECL
          [`1`; `m:complex^2^2`; `x:((A->complex)->complex)^2^2`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[NUMSEG_SING; IN_SING]; ALL_TAC] THEN
        REWRITE_TAC[NUMSEG_SING; VSUM_SING] THEN DISCH_THEN SUBST1_TAC THEN
        CONV_TAC COMPLEX_RING;
        REWRITE_TAC[IN_ELIM_THM; COMPLEX_MUL_RZERO];
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING];
      REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(fun sub -> MP_TAC(MATCH_MP (SPEC gt sub) th))]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "g") THEN
  MAP_EVERY X_GEN_TAC [`m:complex^2^2`; `y:((A->complex)->complex)^2^2`] THEN
    STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:complex^2^2`]
    ARCH_ROW_ISOMETRY0_ADJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`; `w:A->real`;
    `(ring_mat2 ((m:complex^2^2)$2$2) (--((m:complex^2^2)$1$2))
    (--((m:complex^2^2)$2$1)) ((m:complex^2^2)$1$1))`]
    ARCH_INF_GL_INCL_AT_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`; `w:A->real`;
    `(ring_mat2 ((m:complex^2^2)$2$2) (--((m:complex^2^2)$1$2))
    (--((m:complex^2^2)$2$1)) ((m:complex^2^2)$1$1))`]
    ARCH_INF_GL_INCL_AT_GROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; COMPLEX_NEG_NEG; GSYM RING_MAT2_EXPAND] THEN
  DISCH_TAC THEN
  USE_THEN "g" (MP_TAC o SPECL
   [`(ring_mat2 ((m:complex^2^2)$2$2) (--((m:complex^2^2)$1$2))
     (--((m:complex^2^2)$2$1)) ((m:complex^2^2)$1$1))`; `group_inv
     (general_linear_group(infinite_adele_ring (k:A ring)):
     (((A->complex)->complex)^2^2)group)
     (y:((A->complex)->complex)^2^2)`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  REWRITE_TAC[GSYM STA_GL_MUL] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_MUL; GROUP_INV_INV]);;

(* ------------------------------------------------------------------------- *)
(* The characters of cbd_ktypes: chi(c) * chi(adj c) = 1 on the row          *)
(* isometries; hence a factor of such a type is invariant under conjugation  *)
(* by the row isometries at every infinite place.                            *)
(* ------------------------------------------------------------------------- *)

let STA_WEIGHT_TYPE_ADJ = prove
 (`!(k:A ring) chi (w:A->real) (c:complex^2^2).
        chi IN cbd_ktypes k /\ w IN infinite_places k /\ c IN
          arch_row_isometry0 k w
        ==> chi w c * chi w (ring_mat2 (c$2$2) (--(c$1$2)) (--(c$2$1)) (c$1$1))
          = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_ktypes; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `wt:int` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[cbd_weight_type] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
  ASM_REWRITE_TAC[ARCH_ROW_ISOMETRY0_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex` (X_CHOOSE_THEN `b:complex`
   (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 MP_TAC MP_TAC)))) THEN
  REWRITE_TAC[REAL_EXISTS; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `x:real` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `y:real` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_POW2_ABS] THEN DISCH_TAC THEN
  REWRITE_TAC[arch_weight_char_real; RING_MAT2_COMPONENT; LET_DEF;
              LET_END_DEF; CNJ_CX; GSYM CX_NEG; RE_CX; REAL_NEG_NEG] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THENL
   [REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM; complex_pow;
                COMPLEX_MUL_LID];
    REWRITE_TAC[INT_ARITH `~(&0:int <= -- &1)`; INT_NEG_NEG;
                NUM_OF_INT_OF_NUM; COMPLEX_POW_1; GSYM COMPLEX_INV_MUL] THEN
    SUBGOAL_THEN `complex(x,--y) * complex(x,y) = Cx(&1)`
     (fun th -> REWRITE_TAC[th; COMPLEX_INV_1]) THEN
    REWRITE_TAC[COMPLEX_EQ; complex_mul; RE; IM; RE_CX; IM_CX] THEN
    UNDISCH_TAC `x pow 2 + y pow 2 = &1` THEN CONV_TAC REAL_RING]);;

let STA_TYPE_CONJ_INVARIANT = prove
 (`!(k:A ring) chi (fa:((A->complex)->complex)^2^2->complex) w c x.
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa /\
        chi IN cbd_ktypes k /\ w IN infinite_places k /\
        c IN arch_row_isometry0 k w /\ x IN
          group_carrier(general_linear_group(infinite_adele_ring k))
        ==>
          fa(ring_matrix_mul (infinite_adele_ring k)
          (ring_matrix_mul (infinite_adele_ring k) (arch_inf_gl_incl_at k w c)
          x)
          (group_inv
          (general_linear_group(infinite_adele_ring (k:A ring)):
          (((A->complex)->complex)^2^2)group) (arch_inf_gl_incl_at k w c))) =
            fa x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `c:complex^2^2`]
    ARCH_INF_GL_INCL_AT_GROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `c:complex^2^2`]
    ARCH_ROW_ISOMETRY0_ADJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `c:complex^2^2`]
    ARCH_INF_GL_INCL_AT_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix_mul (infinite_adele_ring k)
    (arch_inf_gl_incl_at k w (c:complex^2^2)) (x:((A->complex)->complex)^2^2)
    IN group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
     `fa:((A->complex)->complex)^2^2->complex`;
    `w:A->real`] STA_TYPE_RIGHT_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(ring_mat2 ((c:complex^2^2)$2$2) (--((c:complex^2^2)$1$2))
     (--((c:complex^2^2)$2$1)) ((c:complex^2^2)$1$1))`; `ring_matrix_mul
     (infinite_adele_ring k) (arch_inf_gl_incl_at k w (c:complex^2^2))
     (x:((A->complex)->complex)^2^2)`]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; COMPLEX_NEG_NEG; GSYM RING_MAT2_EXPAND] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
     `fa:((A->complex)->complex)^2^2->complex`;
    `w:A->real`] STA_TYPE_LEFT_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`c:complex^2^2`; `x:((A->complex)->complex)^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:(A->real)->complex^2^2->complex`; `w:A->real`;
    `c:complex^2^2`] STA_WEIGHT_TYPE_ADJ) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The characters of cbd_ktypes are multiplicative on the row isometries     *)
(* and 1 at the identity.                                                    *)
(* ------------------------------------------------------------------------- *)

let STA_WEIGHT_TYPE_MUL = prove
 (`!(k:A ring) chi (w:A->real) (c:complex^2^2) c'.
        chi IN cbd_ktypes k /\ w IN infinite_places k /\
        c IN arch_row_isometry0 k w /\ c' IN arch_row_isometry0 k w
        ==> chi w (ring_matrix_mul complex_ring c c') = chi w c * chi w c'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_ktypes; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `wt:int` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[cbd_weight_type] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
  ASM_REWRITE_TAC[ARCH_ROW_ISOMETRY0_MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:complex` (X_CHOOSE_THEN `b:complex`
     (CONJUNCTS_THEN2 SUBST1_TAC (MP_TAC o CONJUNCT2))))
   (X_CHOOSE_THEN `a':complex` (X_CHOOSE_THEN `b':complex`
     (CONJUNCTS_THEN2 SUBST1_TAC (MP_TAC o CONJUNCT2))))) THEN
  REWRITE_TAC[REAL_EXISTS; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `x':real` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `y':real` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `x:real` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `y:real` THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[arch_weight_char_real; RING_MAT2_COMPONENT; LET_DEF;
              LET_END_DEF; CNJ_CX; GSYM CX_NEG; GSYM CX_MUL; GSYM CX_ADD;
              RE_CX] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THENL
   [REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM; complex_pow;
                COMPLEX_MUL_LID];
    REWRITE_TAC[INT_ARITH `~(&0:int <= -- &1)`; INT_NEG_NEG;
                NUM_OF_INT_OF_NUM; COMPLEX_POW_1; GSYM COMPLEX_INV_MUL] THEN
    AP_TERM_TAC THEN REWRITE_TAC[COMPLEX_EQ; complex_mul; RE; IM] THEN
    CONV_TAC REAL_RING]);;

let STA_WEIGHT_TYPE_ONE = prove
 (`!(k:A ring) chi (w:A->real).
        chi IN cbd_ktypes k
        ==> chi w (ring_matrix_1 complex_ring) = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_ktypes; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `wt:int`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[cbd_weight_type] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2; COMPLEX_RING_CLAUSES; arch_weight_char_real;
              RING_MAT2_COMPONENT; LET_DEF; LET_END_DEF; RE_CX;
              GSYM CX_DEF] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[INT_LE_REFL; INT_ARITH `~(&0:int <= -- &1)`; INT_NEG_NEG;
              NUM_OF_INT_OF_NUM; complex_pow; COMPLEX_POW_1; COMPLEX_INV_1]);;

(* ------------------------------------------------------------------------- *)
(* The one-dimensional representation of the row isometries at a place by a  *)
(* character of cbd_ktypes is an irreducible group module (the hypothesis    *)
(* of the commutation theorems of FLT/convcomm.ml for the type).             *)
(* ------------------------------------------------------------------------- *)

let STA_EXTENSIONAL = prove
 (`!s (f:A->B). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
  REWRITE_TAC[REWRITE_RULE[IN] IN_EXTENSIONAL] THEN REWRITE_TAC[IN]);;

let STA_TYPE_IRREDUCIBLE = prove
 (`!(k:A ring) chi (w:A->real).
        chi IN cbd_ktypes k /\ w IN infinite_places k
        ==> irreducible_group_module complex_ring
              (subgroup_generated (general_linear_group complex_ring)
                                  (arch_row_isometry0 k w))
              (product_module (1..1) (\i. ring_module complex_ring))
              (\g v. RESTRICTION (1..1)
                       (\i. vsum (1..1) (\j. chi w g * v j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] ARCH_ROW_ISOMETRY0_GROUP_FACTS) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[irreducible_group_module; group_module] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE];
    REWRITE_TAC[group_action] THEN
    ASM_REWRITE_TAC[product_module; ring_module; FST; SND; PRODUCT_GROUP;
                    RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                    SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP; NUMSEG_SING;
                    VSUM_SING] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ASM_SIMP_TAC[STA_WEIGHT_TYPE_ONE; COMPLEX_MUL_LID] THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV;
                  STA_EXTENSIONAL; IN_SING] THEN
      X_GEN_TAC `x:num->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_SING] THEN
      X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[STA_WEIGHT_TYPE_MUL] THEN
      REWRITE_TAC[RESTRICTION; IN_SING; COMPLEX_MUL_ASSOC]];
    X_GEN_TAC `g:complex^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`1`; `\(l:num) (m:num).
              (chi:(A->real)->complex^2^2->complex) w g`]
     PRODUCT_MODULE_MATRIX_HOMOMORPHISM) THEN
    REWRITE_TAC[];
    REWRITE_TAC[trivial_group; product_module; ring_module; FST; PRODUCT_GROUP;
                RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; NUMSEG_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `RESTRICTION {1} (\i:num. Cx(&1))` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV; IN_SING;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    DISCH_THEN(MP_TAC o C AP_THM `1`) THEN
    REWRITE_TAC[RESTRICTION; IN_SING; CX_INJ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[group_submodule; product_module; ring_module; FST; SND] THEN
    REWRITE_TAC[submodule; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; NUMSEG_SING; IN_UNIV] THEN
    X_GEN_TAC `s:(num->complex)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sc")) (K ALL_TAC)) THEN
    ASM_CASES_TAC `s = {RESTRICTION {1} (\i:num. Cx(&0))}` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?x0:num->complex. x0 IN s /\ ~(x0 = RESTRICTION {1} (\i. Cx(&0)))`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(x0:num->complex) IN cartesian_product {1} (\i. (:complex))`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV;
                STA_EXTENSIONAL; IN_SING] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~((x0:num->complex) 1 = Cx(&0))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(x0 = RESTRICTION {1} (\i:num. Cx(&0)))` THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_SING] THEN
      X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_CARTESIAN_PRODUCT; IN_UNIV;
                STA_EXTENSIONAL; IN_SING] THEN
    X_GEN_TAC `u:num->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `u = RESTRICTION {1} (\i:num. (u 1 / x0 1) * (x0:num->complex) i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_SING] THEN
      X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[COMPLEX_DIV_RMUL];
      USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The finite part of GL2 of the adeles is a continuous map to GL2 of the    *)
(* finite adeles (as CONTINUOUS_MAP_GL2_ADELE_LOCAL of                       *)
(* FLT/adele_gltopology.ml); a level is the trace on the finite adelic       *)
(* group of an open subgroup of GL2 of the adeles.                           *)
(* ------------------------------------------------------------------------- *)

let STA_FINITE_PART_CONTINUOUS = prove
 (`!(k:A ring).
        number_field k
        ==> continuous_map
             ((general_linear_topology (adele_ring k) (adele_topology k)),
              general_linear_topology
                (finite_adele_ring (ring_of_integers k))
                (finite_adele_topology (ring_of_integers k)))
             (ring_matrix_map SND :
               (((A->complex)->complex)#
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 ->
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `topspace(finite_adele_topology (ring_of_integers (k:A ring))) =
    ring_carrier(finite_adele_ring (ring_of_integers k)) /\
    topspace(adele_topology k) = ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELICGL2_SND_GL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
    SUBGOAL_THEN
      `(\x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. SND(x$i$j)) = SND
      o
      (\x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. x$i$j)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY] THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
       SND((ring_matrix_inv (adele_ring (k:A ring)) x)$i$j)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      X_GEN_TAC
        `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
        DISCH_TAC THEN
      MP_TAC(CONJUNCT2(ISPEC `k:A ring`
        GROUP_HOMOMORPHISM_GL_ADELE_PARTS)) THEN
      DISCH_THEN(MP_TAC o SPEC
        `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` o MATCH_MP
        GROUP_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
      SUBGOAL_THEN
       `(\x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
         SND((ring_matrix_inv (adele_ring (k:A ring)) x)$i$j)) =
        SND o
          (\x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
          (ring_matrix_inv (adele_ring k) x)$i$j)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY] THEN
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND]]]);;

let STA_LEVEL_OPEN_SUBGROUP = prove
 (`!(k:A ring) s
   (lev:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool).
        number_field k /\ cbd_level k s lev
        ==> ?O'. O' subgroup_of
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) /\
          open_in (general_linear_topology (adele_ring k) (adele_topology k))
          O' /\
                 lev = O' INTER finite_adelic_gl_subgroup k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`; `s:(A->bool)->bool`;
    `lev:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `uf =
    {b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
    finite_gl_embedding (k:A ring) b IN lev}` THEN
  STRIP_TAC THEN
  EXISTS_TAC
    `{g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 | g IN
    group_carrier(general_linear_group(adele_ring k)) /\ ring_matrix_map SND g
    IN (uf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN EXISTS_TAC
     `(general_linear_group(finite_adele_ring(ring_of_integers (k:A ring))):
     (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group)` THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_GL_ADELE_PARTS; ETA_AX];
    MP_TAC(ISPECL
     [`ring_matrix_map SND :
       (((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 ->
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
       `(general_linear_topology (adele_ring k)
       (adele_topology k)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)topology`;
      `general_linear_topology
         (finite_adele_ring (ring_of_integers (k:A ring)))
         (finite_adele_topology
           (ring_of_integers k)):(((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)^2^2)topology`;
      `uf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->bool`]
        OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[STA_FINITE_PART_CONTINUOUS;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC
      `u:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `s:(A->bool)->bool`;
         `lev:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
         `u:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
       STF_LEVEL_ELEMENT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
        [`k:A ring`; `s:(A->bool)->bool`;
        `lev:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]
        STF_LEVEL_FACTS) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(fun th ->
        ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
        ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "uf" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM IMAGE_FINITE_GL_EMBEDDING; IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT2)
       (X_CHOOSE_THEN `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
      REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN EXPAND_TAC "uf" THEN
      REWRITE_TAC[IN_ELIM_THM]]]);;

(* ------------------------------------------------------------------------- *)
(* The inclusion at an infinite place is the archimedean embedding of its    *)
(* infinite part; the level unit of a factor of the type of a character of   *)
(* cbd_ktypes is level spherical of that type (FLT/spectralsmooth.ml).       *)
(* ------------------------------------------------------------------------- *)

let STA_ARCH_INCL_EMBED = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2).
        arch_gl_incl_at k w c = arch_gl_embedding k
          (arch_inf_gl_incl_at k w c)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; STA_ARCH_EMBED_EQ; arch_inf_gl_incl_at; arch_gl_incl_at;
           LAMBDA_BETA; RING_MATRIX_1_COMPONENT; PAIR_EQ]);;

let STA_LEVEL_UNIT_SPHERICAL = prove
 (`!(k:A ring) s lev chi (fa:((A->complex)->complex)^2^2->complex).
        number_field k /\ cbd_level k s lev /\ chi IN cbd_ktypes k /\
        is_arch_test_factor k fa /\
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa
        ==> is_level_spherical_of_type k
              ((\w:A->real. 1),
               (\(w:A->real) (i:num).
                   1,(\(m:complex^2^2) (r:num) (s:num). chi w m)))
              lev (cbd_level_unit k lev fa)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[arch_type_of_char]) THEN
  REWRITE_TAC[is_level_spherical_of_type] THEN
  EXISTS_TAC `fa:((A->complex)->complex)^2^2->complex` THEN
    ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC STA_TYPE_CONJ_INVARIANT THEN
    EXISTS_TAC `chi:(A->real)->complex^2^2->complex` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[cbd_level_unit] THEN SIMP_TAC[];
    X_GEN_TAC
      `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC
      THEN ASM_REWRITE_TAC[cbd_level_unit] THEN
    REWRITE_TAC[GSYM ring_matrix_map] THEN
    SUBGOAL_THEN
     `ring_matrix_map SND
       (g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
      IMAGE
        (\u:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. ring_matrix_map
        SND u) lev <=>
      finite_gl_embedding k (ring_matrix_map SND g) IN lev`
    SUBST1_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN
         `u:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        MP_TAC(ISPECL
         [`k:A ring`; `s:(A->bool)->bool`;
           `lev:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
           `u:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
         STF_LEVEL_ELEMENT) THEN
        ASM_SIMP_TAC[];
        DISCH_TAC THEN
        EXISTS_TAC
         `finite_gl_embedding (k:A ring)
           (ring_matrix_map SND
           (g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))` THEN
        ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS]];
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* The parts of a product with an archimedean embedding, and the             *)
(* translation laws under the inclusions at the infinite places of a         *)
(* function h = fa (x) ffn on GL2 of the adeles whose archimedean factor is  *)
(* of the type of a character.                                               *)
(* ------------------------------------------------------------------------- *)

let STA_FST_PART_GL = prove
 (`!(k:A ring)
   (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2). x IN
   group_carrier(general_linear_group(adele_ring k)) ==> ring_matrix_map FST x
   IN group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONJUNCT1(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL_ADELE_PARTS)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let STA_MUL_ARCH_PARTS = prove
 (`!(k:A ring)
   (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
   (y:((A->complex)->complex)^2^2).
        x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ring_matrix_mul (adele_ring k) x (arch_gl_embedding k y) IN
          group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_map FST
              (ring_matrix_mul (adele_ring k) x (arch_gl_embedding k y)) =
            ring_matrix_mul (infinite_adele_ring k) (ring_matrix_map FST x)
              y /\
            ring_matrix_map SND
              (ring_matrix_mul (adele_ring k) x (arch_gl_embedding k y)) =
            ring_matrix_map SND x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:((A->complex)->complex)^2^2`]
    STA_ARCH_EMBED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_map FST
    (arch_gl_embedding (k:A ring) (y:((A->complex)->complex)^2^2)) = y`
  ASSUME_TAC THENL
   [SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA; STA_ARCH_EMBED_EQ; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) /\
    ring_matrix (adele_ring k)
      (arch_gl_embedding k
      (y:((A->complex)->complex)^2^2):(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
       group_carrier(general_linear_group(adele_ring k))`; `arch_gl_embedding
       (k:A ring)
       (y:((A->complex)->complex)^2^2):(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 IN
       group_carrier(general_linear_group(adele_ring k))`] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
    [`k:A ring`;
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    ADELICGL2_SND_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM STA_GL_MUL; GSYM STA_GL_ID] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID]);;

let STA_ARCH_MUL_PARTS = prove
 (`!(k:A ring)
   (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
   (y:((A->complex)->complex)^2^2).
        x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ring_matrix_mul (adele_ring k) (arch_gl_embedding k y) x IN
          group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_map FST
              (ring_matrix_mul (adele_ring k) (arch_gl_embedding k y) x) =
            ring_matrix_mul (infinite_adele_ring k) y
              (ring_matrix_map FST x) /\
            ring_matrix_map SND
              (ring_matrix_mul (adele_ring k) (arch_gl_embedding k y) x) =
            ring_matrix_map SND x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:((A->complex)->complex)^2^2`]
    STA_ARCH_EMBED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_map FST
    (arch_gl_embedding (k:A ring) (y:((A->complex)->complex)^2^2)) = y`
  ASSUME_TAC THENL
   [SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA; STA_ARCH_EMBED_EQ; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) /\
    ring_matrix (adele_ring k)
      (arch_gl_embedding k
      (y:((A->complex)->complex)^2^2):(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
       group_carrier(general_linear_group(adele_ring k))`; `arch_gl_embedding
       (k:A ring)
       (y:((A->complex)->complex)^2^2):(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 IN
       group_carrier(general_linear_group(adele_ring k))`] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
    [`k:A ring`;
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    ADELICGL2_SND_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM STA_GL_MUL; GSYM STA_GL_ID] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID]);;

let STA_ARCH_INCL_INV = prove
 (`!(k:A ring) (w:A->real) (m:complex^2^2).
        w IN infinite_places k /\ m IN arch_row_isometry0 k w
        ==> arch_gl_incl_at k w m IN
          group_carrier(general_linear_group(adele_ring k)) /\
            group_inv
              (general_linear_group(adele_ring (k:A ring)):
              ((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
              (arch_gl_incl_at k w m) =
            arch_gl_incl_at k w
              (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:complex^2^2`]
    ARCH_INF_GL_INCL_AT_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[STA_ARCH_INCL_EMBED] THEN
  ASM_SIMP_TAC[STA_ARCH_EMBED] THEN
  MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV
   (ISPEC `k:A ring` STA_ARCH_EMBED_HOM)) THEN
  DISCH_THEN(MP_TAC o SPEC `arch_inf_gl_incl_at (k:A ring) (w:A->real)
    (m:complex^2^2)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_GROUP_INV]);;

let STA_TYPED_ADELIC_RIGHT = prove
 (`!(k:A ring) chi (fa:((A->complex)->complex)^2^2->complex)
   (ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
   (h:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> h x = fa(ring_matrix_map FST x) * ffn(ring_matrix_map SND x))
        ==> !w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\ x
          IN group_carrier(general_linear_group(adele_ring k))
                    ==> ring_matrix_mul (adele_ring k) x
                      (arch_gl_incl_at k w m) IN
                      group_carrier(general_linear_group(adele_ring k)) /\
                        h(ring_matrix_mul (adele_ring k) x
                          (arch_gl_incl_at k w m)) =
                        chi w
                          (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)) *
                          h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:complex^2^2`]
    ARCH_INF_GL_INCL_AT_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`;
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `arch_inf_gl_incl_at (k:A ring) (w:A->real) (m:complex^2^2)`]
    STA_MUL_ARCH_PARTS) THEN
  ASM_REWRITE_TAC[GSYM STA_ARCH_INCL_EMBED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`;
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    STA_FST_PART_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
     `fa:((A->complex)->complex)^2^2->complex`;
    `w:A->real`] STA_TYPE_RIGHT_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m:complex^2^2`; `ring_matrix_map FST
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2):((A->complex)->complex)^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

let STA_TYPED_ADELIC_LEFT = prove
 (`!(k:A ring) chi (fa:((A->complex)->complex)^2^2->complex)
   (ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
   (h:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> h x = fa(ring_matrix_map FST x) * ffn(ring_matrix_map SND x))
        ==> !w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\ x
          IN group_carrier(general_linear_group(adele_ring k))
                    ==> ring_matrix_mul (adele_ring k) (arch_gl_incl_at k w m)
                      x IN group_carrier(general_linear_group(adele_ring k)) /\
                        h(ring_matrix_mul (adele_ring k)
                          (arch_gl_incl_at k w m) x) =
                        chi w
                          (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)) *
                          h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:complex^2^2`]
    ARCH_INF_GL_INCL_AT_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`;
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `arch_inf_gl_incl_at (k:A ring) (w:A->real) (m:complex^2^2)`]
    STA_ARCH_MUL_PARTS) THEN
  ASM_REWRITE_TAC[GSYM STA_ARCH_INCL_EMBED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`;
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    STA_FST_PART_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
     `fa:((A->complex)->complex)^2^2->complex`;
    `w:A->real`] STA_TYPE_LEFT_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m:complex^2^2`; `ring_matrix_map FST
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2):((A->complex)->complex)^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A function h = fa (x) ffn on GL2 of the adeles (0 off the group) with fa  *)
(* of the type of a character is arch_bi_finite_test_fn of that type: it is  *)
(* itself a generator of the type submodules (FLT/archtypes.ml).             *)
(* ------------------------------------------------------------------------- *)

let STA_TYPED_BI_FINITE = prove
 (`!(k:A ring) chi (fa:((A->complex)->complex)^2^2->complex)
   (ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
   (h:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa /\
        (!x. ~(x IN group_carrier(general_linear_group(adele_ring k))) ==> h x
          = Cx(&0)) /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> h x = fa(ring_matrix_map FST x) * ffn(ring_matrix_map SND x))
        ==> arch_bi_finite_test_fn k
              ((\w:A->real. 1),
               (\(w:A->real) (i:num).
                   1,(\(m:complex^2^2) (r:num) (s:num). chi w m)))
              h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hz") (LABEL_TAC "hf"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
     `fa:((A->complex)->complex)^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_TYPED_ADELIC_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rt") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
     `fa:((A->complex)->complex)^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_TYPED_ADELIC_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lt") THEN
  REWRITE_TAC[arch_bi_finite_test_fn; arch_dual_cut_submodule;
              arch_cut_submodule; IN_ELIM_THM] THEN
  SUBGOAL_THEN `{i:num | i < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IMAGE_CLAUSES; UNIONS_1] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
    REWRITE_TAC[type_submodule_at] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `\j:num.
       (\x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. if x IN
       group_carrier(general_linear_group(adele_ring k)) then
       (h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
       (group_inv
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) x)
                       else Cx(&0))` THEN
    EXISTS_TAC `\j:num. Cx(&1)` THEN
    REWRITE_TAC[NUMSEG_SING; IN_SING; VSUM_SING; COMPLEX_MUL_LID; ETA_AX] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
      [`j:num`; `m:complex^2^2`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] THEN
    STRIP_TAC THEN
    USE_THEN "rt"
      (MP_TAC o SPECL
      [`w:A->real`; `m:complex^2^2`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:complex^2^2`]
      STA_ARCH_INCL_INV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:complex^2^2`]
      ARCH_ROW_ISOMETRY0_ADJUGATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM STA_GL_MUL] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL] THEN REWRITE_TAC[STA_GL_MUL] THEN
    USE_THEN "lt" (MP_TAC o SPECL
     [`w:A->real`;
       `(ring_mat2 ((m:complex^2^2)$2$2) (--((m:complex^2^2)$1$2))
       (--((m:complex^2^2)$2$1)) ((m:complex^2^2)$1$1))`; `group_inv
       (general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
       (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; COMPLEX_NEG_NEG;
                GSYM RING_MAT2_EXPAND] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    USE_THEN "hz" ACCEPT_TAC;
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
    REWRITE_TAC[arch_rep_dual; type_submodule_at] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `\j:num.
      (h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)` THEN
    EXISTS_TAC `\j:num. Cx(&1)` THEN
    REWRITE_TAC[NUMSEG_SING; IN_SING; VSUM_SING; COMPLEX_MUL_LID; ETA_AX] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "hz" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
      [`j:num`; `m:complex^2^2`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] THEN
    STRIP_TAC THEN
    USE_THEN "rt"
      (MP_TAC o SPECL
      [`w:A->real`; `m:complex^2^2`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* conv_op of a continuous function with compact support keeps continuity    *)
(* (as the local lemma l218_cont of FLT/spectralcuspadj.ml); the level       *)
(* unit of a typed factor commutes with a typed tensor of the SAME type:     *)
(* CONV_OP_CONV_OP_COMM_OF_LEVEL_SPHERICAL_COMPACT of FLT/convcomm.ml.       *)
(* ------------------------------------------------------------------------- *)

let STA_CONV_OP_CONTINUOUS = prove
 (`!(k:A ring)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
          (?cpt. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
          !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v
        ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) (conv_op k f v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN
     `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`
     STRIP_ASSUME_TAC)
     ASSUME_TAC))) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `right_convolution
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     ((@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space)
      (v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
        (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)` THEN
  CONJ_TAC THENL
   [SIMP_TAC[conv_op; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_RIGHT_CONV_OF_CONTINUOUS_OF_HAS_COMPACT_SUPPORT THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC
    `cpt:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool` THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
    ASM_SIMP_TAC[HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY]]);;

let STA_LEVEL_UNIT_COMM_TYPED = prove
 (`!(k:A ring) s lev chi (fa1:((A->complex)->complex)^2^2->complex)
   (fa2:((A->complex)->complex)^2^2->complex)
    (ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
      (h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g.
        number_field k /\ cbd_level k s lev /\ chi IN cbd_ktypes k /\
        is_arch_test_factor k fa1 /\
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa1 /\
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa2 /\
        is_factorizable_test_fn k h /\
        (!x. ~(x IN group_carrier(general_linear_group(adele_ring k))) ==> h x
          = Cx(&0)) /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> h x = fa2(ring_matrix_map FST x) *
                       ffn(ring_matrix_map SND x)) /\
        is_bi_invariant_under k lev h /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\ g IN
          group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k h (conv_op k (cbd_level_unit k lev fa1) v) g =
            conv_op k (cbd_level_unit k lev fa1) (conv_op k h v) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`; `s:(A->bool)->bool`;
    `lev:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN infinite_places (k:A ring)
        ==> irreducible_group_module complex_ring
              (subgroup_generated (general_linear_group complex_ring)
                                  (arch_row_isometry0 k w))
              (product_module (1..1) (\i. ring_module complex_ring))
              (\g v. RESTRICTION (1..1)
                       (\i. vsum (1..1) (\j. chi w g * v j)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC STA_TYPE_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
    `chi:(A->real)->complex^2^2->complex`;
      `fa1:((A->complex)->complex)^2^2->complex`]
   STA_LEVEL_UNIT_SPHERICAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
     `fa2:((A->complex)->complex)^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_TYPED_BI_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x v'. x IN group_carrier(general_linear_group(adele_ring k)) /\ v' IN lev
           ==>
             (h:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
             (group_mul
             (general_linear_group(adele_ring (k:A ring)):
             ((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) v'
             x) = h x /\
               h(group_mul
                 (general_linear_group(adele_ring (k:A ring)):
                 ((((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
                 x v') = h x`
  ASSUME_TAC THENL
   [UNDISCH_TAC `is_bi_invariant_under (k:A ring) lev
     (h:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)` THEN
    REWRITE_TAC[is_bi_invariant_under] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `s:(A->bool)->bool`;
    `lev:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]
    STA_LEVEL_OPEN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `O':(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (fun th ->
        MP_TAC(ISPECL
         [`k:A ring`;
          `\w:A->real. 1,(\(m:complex^2^2) (r:num) (s:num).
                            (chi:(A->real)->complex^2^2->complex) w m)`;
          `O':(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
            `lev:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
          `cbd_level_unit (k:A ring) lev
            (fa1:((A->complex)->complex)^2^2->complex)`;
          `h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
            `v:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
            `g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
         CONV_OP_CONV_OP_COMM_OF_LEVEL_SPHERICAL_COMPACT) THEN
        REWRITE_TAC[FST; SND] THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ACCEPT_TAC th;
          DISCH_THEN ACCEPT_TAC])))));;

(* ------------------------------------------------------------------------- *)
(* The matrix -1 among the row isometries; the values of the characters of   *)
(* cbd_ktypes at it at a real place; two different characters of cbd_ktypes  *)
(* have the product of values -1 at some real place.                         *)
(* ------------------------------------------------------------------------- *)

let STA_MINUS_ONE = prove
 (`!(k:A ring) (w:A->real).
        ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1)) IN
          arch_row_isometry0 k w /\
        (ring_mat2 ((ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1))
               :complex^2^2)$2$2)
                 (--((ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1))
               :complex^2^2)$1$2))
                 (--((ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1))
               :complex^2^2)$2$1))
                 ((ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1))
               :complex^2^2)$1$1)) =
        ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; COMPLEX_NEG_0; ARCH_ROW_ISOMETRY0_MEM] THEN
  MAP_EVERY EXISTS_TAC [`Cx(-- &1)`; `Cx(&0)`] THEN
  REWRITE_TAC[CNJ_CX; COMPLEX_NEG_0; COMPLEX_NORM_CX; REAL_CX] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let STA_WEIGHT_TYPE_MINUS_ONE = prove
 (`!(k:A ring) (w:A->real).
        w IN real_infinite_places k
        ==> cbd_weight_type k (&0) w
              (ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1))) =
            Cx(&1) /\
            cbd_weight_type k (-- &1) w
              (ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1))) =
            --Cx(&1)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[cbd_weight_type; arch_weight_char_real; RING_MAT2_COMPONENT;
                  LET_DEF; LET_END_DEF; RE_CX; GSYM CX_DEF; INT_LE_REFL;
                  INT_ARITH `~(&0:int <= -- &1)`; INT_NEG_NEG;
                  NUM_OF_INT_OF_NUM; complex_pow; COMPLEX_POW_1;
                  GSYM CX_INV; GSYM CX_NEG; CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let STA_REAL_PLACE_EXISTS = prove
 (`!(k:A ring).
        ~(cbd_weight_type k (&0) = cbd_weight_type k (-- &1))
        ==> ?w0. w0 IN real_infinite_places k`,
  GEN_TAC THEN GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; cbd_weight_type] THEN ASM_REWRITE_TAC[]);;

let STA_KTYPES_DISTINCT = prove
 (`!(k:A ring) chi1 chi2.
        chi1 IN cbd_ktypes k /\ chi2 IN cbd_ktypes k /\ ~(chi1 = chi2)
        ==> ?w0. w0 IN real_infinite_places k /\
                 chi1 w0 (ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0))
                                    (Cx(-- &1))) *
                 chi2 w0 (ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0))
                                    (Cx(-- &1))) =
                 --Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_ktypes; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[];
    MP_TAC(SPEC `k:A ring` STA_REAL_PLACE_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w0:A->real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[STA_WEIGHT_TYPE_MINUS_ONE] THEN CONV_TAC COMPLEX_RING;
    FIRST_X_ASSUM(ASSUME_TAC o GSYM) THEN
    MP_TAC(SPEC `k:A ring` STA_REAL_PLACE_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w0:A->real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[STA_WEIGHT_TYPE_MINUS_ONE] THEN CONV_TAC COMPLEX_RING;
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For typed tensors F1, F2 (types chiA, chiB) the composite R(F1) R(F2) v   *)
(* is multiplied by chiA(-1) * chiB(-1) at an infinite place when the        *)
(* variable is translated by -1 there (right invariance of haar); hence it   *)
(* vanishes for two different characters of cbd_ktypes.                      *)
(* ------------------------------------------------------------------------- *)

let STA_TYPED_COMP_SIGN = prove
 (`!(k:A ring) chiA (faA:((A->complex)->complex)^2^2->complex)
   (ffA:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
   (F1:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    chiB (faB:((A->complex)->complex)^2^2->complex)
      (ffB:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
      (F2:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) w0 g.
        number_field k /\ w0 IN infinite_places k /\
        is_arch_factor_bi_finite k (arch_type_of_char chiA) faA /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> F1 x = faA(ring_matrix_map FST x) *
                        ffA(ring_matrix_map SND x)) /\
        is_arch_factor_bi_finite k (arch_type_of_char chiB) faB /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> F2 x = faB(ring_matrix_map FST x) *
                        ffB(ring_matrix_map SND x)) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k F1 (conv_op k F2 v) g =
            (chiA w0 (ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1))) *
             chiB w0 (ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1)))) *
            conv_op k F1 (conv_op k F2 v) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `mi:complex^2^2 = ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1))` THEN
  MP_TAC(ISPECL [`k:A ring`; `w0:A->real`] STA_MINUS_ONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
    `c0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 = arch_gl_incl_at
    (k:A ring) w0 mi` THEN
  MP_TAC(ISPECL [`k:A ring`; `w0:A->real`; `mi:complex^2^2`]
    STA_ARCH_INCL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chiA:(A->real)->complex^2^2->complex`;
     `faA:((A->complex)->complex)^2^2->complex`;
    `ffA:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `F1:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_TYPED_ADELIC_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`w0:A->real`; `mi:complex^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "r1") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chiB:(A->real)->complex^2^2->complex`;
     `faB:((A->complex)->complex)^2^2->complex`;
    `ffB:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `F2:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STA_TYPED_ADELIC_LEFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`w0:A->real`; `mi:complex^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "l2") THEN
  SUBGOAL_THEN
   `haar_measure
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     (general_linear_topology (adele_ring k) (adele_topology k))
     ((@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space)`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_GL2_HAAR_RIGHT_INVARIANT o
    CONJ (ASSUME `number_field (k:A ring)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  MP_TAC(ISPEC `k:A ring` STA_HAAR_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. z IN
     group_carrier(general_linear_group(adele_ring k))
            ==> conv_op k
              (F2:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
              (v:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
              (ring_matrix_mul (adele_ring k) z c0) =
                chiB (w0:A->real) (mi:complex^2^2) * conv_op k F2 v z`
  (LABEL_TAC "w2") THENL
   [X_GEN_TAC
     `z:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
     DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
      (z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
      (c0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM STA_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[conv_op] THEN REWRITE_TAC[GSYM STA_GL_MUL] THEN
    MP_TAC(ISPECL
     [`(general_linear_group(adele_ring (k:A ring)):
       ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
       `(@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k))
       m):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
       `v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `F2:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
        `z:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
        `c0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
     RIGHT_CONVOLUTION_MUL_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[right_convolution;
                GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC
      THEN REWRITE_TAC[STA_GL_MUL] THEN
    USE_THEN "l2"
      (MP_TAC o SPEC
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ABBREV_TAC
    `W:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex = conv_op k
    (F2:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) v` THEN
  REWRITE_TAC[conv_op] THEN ASM_REWRITE_TAC[right_convolution] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `(@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
     `c0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `\x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
      (W:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (group_mul
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g x) *
      (F1:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) x`]
   RIGHT_INVARIANT_MEASURE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     (g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
     (group_mul
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) y c0) =
    group_mul
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
      (group_mul
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g y) c0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[STA_GL_MUL] THEN
  USE_THEN "w2"
    (MP_TAC o SPEC `ring_matrix_mul (adele_ring k)
    (g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
    (y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "r1"
    (MP_TAC o SPEC
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN CONV_TAC COMPLEX_RING);;

let STA_TYPED_COMP_ZERO = prove
 (`!(k:A ring) chiA (faA:((A->complex)->complex)^2^2->complex)
   (ffA:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
   (F1:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    chiB (faB:((A->complex)->complex)^2^2->complex)
      (ffB:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
      (F2:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g.
        number_field k /\
        chiA IN cbd_ktypes k /\ chiB IN cbd_ktypes k /\ ~(chiA = chiB) /\
        is_arch_factor_bi_finite k (arch_type_of_char chiA) faA /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> F1 x = faA(ring_matrix_map FST x) *
                        ffA(ring_matrix_map SND x)) /\
        is_arch_factor_bi_finite k (arch_type_of_char chiB) faB /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> F2 x = faB(ring_matrix_map FST x) *
                        ffB(ring_matrix_map SND x)) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k F1 (conv_op k F2 v) g = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chiA:(A->real)->complex^2^2->complex`;
    `chiB:(A->real)->complex^2^2->complex`] STA_KTYPES_DISTINCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:A->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(w0:A->real) IN infinite_places (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chiA:(A->real)->complex^2^2->complex`;
     `faA:((A->complex)->complex)^2^2->complex`;
    `ffA:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `F1:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
    `chiB:(A->real)->complex^2^2->complex`;
      `faB:((A->complex)->complex)^2^2->complex`;
    `ffB:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `F2:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `w0:A->real`;
    `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      STA_TYPED_COMP_SIGN) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The level unit as a tensor; the level unit of a typed factor commutes     *)
(* with a typed tensor, for any two characters of cbd_ktypes.                *)
(* ------------------------------------------------------------------------- *)

let STA_LEVEL_UNIT_TENSOR = prove
 (`!(k:A ring)
   (lev:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool)
   (fa:((A->complex)->complex)^2^2->complex) x.
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_level_unit k lev fa x =
            fa(ring_matrix_map FST x) *
            (if finite_gl_embedding k (ring_matrix_map SND x) IN lev
             then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cbd_level_unit] THEN
  REWRITE_TAC[GSYM ring_matrix_map] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]);;

let STA_LEVEL_UNIT_COMM_TYPES = prove
 (`!(k:A ring) s lev chi1 chi2 (fa1:((A->complex)->complex)^2^2->complex)
   (fa2:((A->complex)->complex)^2^2->complex)
    (ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
      (h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g.
        number_field k /\ cbd_level k s lev /\
        chi1 IN cbd_ktypes k /\ chi2 IN cbd_ktypes k /\
        is_arch_test_factor k fa1 /\
        is_arch_factor_bi_finite k (arch_type_of_char chi1) fa1 /\
        is_arch_factor_bi_finite k (arch_type_of_char chi2) fa2 /\
        is_factorizable_test_fn k h /\
        (!x. ~(x IN group_carrier(general_linear_group(adele_ring k))) ==> h x
          = Cx(&0)) /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> h x = fa2(ring_matrix_map FST x) *
                       ffn(ring_matrix_map SND x)) /\
        is_bi_invariant_under k lev h /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\ g IN
          group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k h (conv_op k (cbd_level_unit k lev fa1) v) g =
            conv_op k (cbd_level_unit k lev fa1) (conv_op k h v) g`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(chi1:(A->real)->complex^2^2->complex) = chi2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC STA_LEVEL_UNIT_COMM_TYPED THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->bool)->bool`; `chi2:(A->real)->complex^2^2->complex`;
      `fa2:((A->complex)->complex)^2^2->complex`;
        `ffn:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi2:(A->real)->complex^2^2->complex`;
     `fa2:((A->complex)->complex)^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
    `chi1:(A->real)->complex^2^2->complex`;
      `fa1:((A->complex)->complex)^2^2->complex`;
    `\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. if
      finite_gl_embedding (k:A ring) b IN
      (lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool)
             then Cx(&1) else Cx(&0)`;
    `cbd_level_unit (k:A ring) lev (fa1:((A->complex)->complex)^2^2->complex)`;
    `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      STA_TYPED_COMP_ZERO) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi1:(A->real)->complex^2^2->complex`;
     `fa1:((A->complex)->complex)^2^2->complex`;
    `\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. if
      finite_gl_embedding (k:A ring) b IN
      (lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool)
             then Cx(&1) else Cx(&0)`;
    `cbd_level_unit (k:A ring) lev (fa1:((A->complex)->complex)^2^2->complex)`;
    `chi2:(A->real)->complex^2^2->complex`;
      `fa2:((A->complex)->complex)^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
    `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      STA_TYPED_COMP_ZERO) THEN
  ASM_SIMP_TAC[STA_LEVEL_UNIT_TENSOR] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Small lemmas on conv_op: it depends on the two functions only through     *)
(* their values on the group; it is additive in the second function (for a   *)
(* first function whose cut-off is factorizable); a single typed factor is   *)
(* in the archimedean algebra; a factorizable function is continuous with    *)
(* compact support.                                                          *)
(* ------------------------------------------------------------------------- *)

let STA_CONV_OP_EQ_ON = prove
 (`!(k:A ring)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) f'
   (w:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\
          (!x. x IN group_carrier(general_linear_group(adele_ring k)) ==> f x =
          f' x)
        ==> conv_op k f w = conv_op k f' w`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; conv_op; right_convolution] THEN
  X_GEN_TAC
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN COND_CASES_TAC
    THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC
    MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_SIMP_TAC[STA_HAAR_CARRIER]);;

let STA_CONV_OP_FUN_EQ_ON = prove
 (`!(k:A ring)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (w:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) w' g.
        number_field k /\
          (!z. z IN group_carrier(general_linear_group(adele_ring k)) ==> w z =
          w' z) /\ g IN group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k f w g = conv_op k f w' g`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[conv_op; right_convolution] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  ASM_SIMP_TAC[STA_HAAR_CARRIER; GROUP_MUL]);;

let STA_CONV_OP_FUN_ZERO = prove
 (`!(k:A ring)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        conv_op k f (\z. Cx(&0)) = (\g. Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; conv_op; right_convolution; COMPLEX_MUL_LZERO] THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

let STA_CONV_OP_VSUM_FUN = prove
 (`!(k:A ring)
   (f0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) (n:num)
   (wj:num->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g.
        number_field k /\
        is_factorizable_test_fn k
          (\x. if x IN group_carrier(general_linear_group(adele_ring k)) then
          f0 x else Cx(&0)) /\
        (!j. j < n ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) (wj j)) /\ g IN
          group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k f0 (\z. vsum {j | j < n} (\j. wj j z)) g =
            vsum {j | j < n} (\j. conv_op k f0 (wj j) g)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[conv_op; right_convolution; STA_GL_MUL] THEN
  MP_TAC(ISPECL
   [`(@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
    `\(j:num)
      (y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
      (wj:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) j
      (ring_matrix_mul (adele_ring k) g y) *
                       (f0:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool))^2^2->complex) y`;
    `{j:num | j < n}`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC STA_CONV_INTEGRABLE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT]);;

let STA_TYPED_IN_ALGEBRA = prove
 (`!(k:A ring) chis chi (fa:((A->complex)->complex)^2^2->complex).
        chi IN chis /\ is_arch_test_factor k fa /\
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa
        ==> fa IN cbd_arch_algebra k chis`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  EXISTS_TAC `1` THEN EXISTS_TAC `\j:num.
    (fa:((A->complex)->complex)^2^2->complex)` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    EXISTS_TAC `chi:(A->real)->complex^2^2->complex` THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `{j:num | j < 1} = {0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
      REWRITE_TAC[VSUM_SING; ETA_AX]]]);;

let STA_FACTORIZABLE_CSUPP = prove
 (`!(k:A ring)
   (h:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\ is_factorizable_test_fn k h
        ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) h /\
          (?cpt. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
          !pt. ~(pt IN cpt) ==> h pt = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`;
    `h:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
    IS_FACTORIZABLE_TEST_FN_CONTINUOUS_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN
     `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`
     STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC
    `cpt:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC
    `pt:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  ASM_CASES_TAC
    `(pt:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` THENL
   [ASM_SIMP_TAC[];
    UNDISCH_TAC `is_factorizable_test_fn (k:A ring)
      (h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)` THEN
    REWRITE_TAC[is_factorizable_test_fn] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tensor fa (x) ff of an archimedean and a finite test factor (0 off    *)
(* the group) is factorizable; it is bi-invariant under a level when ff is   *)
(* invariant under the finite part of the level.                             *)
(* ------------------------------------------------------------------------- *)

let STA_TENSOR_FACTORIZABLE = prove
 (`!(k:A ring) (fa:((A->complex)->complex)^2^2->complex)
   (ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex).
        is_arch_test_factor k fa /\ is_fin_test_factor k ff
        ==> is_factorizable_test_fn k
              (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                   then fa(ring_matrix_map FST x) * ff(ring_matrix_map SND x)
                   else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[is_factorizable_test_fn] THEN
  MAP_EVERY EXISTS_TAC
    [`fa:((A->complex)->complex)^2^2->complex`;
    `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`] THEN
  ASM_REWRITE_TAC[GSYM ring_matrix_map] THEN SIMP_TAC[]);;

let STA_TENSOR_BI_INVARIANT = prove
 (`!(k:A ring) s lev (fa:((A->complex)->complex)^2^2->complex)
   (ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex).
        number_field k /\ cbd_level k s lev /\
        (!xf b. xf IN group_carrier
          (general_linear_group(finite_adele_ring(ring_of_integers
          (k:A ring))):
          (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
                finite_gl_embedding k xf IN lev /\ b IN group_carrier
                  (general_linear_group(finite_adele_ring(ring_of_integers
                  (k:A ring))):
                  (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group)
                ==>
                  ff(group_mul
                  (general_linear_group(finite_adele_ring(ring_of_integers
                  (k:A ring))):
                  (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group)
                  xf b) = ff b /\
                    ff(group_mul
                      (general_linear_group(finite_adele_ring(ring_of_integers
                      (k:A ring))):
                      (((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)^2^2)group) b xf) = ff b)
        ==> is_bi_invariant_under k lev
              (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                   then fa(ring_matrix_map FST x) * ff(ring_matrix_map SND x)
                   else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ffi"))) THEN
  REWRITE_TAC[is_bi_invariant_under] THEN
  MAP_EVERY X_GEN_TAC
    [`x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] THEN
    STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
   STF_LEVEL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`; `s:(A->bool)->bool`;
    `lev:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`; `ring_matrix_map SND
    (x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2):((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2`]
    FINITE_GL_EMBEDDING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) /\ ring_matrix
     (adele_ring k)
     (g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k))`;
     `(g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring k))`] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) g IN
     group_carrier(general_linear_group(adele_ring k)) /\ group_mul
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g x IN
     group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
    [`k:A ring`;
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    ADELICGL2_SND_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`;
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    STA_FST_PART_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[STA_GL_MUL] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX] THEN
  REWRITE_TAC[GSYM STA_GL_MUL; GSYM STA_GL_ID] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID] THEN
  USE_THEN "ffi" (MP_TAC o SPECL
   [`ring_matrix_map SND
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2):((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2`; `ring_matrix_map SND
     (g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2):((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The level unit of a typed factor commutes with a pure test function: the  *)
(* archimedean factor of the pure function is a sum of typed factors, its    *)
(* finite factor is invariant under the finite part of the level             *)
(* (STF_PURE_FIN_INVARIANT), so the function is a sum of typed tensors (on   *)
(* the group) and STA_LEVEL_UNIT_COMM_TYPES applies term by term.            *)
(* ------------------------------------------------------------------------- *)

let STA_LEVEL_UNIT_COMM_PURE_TYPED = prove
 (`!(k:A ring) s lev s1 chi1 (fa1:((A->complex)->complex)^2^2->complex)
   (f1:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g.
        number_field k /\ cbd_level k s lev /\ chi1 IN cbd_ktypes k /\
        is_arch_test_factor k fa1 /\
        is_arch_factor_bi_finite k (arch_type_of_char chi1) fa1 /\
        cbd_pure_test_fn k (cbd_ktypes k) lev s1 f1 /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\ g IN
          group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k (cbd_level_unit k lev fa1) (conv_op k f1 v) g =
            conv_op k f1 (conv_op k (cbd_level_unit k lev fa1) v) g`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `!x. x IN group_carrier(general_linear_group(adele_ring k)) ==>
    (f1:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) x =
    Cx(&0)` THENL
   [ASM_SIMP_TAC[STA_CONV_OP_ZERO; STA_CONV_OP_FUN_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_ktypes (k:A ring)`;
    `chi1:(A->real)->complex^2^2->complex`;
      `fa1:((A->complex)->complex)^2^2->complex`]
   STA_TYPED_IN_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `fa1:((A->complex)->complex)^2^2->complex`]
   STF_LEVEL_UNIT_PURE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `eu:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex =
     cbd_level_unit (k:A ring) lev
     (fa1:((A->complex)->complex)^2^2->complex)` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn])
   (X_CHOOSE_THEN
     `ffe:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`
     (ASSUME_TAC o MATCH_MP STF_UNIT_FACT_FACTORIZABLE))) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN ASSUME_TAC(el 3 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `continuous_map
    (general_linear_topology (adele_ring k) (adele_topology k), euclidean)
    (conv_op k
    (eu:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    (v:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STA_CONV_OP_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    ASSUME_TAC(el 4 l) THEN MP_TAC(el 5 l)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:((A->complex)->complex)^2^2->complex`
    (X_CHOOSE_THEN
    `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`
   (X_CHOOSE_THEN
     `fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN `faj:num->((A->complex)->complex)^2^2->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "tj") SUBST_ALL_TAC))) THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(MATCH_MP STA_UNIT_FACT th) in
    ASSUME_TAC(el 1 l) THEN LABEL_TAC "u5" (el 4 l)) THEN
  SUBGOAL_THEN
   `!xf b. xf IN group_carrier
     (general_linear_group(finite_adele_ring(ring_of_integers (k:A ring))):
     (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group) /\
           finite_gl_embedding (k:A ring) xf IN lev /\
           b IN group_carrier
             (general_linear_group(finite_adele_ring(ring_of_integers
             (k:A ring))):
             (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group)
           ==>
             (ff:((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)^2^2->complex)
             (group_mul
             (general_linear_group(finite_adele_ring(ring_of_integers
             (k:A ring))):
             (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group) xf
             b) = ff b /\
               ff(group_mul
                 (general_linear_group(finite_adele_ring(ring_of_integers
                 (k:A ring))):
                 (((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group)
                 b xf) = ff b`
  (LABEL_TAC "ffi") THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `g0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`
      STRIP_ASSUME_TAC) THEN
    MAP_EVERY X_GEN_TAC
      [`xf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
      `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`] THEN
      STRIP_TAC THEN
    MATCH_MP_TAC STF_PURE_FIN_INVARIANT THEN
    MAP_EVERY EXISTS_TAC
     [`lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
       `s1:(A->bool)->bool`;
       `f1:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `\x:((A->complex)->complex)^2^2. vsum {j | j < m}
        (\j. (faj:num->((A->complex)->complex)^2^2->complex) j x)`;
      `fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
        `ring_matrix_map FST
        (g0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2):((A->complex)->complex)^2^2`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC STA_FST_PART_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC
      `~((f1:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g0 =
      Cx(&0))` THEN
    REWRITE_TAC[] THEN
    USE_THEN "u5"
      (MP_TAC o SPEC
      `g0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `hl = \(l:num)
     (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2).
           if x IN group_carrier(general_linear_group(adele_ring k))
           then (faj:num->((A->complex)->complex)^2^2->complex) l
             (ring_matrix_map FST x) *
                (ff:((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)^2^2->complex) (ring_matrix_map SND x)
           else Cx(&0)` THEN
  SUBGOAL_THEN
   `!l. l < m
        ==> is_factorizable_test_fn k
          ((hl:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
          l) /\
            is_bi_invariant_under k lev (hl l) /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean) (hl l) /\
              (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k)) cpt
              /\ !pt. ~(pt IN cpt) ==> (hl l) pt = Cx(&0))`
  (LABEL_TAC "hp") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "tj" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `chl:(A->real)->complex^2^2->complex`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `is_factorizable_test_fn k
      ((hl:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) l)`
    ASSUME_TAC THENL
     [EXPAND_TAC "hl" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC STA_TENSOR_FACTORIZABLE THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    MP_TAC(ISPECL
      [`k:A ring`;
      `(hl:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) l`]
      STA_FACTORIZABLE_CSUPP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "hl" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC STA_TENSOR_BI_INVARIANT THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex.
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) w
        ==> conv_op k
          (f1:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) w =
            (\g. vsum {l | l < m}
                   (\l. conv_op k
                     ((hl:num->(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2->complex) l) w g))`
  (LABEL_TAC "c1") THENL
   [X_GEN_TAC
     `w:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex` THEN
     DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:num`;
       `hl:num->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
       `w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
     STF_CONV_OP_VSUM) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      USE_THEN "hp" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC STA_CONV_OP_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
      DISCH_TAC THEN
    USE_THEN "u5"
      (MP_TAC o SPEC
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "hl" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  USE_THEN "c1"
    (MP_TAC o SPEC
    `v:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "c1" (MP_TAC o SPEC
   `conv_op k
     (eu:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `eu:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`; `m:num`;
    `\l:num. conv_op k
      ((hl:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) l)
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)`;
    `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      STA_CONV_OP_VSUM_FUN) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC STA_CONV_OP_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hp" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `l:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  USE_THEN "tj" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `chl:(A->real)->complex^2^2->complex`
    STRIP_ASSUME_TAC) THEN
  USE_THEN "hp" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  EXPAND_TAC "eu" THEN MATCH_MP_TAC STA_LEVEL_UNIT_COMM_TYPES THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->bool)->bool`; `chi1:(A->real)->complex^2^2->complex`;
    `chl:(A->real)->complex^2^2->complex`;
    `(faj:num->((A->complex)->complex)^2^2->complex) l`;
      `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "hl" THEN REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The level unit of an element of the archimedean algebra commutes with a   *)
(* pure test function (sum over the typed factors of the element) and with   *)
(* a test function (sum over its pure summands).                             *)
(* ------------------------------------------------------------------------- *)

let STA_LEVEL_UNIT_COMM_PURE = prove
 (`!(k:A ring) s lev s1 (fa:((A->complex)->complex)^2^2->complex)
   (f1:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g.
        number_field k /\ cbd_level k s lev /\
        fa IN cbd_arch_algebra k (cbd_ktypes k) /\
        cbd_pure_test_fn k (cbd_ktypes k) lev s1 f1 /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\ g IN
          group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k (cbd_level_unit k lev fa) (conv_op k f1 v) g =
            conv_op k f1 (conv_op k (cbd_level_unit k lev fa) v) g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN `faj:num->((A->complex)->complex)^2^2->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "tj") SUBST1_TAC))) THEN
  ABBREV_TAC
   `euj = \j:num. cbd_level_unit (k:A ring) lev
                    ((faj:num->((A->complex)->complex)^2^2->complex) j)` THEN
  SUBGOAL_THEN
   `cbd_level_unit (k:A ring) lev
      (\x:((A->complex)->complex)^2^2. vsum {j | j < m}
        (\j. (faj:num->((A->complex)->complex)^2^2->complex) j x)) =
    (\g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. vsum {j | j < m}
      (\j.
      (euj:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) j g))`
  SUBST1_TAC THENL
   [EXPAND_TAC "euj" THEN REWRITE_TAC[FUN_EQ_THM; cbd_level_unit] THEN
    X_GEN_TAC
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
      COND_CASES_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean)
          ((euj:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
          j) /\
            (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k)) cpt
              /\ !pt. ~(pt IN cpt) ==>
              ((euj:num->(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
              j) pt = Cx(&0))`
  (LABEL_TAC "ej") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "tj" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `chj:(A->real)->complex^2^2->complex`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `cbd_ktypes (k:A ring)`;
      `chj:(A->real)->complex^2^2->complex`;
        `(faj:num->((A->complex)->complex)^2^2->complex) j`]
     STA_TYPED_IN_ALGEBRA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
      `(faj:num->((A->complex)->complex)^2^2->complex) j`]
        STF_LEVEL_UNIT_PURE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn] o CONJUNCT1) THEN
    EXPAND_TAC "euj" THEN REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex.
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) w
        ==> conv_op k
          (\g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. vsum
          {j | j < m}
                                 (\j.
                                   (euj:num->(((A->complex)->complex)#
                                   ((A->bool)->(num->A->bool)#
                                   (num->A->bool)->bool))^2^2->complex) j g)) w
                                   =
            (\g. vsum {j | j < m} (\j. conv_op k (euj j) w g))`
  (LABEL_TAC "c2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:num`;
       `euj:num->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
       `w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
     STF_CONV_OP_VSUM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    ASSUME_TAC(el 2 l) THEN ASSUME_TAC(el 3 l) THEN MP_TAC(el 5 l)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fa':((A->complex)->complex)^2^2->complex`
    (X_CHOOSE_THEN
    `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`
   (X_CHOOSE_THEN
     `fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`
     (ASSUME_TAC o MATCH_MP STF_UNIT_FACT_FACTORIZABLE o CONJUNCT1)))) THEN
  SUBGOAL_THEN `continuous_map
    (general_linear_topology (adele_ring k) (adele_topology k), euclidean)
    (conv_op k
    (f1:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    (v:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STA_CONV_OP_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "c2" (MP_TAC o SPEC
   `conv_op k
     (f1:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "c2"
    (MP_TAC o SPEC
    `v:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `f1:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`; `m:num`;
    `\j:num. conv_op k
      ((euj:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) j)
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)`;
    `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      STA_CONV_OP_VSUM_FUN) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC STA_CONV_OP_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ej" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  USE_THEN "tj" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `chj:(A->real)->complex^2^2->complex`
    STRIP_ASSUME_TAC) THEN
  EXPAND_TAC "euj" THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC STA_LEVEL_UNIT_COMM_PURE_TYPED THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->bool)->bool`; `s1:(A->bool)->bool`;
    `chj:(A->real)->complex^2^2->complex`] THEN
  ASM_REWRITE_TAC[]);;

let STA_LEVEL_UNIT_COMM = prove
 (`!(k:A ring) s lev s1 (fa:((A->complex)->complex)^2^2->complex)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) g.
        number_field k /\ cbd_level k s lev /\
        fa IN cbd_arch_algebra k (cbd_ktypes k) /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\ g IN
          group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k (cbd_level_unit k lev fa) (conv_op k f v) g =
            conv_op k f (conv_op k (cbd_level_unit k lev fa) v) g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[cbd_test_fn] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
    (X_CHOOSE_THEN
    `fi:num->(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "pf") SUBST1_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `fa:((A->complex)->complex)^2^2->complex`]
   STF_LEVEL_UNIT_PURE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `eu:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex =
     cbd_level_unit (k:A ring) lev
     (fa:((A->complex)->complex)^2^2->complex)` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn])
   (X_CHOOSE_THEN
     `ffe:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`
     (ASSUME_TAC o MATCH_MP STF_UNIT_FACT_FACTORIZABLE))) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN ASSUME_TAC(el 3 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `continuous_map
    (general_linear_topology (adele_ring k) (adele_topology k), euclidean)
    (conv_op k
    (eu:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    (v:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STA_CONV_OP_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean)
          ((fi:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
          i) /\
            (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k)) cpt
              /\ !pt. ~(pt IN cpt) ==>
              ((fi:num->(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
              i) pt = Cx(&0))`
  (LABEL_TAC "ci") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pf" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex.
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) w
        ==> conv_op k
          (\g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. vsum
          {i | i < n}
                                 (\i.
                                   (fi:num->(((A->complex)->complex)#
                                   ((A->bool)->(num->A->bool)#
                                   (num->A->bool)->bool))^2^2->complex) i g)) w
                                   =
            (\g. vsum {i | i < n} (\i. conv_op k (fi i) w g))`
  (LABEL_TAC "c3") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `n:num`;
       `fi:num->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
       `w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
     STF_CONV_OP_VSUM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "c3"
    (MP_TAC o SPEC
    `v:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "c3" (MP_TAC o SPEC
   `conv_op k
     (eu:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `eu:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`; `n:num`;
    `\i:num. conv_op k
      ((fi:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) i)
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)`;
    `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
      STA_CONV_OP_VSUM_FUN) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC STA_CONV_OP_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ci" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  EXPAND_TAC "eu" THEN MATCH_MP_TAC STA_LEVEL_UNIT_COMM_PURE THEN
  MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `s1:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "pf" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* STF_ARCH_CONV_COMMUTE: cbd_arch_conv k fa is, on continuous right         *)
(* invariant functions, 1/c times conv_op of the level unit of fa            *)
(* (STF_LEVEL_UNIT), and the level unit commutes with a test function        *)
(* (STA_LEVEL_UNIT_COMM).                                                    *)
(* ------------------------------------------------------------------------- *)

let STF_ARCH_CONV_COMMUTE = prove
 (`!(k:A ring) s lev s1 fa f
   (v:((((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)).
   number_field k /\ cbd_level k s lev /\ fa IN cbd_arch_algebra k
     (cbd_ktypes k) /\
   cbd_test_fn k (cbd_ktypes k) lev s1 f /\ continuous_map
     (general_linear_topology (adele_ring k) (adele_topology k), euclidean) v
     /\
     (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN lev
     ==> v((ring_matrix_mul (adele_ring k) x y)) = v x)
   ==> cbd_arch_conv k fa (conv_op k f v) =
       conv_op k f (cbd_arch_conv k fa v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4]) THEN
    LABEL_TAC "vinv" (el 5 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STA_LEVEL_FACTS) THEN
  MP_TAC(ISPECL
    [`k:A ring`; `s:(A->bool)->bool`;
    `lev:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lu"))) THEN
  SUBGOAL_THEN `~(Cx c = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_ktypes (k:A ring)`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
    `s1:(A->bool)->bool`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `continuous_map
    (general_linear_topology (adele_ring k) (adele_topology k), euclidean)
    (conv_op k
    (f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    (v:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STA_CONV_OP_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_ktypes (k:A ring)`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
    `s1:(A->bool)->bool`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
      STF_TEST_FN_BI_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
     `v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   STF_CONV_OP_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "winv") THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
  ASM_CASES_TAC
    `(x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` THENL
   [ALL_TAC; ASM_REWRITE_TAC[cbd_arch_conv; conv_op]] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!c e a b. ~(c = Cx(&0)) /\ e = c * a /\ e = c * b ==> a = b`) THEN
  EXISTS_TAC `Cx c` THEN
  EXISTS_TAC
   `conv_op k
     (cbd_level_unit (k:A ring) lev (fa:((A->complex)->complex)^2^2->complex))
      (conv_op k
        (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
        (v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex))
        (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "lu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `s1:(A->bool)->bool`;
    `fa:((A->complex)->complex)^2^2->complex`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
   STA_LEVEL_UNIT_COMM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `conv_op k
     (f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (\z:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. Cx c *
        cbd_arch_conv k (fa:((A->complex)->complex)^2^2->complex)
        (v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) z)
      (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STA_CONV_OP_FUN_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC
      `z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
      DISCH_TAC THEN
    USE_THEN "lu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[conv_op; right_convolution] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]]);;
(* ------------------------------------------------------------------------- *)
(* Towards STF_STABLE. conv_op is homogeneous in the second function and     *)
(* commutes with left translations.                                          *)
(* ------------------------------------------------------------------------- *)

let STA_CONV_OP_LMUL = prove
 (`!(k:A ring)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) c.
        conv_op k f (\x. c * v x) = (\g. c * conv_op k f v g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; conv_op; right_convolution] THEN
  X_GEN_TAC
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
    COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; GSYM COMPLEX_MUL_ASSOC;
              MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

let STA_CONV_OP_LEFT_MUL = prove
 (`!(k:A ring)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) z g.
        number_field k /\ z IN
          group_carrier(general_linear_group(adele_ring k)) /\ g IN
          group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k f v (ring_matrix_mul (adele_ring k) z g) =
            conv_op k f (\x. v(ring_matrix_mul (adele_ring k) z x)) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring k)
    (z:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) g IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[conv_op; right_convolution] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  ASM_SIMP_TAC[STA_HAAR_CARRIER] THEN
  X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM STA_GL_MUL] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC]);;
(* ------------------------------------------------------------------------- *)
(* The constant terms of conv_op k f v vanish with those of v, for a test    *)
(* function f: IS_CUSPIDAL_FN_RIGHT_CONV of FLT/spectralcore.ml for the      *)
(* pure summands (factorizable), and linearity of the integral over the box  *)
(* (MEASURE_INTEGRABLE_ADELIC_BOX_UNIPOTENT_MUL of                           *)
(* FLT/spectralcuspliftconv.ml).                                             *)
(* ------------------------------------------------------------------------- *)

let STA_CONV_OP_CUSPIDAL = prove
 (`!(k:A ring) chis lev s1
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\ cbd_test_fn k chis lev s1 f /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        (!g. g IN group_carrier(general_linear_group(adele_ring k)) ==>
          constant_term
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
          (measure_scale
          (inv(measure_value
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w))))
          (restrict_measure
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w))))
          (\x. ring_mat2 (ring_1(adele_ring (k:A ring))) x
          (ring_0(adele_ring k)) (ring_1(adele_ring k))) v g = Cx(&0))
        ==> !g. g IN group_carrier(general_linear_group(adele_ring k))
                ==> constant_term
                  (general_linear_group(adele_ring (k:A ring)):
                  ((((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
                  (measure_scale
                  (inv(measure_value
                  (@h. haar_measure
                  (ring_additive_group(adele_ring (k:A ring)))
                  (adele_topology k) h)
                  (adelic_box (k:A ring)
                  (@w. free_basis (integer_ring, ring_of_integers k)
                  (ring_of_int k)
                  (extension_degree (subfield_generated k {}, k) I) w))))
                  (restrict_measure
                  (@h. haar_measure
                  (ring_additive_group(adele_ring (k:A ring)))
                  (adele_topology k) h)
                  (adelic_box (k:A ring)
                  (@w. free_basis (integer_ring, ring_of_integers k)
                  (ring_of_int k)
                  (extension_degree (subfield_generated k {}, k) I) w))))
                  (\x. ring_mat2 (ring_1(adele_ring (k:A ring))) x
                  (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                  (conv_op k f v) g =
                    Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_test_fn; constant_term] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m:num`
     (X_CHOOSE_THEN
     `fj:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "pu") SUBST1_TAC)))
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cu")))) THEN
  SUBGOAL_THEN `!j. j < m ==> continuous_map
    (general_linear_topology (adele_ring k) (adele_topology k), euclidean)
    ((fj:num->(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) j) /\
                              (?cpt. compact_in
                                (general_linear_topology (adele_ring k)
                                (adele_topology k)) cpt /\ !pt. ~(pt IN cpt)
                                ==>
                                ((fj:num->(((A->complex)->complex)#
                                ((A->bool)->(num->A->bool)#
                                (num->A->bool)->bool))^2^2->complex) j) pt =
                                Cx(&0))`
  (LABEL_TAC "cc") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pu" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
      `c:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool` THEN
      ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `m:num`;
    `fj:num->(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
                 `v:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2->complex`] STF_CONV_OP_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(measure_scale
     (inv(measure_value
     (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
     (adele_topology k) h)
     (adelic_box (k:A ring)
     (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
     (extension_degree (subfield_generated k {}, k) I) w))))
     (restrict_measure
     (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
     (adele_topology k) h)
     (adelic_box (k:A ring)
     (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
     (extension_degree (subfield_generated k {}, k) I) w))))`;
    `\(j:num)
      (q:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))).
        conv_op k
          ((fj:num->(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) j)
          (v:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
          (group_mul
            (general_linear_group(adele_ring (k:A ring)):
            ((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
             (ring_mat2 (ring_1(adele_ring k)) q (ring_0(adele_ring k))
                        (ring_1(adele_ring k))) g)`;
    `{j:num | j < m}`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_ADELIC_BOX_UNIPOTENT_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STA_CONV_OP_CONTINUOUS THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "cc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` IS_CUSPIDAL_FN_RIGHT_CONV) THEN
  REWRITE_TAC[production_pins_of; cuspidal_fn; constant_term] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
     `(fj:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) j`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC STF_PURE_TEST_FN_FACTORIZABLE THEN
    MAP_EVERY EXISTS_TAC
     [`chis:((A->real)->complex^2^2->complex)->bool`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
      `s1:(A->bool)->bool`] THEN
    USE_THEN "pu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o SPEC
      `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`) THEN
      ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The elements of the archimedean algebra are invariant under conjugation   *)
(* by the row isometries at an infinite place (in the form inverse on the    *)
(* left): for a factor of a type by the two translation laws.                *)
(* ------------------------------------------------------------------------- *)

let STA_TYPE_CONJ_ADJ = prove
 (`!(k:A ring) chi (fa:((A->complex)->complex)^2^2->complex) w c x.
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa /\
        chi IN cbd_ktypes k /\ w IN infinite_places k /\
        c IN arch_row_isometry0 k w /\ x IN
          group_carrier(general_linear_group(infinite_adele_ring k))
        ==>
          fa(ring_matrix_mul (infinite_adele_ring k)
          (arch_inf_gl_incl_at k w
          (ring_mat2 (c$2$2) (--(c$1$2)) (--(c$2$1)) (c$1$1)))
          (ring_matrix_mul (infinite_adele_ring k) x
          (arch_inf_gl_incl_at k w c))) = fa x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
                 `fa:((A->complex)->complex)^2^2->complex`; `w:A->real`]
                   STA_TYPE_LEFT_EQUIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
                 `fa:((A->complex)->complex)^2^2->complex`; `w:A->real`]
                   STA_TYPE_RIGHT_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`c:complex^2^2`; `x:((A->complex)->complex)^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(ring_mat2 ((c:complex^2^2)$2$2) (--((c:complex^2^2)$1$2))
     (--((c:complex^2^2)$2$1)) ((c:complex^2^2)$1$1))`;
    `ring_matrix_mul (infinite_adele_ring k) (x:((A->complex)->complex)^2^2)
      (arch_inf_gl_incl_at (k:A ring) (w:A->real)
                       (c:complex^2^2))`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ARCH_ROW_ISOMETRY0_ADJUGATE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM STA_GL_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ARCH_INF_GL_INCL_AT_IN_GL THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
                 `w:A->real`;
                   `(ring_mat2 ((c:complex^2^2)$2$2) (--((c:complex^2^2)$1$2))
                   (--((c:complex^2^2)$2$1)) ((c:complex^2^2)$1$1))`]
    STA_WEIGHT_TYPE_ADJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ARCH_ROW_ISOMETRY0_ADJUGATE THEN
    ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_RING]);;

let STA_ALGEBRA_CONJ_ADJ = prove
 (`!(k:A ring) (fa:((A->complex)->complex)^2^2->complex) w c x.
        fa IN cbd_arch_algebra k (cbd_ktypes k) /\ w IN infinite_places k /\
        c IN arch_row_isometry0 k w /\ x IN
          group_carrier(general_linear_group(infinite_adele_ring k))
        ==>
          fa(ring_matrix_mul (infinite_adele_ring k)
          (arch_inf_gl_incl_at k w
          (ring_mat2 (c$2$2) (--(c$1$2)) (--(c$2$1)) (c$1$1)))
          (ring_matrix_mul (infinite_adele_ring k) x
          (arch_inf_gl_incl_at k w c))) = fa x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `n:num`
     (X_CHOOSE_THEN `faj:num->((A->complex)->complex)^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "ty") SUBST1_TAC))) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "ty" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC STA_TYPE_CONJ_ADJ THEN
  EXISTS_TAC `chi:(A->real)->complex^2^2->complex` THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* A test function is invariant under conjugation by the image of a row      *)
(* isometry at an infinite place (the archimedean factors of its pure        *)
(* summands are in the archimedean algebra; the finite parts do not move).   *)
(* ------------------------------------------------------------------------- *)

let STA_TEST_FN_CONJ = prove
 (`!(k:A ring) lev s1
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) w c x.
        cbd_test_fn k (cbd_ktypes k) lev s1 f /\ w IN infinite_places k /\
        c IN arch_row_isometry0 k w /\ x IN
          group_carrier(general_linear_group(adele_ring k))
        ==>
          f(ring_matrix_mul (adele_ring k)
          (arch_gl_incl_at k w
          (ring_mat2 (c$2$2) (--(c$1$2)) (--(c$2$1)) (c$1$1)))
          (ring_matrix_mul (adele_ring k) x (arch_gl_incl_at k w c))) = f x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_test_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m:num`
     (X_CHOOSE_THEN
     `fj:num->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "pu") SUBST1_TAC))) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "pu" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[cbd_pure_test_fn] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:((A->complex)->complex)^2^2->complex`
    (X_CHOOSE_THEN
    `ff:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`
   (X_CHOOSE_THEN
     `fs:(A->bool)->((num->A->bool)# (num->A->bool)->bool)^2^2->complex`
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  REWRITE_TAC[is_unit_factorization; GSYM ring_matrix_map] THEN
  DISCH_THEN(LABEL_TAC "fac" o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `c:complex^2^2`]
    ARCH_INF_GL_INCL_AT_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `c:complex^2^2`]
    ARCH_ROW_ISOMETRY0_ADJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`; `w:A->real`;
    `(ring_mat2 ((c:complex^2^2)$2$2) (--((c:complex^2^2)$1$2))
    (--((c:complex^2^2)$2$1)) ((c:complex^2^2)$1$1))`]
    ARCH_INF_GL_INCL_AT_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[STA_ARCH_INCL_EMBED] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `arch_inf_gl_incl_at (k:A ring) (w:A->real) (c:complex^2^2)`]
   STA_MUL_ARCH_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_matrix_mul (adele_ring k)
      (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
      (arch_gl_embedding (k:A ring)
        (arch_inf_gl_incl_at k (w:A->real) (c:complex^2^2)))`;
    `arch_inf_gl_incl_at (k:A ring) (w:A->real)
      (ring_mat2 ((c:complex^2^2)$2$2) (--((c:complex^2^2)$1$2))
      (--((c:complex^2^2)$2$1)) ((c:complex^2^2)$1$1))`]
   STA_ARCH_MUL_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`;
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
    STA_FST_PART_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC STA_ALGEBRA_CONJ_ADJ THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* conv_op with a test function keeps the archimedean characters: the        *)
(* substitution x -> c^-1 x c in the integral (haar is left and right        *)
(* invariant), where the test function does not change.                      *)
(* ------------------------------------------------------------------------- *)

let STA_CONV_OP_ARCH_CHARACTER = prove
 (`!(k:A ring) lev s1
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) w chw.
        number_field k /\ cbd_test_fn k (cbd_ktypes k) lev s1 f /\
        w IN infinite_places k /\ has_arch_character_at0 k w chw v
        ==> has_arch_character_at0 k w chw (conv_op k f v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_arch_character_at0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ac")))) THEN
  MAP_EVERY X_GEN_TAC
    [`c:complex^2^2`;
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] THEN
    STRIP_TAC THEN
  SUBGOAL_THEN `(c:complex^2^2) IN arch_row_isometry0 (k:A ring) w`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. y IN
     group_carrier(general_linear_group(adele_ring k))
            ==>
              (v:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
              (ring_matrix_mul (adele_ring k) y
              (arch_gl_incl_at (k:A ring) w c)) =
                chw (c:complex^2^2) * v y`
  (LABEL_TAC "vc") THENL
   [X_GEN_TAC
     `y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
     USE_THEN "ac" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `c:complex^2^2`]
    STA_ARCH_INCL_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN
   `!x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. x IN
     group_carrier(general_linear_group(adele_ring k))
            ==>
              (f:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
                  (group_mul
                    (general_linear_group(adele_ring (k:A ring)):
                    ((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)group)
                    (group_inv
                    (general_linear_group(adele_ring (k:A ring)):
                    ((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)group)
                    (arch_gl_incl_at (k:A ring) w c))
                     (group_mul
                       (general_linear_group(adele_ring (k:A ring)):
                       ((((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)group) x
                       (arch_gl_incl_at k w c))) = f x`
  (LABEL_TAC "fc") THENL
   [X_GEN_TAC
     `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
     DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
       `s1:(A->bool)->bool`;
       `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `w:A->real`; `c:complex^2^2`;
        `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`]
        STA_TEST_FN_CONJ) THEN
    ASM_REWRITE_TAC[STA_GL_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
    `cg:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 = arch_gl_incl_at
    (k:A ring) w c` THEN
  SUBGOAL_THEN
   `haar_measure
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     ((general_linear_topology (adele_ring k)
     (adele_topology k)):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)topology)
     ((@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space) /\
    measure_carrier
      ((@m. haar_measure (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k))
      m):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space) =
      group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC STF_HAAR_ADELE_GL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `right_invariant_measure
    (general_linear_group(adele_ring (k:A ring)):
    ((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
    ((@m. haar_measure (general_linear_group(adele_ring k))
    (general_linear_topology (adele_ring k) (adele_topology k))
    m):((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADELE_GL2_HAAR_RIGHT_INVARIANT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_inv
    (general_linear_group(adele_ring (k:A ring)):
    ((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
    (cg:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\ ring_matrix_mul
    (adele_ring k)
    (g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) cg IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[conv_op; right_convolution] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `(general_linear_topology (adele_ring k)
     (adele_topology k)):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)topology`;
     `(@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
    `\x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (group_mul
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
      (ring_matrix_mul (adele_ring k)
      (g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
      (cg:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)) x) *
             (f:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
               x`;
    `group_inv
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
      (cg:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)`]
      STF_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)`;
     `(@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)measure_space`;
     `cg:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
    `\x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2.
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
               (group_mul
                 (general_linear_group(adele_ring (k:A ring)):
                 ((((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
                 (ring_matrix_mul (adele_ring k)
                 (g:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)
                 (cg:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2))
                  (group_mul
                    (general_linear_group(adele_ring (k:A ring)):
                    ((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)group)
                    (group_inv
                    (general_linear_group(adele_ring (k:A ring)):
                    ((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)group) cg) x)) *
             (f:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
               (group_mul
               (general_linear_group(adele_ring (k:A ring)):
               ((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
               (group_inv
               (general_linear_group(adele_ring (k:A ring)):
               ((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
               cg) x)`]
   RIGHT_INVARIANT_MEASURE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  USE_THEN "fc"
    (MP_TAC o SPEC
    `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `group_mul
     (general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
     (ring_matrix_mul (adele_ring k)
     (g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2) cg)
      (group_mul
        (general_linear_group(adele_ring (k:A ring)):
        ((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group)
        (group_inv
        (general_linear_group(adele_ring (k:A ring)):
        ((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) cg)
        (group_mul
        (general_linear_group(adele_ring (k:A ring)):
        ((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) x cg)) =
    ring_matrix_mul (adele_ring k)
      (group_mul
      (general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) g x) cg`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul G (group_mul G g c)
        (group_mul G (group_inv G c) (group_mul G x c)) =
      group_mul G (group_mul G g x) c:A`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "vc"
    (MP_TAC o SPEC `group_mul
    (general_linear_group(adele_ring (k:A ring)):
    ((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
    (g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;
(* ------------------------------------------------------------------------- *)
(* The finite adelic subgroup of GL2 in the form of the pins (the matrices   *)
(* with infinite part 1): the statement and proof of                         *)
(* LTST_FINITE_ADELIC_GL_SUBGROUP of FLT/ltstar.ml and of                    *)
(* THRZ_FINITE_ADELIC_GL_SUBGROUP of FLT/thetarealization.ml, which are      *)
(* outside the closure of this file. A level is open in it.                  *)
(* ------------------------------------------------------------------------- *)

let STA_FINITE_ADELIC_GL_SUBGROUP = prove
 (`!k:A ring.
        finite_adelic_gl_subgroup k =
        {g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 | g IN
          group_carrier(general_linear_group(adele_ring k)) /\
                 ((lambda i j. FST(g$i$j)):((A->complex)->complex)^2^2) =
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

let STA_LEVEL_OPEN_IN_FINITE = prove
 (`!(k:A ring) s lev.
        cbd_level k s lev
        ==> open_in
          (subtopology
          (general_linear_topology (adele_ring k) (adele_topology k))
               {g:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2 | g IN
                 group_carrier(general_linear_group(adele_ring k)) /\
                        ((lambda i j. FST(g$i$j)):((A->complex)->complex)^2^2)
                          =
                        ring_mat2 (ring_1(infinite_adele_ring k))
                                  (ring_0(infinite_adele_ring k))
                                  (ring_0(infinite_adele_ring k))
                                  (ring_1(infinite_adele_ring k))}) lev /\
            group_id
              (general_linear_group(adele_ring (k:A ring)):
              ((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) IN
              lev`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_level; GSYM STA_FINITE_ADELIC_GL_SUBGROUP] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_ID]);;
(* ------------------------------------------------------------------------- *)
(* The Hecke eigenvalue equations and the equations under the centre pass    *)
(* from v to conv_op k f v.                                                  *)
(* ------------------------------------------------------------------------- *)

let STA_STABLE_HECKE = prove
 (`!(k:A ring) s lev s1 pr reps
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) c.
        number_field k /\ cbd_level k s lev /\ prime_ideal (ring_of_integers k)
          pr /\ ~(pr = {ring_0 k}) /\ ~(pr IN s) /\
        hecke_coset_system
          (general_linear_group(adele_ring (k:A ring)):
          ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2)group) lev
          (hecke_generator k pr)
          (0..ideal_norm (ring_of_integers k) pr) reps /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
          (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
          lev ==> v(ring_matrix_mul (adele_ring k) x y) = v x) /\
        (!g. g IN group_carrier(general_linear_group(adele_ring k))
             ==> vsum (0..ideal_norm (ring_of_integers k) pr)
                      (\i. v(ring_matrix_mul (adele_ring k) g (reps i))) = c *
                        v g)
        ==> !g. g IN group_carrier(general_linear_group(adele_ring k))
                ==> vsum (0..ideal_norm (ring_of_integers k) pr)
                         (\i. conv_op k f v
                           (ring_matrix_mul (adele_ring k) g (reps i))) =
                    c * conv_op k f v g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
     `s1:(A->bool)->bool`;
    `pr:A->bool`;
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   STF_HECKE_COMMUTE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM
    `g:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`) THEN
  ASM_REWRITE_TAC[cbd_hecke_op] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `conv_op k
     (f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (\x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. c *
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) x)
     g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STA_CONV_OP_FUN_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC
      `z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC
      THEN ASM_SIMP_TAC[];
    REWRITE_TAC[STA_CONV_OP_LMUL]]);;

let STA_STABLE_CENTRAL = prove
 (`!(k:A ring)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
   (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) z c.
        number_field k /\ z IN
          group_carrier(general_linear_group(adele_ring k)) /\
        (!g. g IN group_carrier(general_linear_group(adele_ring k)) ==>
          v(ring_matrix_mul (adele_ring k) z g) = c * v g)
        ==> !g. g IN group_carrier(general_linear_group(adele_ring k))
                ==> conv_op k f v (ring_matrix_mul (adele_ring k) z g) = c *
                  conv_op k f v g`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[STA_CONV_OP_LEFT_MUL] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `conv_op k
     (f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (\x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2. c *
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex) x)
     g` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STA_CONV_OP_FUN_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN DISCH_TAC
      THEN ASM_SIMP_TAC[];
    REWRITE_TAC[STA_CONV_OP_LMUL]]);;
(* ------------------------------------------------------------------------- *)
(* conv_op with a test function keeps the cusp forms at the production pins  *)
(* (continuous, zero off the group): the automorphic part is                 *)
(* STF_CONV_OP_CONT_MEMBER, the constant terms are STA_CONV_OP_CUSPIDAL.     *)
(* ------------------------------------------------------------------------- *)

let STA_STABLE_CUSP = prove
 (`!(k:A ring) alpha beta s0 xc md chis lev s1
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
    (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        cbd_test_fn k chis lev s1 f /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        (!g. ~(g IN group_carrier(general_linear_group(adele_ring k))) ==> v g
          = Cx(&0)) /\
        adelic_cusp_form k
          (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) s0
          {x | ring_unit (adele_ring k) x} xc
          (measure_scale
          (inv(measure_value
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w))))
          (restrict_measure
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w)))) v
        ==> adelic_cusp_form k
          (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m) s0
          {x | ring_unit (adele_ring k) x} xc
          (measure_scale
          (inv(measure_value
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w))))
          (restrict_measure
          (@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h)
          (adelic_box (k:A ring)
          (@w. free_basis (integer_ring, ring_of_integers k) (ring_of_int k)
          (extension_degree (subfield_generated k {}, k) I) w))))
          (conv_op k f v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adelic_cusp_form] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chis:((A->real)->complex^2^2->complex)->bool`;
    `lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
      `s1:(A->bool)->bool`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
   STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
      `xc:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))->complex`;
        `md:real`;
        `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
        `v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
     STF_CONV_OP_CONT_MEMBER) THEN
    REWRITE_TAC[cbd_cont_members; cont_member_submodule; member_submodule;
                IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC
       `cpt:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool` THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    MATCH_MP_TAC STA_CONV_OP_CUSPIDAL THEN
    MAP_EVERY EXISTS_TAC
     [`chis:((A->real)->complex^2^2->complex)->bool`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
      `s1:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* conv_op with a test function of the level keeps the isotypic cusp forms   *)
(* at the production pins of the level: the clauses of isotypic_cusp_form_at *)
(* one by one (the Hecke clause by STA_STABLE_HECKE, with GPS_COSET_SYSTEM). *)
(* ------------------------------------------------------------------------- *)

let STA_STABLE_ISOTYPIC = prove
 (`!(k:A ring) alpha beta s0 xc md lev s s1 nn a b
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        cbd_level k s lev /\ cbd_test_fn k (cbd_ktypes k) lev s1 f /\
        isotypic_cusp_form_at k
          (production_pins_of k s0 (\J:A->bool. lev) (hecke_generator k)
             (adelic_box (k:A ring)
               (@w. free_basis (integer_ring, ring_of_integers k)
               (ring_of_int k)
               (extension_degree (subfield_generated k {}, k) I) w))) xc nn s
               (nn, a, b) v
        ==> isotypic_cusp_form_at k
              (production_pins_of k s0 (\J:A->bool. lev) (hecke_generator k)
                 (adelic_box (k:A ring)
                   (@w. free_basis (integer_ring, ring_of_integers k)
                   (ring_of_int k)
                   (extension_degree (subfield_generated k {}, k) I) w))) xc nn
                   s (nn, a, b) (conv_op k f v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[production_pins_of; isotypic_cusp_form_at] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i l) [0;1;2;3;4;5;6;7;8;9;10;12;13]) THEN
    LABEL_TAC "v9" (el 14 l) THEN LABEL_TAC "v10" (el 15 l)) THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (adele_ring k) (adele_topology k), euclidean)
     (conv_op (k:A ring)
     (f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STA_CONV_OP_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `cbd_ktypes (k:A ring)`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
      `s1:(A->bool)->bool`;
        `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
     STF_TEST_FN_CONTINUOUS_COMPACT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
     (lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool) ==>
     (conv_op (k:A ring)
     (f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex))
     (ring_matrix_mul (adele_ring k) x y) =
     (conv_op (k:A ring)
     (f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
     (v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)) x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STF_CONV_OP_INVARIANT THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `s:(A->bool)->bool`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]
        STA_LEVEL_FACTS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MATCH_MP_TAC STF_TEST_FN_BI_INVARIANT THEN
      MAP_EVERY EXISTS_TAC [`cbd_ktypes (k:A ring)`; `s1:(A->bool)->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    SIMP_TAC[conv_op];
    MATCH_MP_TAC STA_STABLE_CUSP THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `md:real`; `cbd_ktypes (k:A ring)`;
      `lev:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
        `s1:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC
      `lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool` THEN
    MP_TAC(ISPECL
      [`k:A ring`; `s:(A->bool)->bool`;
      `lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`]
      STA_LEVEL_OPEN_IN_FINITE) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `pr:A->bool` THEN STRIP_TAC THEN
    USE_THEN "v9" (MP_TAC o SPEC `pr:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`
     (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
    EXISTS_TAC
      `reps:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
      ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC STA_STABLE_HECKE THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->bool)->bool`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
       `s1:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[hecke_coset_system];
    MAP_EVERY X_GEN_TAC
      [`pr:A->bool`;
      `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`] THEN
      STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
       `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
       `v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `ring_matrix_scalar (adele_ring (k:A ring))
         (ring_matrix_det (adele_ring k)
            (hecke_generator k (pr:A->bool))):(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`;
      `inv(Cx(&(ideal_norm (ring_of_integers (k:A ring)) pr))) *
       (b:(A->bool)->complex) pr`]
     STA_STABLE_CENTRAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR;
                      GSYM COMPLEX_MUL_ASSOC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] HECKE_GENERATOR) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
        X_GEN_TAC
          `y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2` THEN
          DISCH_TAC THEN
        USE_THEN "v10" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC
        `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2`) THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC]]]);;
(* ------------------------------------------------------------------------- *)
(* The class spaces are stable under conv_op with a test function of the     *)
(* level, with the table written out: the cusp form clauses                  *)
(* (STA_STABLE_ISOTYPIC), the archimedean characters                         *)
(* (STA_CONV_OP_ARCH_CHARACTER) and the character of the archimedean         *)
(* algebra (STF_ARCH_CONV_COMMUTE).                                          *)
(* ------------------------------------------------------------------------- *)

let STA_STABLE_COMPONENTS = prove
 (`!(k:A ring) alpha beta s0 xc md lev s s1 nn a b chi cht
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex)
      (v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        cbd_level k s lev /\ cbd_test_fn k (cbd_ktypes k) lev s1 f /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) ((nn,a,b),chi,cht)
        ==> conv_op k f v IN
            cbd_class_space k s0 xc lev s (cbd_ktypes k)
              ((nn,a,b),chi,cht)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_class_space; IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    let m = CONJUNCTS(REWRITE_RULE[production_pins_of; isotypic_cusp_form_at]
                        (el 6 l)) in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5;6]) THEN
    LABEL_TAC "vb" (el 7 l) THEN LABEL_TAC "vc" (el 8 l) THEN
    ASSUME_TAC (el 6 m) THEN ASSUME_TAC (el 7 m)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STA_STABLE_ISOTYPIC THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `md:real`; `s1:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC STA_CONV_OP_ARCH_CHARACTER THEN
    MAP_EVERY EXISTS_TAC
      [`lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
      `s1:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "vb" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `fa:((A->complex)->complex)^2^2->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`;
       `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->bool`;
      `s1:(A->bool)->bool`; `fa:((A->complex)->complex)^2^2->complex`;
        `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`;
      `v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))^2^2->complex`]
        STF_ARCH_CONV_COMMUTE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "vc"
      (MP_TAC o SPEC `fa:((A->complex)->complex)^2^2->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[STA_CONV_OP_LMUL]]);;
(* ------------------------------------------------------------------------- *)
(* STF_STABLE: for a test function f of the level (ANY factorization set)    *)
(* conv_op k f maps every class space of the level into itself. The table    *)
(* tb is split into its components.                                          *)
(* ------------------------------------------------------------------------- *)

let STF_STABLE = prove
 (`!(k:A ring) alpha beta s0 xi md U s s' tb f v.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xi /\ has_modulus k xi md /\ cbd_level k s U /\
     cbd_test_fn k (cbd_ktypes k) U s' f /\
     v IN cbd_class_space k s0 xi U s (cbd_ktypes k) tb
     ==> conv_op k f v IN cbd_class_space k s0 xi U s (cbd_ktypes k) tb`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC STA_STABLE_COMPONENTS);;

the_interface := cbd_stf_action_saved_interface;;
type_invention_error := cbd_stf_action_saved_tie;;

