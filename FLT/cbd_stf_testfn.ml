(* ========================================================================= *)
(* Langlands-Tunnell at 3: the test functions on GL2 of the adeles of a      *)
(* number field (pure test functions, finite sums of them), unit             *)
(* factorizations, convolution, the level unit, and the factor of a class    *)
(* space under the archimedean algebra (definitions: FLT/cbd_defs.ml,        *)
(* FLT/unitfactor.ml).                                                       *)
(*                                                                           *)
(* GENERAL STATEMENTS:                                                       *)
(*   HAAR_MEASURE_CARRIER_BOREL_COMPACT, MEASURE_INTEGRAL_EQ_ON_CARRIER      *)
(*   ADELE_GL_PAIR_FST_SND, ADELE_GL_HAAR_INTEGRAL_FUBINI: Fubini for the    *)
(*     Haar measure of GL_N of the adeles against those of the infinite and  *)
(*     of the finite adeles, any N                                           *)
(*   ADELE_GL2_GROUP_FRAME_EMBEDDINGS, ADELE_GL2_PAIR_EMBEDDINGS,            *)
(*     ADELE_GL2_EMBEDDINGS_IN                                               *)
(*   RING_MATRIX_PAIR_COMPONENTS                                             *)
(*   GENERAL_LINEAR_GROUP_MUL_IN, GENERAL_LINEAR_GROUP_MUL_ASSOC             *)
(*   HAAR_MEASURE_CONVOLUTION_INTEGRAND                                      *)
(*   CONTINUOUS_COMPACT_SUPPORT_VSUM, CLOPEN_COMPACT_INDICATOR               *)
(*   ARCH_TEST_FAMILY_LINEAR_COMBINATION .. IS_ARCH_TEST_FACTOR_VSUM: six    *)
(*     local lemmas of FLT/spectralconv.ml, copied to the top level          *)
(*   INTEGRAL_FINITE_ADELE_IN_IDEAL_BALL_CARRIER,                            *)
(*     FINITE_LEVEL_ZERO_SUBSET_LEVEL_ONE_CARRIER                            *)
(*   FINITE_LEVEL_ZERO_CARRIER_LOCAL                                         *)
(*   CONTINUOUS_MAP_FINITE_ADELE_SPLICE, CONTINUOUS_MAP_LOCAL_GL_EMBEDDING   *)
(*   Under STF names, of general use on GL2 of the finite adeles and of the  *)
(*   completions:                                                            *)
(*     STF_LOCAL_INTEGRAL_SET_SUBGROUP, STF_COMPONENT_HOMOMORPHISM,          *)
(*     STF_LOCAL_EMBEDDING_COMPONENT, STF_LOCAL_REPLACE,                     *)
(*     STF_PRESCRIBED_COMPONENTS, STF_CONTINUOUS_COMPONENT,                  *)
(*     STF_TOPOLOGICAL_GROUP_FINITE, STF_TOPOLOGICAL_GROUP_LOCAL,            *)
(*     STF_FINITE_INTEGRAL_COMPACT, STF_BOX_COMPACT                          *)
(*                                                                           *)
(* THE MAIN STATEMENTS:                                                      *)
(*   STF_CLASS_ARCH_FACTOR      conv_op k f v = cht fa * t on a class space, *)
(*                              for every unit factorization of f (Fubini    *)
(*                              and the last clause of the class space)      *)
(*   STF_TEST_FN_CONTINUOUS_COMPACT, STF_TEST_FN_FACTORIZABLE and the        *)
(*   forms "above"; STF_TEST_FN_BI_INVARIANT                                 *)
(*   STF_CONV_OP_INVARIANT, STF_CONV_OP_VSUM, STF_CONV_OP_CONT_MEMBER,       *)
(*   STF_CONVOLUTION_CONV_OP, STF_CLASS_KILLED                               *)
(*   STF_FLAT_ANNIHILATED       (from GPS_FLAT_FLAT)                         *)
(*   STF_UNIT_FACT_EXTEND, STF_PURE_TEST_FN_EXTEND                           *)
(*   STF_LEVEL_UNIT             the level unit acts as c * cbd_arch_conv     *)
(*   GPS_LEVEL_LOCAL            outside s the local image of a level is the  *)
(*                              local integral set (STF_LEVEL_PRODUCT_FORM,  *)
(*                              STF_LEVEL_LOCAL_EMBED)                       *)
(*   STF_LEVEL_UNIT_PURE, STF_LEVEL_UNIT_TEST_FN, STF_LEVEL_UNIT_PURE_EXTEND *)
(*   STF_PURE_RECOGNIZE         a unit factorization with components         *)
(*                              bi-invariant under the local images of the   *)
(*                              level gives a pure test function             *)
(*   STF_PURE_EXISTS            a pure test function with given components:  *)
(*                              the restricted tensor of local test          *)
(*                              functions is a finite test factor            *)
(*                              (STF_TENSOR_LOCALLY_CONSTANT_GEN,            *)
(*                              STF_TENSOR_COMPACT_SUPPORT)                  *)
(*   STF_PURE_COMPONENTS        the components of a pure test function that  *)
(*                              is not 0 on GL2 are bi-invariant under the   *)
(*                              local images of the level                    *)
(*   STF_PURE_REPLACE_LEVEL     a new archimedean factor and, at any primes  *)
(*                              of s1, new components that are local test    *)
(*                              functions bi-invariant under the local       *)
(*                              images of the level (STF_UNIT_FACT_ZERO,     *)
(*                              STF_TENSOR_UNIT_FACTORIZATION)               *)
(*   STF_PURE_REPLACE           its case of spherical components outside s   *)
(*                              (STF_SPHERICAL_LOCAL_TEST_FN)                *)
(*                                                                           *)
(* GPS_FLAT_FLAT (used in STF_FLAT_ANNIHILATED) is a theorem of              *)
(* FLT/cbd_gps_kernel.ml.                                                    *)
(* Numeral priorities are pinned for the text and the interface is restored  *)
(* at the end; type_invention_error is on for the text.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 114 of 117 theorems of this file are kept.    *)

let cbd_stf_testfn_saved_tie = !type_invention_error;;
(* The 17 needs lines of FLT/cbd_defs.ml that come before its Fourier        *)
(* file, in its order, then FLT/adele_glhaar.ml (it must be loaded           *)
(* before Autoformalization/fourier_transform.ml, which defines the constant *)
(* eta that adele_glhaar.ml uses as a variable), then the definitions.       *)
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
(* LOCAL_HAAR and COMPACT_OPEN_LOCAL_INTEGRAL_SET (FLT/orbscalar.ml).        *)
type_invention_error := false;;
needs "FLT/localhaar.ml";;
(* GPS_FLAT_FLAT (the kernel of a test function with central character).    *)
type_invention_error := false;;
needs "FLT/cbd_gps_kernel.ml";;
type_invention_error := true;;

let cbd_stf_testfn_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* A variant of prove that accepts theorems with hypotheses (it acts as      *)
(* prove).                                                                   *)

let stf_testfn_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ ->
    failwith "stf_testfn_prove: justification generated wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* Fubini for a Haar measure of GL_N of the adeles of a number field: for    *)
(* Haar measures m, ma, mf of GL_N of the adeles, of the infinite adeles and *)
(* of the finite adeles there is a constant c > 0 such that the integral for *)
(* m of every Borel measurable integrable function h is c times the iterated *)
(* integral of h at the                                                      *)
(* matrix with the entries (a$i$j,b$i$j), over a for ma and then over b for  *)
(* mf. (The tree has the case of a product of a function of a and a function *)
(* of b.) Before it: the facts on a Haar measure that the proofs of this     *)
(* file use, and the matrix of pairs of the two components of a matrix.      *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_CARRIER_BOREL_COMPACT = prove
 (`!(G:A group) top m.
        haar_measure G top m
        ==> measure_carrier m = group_carrier G /\
            topspace top = group_carrier G /\
            radon_measure top m /\
            (!s. borel_in top s ==> s IN measure_sets m) /\
            (!s. open_in top s ==> s IN measure_sets m) /\
            (!c. compact_in top c ==> c IN measure_finite m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; left_invariant_measure] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]);;

let ADELE_GL_PAIR_FST_SND = prove
 (`!x:(A#B)^N^M.
        (lambda i j. (ring_matrix_map FST x:A^N^M)$i$j,
                     (ring_matrix_map SND x:B^N^M)$i$j) = x`,
  GEN_TAC THEN ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  REWRITE_TAC[RING_MATRIX_MAP_FST_SND_LAMBDA]);;

let ADELE_GL_HAAR_INTEGRAL_FUBINI = prove
 (`!(k:A ring)
    (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N) measure_space)
    (ma:(((A->complex)->complex)^N^N) measure_space)
    (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) measure_space).
     number_field k /\
     haar_measure (general_linear_group (adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k)) m /\
     haar_measure (general_linear_group (infinite_adele_ring k))
      (general_linear_topology (infinite_adele_ring k)
        (infinite_adele_topology k)) ma /\
     haar_measure
      (general_linear_group (finite_adele_ring (ring_of_integers k)))
      (general_linear_topology (finite_adele_ring (ring_of_integers k))
        (finite_adele_topology (ring_of_integers k))) mf
     ==> ?c. &0 < c /\
             !h:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N
                ->complex.
               borel_measurable_map
                (general_linear_topology (adele_ring k) (adele_topology k),
                 euclidean) h /\
               measure_integrable m h
               ==> measure_integrable mf
                     (\b. measure_integral ma
                            (\a. h(lambda i j. (a$i$j,b$i$j)))) /\
                   measure_integral m h =
                   Cx c * measure_integral mf
                            (\b. measure_integral ma
                                   (\a. h(lambda i j. (a$i$j,b$i$j))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`;
   `m:((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N) measure_space`;
   `ma:(((A->complex)->complex)^N^N) measure_space`;
   `mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) measure_space`]
   ADELE_GL_HAAR_PUSHFORWARD_EQ_SCALE_PROD) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "scale")) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC
   `h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N->complex` THEN
  STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[adele_ring; adele_topology]) THEN
  SUBGOAL_THEN
   `topspace(infinite_adele_topology (k:A ring)) =
    ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [MESON_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING; topological_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace(finite_adele_topology (ring_of_integers (k:A ring))) =
    ring_carrier(finite_adele_ring (ring_of_integers k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `second_countable(general_linear_topology (infinite_adele_ring (k:A ring))
      (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology) /\
    second_countable(general_linear_topology
      (finite_adele_ring (ring_of_integers (k:A ring)))
      (finite_adele_topology (ring_of_integers k))
      :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)topology)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
      MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_FINITE_ADELE_TOPOLOGY THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> STRIP_ASSUME_TAC
     (MATCH_MP HAAR_MEASURE_CARRIER_BOREL_COMPACT th))
   [ASSUME `haar_measure
      (general_linear_group
        (prod_ring (infinite_adele_ring (k:A ring))
                   (finite_adele_ring (ring_of_integers k))))
      (general_linear_topology
        (prod_ring (infinite_adele_ring k)
                   (finite_adele_ring (ring_of_integers k)))
        (prod_topology (infinite_adele_topology k)
                       (finite_adele_topology (ring_of_integers k))))
      (m:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)
         measure_space)`;
    ASSUME `haar_measure (general_linear_group (infinite_adele_ring (k:A
      ring)))
      (general_linear_topology (infinite_adele_ring k)
        (infinite_adele_topology k))
      (ma:(((A->complex)->complex)^N^N) measure_space)`;
    ASSUME `haar_measure
      (general_linear_group (finite_adele_ring (ring_of_integers (k:A ring))))
      (general_linear_topology (finite_adele_ring (ring_of_integers k))
        (finite_adele_topology (ring_of_integers k)))
      (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
          measure_space)`] THEN
  SUBGOAL_THEN
   `sigma_finite_measure (ma:(((A->complex)->complex)^N^N) measure_space) /\
    sigma_finite_measure
     (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
         measure_space)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THENL
     [MAP_EVERY EXISTS_TAC
       [`general_linear_group (infinite_adele_ring (k:A ring))
         :(((A->complex)->complex)^N^N)group`;
        `general_linear_topology (infinite_adele_ring (k:A ring))
          (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology`];
      MAP_EVERY EXISTS_TAC
       [`general_linear_group (finite_adele_ring (ring_of_integers (k:A ring)))
         :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)group`;
        `general_linear_topology (finite_adele_ring (ring_of_integers k))
          (finite_adele_topology (ring_of_integers (k:A ring)))
         :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)topology`]]
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                 `finite_adele_ring (ring_of_integers (k:A ring))`;
                 `infinite_adele_topology (k:A ring)`;
                 `finite_adele_topology (ring_of_integers (k:A ring))`]
    HOMEOMORPHIC_MAP_GENERAL_LINEAR_PROD_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "phib" o
    MATCH_MP CONTINUOUS_IMP_BOREL_MEASURABLE_MAP o
    MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP) THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring (ring_of_integers (k:A ring))`;
    `infinite_adele_topology (k:A ring)`;
    `finite_adele_topology (ring_of_integers (k:A ring))`;
    `prod_topology
      (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology)
      (general_linear_topology (finite_adele_ring (ring_of_integers k))
        (finite_adele_topology (ring_of_integers k))
        :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)topology)`;
    `FST:(((A->complex)->complex)^N^N)#
         (((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
         ->((A->complex)->complex)^N^N`;
    `SND:(((A->complex)->complex)^N^N)#
         (((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
         ->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`]
    CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR) THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND] THEN
  DISCH_THEN(LABEL_TAC "psic") THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier
          (m:((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)
             measure_space)
        ==> (\g. ring_matrix_map FST g,ring_matrix_map SND g) x IN
            group_carrier
             (prod_group (general_linear_group (infinite_adele_ring k))
               (general_linear_group
                 (finite_adele_ring (ring_of_integers (k:A ring)))))`
  (LABEL_TAC "into") THENL
   [ASM_REWRITE_TAC[CONJUNCT1 PROD_GROUP; IN_CROSS;
                    GSYM GENERAL_LINEAR_GROUP_PROD_RING];
    ALL_TAC] THEN
  (* Borel sets of the product are measurable for the product measure and *)
  (* for the pushforward.                                                  *)
  SUBGOAL_THEN
   `!s. borel_in
         (prod_topology
           (general_linear_topology (infinite_adele_ring (k:A ring))
             (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology)
           (general_linear_topology (finite_adele_ring (ring_of_integers k))
             (finite_adele_topology (ring_of_integers k))
            :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)topology))
         s
        ==> s IN measure_sets (prod_measure ma mf) /\
            s IN measure_sets
              (pushforward_measure
                (\g:((((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N).
                   ring_matrix_map FST g,ring_matrix_map SND g)
                (group_carrier
                  (prod_group
                    (general_linear_group (infinite_adele_ring k))
                    (general_linear_group
                      (finite_adele_ring (ring_of_integers k)))))
                m)`
  (LABEL_TAC "borel") THENL
   [X_GEN_TAC
     `s:(((A->complex)->complex)^N^N)#
        (((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)->bool` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
      MAP_EVERY EXISTS_TAC
       [`general_linear_topology (infinite_adele_ring (k:A ring))
          (infinite_adele_topology k)
         :(((A->complex)->complex)^N^N)topology`;
        `general_linear_topology (finite_adele_ring (ring_of_integers k))
          (finite_adele_topology (ring_of_integers (k:A ring)))
         :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
          topology`] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "into" (fun th ->
        REWRITE_TAC[MATCH_MP PUSHFORWARD_MEASURE th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
        ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; CONJUNCT1 PROD_GROUP];
        USE_THEN "phib" (MP_TAC o SPEC
         `s:(((A->complex)->complex)^N^N)#
            (((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)->bool` o
         CONJUNCT2 o REWRITE_RULE[borel_measurable_map]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  (* The integral for m is the integral for the pushforward. *)
  MP_TAC(ISPECL
   [`\g:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N).
       ring_matrix_map FST g,ring_matrix_map SND g`;
    `group_carrier
      (prod_group (general_linear_group (infinite_adele_ring (k:A ring)))
        (general_linear_group (finite_adele_ring (ring_of_integers k))))
     :((((A->complex)->complex)^N^N)#
       (((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N))->bool`;
    `m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N) measure_space`;
    `(h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N->complex) o
     (\z:(((A->complex)->complex)^N^N)#
         (((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N).
        (lambda i j. (FST z$i$j,SND z$i$j)))`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `((h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N->complex) o
     (\z:(((A->complex)->complex)^N^N)#
         (((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N).
        (lambda i j. (FST z$i$j,SND z$i$j)))) o
    (\g. ring_matrix_map FST g,ring_matrix_map SND g) = h`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ADELE_GL_PAIR_FST_SND]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  (* The pushforward is c times the product measure on the Borel sets. *)
  MP_TAC(ISPECL
   [`prod_topology
      (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology)
      (general_linear_topology (finite_adele_ring (ring_of_integers k))
        (finite_adele_topology (ring_of_integers k))
        :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)topology)`;
    `prod_measure (ma:(((A->complex)->complex)^N^N) measure_space)
      (mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
          measure_space)`;
    `pushforward_measure
      (\g:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N).
         ring_matrix_map FST g,ring_matrix_map SND g)
      (group_carrier
        (prod_group (general_linear_group (infinite_adele_ring (k:A ring)))
          (general_linear_group (finite_adele_ring (ring_of_integers k)))))
      (m:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)
         measure_space)`;
    `c:real`;
    `(h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N->complex) o
     (\z:(((A->complex)->complex)^N^N)#
         (((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N).
        (lambda i j. (FST z$i$j,SND z$i$j)))`]
   MEASURE_INTEGRAL_BOREL_SCALED_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "into" (fun th ->
        REWRITE_TAC[MATCH_MP PUSHFORWARD_MEASURE th]) THEN
      REWRITE_TAC[CONJUNCT1 PROD_GROUP];
      X_GEN_TAC
       `s:(((A->complex)->complex)^N^N)#
          (((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)->bool` THEN
      DISCH_TAC THEN
      USE_THEN "borel" (MP_TAC o SPEC
       `s:(((A->complex)->complex)^N^N)#
          (((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "scale" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC
       `general_linear_topology
         (prod_ring (infinite_adele_ring (k:A ring))
           (finite_adele_ring (ring_of_integers k)))
         (prod_topology (infinite_adele_topology k)
           (finite_adele_topology (ring_of_integers k)))
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)topology`
      THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP PROD_FUBINI_VECTOR_SWAP) THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* GL2 of the adeles is framed by GL2 of the infinite and of the finite      *)
(* adeles with the embeddings arch_gl_embedding and finite_gl_embedding;     *)
(* the matrix with the entries (a$i$j,b$i$j) is the product of the two       *)
(* embedded matrices, in both orders.                                        *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_GROUP_FRAME_EMBEDDINGS = prove
 (`!k:A ring.
     group_frame
       (general_linear_group(adele_ring k):((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       (general_linear_group(infinite_adele_ring k)) (general_linear_group
         (finite_adele_ring(ring_of_integers k)))
       (ring_matrix_map FST) (ring_matrix_map SND)
       (arch_gl_embedding k) (finite_gl_embedding k)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `arch_gl_embedding (k:A ring) =
    (\a:((A->complex)->complex)^2^2. lambda i j.
        (a$i$j,
         (ring_matrix_1 (finite_adele_ring(ring_of_integers
           k)):((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)$i$j)) /\
    finite_gl_embedding k =
    (\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. lambda i j.
        ((ring_matrix_1 (infinite_adele_ring
          k):((A->complex)->complex)^2^2)$i$j,b$i$j))`
  (fun th -> REWRITE_TAC[th; GROUP_FRAME_GENERAL_LINEAR_ADELE]) THEN
  REWRITE_TAC[FUN_EQ_THM; arch_gl_embedding; finite_gl_embedding] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_1]);;

let ADELE_GL2_PAIR_EMBEDDINGS = prove
 (`!(k:A ring) (a:((A->complex)->complex)^2^2) (b:((A->bool)->(num->A->bool)#
   (num->A->bool)->bool)^2^2).
     a IN group_carrier (general_linear_group(infinite_adele_ring k)) /\ b IN
       group_carrier (general_linear_group (finite_adele_ring(ring_of_integers
         k)))
     ==> arch_gl_embedding k a IN group_carrier
       (general_linear_group(adele_ring k)) /\
         finite_gl_embedding k b IN group_carrier
           (general_linear_group(adele_ring k)) /\
         ((lambda i j. (a$i$j,b$i$j)):(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
             group_carrier (general_linear_group(adele_ring k)) /\
         (lambda i j. (a$i$j,b$i$j)) =
         ring_matrix_mul (adele_ring k)
           (finite_gl_embedding k b) (arch_gl_embedding k a) /\
         (lambda i j. (a$i$j,b$i$j)) =
         ring_matrix_mul (adele_ring k)
           (arch_gl_embedding k a) (finite_gl_embedding k b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ADELE_GL2_GROUP_FRAME_EMBEDDINGS) THEN
  REWRITE_TAC[adele_ring] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `arch_gl_embedding (k:A
      ring):((A->complex)->complex)^2^2->(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `finite_gl_embedding (k:A ring):((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2->(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `a:((A->complex)->complex)^2^2`; `b:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2`]
   GROUP_FRAME_GENERAL_LINEAR_PROD_RING_MUL_I_J) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (prod_ring (infinite_adele_ring (k:A ring))
                 (finite_adele_ring(ring_of_integers
                   k))):((((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->
                       bool))^2^2)group`;
    `general_linear_group(infinite_adele_ring (k:A
      ring)):(((A->complex)->complex)^2^2)group`;
    `general_linear_group(finite_adele_ring(ring_of_integers (k:A ring)))
     :(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group`;
    `ring_matrix_map FST:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->
        complex)^2^2`;
    `ring_matrix_map SND:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->bool)->
        (num->A->bool)# (num->A->bool)->bool)^2^2`;
    `arch_gl_embedding (k:A
      ring):((A->complex)->complex)^2^2->(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `finite_gl_embedding (k:A ring):((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2->(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `a:((A->complex)->complex)^2^2`; `b:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2`]
   GROUP_FRAME_COMM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  ASM_REWRITE_TAC[]);;

let ADELE_GL2_EMBEDDINGS_IN = prove
 (`!k:A ring.
     (!a:((A->complex)->complex)^2^2. a IN group_carrier
       (general_linear_group(infinite_adele_ring k)) ==> arch_gl_embedding k a
         IN group_carrier (general_linear_group(adele_ring k))) /\
     (!b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. b IN
       group_carrier (general_linear_group (finite_adele_ring(ring_of_integers
         k))) ==> finite_gl_embedding k b IN group_carrier
           (general_linear_group(adele_ring k)))`,
  GEN_TAC THEN
  MP_TAC(MATCH_MP GROUP_FRAME_CLAUSES
   (ISPEC `k:A ring` ADELE_GL2_GROUP_FRAME_EMBEDDINGS)) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The components of a matrix of pairs, products in a general linear group   *)
(* written with ring_matrix_mul, integrals of functions that agree on the    *)
(* carrier.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_PAIR_COMPONENTS = prove
 (`!(a:A^N^M) (b:B^N^M).
        (lambda i j. FST(((lambda i j. (a$i$j,b$i$j)):(A#B)^N^M)$i$j)) = a /\
        (lambda i j. SND(((lambda i j. (a$i$j,b$i$j)):(A#B)^N^M)$i$j)) = b`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

let GENERAL_LINEAR_GROUP_MUL_IN = prove
 (`!(r:A ring) (x:A^N^N) y.
        x IN group_carrier(general_linear_group r) /\
        y IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r x y IN group_carrier(general_linear_group r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

let GENERAL_LINEAR_GROUP_MUL_ASSOC = prove
 (`!(r:A ring) (x:A^N^N) y z.
        x IN group_carrier(general_linear_group r) /\
        y IN group_carrier(general_linear_group r) /\
        z IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r x (ring_matrix_mul r y z) =
            ring_matrix_mul r (ring_matrix_mul r x y) z`,
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN ASM_REWRITE_TAC[]);;

let MEASURE_INTEGRAL_EQ_ON_CARRIER = prove
 (`!m (f:A->real^N) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o MATCH_MP MEASURE_INTEGRAL_EQ_ON));;

(* ------------------------------------------------------------------------- *)
(* Unit factorizations: the function cut off outside GL2 of the adeles is a  *)
(* factorizable test function of the tree, so the function is continuous     *)
(* and vanishes off a compact set (FLT/cuspcyclic.ml).                       *)
(* ------------------------------------------------------------------------- *)

let STF_UNIT_FACT_FACTORIZABLE = prove
 (`!(k:A ring) s f fa ff fs.
     is_unit_factorization k s f fa ff fs
     ==> is_factorizable_test_fn k
          (\g. if g IN group_carrier (general_linear_group(adele_ring k)) then
            f g else Cx(&0))`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `s:(A->bool)->bool`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`; `ffn:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  REWRITE_TAC[is_unit_factorization] THEN STRIP_TAC THEN
  REWRITE_TAC[is_factorizable_test_fn] THEN
  MAP_EVERY EXISTS_TAC
   [`fa:((A->complex)->complex)^2^2->complex`; `ffn:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2->complex`] THEN
  ASM_SIMP_TAC[]);;

let STF_UNIT_FACT_CONTINUOUS_COMPACT = prove
 (`!(k:A ring) s f fa ff fs.
     number_field k /\ is_unit_factorization k s f fa ff fs
     ==> continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),euclidean) f /\
         ?cpt. compact_in (general_linear_topology (adele_ring k)
           (adele_topology k)) cpt /\
               !z. z IN group_carrier (general_linear_group(adele_ring k)) /\
                 ~(z IN cpt) ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP STF_UNIT_FACT_FACTORIZABLE) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. if g IN
        group_carrier (general_linear_group(adele_ring k)) then
          (f:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) g
              else Cx(&0)`]
   IS_FACTORIZABLE_TEST_FN_CONTINUOUS_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
       STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. if g IN
         group_carrier (general_linear_group(adele_ring k)) then
           (f:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) g
               else Cx(&0)` THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN SIMP_TAC[];
    EXISTS_TAC `cpt:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
        ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN STRIP_TAC
        THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
        ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of conv_op k f v at a point of GL2 of the adeles, for f     *)
(* continuous and 0 off a compact set and v continuous: continuous,          *)
(* integrable. (General lemma.)                                              *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_CONVOLUTION_INTEGRAND = prove
 (`!(G:A group) top m (f:A->complex) (v:A->complex) cpt x.
     haar_measure G top m /\
     continuous_map (top,euclidean) f /\
     compact_in top cpt /\
     (!z. z IN group_carrier G /\ ~(z IN cpt) ==> f z = Cx(&0)) /\
     continuous_map (top,euclidean) v /\
     x IN group_carrier G
     ==> continuous_map (top,euclidean) (\y. v(group_mul G x y) * f y) /\
         measure_integrable m (\y. v(group_mul G x y) * f y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group (G:A group) top` ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`;
                   `euclidean:complex topology`; `v:A->complex`; `x:A`]
      CONTINUOUS_MAP_GROUP_TRANSLATES_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`; `cpt:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
    THEN DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The Haar measures of this file: the measure of GL2 of the adeles that     *)
(* conv_op and cbd_convolution choose, arch_haar_gl2 k, and a Haar measure   *)
(* mf of GL2 of the finite adeles, with the constant c of Fubini             *)
(* (ADELE_GL_HAAR_INTEGRAL_FUBINI) for these three.                          *)
(* ------------------------------------------------------------------------- *)

let STF_HAAR_ADELE_GL2 = prove
 (`!k:A ring.
     number_field k
     ==> haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k)) ((@m.
         haar_measure (general_linear_group(adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k))
             m):((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->
                 bool))^2^2)measure_space) /\
         measure_carrier ((@m. haar_measure (general_linear_group(adele_ring
           k)) (general_linear_topology (adele_ring k) (adele_topology k))
             m):((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->
                 bool))^2^2)measure_space) = group_carrier
                   (general_linear_group(adele_ring k))`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o
      MATCH_MP HAAR_MEASURE_CARRIER_BOREL_COMPACT)]);;

let STF_HAAR_FUBINI = prove
 (`!k:A ring.
     number_field k
     ==> haar_measure (general_linear_group(infinite_adele_ring k))
       (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k)) (arch_haar_gl2 k) /\
         measure_carrier (arch_haar_gl2 k) = group_carrier
           (general_linear_group(infinite_adele_ring k)) /\
         ?(mf:(((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)^2^2)measure_space) c.
            haar_measure (general_linear_group
              (finite_adele_ring(ring_of_integers k))) (general_linear_topology
                (finite_adele_ring(ring_of_integers k))
                  (finite_adele_topology(ring_of_integers k))) mf /\
            measure_carrier mf = group_carrier (general_linear_group
              (finite_adele_ring(ring_of_integers k))) /\
            &0 < c /\
            !h:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex.
               borel_measurable_map (general_linear_topology (adele_ring k)
                 (adele_topology k),euclidean) h /\
               measure_integrable ((@m. haar_measure
                 (general_linear_group(adele_ring k)) (general_linear_topology
                   (adele_ring k) (adele_topology k)) m)) h
               ==> measure_integrable mf
                     (\b. measure_integral (arch_haar_gl2 k)
                            (\a. h(lambda i j. (a$i$j,b$i$j)))) /\
                   measure_integral ((@m. haar_measure
                     (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k) (adele_topology
                         k)) m)) h =
                   Cx c * measure_integral mf
                            (\b. measure_integral (arch_haar_gl2 k)
                                   (\a. h(lambda i j. (a$i$j,b$i$j))))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(infinite_adele_ring k))
     (general_linear_topology (infinite_adele_ring k) (infinite_adele_topology
       k)) (arch_haar_gl2 (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[arch_haar_gl2] THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring`
    (INST_TYPE [`:2`,`:N`] EXISTS_HAAR_MEASURE_GL_FINITE_ADELE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mf:(((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2)measure_space`) THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(CONJUNCT1(MATCH_MP HAAR_MEASURE_CARRIER_BOREL_COMPACT th))
    with Failure _ -> ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `mf:(((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2)measure_space` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
       m):((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
           `arch_haar_gl2 (k:A ring)`;
    `mf:(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)measure_space`]
      ADELE_GL_HAAR_INTEGRAL_FUBINI) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* What the proofs of this file use of a member of a class space: it is      *)
(* continuous, it is 0 off GL2 of the adeles, and the archimedean algebra    *)
(* acts on it by the character of the table.                                 *)
(* ------------------------------------------------------------------------- *)

let STF_CLASS_SPACE_MEMBER = prove
 (`!(k:A ring) s0 xc lev s chis ev chi cht (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
     v IN cbd_class_space k s0 xc lev s chis (ev,chi,cht)
     ==> continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),euclidean) v /\
         (!g. ~(g IN group_carrier (general_linear_group(adele_ring k))) ==> v
           g = Cx(&0)) /\
         (!fa. fa IN cbd_arch_algebra k chis
               ==> cbd_arch_conv k fa v = (\g. cht fa * v g))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `?ev1 ev2 ev3.
      (ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)) =
      (ev1,ev2,ev3)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_class_space; production_pins_of;
                  isotypic_cusp_form_at; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* STF_CLASS_ARCH_FACTOR: on a class space with archimedean character cht,   *)
(* conv_op of a function with a unit factorization (fa,ff,fs) over s1 is     *)
(* cht fa times a function t that depends on s1 and fs only. Proof: Fubini   *)
(* for the Haar measure (ADELE_GL_HAAR_INTEGRAL_FUBINI): the inner integral, *)
(* over the infinite part a of y = (a,b), of v(x * y) * f y is ff b times    *)
(* cbd_arch_conv k fa v at the point x * finite_gl_embedding k b, which is   *)
(* cht fa * v(x * finite_gl_embedding k b) by the last clause of the class   *)
(* space; and ff b is given by s1 and fs on GL2 of the finite adeles.        *)
(* ------------------------------------------------------------------------- *)

let STF_CLASS_ARCH_FACTOR = prove
 (`!(k:A ring) s0 xc lev s ev chi cht s1 fs (v:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
     number_field k /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,cht)
     ==> ?t. !f fa ff.
                is_unit_factorization k s1 f fa ff fs /\
                fa IN cbd_arch_algebra k (cbd_ktypes k)
                ==> !x. x IN group_carrier (general_linear_group(adele_ring k))
                  ==> conv_op k f v x = cht fa * t x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cls"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_HAAR_FUBINI) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `mf:(((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2)measure_space` (X_CHOOSE_THEN `c:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fub")))))))) THEN
  EXISTS_TAC
   `\x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx c *
       measure_integral (mf:(((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)^2^2)measure_space)
      (\b. (v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
             (ring_matrix_mul (adele_ring k) x (finite_gl_embedding k b)) *
           (if !p. prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
                   ==> (lambda i j. (b$i$j) p) IN local_integral_set k p
            then cproduct s1
                  (\p.
                    (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                      complex) p
                         (lambda i j. (b$i$j) p))
            else Cx(&0)))` THEN
  MAP_EVERY X_GEN_TAC
   [`f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
       `fa:((A->complex)->complex)^2^2->complex`;
         `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`]
           THEN
  STRIP_TAC THEN X_GEN_TAC `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`; `ffn:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
   STF_UNIT_FACT_CONTINUOUS_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
       STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
       `general_linear_topology (adele_ring k) (adele_topology
         k):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `(@m. haar_measure (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k))
        m):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
            `f:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
                `v:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
                    complex`;
    `cpt:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
        `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   HAAR_MEASURE_CONVOLUTION_INTEGRAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "u4")
     (CONJUNCTS_THEN2 (LABEL_TAC "u5") (LABEL_TAC "u6")))))) THEN
  (* Fubini for the integrand of conv_op k f v at x. *)
  USE_THEN "fub" (MP_TAC o SPEC
   `\y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
       (v:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
           complex)(group_mul (general_linear_group(adele_ring k)) x y) * f y`)
             THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[conv_op; right_convolution] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(i1:complex) = a * i2 ==> c * i1 = a * c * i2`) THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    DISCH_TAC THEN
  SUBGOAL_THEN `finite_gl_embedding (k:A ring) (b:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2) IN group_carrier
      (general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ADELE_GL2_EMBEDDINGS_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (finite_gl_embedding k (b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)) IN group_carrier
          (general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral (arch_haar_gl2 (k:A ring))
     (\a:((A->complex)->complex)^2^2. (ffn:((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2->complex) b *
          ((v:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k) x (finite_gl_embedding k b))
               (arch_gl_embedding k a)) * fa a))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:((A->complex)->complex)^2^2`;
      `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
      ADELE_GL2_PAIR_EMBEDDINGS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)))) THEN
    USE_THEN "u6" (MP_TAC o SPEC
     `(lambda i j.
       ((a:((A->complex)->complex)^2^2)$i$j,(b:((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)^2^2)$i$j)):(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_MATRIX_PAIR_COMPONENTS] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `finite_gl_embedding (k:A ring) (b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)`;
      `arch_gl_embedding (k:A ring) (a:((A->complex)->complex)^2^2)`]
     GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  USE_THEN "cls" (MP_TAC o SPEC `fa:((A->complex)->complex)^2^2->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM
   `ring_matrix_mul (adele_ring (k:A ring)) (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (finite_gl_embedding k (b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2))`) THEN
  REWRITE_TAC[cbd_arch_conv] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(p:complex) = q ==> p * a * w = a * w * q`) THEN
  COND_CASES_TAC THENL
   [REMOVE_THEN "u4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "u5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; GSYM CONJ_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Test functions are continuous with compact support and finite sums of     *)
(* factorizable test functions of the tree.                                  *)
(* ------------------------------------------------------------------------- *)

(* A finite sum of continuous functions each of which vanishes off a         *)
(* compact set.                                                              *)

let CONTINUOUS_COMPACT_SUPPORT_VSUM = prove
 (`!(top:A topology) (m:num) (fj:num->A->complex).
     (!j. j < m
          ==> continuous_map (top,euclidean) (fj j) /\
              (?c. compact_in top c /\ !g. ~(g IN c) ==> fj j g = Cx(&0)))
     ==> continuous_map (top,euclidean) (\g. vsum {j | j < m} (\j. fj j g)) /\
         (?c. compact_in top c /\
              !g. ~(g IN c) ==> vsum {j | j < m} (\j. fj j g) = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; ETA_AX] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?cj. !j. j < m
             ==> compact_in (top:A topology) (cj j) /\
                 !g. ~(g IN cj j) ==> (fj:num->A->complex) j g = Cx(&0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `UNIONS (IMAGE (cj:num->A->bool) {j | j < m})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `y:A` THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN ASM_MESON_TAC[]]);;

let STF_TEST_FN_CONTINUOUS_COMPACT = prove
 (`!(k:A ring) chis lev s1 f.
     cbd_test_fn k chis lev s1 f
     ==> continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),euclidean) f /\
         (?cpt. compact_in (general_linear_topology (adele_ring k)
           (adele_topology k)) cpt /\
                !pt. ~(pt IN cpt) ==> f pt = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_test_fn] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
    `fj:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_COMPACT_SUPPORT_VSUM THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
  ASM_REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[]);;

let STF_TEST_FN_ABOVE_CONTINUOUS_COMPACT = prove
 (`!(k:A ring) (l:B ring) h chis lev s1 ph.
     cbd_test_fn_above (k,l) h chis lev s1 ph
     ==> continuous_map
          (general_linear_topology (adele_ring l) (adele_topology l),
           euclidean) ph /\
         (?cpt. compact_in
                 (general_linear_topology (adele_ring l) (adele_topology l))
                 cpt /\
                !pt. ~(pt IN cpt) ==> ph pt = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_test_fn_above] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
    `pj:num->(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_COMPACT_SUPPORT_VSUM THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
  ASM_REWRITE_TAC[cbd_pure_test_fn_above] THEN SIMP_TAC[]);;

let STF_PURE_TEST_FN_FACTORIZABLE = prove
 (`!(k:A ring) chis lev s f.
     cbd_pure_test_fn k chis lev s f ==> is_factorizable_test_fn k f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
       STRIP_ASSUME_TAC)
   (MP_TAC o CONJUNCT2)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`fa:((A->complex)->complex)^2^2->complex`; `ffn:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[is_unit_factorization] THEN STRIP_TAC THEN
  REWRITE_TAC[is_factorizable_test_fn] THEN
  MAP_EVERY EXISTS_TAC [`fa:((A->complex)->complex)^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN ASM SET_TAC[]);;

let STF_TEST_FN_FACTORIZABLE = prove
 (`!(k:A ring) chis lev s1 f.
     number_field k /\ cbd_test_fn k chis lev s1 f
     ==> (?(m:num) fj.
            (!j. j < m ==> is_factorizable_test_fn k (fj j)) /\
            f = (\x. vsum {j | j < m} (\j. fj j x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_test_fn] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MESON_TAC[STF_PURE_TEST_FN_FACTORIZABLE]);;

(* ------------------------------------------------------------------------- *)
(* conv_op: translation invariance of the Haar integral (twin of             *)
(* HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE of FLT/cbd_real_twistedorb.ml,       *)
(* which is not in the closure of this file), a group identity, invariance   *)
(* of conv_op k f v under a group that leaves f invariant, linearity in f,   *)
(* and R(f1 * f2) = R(f1) R(f2).                                             *)
(* ------------------------------------------------------------------------- *)

let STF_HAAR_INTEGRAL_LEFT_TRANSLATE = prove
 (`!(G:A group) top m (f:A->real^N) a.
     haar_measure G top m /\ a IN group_carrier G
     ==> measure_integral m (\x. f(group_mul G a x)) = measure_integral m f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; left_invariant_measure] THEN
  STRIP_TAC THEN MATCH_MP_TAC MEASURE_INTEGRAL_PUSHFORWARD_EQ_SELF THEN
  EXISTS_TAC `group_carrier (G:A group)` THEN
  ASM_SIMP_TAC[GROUP_MUL; ETA_AX]);;

let STF_GROUP_INV_MUL_MUL = GROUP_RULE
 `!G (x:A) y.
     x IN group_carrier G /\ y IN group_carrier G
     ==> group_mul G (group_inv G (group_mul G y x)) y = group_inv G x`;;

let STF_CONV_OP_INVARIANT = prove
 (`!(k:A ring) lev (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
     number_field k /\ lev subgroup_of (general_linear_group(adele_ring k)) /\
     is_bi_invariant_under k lev f
     ==> (!x y. x IN group_carrier (general_linear_group(adele_ring k)) /\ y IN
       lev
                ==> conv_op k f v((ring_matrix_mul (adele_ring k) x y)) =
                    conv_op k f v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
          THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  SUBGOAL_THEN
   `(y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
       (general_linear_group(adele_ring k)) /\ group_inv
         (general_linear_group(adele_ring k)) y IN lev`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[subgroup_of; SUBSET]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring (k:A ring))
    (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) y IN group_carrier
        (general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[conv_op] THEN ASM_REWRITE_TAC[right_convolution] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
       `general_linear_topology (adele_ring k) (adele_topology
         k):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `(@m. haar_measure (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k))
        m):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
    `\w:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        (v:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
            complex)(group_mul (general_linear_group(adele_ring k)) x w) *
             f(group_mul (general_linear_group(adele_ring k)) (group_inv
               (general_linear_group(adele_ring k)) y) w)`;
    `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   STF_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
   (MESON[] `(t1:complex) = t2 ==> l = t1 /\ t2 = r ==> l = r`) th)) THEN
  CONJ_TAC THEN MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
                 GROUP_MUL_LID];
    AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_bi_invariant_under]) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`group_inv (general_linear_group(adele_ring k))
       (y:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
           `z:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
    ASM_SIMP_TAC[]]);;

let STF_CONV_OP_VSUM = prove
 (`!(k:A ring) (m:num) (fj:num->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) v.
     number_field k /\
     (!j. j < m
          ==> continuous_map (general_linear_topology (adele_ring k)
            (adele_topology k),euclidean) (fj j) /\
              (?cpt. compact_in (general_linear_topology (adele_ring k)
                (adele_topology k)) cpt /\
                     !g. ~(g IN cpt) ==> fj j g = Cx(&0))) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),euclidean) v
     ==> conv_op k (\g. vsum {j | j < m} (\j. fj j g)) v =
         (\g. vsum {j | j < m} (\j. conv_op k (fj j) v g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `gx:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      REWRITE_TAC[conv_op] THEN
  COND_CASES_TAC THENL
   [ALL_TAC; REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]] THEN
  REWRITE_TAC[right_convolution] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  MP_TAC(ISPECL
   [`(@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
       m):((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
    `\(j:num) (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        (v:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
            complex)(group_mul (general_linear_group(adele_ring k)) gx x) * fj
              j x`;
    `{j:num | j < m}`]
   MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `cj:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
         STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
         `general_linear_topology (adele_ring k) (adele_topology
           k):((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `(@m. haar_measure (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k))
          m):((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->
              bool))^2^2)measure_space`; `(fj:num->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                  j`;
      `v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
          `cj:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
              `gx:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     HAAR_MEASURE_CONVOLUTION_INTEGRAND) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT]]);;

(* ------------------------------------------------------------------------- *)
(* STF_CONVOLUTION_CONV_OP: R(f1 * f2) = R(f1) R(f2) for continuous f1, f2   *)
(* with compact support and continuous v. From the tree: R(f1)(R(f2) v) is   *)
(* an iterated right convolution (FLT/convcomm.ml) that equals the           *)
(* right convolution of v with y |-> INT f1(y * x) * f2(x^-1) dx             *)
(* (FLT/spectralconv.ml); this function is cbd_convolution k f1 f2 on        *)
(* GL2 of the adeles by the left invariance of the Haar measure.             *)
(* ------------------------------------------------------------------------- *)

let STF_CONVOLUTION_CONV_OP = prove
 (`!(k:A ring) (f1:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (f2:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
         (v:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
     number_field k /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),euclidean) f1 /\
     (?cpt. compact_in (general_linear_topology (adele_ring k) (adele_topology
       k)) cpt /\
            !pt. ~(pt IN cpt) ==> f1 pt = Cx(&0)) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),euclidean) f2 /\
     (?cpt. compact_in (general_linear_topology (adele_ring k) (adele_topology
       k)) cpt /\
            !pt. ~(pt IN cpt) ==> f2 pt = Cx(&0)) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),euclidean) v
     ==> conv_op k (cbd_convolution k f1 f2) v =
         conv_op k f1 (conv_op k f2 v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
       STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c2:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
           STRIP_ASSUME_TAC)
          ASSUME_TAC))))) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gx:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ASM_CASES_TAC `(gx:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring k))` THENL
   [ALL_TAC; ASM_REWRITE_TAC[conv_op]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  SUBGOAL_THEN `hausdorff_space (general_linear_topology (adele_ring k)
    (adele_topology k):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)`
        ASSUME_TAC THENL
   [MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f2:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
       `f1:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
           `v:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `gx:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
        CONV_OP_CONV_OP_EQ_RIGHT_CONVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
       m):((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
           `v:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `f2:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
        `f1:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
            `gx:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   RIGHT_CONV_RIGHT_CONV_COMP_INV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC COMPACT_IN_CLOSURE_OF_SUPPORT THENL
     [EXISTS_TAC `c2:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; EXISTS_TAC
         `c1:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[conv_op] THEN ASM_REWRITE_TAC[right_convolution] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN
  ASM_REWRITE_TAC[cbd_convolution] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
       `general_linear_topology (adele_ring k) (adele_topology
         k):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `(@m. haar_measure (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k))
        m):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
    `\z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        (f1:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) z *
             (f2:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
               (ring_matrix_mul (adele_ring k) (group_inv
                 (general_linear_group(adele_ring k)) z)
                  (y:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`;
    `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   STF_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  MATCH_MP_TAC STF_GROUP_INV_MUL_MUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A test function is bi-invariant under its level; conv_op of a continuous  *)
(* function with compact support keeps the continuous members                *)
(* (CONV_OP_IN_CONT_MEMBER_SUBMODULE of FLT/spectralcuspliftconv.ml).        *)
(* ------------------------------------------------------------------------- *)

let STF_TEST_FN_BI_INVARIANT = prove
 (`!(k:A ring) chis lev s1 (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
     cbd_test_fn k chis lev s1 f ==> is_bi_invariant_under k lev f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_test_fn; cbd_pure_test_fn] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
    `fj:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  REWRITE_TAC[is_bi_invariant_under] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[is_bi_invariant_under] THEN ASM_SMT_TAC[]);;

let STF_CONV_OP_CONT_MEMBER = prove
 (`!(k:A ring) alpha beta s0 xc md (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) v.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),euclidean) f /\
     (?cpt. compact_in (general_linear_topology (adele_ring k) (adele_topology
       k)) cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     v IN (cbd_cont_members k s0 xc)
     ==> conv_op k f v IN (cbd_cont_members k s0 xc)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cont_members; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONV_OP_IN_CONT_MEMBER_SUBMODULE THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[hecke_character]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `cpt:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[conv_op] THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* STF_FLAT_ANNIHILATED (from GPS_FLAT_FLAT of gp1) and the extension of a   *)
(* unit factorization to a larger finite set of primes (STF_UNIT_FACT_       *)
(* EXTEND): the new components are the indicators of the integral groups.    *)
(* ------------------------------------------------------------------------- *)

let STF_FLAT_ANNIHILATED = stf_testfn_prove
 (`!(k:A ring) a md (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
     number_field k /\
     (!x. ~(x IN group_carrier (general_linear_group(adele_ring k))) ==> f x =
       Cx(&0)) /\
     cbd_annihilated k a md f
     ==> cbd_annihilated k a md (spectrum_flat k md f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_annihilated] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `md:real`; `f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
      GPS_FLAT_FLAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The indicator of an open, closed and compact set is locally constant and  *)
(* vanishes off a compact set.                                               *)

let CLOPEN_COMPACT_INDICATOR = prove
 (`!(top:A topology) u.
     open_in top u /\ closed_in top u /\ compact_in top u
     ==> (!g. g IN topspace top
              ==> ?v. open_in top v /\ g IN v /\
                      !h. h IN v
                          ==> (if h IN u then Cx(&1) else Cx(&0)) =
                              (if g IN u then Cx(&1) else Cx(&0))) /\
         (?c. compact_in top c /\
              !g. g IN topspace top /\ ~(g IN c)
                  ==> (if g IN u then Cx(&1) else Cx(&0)) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(y:A) IN u` THENL
     [EXISTS_TAC `u:A->bool` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `topspace top DIFF (u:A->bool)` THEN
      ASM_SIMP_TAC[IN_DIFF] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [closed_in]) THEN
      SIMP_TAC[]];
    EXISTS_TAC `u:A->bool` THEN ASM_SIMP_TAC[]]);;

let STF_LOCAL_INDICATOR_TEST_FN = prove
 (`!(k:A ring) p (u:((num->A->bool)#(num->A->bool)->bool)^2^2->bool).
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)}) /\
     compact_in (general_linear_topology (fraction_ring(adic_completion_ring
       (ring_of_integers k) p)) (adic_completion_field_topology
         (ring_of_integers k) p)) u /\ open_in (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p)) u
     ==> is_local_test_fn k p (\x. if x IN u then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `closed_in (general_linear_topology
    (fraction_ring(adic_completion_ring (ring_of_integers k) p))
      (adic_completion_field_topology (ring_of_integers k) p))
        (u:((num->A->bool)#(num->A->bool)->bool)^2^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC
      HAUSDORFF_SPACE_GENERAL_LINEAR_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC CLOPEN_COMPACT_INDICATOR THEN ASM_REWRITE_TAC[]);;

let STF_LOCAL_UNIT_TEST_FN = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})
     ==> is_local_test_fn k p
          (\x. if x IN local_integral_set k p then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC STF_LOCAL_INDICATOR_TEST_FN THEN
  ASM_SIMP_TAC[COMPACT_OPEN_LOCAL_INTEGRAL_SET]);;

let STF_UNIT_FACT_EXTEND = prove
 (`!(k:A ring) s s1 f fa ff fs fs1.
     number_field k /\ FINITE s1 /\ s SUBSET s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     is_unit_factorization k s f fa ff fs /\
     (!p. p IN s ==> fs1 p = fs p) /\
     (!p x. p IN s1 /\ ~(p IN s)
            ==> fs1 p x = (if x IN local_integral_set k p then Cx(&1)
                           else Cx(&0)))
     ==> is_unit_factorization k s1 f fa ff fs1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
     (CONJUNCTS_THEN2 MP_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "old") (LABEL_TAC "new"))))))) THEN
  REWRITE_TAC[is_unit_factorization] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "u3") (CONJUNCTS_THEN2 (LABEL_TAC "u4")
     (CONJUNCTS_THEN2 (LABEL_TAC "u5") (LABEL_TAC "u6")))))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(p:A->bool) IN s` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p =
      (\x. if x IN local_integral_set k p then Cx(&1) else Cx(&0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN
      USE_THEN "new" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    MATCH_MP_TAC STF_LOCAL_UNIT_TEST_FN THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    X_GEN_TAC `gf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      STRIP_TAC THEN
    ASM_CASES_TAC
     `!p. p IN s1 /\ ~(p IN s)
          ==> (lambda i j. ((gf:((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)^2^2)$i$j) p) IN local_integral_set k p`
    THENL
     [TRANS_TAC EQ_TRANS
       `cproduct s (\p.
         (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
                          (lambda i j. ((gf:((A->bool)->(num->A->bool)#
                            (num->A->bool)->bool)^2^2)$i$j) p))` THEN
      CONJ_TAC THENL
       [REMOVE_THEN "u4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
        ASM_CASES_TAC `(p:A->bool) IN s1` THEN ASM_SIMP_TAC[];
        CONV_TAC SYM_CONV THEN
        TRANS_TAC EQ_TRANS
         `cproduct s (\p.
           (fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
             p
                            (lambda i j. ((gf:((A->bool)->(num->A->bool)#
                              (num->A->bool)->bool)^2^2)$i$j) p))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CPRODUCT_SUPERSET THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
          USE_THEN "new" (fun th -> ASM_SIMP_TAC[th]);
          MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN
          DISCH_TAC THEN REWRITE_TAC[] THEN
          USE_THEN "old" (fun th -> ASM_SIMP_TAC[th])]];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
      REWRITE_TAC[NOT_IMP] THEN
      DISCH_THEN(X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC(MESON[]
       `(a:complex) = Cx(&0) /\ b = Cx(&0) ==> a = b`) THEN
      CONJ_TAC THENL
       [REMOVE_THEN "u5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `p0:A->bool` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "pr" (MP_TAC o SPEC `p0:A->bool`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[RING_OF_INTEGERS];
        ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN EXISTS_TAC `p0:A->bool` THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "new" (fun th -> ASM_SIMP_TAC[th])]];
    X_GEN_TAC `gf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "u5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `p0:A->bool` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finite linear combinations of archimedean test factors are archimedean    *)
(* test factors. These six lemmas are the local lemmas ARCHFAM_LINCOMB_457,  *)
(* LEMMA_AVOID_458, LEMMA_OP_458, LEMMA_ZERO_458, LEMMA_LC_458,              *)
(* LEMMA_SUM_458 of the proof of                                             *)
(* IS_FACTORIZABLE_TEST_FN_SUM_MUL_COMP_MUL_MUL of FLT/spectralconv.ml,      *)
(* copied and bound at top level under new names; the variables g, g0, S, D  *)
(* of the tree text are renamed em, em0, fam, dn (g and S are constants in   *)
(* other parts of the tree).                                                 *)
(* ------------------------------------------------------------------------- *)

let ARCH_TEST_FAMILY_LINEAR_COMBINATION = prove
 (`!(top:A topology) (lin:A->A->real->A) (cu:A->bool)
    (f1:A->complex) (f2:A->complex) (a:complex).
     (!x u. x IN topspace top /\ cu u
            ==> ?e. &0 < e /\ !s. abs s < e ==> lin x u s IN topspace top) /\
     (?d. f1 IN d /\
          !q. q IN d
              ==> continuous_map (top,euclidean) q /\
                  !u. cu u
                      ==> (!x. x IN topspace top
                               ==> (\t:real^1. q(lin x u (drop t)))
                                   differentiable (at (lift(&0)))) /\
                          (\x. vector_derivative
                                 (\t:real^1. q(lin x u (drop t)))
                                 (at (lift(&0)))) IN d) /\
     (?d. f2 IN d /\
          !q. q IN d
              ==> continuous_map (top,euclidean) q /\
                  !u. cu u
                      ==> (!x. x IN topspace top
                               ==> (\t:real^1. q(lin x u (drop t)))
                                   differentiable (at (lift(&0)))) /\
                          (\x. vector_derivative
                                 (\t:real^1. q(lin x u (drop t)))
                                 (at (lift(&0)))) IN d)
     ==> ?d. (\x. a * f1 x + f2 x) IN d /\
             !q. q IN d
                 ==> continuous_map (top,euclidean) q /\
                     !u. cu u
                         ==> (!x. x IN topspace top
                                  ==> (\t:real^1. q(lin x u (drop t)))
                                      differentiable (at (lift(&0)))) /\
                             (\x. vector_derivative
                                    (\t:real^1. q(lin x u (drop t)))
                                    (at (lift(&0)))) IN d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "op") (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `d1:(A->complex)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1")))
    (X_CHOOSE_THEN `d2:(A->complex)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2"))))) THEN
  EXISTS_TAC `{q:A->complex | ?q1 q2. q1 IN d1 /\ q2 IN d2 /\
                 !x. x IN topspace top ==> q x = a * q1 x + q2 x}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`f1:A->complex`; `f2:A->complex`] THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q:A->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:A->complex`
    (X_CHOOSE_THEN `q2:A->complex` STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "d1" (MP_TAC o SPEC `q1:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1")) THEN
  REMOVE_THEN "d2" (MP_TAC o SPEC `q2:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2")) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\x:A. a * (q1:A->complex) x + (q2:A->complex) x` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\x:A. a * (q1:A->complex) x) = (\z. a * z) o q1`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:complex topology` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM SUBTOPOLOGY_UNIV] THEN
    REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN2; SUBSET_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
    REWRITE_TAC[CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  X_GEN_TAC `u:A` THEN DISCH_TAC THEN
  REMOVE_THEN "e1" (MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REMOVE_THEN "e2" (MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN topspace (top:A topology)
        ==> ((\t:real^1. (q:A->complex)((lin:A->A->real->A) x u (drop t)))
             has_vector_derivative
             (a * vector_derivative
                    (\t:real^1. (q1:A->complex)(lin x (u:A) (drop t)))
                    (at (lift(&0))) +
              vector_derivative
                    (\t:real^1. (q2:A->complex)(lin x u (drop t)))
                    (at (lift(&0)))))
            (at (lift(&0)))`
  (LABEL_TAC "hd") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "op" (MP_TAC o SPECL [`x:A`; `u:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC `\t:real^1. a * (q1:A->complex)(lin (x:A) (u:A) (drop t)) +
                           (q2:A->complex)(lin x u (drop t))` THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN
      REWRITE_TAC[LIFT_NUM; DIST_0; NORM_1] THEN DISCH_TAC THEN
      BETA_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`( * ):complex->complex->complex`; `\t:real^1. (a:complex)`;
        `\t:real^1. (q1:A->complex)(lin (x:A) (u:A) (drop t))`;
        `vec 0:complex`;
        `vector_derivative
           (\t:real^1. (q1:A->complex)(lin (x:A) (u:A) (drop t)))
           (at (lift(&0)))`;
        `lift(&0)`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
      REWRITE_TAC[BILINEAR_COMPLEX_MUL; HAS_VECTOR_DERIVATIVE_CONST] THEN
      ASM_SIMP_TAC[GSYM VECTOR_DERIVATIVE_WORKS] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
      REWRITE_TAC[GSYM VECTOR_DERIVATIVE_WORKS] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "hd" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[differentiable; has_vector_derivative] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\x:A. vector_derivative
           (\t:real^1. (q1:A->complex)(lin x (u:A) (drop t)))
                           (at (lift(&0)))`;
    `\x:A. vector_derivative
            (\t:real^1. (q2:A->complex)(lin x (u:A) (drop t)))
                           (at (lift(&0)))`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_SIMP_TAC[]);;

let FINITE_FAMILY_CONTINUOUS_AVOID_ZERO = prove
 (`!(fam:C->bool) (dn:C->real->complex).
     FINITE fam /\
     (!em. em IN fam ==> ~(dn em (&0) = Cx(&0)) /\
                     (\t:real^1. dn em (drop t)) continuous at (lift(&0)))
     ==> ?d. &0 < d /\ !s em. abs s < d /\ em IN fam ==> ~(dn em s = Cx(&0))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`fam:C->bool`,`fam:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [EXISTS_TAC `&1:real` THEN REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`em0:C`; `fam:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (MP_TAC o MATCH_MP ih))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\t:real^1. (dn:C->real->complex) em0 (drop t)`;
                 `lift(&0)`; `Cx(&0)`] CONTINUOUS_AT_AVOID) THEN
  ASM_REWRITE_TAC[BETA_THM; LIFT_DROP] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (d1:real) d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  MAP_EVERY X_GEN_TAC [`s:real`; `em:C`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `lift s`) THEN
    REWRITE_TAC[DIST_LIFT; LIFT_DROP] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[]]);;

let GL_INFINITE_ADELE_LINE_IN_TOPSPACE = prove
 (`!(l:B ring) (x:((B->complex)->complex)^2^2)
      (u:((B->complex)->complex)^2^2).
     FINITE(complex_embeddings l) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
     ==> ?d. &0 < d /\
             !s. abs s < d
                 ==> ((lambda i j. RESTRICTION (complex_embeddings l)
                        (\e. (x$i$j) e + Cx s * (u$i$j) e))
                      :((B->complex)->complex)^2^2) IN
                 group_carrier(general_linear_group(infinite_adele_ring l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!(s:real) (em:B->complex) i j.
      em IN complex_embeddings l /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
      ==> ((x:((B->complex)->complex)^2^2)$i$j)
            (RESTRICTION (ring_carrier l) (cnj o em)) +
          Cx s * ((u:((B->complex)->complex)^2^2)$i$j)
            (RESTRICTION (ring_carrier l) (cnj o em)) =
          cnj((x$i$j) em + Cx s * (u$i$j) em)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ring_matrix (infinite_adele_ring l)
                   (x:((B->complex)->complex)^2^2)` THEN
    UNDISCH_TAC `!i j. (u:((B->complex)->complex)^2^2)$i$j IN
                       ring_carrier(infinite_adele_ring l)` THEN
    REWRITE_TAC[ring_matrix; INFINITE_ADELE_RING; IN_ELIM_THM;
                DIMINDEX_2] THEN
    ASM_SIMP_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:real. ring_matrix (infinite_adele_ring l)
      ((lambda i j. RESTRICTION (complex_embeddings l)
          (\e. ((x:((B->complex)->complex)^2^2)$i$j) e +
               Cx s * ((u:((B->complex)->complex)^2^2)$i$j) e))
       :((B->complex)->complex)^2^2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
    REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:real. ring_matrix_det (infinite_adele_ring l)
      ((lambda i j. RESTRICTION (complex_embeddings l)
          (\e. ((x:((B->complex)->complex)^2^2)$i$j) e +
               Cx s * ((u:((B->complex)->complex)^2^2)$i$j) e))
       :((B->complex)->complex)^2^2) =
      RESTRICTION (complex_embeddings l)
       (\e. ((x$1$1) e + Cx s * (u$1$1) e) * ((x$2$2) e + Cx s * (u$2$2) e) -
            ((x$1$2) e + Cx s * (u$1$2) e) * ((x$2$1) e + Cx s * (u$2$1) e))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP RING_MATRIX_TRACE_DET_2 o
                SPEC `s:real`) THEN
    DISCH_THEN SUBST1_TAC THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[ring_sub; INFINITE_ADELE_RING; RESTRICTION; FUN_EQ_THM;
                BETA_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!em:B->complex. em IN complex_embeddings l
      ==> ~(((x:((B->complex)->complex)^2^2)$1$1) em * (x$2$2) em -
            (x$1$2) em * (x$2$1) em = Cx(&0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `em:B->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`infinite_adele_ring l:((B->complex)->complex)ring`;
                   `x:((B->complex)->complex)^2^2`]
                    RING_MATRIX_TRACE_DET_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    UNDISCH_TAC `ring_unit (infinite_adele_ring l)
      (ring_matrix_det (infinite_adele_ring l)
         (x:((B->complex)->complex)^2^2))` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE; ring_sub; INFINITE_ADELE_RING;
                RESTRICTION; BETA_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `em:B->complex` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[GSYM complex_sub];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_embeddings l:(B->complex)->bool`;
   `\(em:B->complex) (s:real).
      (((x:((B->complex)->complex)^2^2)$1$1) em +
       Cx s * ((u:((B->complex)->complex)^2^2)$1$1) em) *
      ((x$2$2) em + Cx s * (u$2$2) em) -
      ((x$1$2) em + Cx s * (u$1$2) em) * ((x$2$1) em + Cx s * (u$2$1) em)`]
   FINITE_FAMILY_CONTINUOUS_AVOID_ZERO) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `em:B->complex` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN ASM_SIMP_TAC[];
      REPEAT((MATCH_MP_TAC CONTINUOUS_SUB ORELSE
              MATCH_MP_TAC CONTINUOUS_ADD ORELSE
              MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL) THEN CONJ_TAC) THEN
      REWRITE_TAC[CONTINUOUS_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_CX_DROP THEN REWRITE_TAC[CONTINUOUS_AT_ID]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  REWRITE_TAC[RING_UNIT_INFINITE_ADELE; RING_MATRIX_DET] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_MATRIX_DET]; ALL_TAC] THEN
  X_GEN_TAC `em:B->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; BETA_THM] THEN ASM_SIMP_TAC[]);;

let IS_ARCH_TEST_FACTOR_ZERO = prove
 (`!l:B ring.
     is_arch_test_factor l (\x:((B->complex)->complex)^2^2. Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[is_arch_test_factor; LET_DEF; LET_END_DEF] THEN
  BETA_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `{\x:((B->complex)->complex)^2^2. Cx(&0)}` THEN
    REWRITE_TAC[IN_SING] THEN
    X_GEN_TAC `q:((B->complex)->complex)^2^2->complex` THEN
    DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                DIFFERENTIABLE_CONST; VECTOR_DERIVATIVE_CONST_AT;
                COMPLEX_VEC_0];
    EXISTS_TAC `{}:(((B->complex)->complex)^2^2)->bool` THEN
    REWRITE_TAC[COMPACT_IN_EMPTY; NOT_IN_EMPTY]]);;

let IS_ARCH_TEST_FACTOR_LINEAR_COMBINATION = prove
 (`!(l:B ring) (f1:((B->complex)->complex)^2^2->complex) f2 (a:complex).
     FINITE(complex_embeddings l) /\
     is_arch_test_factor l f1 /\ is_arch_test_factor l f2
     ==> is_arch_test_factor l (\x. a * f1 x + f2 x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_test_factor; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `c1:(((B->complex)->complex)^2^2)->bool`))
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `c2:(((B->complex)->complex)^2^2)->bool`)))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
       [`general_linear_topology (infinite_adele_ring l)
           (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology`;
        `\(x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2)
          (s:real).
          (lambda i j. RESTRICTION (complex_embeddings l)
             (\e. (x$i$j) e + Cx s * (u$i$j) e)):((B->complex)->complex)^2^2`;
        `\u:((B->complex)->complex)^2^2.
          !i j. u$i$j IN ring_carrier(infinite_adele_ring l)`;
        `f1:((B->complex)->complex)^2^2->complex`;
        `f2:((B->complex)->complex)^2^2->complex`; `a:complex`]
       ARCH_TEST_FAMILY_LINEAR_COMBINATION)) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GL_INFINITE_ADELE_LINE_IN_TOPSPACE THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `c1 UNION c2:(((B->complex)->complex)^2^2)->bool` THEN
    ASM_SIMP_TAC[COMPACT_IN_UNION; IN_UNION; DE_MORGAN_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING]);;

let IS_ARCH_TEST_FACTOR_VSUM = prove
 (`!(l:B ring) (h:num->((B->complex)->complex)^2^2->complex)
    (c:num->complex) n.
     FINITE(complex_embeddings l) /\
     (!i. i < n ==> is_arch_test_factor l (h i))
     ==> is_arch_test_factor l (\x. vsum {i | i < n} (\i. c i * h i x))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0;
                IS_ARCH_TEST_FACTOR_ZERO];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `{i | i < SUC n} = n INSERT {i | i < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  MATCH_MP_TAC IS_ARCH_TEST_FACTOR_LINEAR_COMBINATION THEN REWRITE_TAC[ETA_AX]
    THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* The elements of the archimedean algebra are archimedean test factors.     *)

let STF_ARCH_ALGEBRA_TEST_FACTOR = prove
 (`!(k:A ring) chis fa.
     number_field k /\ fa IN cbd_arch_algebra k chis
     ==> is_arch_test_factor k fa`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `faj:num->((A->complex)->complex)^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `faj:num->((A->complex)->complex)^2^2->complex`; `\j:num.
     Cx(&1)`; `m:num`]
   IS_ARCH_TEST_FACTOR_VSUM) THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Levels. The finite part {b | finite_gl_embedding k b IN U} of a level U   *)
(* is an open, closed and compact subgroup of GL2 of the finite adeles.      *)
(* ------------------------------------------------------------------------- *)

(* An integral finite adele lies in the ideal ball of the unit ideal, so     *)
(* the level zero group of the unit ideal lies in its level one group.       *)

let INTEGRAL_FINITE_ADELE_IN_IDEAL_BALL_CARRIER = prove
 (`!(r:A ring) (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        x IN integral_finite_adeles r
        ==> x IN finite_adele_ideal_ball r (ring_carrier r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of; SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    integral_finite_adeles r` THEN
  REWRITE_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `q:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
    `!(f:C->B) (s:C->bool) t (x:B).
       s SUBSET t ==> x IN IMAGE f s ==> x IN IMAGE f t`) THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:num->A->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`adic_completion_ring (r:A ring) q`;
                 `IMAGE (adic_completion_ring_map (r:A ring) q)
                        (ring_carrier r)`]
    RING_IDEAL_IDEAL_GENERATED) THEN
  REWRITE_TAC[ring_ideal] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`y:num->A->bool`; `ring_1(adic_completion_ring (r:A ring) q)`] o
   last o CONJUNCTS) THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`adic_completion_ring (r:A ring) q`;
                 `IMAGE (adic_completion_ring_map (r:A ring) q)
                        (ring_carrier r)`]
    IDEAL_GENERATED_SUBSET_CARRIER) THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_1; IN_IMAGE] THEN EXISTS_TAC `ring_1(r:A ring)` THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_1]);;

let FINITE_LEVEL_ZERO_SUBSET_LEVEL_ONE_CARRIER = prove
 (`!r:A ring.
        finite_level_zero r (ring_carrier r) SUBSET
        finite_level_one r (ring_carrier r)`,
  GEN_TAC THEN
  REWRITE_TAC[SUBSET; finite_level_zero; finite_level_one; IN_ELIM_THM;
              finite_level_one_matrix] THEN
  X_GEN_TAC `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC INTEGRAL_FINITE_ADELE_IN_IDEAL_BALL_CARRIER THEN
  MATCH_MP_TAC IN_SUBRING_SUB THEN
  REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING] THEN
  SIMP_TAC[IN_SUBRING_1; INTEGRAL_FINITE_ADELES_SUBRING] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[finite_level_zero_matrix]) THEN
  ASM_SIMP_TAC[ARITH]);;

let STF_LEVEL_FACTS = prove
 (`!(k:A ring) s U.
     cbd_level k s U
     ==> U subgroup_of general_linear_group(adele_ring k) /\
         U SUBSET group_carrier (general_linear_group(adele_ring k)) /\
         U SUBSET finite_adelic_gl_subgroup k /\
         (!x. x IN U
              ==> ring_matrix_map SND x IN
                  finite_level_zero (ring_of_integers k)
                    (ring_carrier(ring_of_integers k))) /\
         (?t. open_in (general_linear_topology (adele_ring k) (adele_topology
           k)) t /\
              U = t INTER finite_adelic_gl_subgroup k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN
    ASSUME_TAC(REWRITE_RULE[is_integral_level; GSYM ring_matrix_map]
                (el 1 ths)) THEN
    MP_TAC(REWRITE_RULE[OPEN_IN_SUBTOPOLOGY] (el 2 ths))) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_FINITE_ADELIC_GL_SUBGROUP_FST] THEN
    ASM_MESON_TAC[SUBSET];
    ASM_SIMP_TAC[]]);;

let STF_CONTINUOUS_FINITE_GL_EMBEDDING = prove
 (`!k:A ring.
     number_field k
     ==> continuous_map (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k)),general_linear_topology
           (adele_ring k) (adele_topology k))
           (finite_gl_embedding k:((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)^2^2->(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `infinite_adele_topology (k:A ring)`;
    `finite_adele_topology(ring_of_integers (k:A ring))`;
    `general_linear_topology (finite_adele_ring(ring_of_integers k))
      (finite_adele_topology(ring_of_integers k)):(((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)topology`;
    `\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. (ring_matrix_1
      (infinite_adele_ring (k:A ring)):((A->complex)->complex)^2^2)`;
    `\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. b`]
   CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR) THEN
  REWRITE_TAC[GSYM adele_ring; GSYM adele_topology; CONTINUOUS_MAP_ID;
              CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MESON_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING; topological_ring];
      ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
      DISJ2_TAC THEN
      REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)); GROUP_ID]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; finite_gl_embedding] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_1]);;

let STF_FINITE_GL_EMBEDDING_IN_FINITE = prove
 (`!(k:A ring) (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     b IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) ==> finite_gl_embedding k b IN
         finite_adelic_gl_subgroup k`,
  REWRITE_TAC[IN_FINITE_ADELIC_GL_SUBGROUP_FST;
              FINITE_GL_EMBEDDING_COMPONENTS] THEN
  REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  SIMP_TAC[ADELE_GL2_EMBEDDINGS_IN]);;

let STF_LEVEL_FINITE_PART = prove
 (`!(k:A ring) s U.
     number_field k /\ cbd_level k s U
     ==> {b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
       finite_gl_embedding k b IN U} subgroup_of general_linear_group
         (finite_adele_ring(ring_of_integers k)) /\
         open_in (general_linear_topology (finite_adele_ring(ring_of_integers
           k)) (finite_adele_topology(ring_of_integers k)))
             {b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
               finite_gl_embedding k b IN U} /\
         closed_in (general_linear_topology (finite_adele_ring(ring_of_integers
           k)) (finite_adele_topology(ring_of_integers k)))
             {b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
               finite_gl_embedding k b IN U} /\
         compact_in (general_linear_topology
           (finite_adele_ring(ring_of_integers k))
             (finite_adele_topology(ring_of_integers k)))
               {b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
                 finite_gl_embedding k b IN U}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_LEVEL_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "flz") (LABEL_TAC "opn"))))) THEN
  SUBGOAL_THEN
   `{b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
     finite_gl_embedding (k:A ring) b IN U} =
    {b | b IN group_carrier (general_linear_group
      (finite_adele_ring(ring_of_integers k))) /\ finite_gl_embedding k b IN
        U}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    MATCH_MP_TAC(TAUT `(q ==> p) ==> (q <=> p /\ q)`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `finite_gl_embedding (k:A ring)
      (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)`]
      ADELICGL2_SND_GL) THEN
    REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group (finite_adele_ring(ring_of_integers
     k)):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group)
       (general_linear_topology (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring`
     (INST_TYPE [`:2`,`:N`] EXISTS_HAAR_MEASURE_GL_FINITE_ADELE)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[haar_measure];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `a /\ b /\ (a /\ b ==> c) /\ (c ==> d) ==> a /\ b /\ c /\ d`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `general_linear_group(adele_ring k):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group` THEN
        ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring`
     (INST_TYPE [`:2`,`:N`] GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
    SIMP_TAC[group_monomorphism; ETA_AX];
    REMOVE_THEN "opn" (X_CHOOSE_THEN `t:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
        STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `{b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 | b IN
       group_carrier (general_linear_group (finite_adele_ring(ring_of_integers
         k))) /\ finite_gl_embedding (k:A ring) b IN U} =
      {b | b IN topspace(general_linear_topology
        (finite_adele_ring(ring_of_integers k))
          (finite_adele_topology(ring_of_integers k))) /\ finite_gl_embedding k
            b IN t}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_ELIM_THM;
                      IN_INTER] THEN
      X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      ASM_CASES_TAC `(b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
        IN group_carrier (general_linear_group
          (finite_adele_ring(ring_of_integers k)))` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[STF_FINITE_GL_EMBEDDING_IN_FINITE];
      MP_TAC(ISPEC `k:A ring` STF_CONTINUOUS_FINITE_GL_EMBEDDING) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[continuous_map] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `general_linear_group (finite_adele_ring(ring_of_integers
      k)):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group` THEN
        ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC
     `IMAGE (ring_matrix_map SND:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->bool)->
         (num->A->bool)# (num->A->bool)->bool)^2^2)
        (adelic_level_one (k:A ring) (ring_carrier(ring_of_integers k)) INTER
         finite_adelic_gl_subgroup k)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `general_linear_topology
       (adele_ring k) (adele_topology k):((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
      ASM_SIMP_TAC[COMPACT_IN_ADELIC_LEVEL_ONE_FINITE_GL;
                   RING_IDEAL_CARRIER] THEN
      REWRITE_TAC[adele_ring; adele_topology] THEN
      MP_TAC(ISPECL
       [`infinite_adele_ring (k:A ring)`;
        `finite_adele_ring(ring_of_integers (k:A ring))`;
        `infinite_adele_topology (k:A ring)`;
        `finite_adele_topology(ring_of_integers (k:A ring))`]
       (INST_TYPE [`:2`,`:N`]
          CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_FST_SND)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY;
                     DEDEKIND_RING_OF_INTEGERS] THEN
        MESON_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING; topological_ring];
        SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; IN_INTER] THEN
      X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
        STRIP_TAC THEN
      EXISTS_TAC `finite_gl_embedding (k:A ring) (b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)` THEN
      REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
      CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
      REWRITE_TAC[adelic_level_one; IN_ELIM_THM; GSYM ring_matrix_map;
                  FINITE_GL_EMBEDDING_COMPONENTS] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET]
        FINITE_LEVEL_ZERO_SUBSET_LEVEL_ONE_CARRIER) THEN
      REMOVE_THEN "flz" (MP_TAC o SPEC
        `finite_gl_embedding (k:A ring) (b:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)`) THEN
      ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS]]]);;

(* ------------------------------------------------------------------------- *)
(* The level unit: its cut-off form is a factorizable test function of the   *)
(* tree (archimedean factor fa, finite factor the indicator of the finite    *)
(* part of the level), so it is continuous with compact support; and         *)
(* STF_LEVEL_UNIT: on the continuous right U-invariant functions it acts as  *)
(* c * cbd_arch_conv k fa, with c = (the constant of Fubini) * (the measure  *)
(* of the finite part of U), which depends on the level only.                *)
(* ------------------------------------------------------------------------- *)

let STF_LEVEL_UNIT_FACTORIZABLE = prove
 (`!(k:A ring) s U fa.
     number_field k /\ cbd_level k s U /\ is_arch_test_factor k fa
     ==> is_factorizable_test_fn k (cbd_level_unit k U fa)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[is_factorizable_test_fn] THEN
  MAP_EVERY EXISTS_TAC
   [`fa:((A->complex)->complex)^2^2->complex`;
    `\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. if b IN
      {b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
        finite_gl_embedding (k:A ring) b IN U}
              then Cx(&1) else Cx(&0)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
     `U:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
      STF_LEVEL_FINITE_PART) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[is_fin_test_factor; LET_DEF; LET_END_DEF] THEN
    MATCH_MP_TAC CLOPEN_COMPACT_INDICATOR THEN ASM_REWRITE_TAC[];
    SIMP_TAC[cbd_level_unit];
    X_GEN_TAC `gx:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
        THEN
    ASM_REWRITE_TAC[cbd_level_unit; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]]);;

let STF_LEVEL_UNIT_CONTINUOUS_COMPACT = prove
 (`!(k:A ring) s U fa.
     number_field k /\ cbd_level k s U /\
     fa IN cbd_arch_algebra k (cbd_ktypes k)
     ==> continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),euclidean) (cbd_level_unit k U fa) /\
         (?cpt. compact_in (general_linear_topology (adele_ring k)
           (adele_topology k)) cpt /\
                !pt. ~(pt IN cpt) ==> cbd_level_unit k U fa pt = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_level_unit (k:A ring) U fa`]
    IS_FACTORIZABLE_TEST_FN_CONTINUOUS_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_LEVEL_UNIT_FACTORIZABLE THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
       STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `c0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(gx:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring k))` THENL
   [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[cbd_level_unit]]);;

let STF_LEVEL_UNIT = prove
 (`!(k:A ring) s U.
     number_field k /\ cbd_level k s U
     ==> ?c. &0 < c /\
             !fa v g.
                fa IN cbd_arch_algebra k (cbd_ktypes k) /\
                continuous_map (general_linear_topology (adele_ring k)
                  (adele_topology k),euclidean) v /\
                (!y x. y IN group_carrier (general_linear_group(adele_ring k))
                  /\ x IN U
                       ==> v(ring_matrix_mul (adele_ring k) y x) = v y) /\
                g IN group_carrier (general_linear_group(adele_ring k))
                ==> conv_op k (cbd_level_unit k U fa) v g =
                    Cx c * cbd_arch_conv k fa v g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_HAAR_FUBINI) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `mf:(((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2)measure_space` (X_CHOOSE_THEN `c0:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fub")))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
     finite_gl_embedding (k:A ring) b IN U} IN
    measure_finite (mf:(((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2)measure_space) /\
    &0 < measure_value mf {b:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2 | finite_gl_embedding (k:A ring) b IN U}`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group (finite_adele_ring(ring_of_integers
         k)):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group`;
           `general_linear_topology (finite_adele_ring(ring_of_integers k))
             (finite_adele_topology(ring_of_integers
               k)):(((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool)^2^2)topology`;
        `mf:(((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)measure_space`]
            HAAR_MEASURE_CARRIER_BOREL_COMPACT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`general_linear_group (finite_adele_ring(ring_of_integers
         k)):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group`;
           `general_linear_topology (finite_adele_ring(ring_of_integers k))
             (finite_adele_topology(ring_of_integers
               k)):(((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool)^2^2)topology`;
        `mf:(((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)measure_space`;
        `{b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
          finite_gl_embedding (k:A ring) b IN U}`]
       HAAR_MEASURE_OPEN_POS) THEN
      ASM_REWRITE_TAC[measure_null] THEN ANTS_TAC THENL
       [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        EXISTS_TAC `group_id (general_linear_group
          (finite_adele_ring(ring_of_integers k))):((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)^2^2` THEN
        MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < x`) THEN
        ASM_REWRITE_TAC[MEASURE_VALUE_POS]]];
    ALL_TAC] THEN
  EXISTS_TAC
   `c0 * measure_value (mf:(((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2)measure_space)
           {b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
             finite_gl_embedding (k:A ring) b IN U}` THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  MAP_EVERY X_GEN_TAC
   [`fa:((A->complex)->complex)^2^2->complex`; `v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
       `gx:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rinv") ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `fa:((A->complex)->complex)^2^2->complex`]
   STF_LEVEL_UNIT_CONTINUOUS_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
       STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
       `general_linear_topology (adele_ring k) (adele_topology
         k):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `(@m. haar_measure (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k))
        m):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
            `cbd_level_unit (k:A ring) U fa`;
    `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
        `cpt:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
            `gx:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   HAAR_MEASURE_CONVOLUTION_INTEGRAND) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  USE_THEN "fub" (MP_TAC o SPEC
   `\y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
       (v:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
           complex)(group_mul (general_linear_group(adele_ring k)) gx y) *
            cbd_level_unit k U fa y`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[conv_op; right_convolution] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral (mf:(((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2)measure_space)
     (\b. if b IN {b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
       finite_gl_embedding (k:A ring) b IN U}
          then cbd_arch_conv k fa (v:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) gx
              else vec 0)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`mf:(((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2)measure_space`;
      `{b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
        finite_gl_embedding (k:A ring) b IN U}`;
      `cbd_arch_conv (k:A ring) fa (v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) gx`]
     MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[COMPLEX_CMUL]] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[cbd_arch_conv] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:((A->complex)->complex)^2^2`;
      `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
      ADELE_GL2_PAIR_EMBEDDINGS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)))) THEN
    SUBGOAL_THEN
     `cbd_level_unit (k:A ring) U fa
        ((lambda i j.
          ((a:((A->complex)->complex)^2^2)$i$j,(b:((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)^2^2)$i$j)):(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) = fa a`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[cbd_level_unit; RING_MATRIX_PAIR_COMPONENTS];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `gx:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `arch_gl_embedding (k:A ring) (a:((A->complex)->complex)^2^2)`;
      `finite_gl_embedding (k:A ring) (b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)`]
     GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "rinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `measure_integral (arch_haar_gl2 (k:A ring))
        (\a:((A->complex)->complex)^2^2. (vec 0:complex))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `a:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[cbd_level_unit; RING_MATRIX_PAIR_COMPONENTS] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      REWRITE_TAC[MEASURE_INTEGRAL_0]]]);;

(* ------------------------------------------------------------------------- *)
(* STF_LEVEL_UNIT_TEST_FN follows from STF_LEVEL_UNIT_PURE (not proved in    *)
(* this file: see the report).                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The bridge between the integrality of a level (finite_level_zero at the   *)
(* unit ideal) and the local integral sets: an element of GL2 of the finite  *)
(* adeles is in the level zero group of the unit ideal iff all its local     *)
(* components are in the local integral sets. (General lemma.)               *)
(* ------------------------------------------------------------------------- *)

let FINITE_LEVEL_ZERO_CARRIER_LOCAL = prove
 (`!(k:A ring) (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     b IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k)))
     ==> (b IN finite_level_zero (ring_of_integers k)
                 (ring_carrier(ring_of_integers k)) <=>
          !p. prime_ideal (ring_of_integers k) p /\ ~(p =
            {ring_0(ring_of_integers k)})
              ==> (lambda i j. (b$i$j) p) IN local_integral_set k p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA; local_integral_set] THEN
  SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
           SUBRING_ADIC_COMPLETION_INTEGERS] THEN
  REWRITE_TAC[integral_units_set; integral_matrix_set; IN_ELIM_THM;
              finite_level_zero; el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers
     k)})
        ==> ring_matrix_map (\x. x p) (b:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2) IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
            ring_matrix_inv (fraction_ring(adic_completion_ring
              (ring_of_integers k) p)) (ring_matrix_map (\x. x p) b) =
            ring_matrix_map (\x. x p)
              (ring_matrix_inv (finite_adele_ring(ring_of_integers k)) b)`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers (k:A ring))`;
       `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (p:A->bool))`;
      `\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x (p:A->bool)`;
      `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
        RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
    ASM_SIMP_TAC[ADELICGL2_RING_HOMOMORPHISM_EVAL;
                 el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers (k:A ring)))
     (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[finite_level_zero_matrix; integral_finite_adeles;
                IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    STRIP_TAC THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "ev" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2];
    DISCH_TAC THEN CONJ_TAC THEN
    (MATCH_MP_TAC FINITE_LEVEL_ZERO_MATRIX_LOCAL THEN
     ASM_REWRITE_TAC[RING_MATRIX_INV] THEN
     MAP_EVERY X_GEN_TAC [`p:A->bool`; `i:num`; `j:num`] THEN STRIP_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool`) THEN
     USE_THEN "ev" (MP_TAC o SPEC `p:A->bool`) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
     ASM_SIMP_TAC[])]);;

(* ------------------------------------------------------------------------- *)
(* The local embedding of GL2 of the completion at p into GL2 of the finite  *)
(* adeles is continuous (general lemmas).                                    *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_FINITE_ADELE_SPLICE = prove
 (`!(r:A ring) p c.
     dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
     c IN ring_carrier(finite_adele_ring r)
     ==> continuous_map
          (adic_completion_field_topology r p,finite_adele_topology r)
          (finite_adele_splice r p c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_adele_splice (r:A ring) p c =
    (\x. RESTRICTION {q | prime_ideal r q /\ ~(q = {ring_0 r})}
           (\q. if q = p then x else c q))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; finite_adele_splice]; ALL_TAC] THEN
  REWRITE_TAC[finite_adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_SINGLE THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY];
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `q:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_REWRITE_TAC[topological_ring] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT1) THEN
    MATCH_MP_TAC ADELICGL2_FINITE_ADELE_EVAL THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `(c:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(finite_adele_ring r)` THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    SIMP_TAC[]]);;

let CONTINUOUS_MAP_LOCAL_GL_EMBEDDING = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})
     ==> continuous_map (general_linear_topology
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))
         (adic_completion_field_topology (ring_of_integers k)
           p),general_linear_topology (finite_adele_ring(ring_of_integers k))
             (finite_adele_topology(ring_of_integers k)))
           (local_gl_embedding (ring_of_integers k)
             p:((num->A->bool)#(num->A->bool)->bool)^2^2->((A->bool)->(num->
               A->bool)# (num->A->bool)->bool)^2^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[topological_ring] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`general_linear_topology (fraction_ring(adic_completion_ring
     (ring_of_integers k) p)) (adic_completion_field_topology (ring_of_integers
       k) p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `finite_adele_topology(ring_of_integers (k:A ring))`;
    `local_gl_embedding (ring_of_integers (k:A ring))
      p:((num->A->bool)#(num->A->bool)->bool)^2^2->((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2`]
   CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
  ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; DIMINDEX_2] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (K ALL_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(if (i:num) = j
     then ring_1 (finite_adele_ring (ring_of_integers (k:A ring)))
     else ring_0 (finite_adele_ring (ring_of_integers k))) IN
    ring_carrier(finite_adele_ring (ring_of_integers k))`
  ASSUME_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x:((num->A->bool)#(num->A->bool)->bool)^2^2. local_gl_embedding
       (ring_of_integers (k:A ring)) p x$i$j) =
      finite_adele_splice (ring_of_integers k) p
       (if i = j then ring_1 (finite_adele_ring (ring_of_integers k))
        else ring_0 (finite_adele_ring (ring_of_integers k))) o
      (\x:((num->A->bool)#(num->A->bool)->bool)^2^2. x$i$j)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; o_THM; local_gl_embedding; LAMBDA_BETA;
                   DIMINDEX_2];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `adic_completion_field_topology (ring_of_integers (k:A ring)) p` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         (p:A->bool))`;
        `adic_completion_field_topology (ring_of_integers (k:A ring)) p`;
        `i:num`; `j:num`]
       (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_SIMP_TAC[DIMINDEX_2];
      MATCH_MP_TAC CONTINUOUS_MAP_FINITE_ADELE_SPLICE THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `finite_adele_splice (ring_of_integers (k:A ring)) p
       (if i = j then ring_1 (finite_adele_ring (ring_of_integers k))
        else ring_0 (finite_adele_ring (ring_of_integers k))) o
      (\x:((num->A->bool)#(num->A->bool)->bool)^2^2. ring_matrix_inv
        (fraction_ring(adic_completion_ring (ring_of_integers k) p)) x$i$j)`
          THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM] THEN DISCH_TAC THEN
      REMOVE_THEN "inv" (MP_TAC o SPEC
        `x:((num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[local_gl_embedding; LAMBDA_BETA; DIMINDEX_2];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `adic_completion_field_topology (ring_of_integers (k:A ring)) p` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           (p:A->bool))`;
          `adic_completion_field_topology (ring_of_integers (k:A ring)) p`;
          `i:num`; `j:num`]
         (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
        ASM_SIMP_TAC[DIMINDEX_2];
        MATCH_MP_TAC CONTINUOUS_MAP_FINITE_ADELE_SPLICE THEN
        ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The product form of a level in terms of the finite parts of its elements, *)
(* and the local images IMAGE (local_at k p) U at the primes of s: compact   *)
(* and open.                                                                 *)
(* ------------------------------------------------------------------------- *)

let STF_LOCAL_AT_FINITE_GL_EMBEDDING = prove
 (`!(k:A ring) p (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     local_at k p (finite_gl_embedding k b) = (lambda i j. (b$i$j) p)`,
  SIMP_TAC[local_at; finite_gl_embedding; CART_EQ; LAMBDA_BETA]);;

let STF_LEVEL_PRODUCT_FORM = prove
 (`!(k:A ring) s U.
     cbd_level k s U
     ==> ?Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool.
       !b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
               b IN group_carrier (general_linear_group
                 (finite_adele_ring(ring_of_integers k)))
               ==> (finite_gl_embedding k b IN U <=>
                    b IN finite_level_zero (ring_of_integers k)
                           (ring_carrier(ring_of_integers k)) /\
                    !p. p IN s ==> (lambda i j. (b$i$j) p) IN Up p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
    `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool` THEN
  DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `b:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; FINITE_GL_EMBEDDING_ADELIC_LEVEL;
              STF_LOCAL_AT_FINITE_GL_EMBEDDING] THEN
  ASM_SIMP_TAC[STF_FINITE_GL_EMBEDDING_IN_FINITE]);;

let STF_LEVEL_ELEMENT = prove
 (`!(k:A ring) s U (u:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     cbd_level k s U /\ u IN U
     ==> ring_matrix_map SND u IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
         finite_gl_embedding k (ring_matrix_map SND u) = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_LEVEL_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o CONJUNCT1))) THEN
  SUBGOAL_THEN
   `(u:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
       (general_linear_group(adele_ring k)) /\ u IN finite_adelic_gl_subgroup
         k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ADELICGL2_SND_GL] THEN
  ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_ADELIC_GL_SUBGROUP_FST]) THEN
  SIMP_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

let STF_LEVEL_PRIMES = prove
 (`!(k:A ring) s U p.
     cbd_level k s U /\ p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let STF_IDENTITY_COMPONENT = prove
 (`!(k:A ring) p.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
     ==> (lambda i j. ((ring_matrix_1 (finite_adele_ring(ring_of_integers k))
                        :((A->bool)->(num->A->bool)#
                          (num->A->bool)->bool)^2^2)$i$j) p) =
         (ring_matrix_1 (fraction_ring(adic_completion_ring (ring_of_integers
           k) p)):((num->A->bool)#(num->A->bool)->bool)^2^2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
  MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN ASM_REWRITE_TAC[]);;

let STF_LOCAL_INTEGRAL_SET_ID = prove
 (`!(k:A ring) p.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
     ==> (ring_matrix_1 (fraction_ring(adic_completion_ring (ring_of_integers
       k) p)):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set
         k p /\
         local_integral_set k p SUBSET group_carrier (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p)))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `ring_matrix_1 (finite_adele_ring(ring_of_integers (k:A
        ring))):((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
     FINITE_LEVEL_ZERO_CARRIER_LOCAL) THEN
    REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)); GROUP_ID] THEN
    SIMP_TAC[IN_SUBGROUP_ID; FINITE_LEVEL_ZERO_SUBGROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `p:A->bool`) THEN
    ASM_REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    ASM_SIMP_TAC[STF_IDENTITY_COMPONENT];
    REWRITE_TAC[local_integral_set; integral_units_set; SUBSET;
                IN_ELIM_THM] THEN
    SIMP_TAC[]]);;

let STF_LEVEL_LOCAL_AT = prove
 (`!(k:A ring) s U
   (Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool) u q.
     cbd_level k s U /\
     (!b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
         b IN group_carrier (general_linear_group
           (finite_adele_ring(ring_of_integers k)))
         ==> (finite_gl_embedding k b IN U <=>
              b IN finite_level_zero (ring_of_integers k)
                     (ring_carrier(ring_of_integers k)) /\
              !p. p IN s ==> (lambda i j. (b$i$j) p) IN Up p)) /\
     u IN U /\ q IN s
     ==> local_at k q u IN local_integral_set k q /\ local_at k q u IN Up q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `u:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   STF_LEVEL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_map SND (u:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->(num->
      A->bool)# (num->A->bool)->bool)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `local_at (k:A ring) q (u:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    (lambda i j. ((ring_matrix_map SND u:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2)$i$j) q)`
  SUBST1_TAC THENL
   [SIMP_TAC[local_at; CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_matrix_map SND (u:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->(num->
      A->bool)# (num->A->bool)->bool)^2^2`]
    FINITE_LEVEL_ZERO_CARRIER_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC STF_LEVEL_PRIMES THEN
  MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
  ASM_REWRITE_TAC[]);;

let STF_LEVEL_LOCAL_EMBED = prove
 (`!(k:A ring) s U
   (Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool) p x.
     cbd_level k s U /\
     (!b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
         b IN group_carrier (general_linear_group
           (finite_adele_ring(ring_of_integers k)))
         ==> (finite_gl_embedding k b IN U <=>
              b IN finite_level_zero (ring_of_integers k)
                     (ring_carrier(ring_of_integers k)) /\
              !p. p IN s ==> (lambda i j. (b$i$j) p) IN Up p)) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
       /\ x IN local_integral_set k p /\ (p IN s ==> x IN Up p)
     ==> finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) p x) IN U`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pf") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!q. q IN s
        ==> prime_ideal (ring_of_integers (k:A ring)) q /\
            ~(q = {ring_0(ring_of_integers k)})`
  ASSUME_TAC THENL [ASM_SMT_TAC[STF_LEVEL_PRIMES]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:((num->A->bool)#(num->A->bool)->bool)^2^2) IN group_carrier
    (general_linear_group (fraction_ring(adic_completion_ring (ring_of_integers
      k) p)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[STF_LOCAL_INTEGRAL_SET_ID; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `local_gl_embedding (ring_of_integers (k:A ring)) p
     (x:((num->A->bool)#(num->A->bool)->bool)^2^2) IN group_carrier
       (general_linear_group (finite_adele_ring(ring_of_integers k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP STF_LEVEL_FACTS) THEN
  SUBGOAL_THEN
   `!q. q IN s
        ==> (ring_matrix_1
              (fraction_ring
                (adic_completion_ring (ring_of_integers (k:A ring)) q))
             :((num->A->bool)#(num->A->bool)->bool)^2^2) IN Up q`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    USE_THEN "pf" (MP_TAC o SPEC
     `ring_matrix_1 (finite_adele_ring(ring_of_integers (k:A
       ring))):((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`)
    THEN
    REWRITE_TAC[ADELICGL2_FGE_1;
                GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)); GROUP_ID] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN
    DISCH_THEN(MP_TAC o SPEC `q:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    ASM_SIMP_TAC[STF_IDENTITY_COMPONENT];
    ALL_TAC] THEN
  REMOVE_THEN "pf" (MP_TAC o SPEC
   `local_gl_embedding (ring_of_integers (k:A ring)) p
     (x:((num->A->bool)#(num->A->bool)->bool)^2^2):((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FINITE_LEVEL_ZERO_CARRIER_LOCAL] THEN
  REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA] THEN
  CONJ_TAC THEN X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[STF_LOCAL_INTEGRAL_SET_ID] THEN
  ASM_MESON_TAC[]);;

let STF_LOCAL_AT_EMBED = prove
 (`!(k:A ring) p (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
     ==> local_at k p
          (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) p x)) = x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[STF_LOCAL_AT_FINITE_GL_EMBEDDING;
              RING_MATRIX_MAP_EVAL_LAMBDA] THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT]);;

let STF_CONTINUOUS_LOCAL_AT = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})
     ==> continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),general_linear_topology (fraction_ring(adic_completion_ring
         (ring_of_integers k) p)) (adic_completion_field_topology
           (ring_of_integers k) p)) (local_at k p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CONTINUOUS_MAP_GL2_ADELE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; local_at] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT]);;

let STF_LEVEL_COMPACT = prove
 (`!(k:A ring) s U.
     number_field k /\ cbd_level k s U ==> compact_in (general_linear_topology
       (adele_ring k) (adele_topology k)) U`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `U = IMAGE (finite_gl_embedding (k:A ring))
              {b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
                finite_gl_embedding k b IN U}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC
      `u:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `ring_matrix_map SND
       (u:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
           (num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `u:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
       STF_LEVEL_ELEMENT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology (finite_adele_ring(ring_of_integers k))
      (finite_adele_topology(ring_of_integers k)):(((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)topology` THEN
    ASM_SIMP_TAC[STF_CONTINUOUS_FINITE_GL_EMBEDDING] THEN
    ASM_SMT_TAC[STF_LEVEL_FINITE_PART]]);;

let STF_LEVEL_LOCAL_IMAGE = prove
 (`!(k:A ring) s U
   (Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool) p.
     cbd_level k s U /\
     (!b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
         b IN group_carrier (general_linear_group
           (finite_adele_ring(ring_of_integers k)))
         ==> (finite_gl_embedding k b IN U <=>
              b IN finite_level_zero (ring_of_integers k)
                     (ring_carrier(ring_of_integers k)) /\
              !p. p IN s ==> (lambda i j. (b$i$j) p) IN Up p)) /\
     p IN s
     ==> IMAGE (local_at k p) U =
         {x | x IN local_integral_set k p /\ x IN Up p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
    {ring_0(ring_of_integers k)})` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC STF_LEVEL_PRIMES THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC
    `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC
     `finite_gl_embedding (k:A ring)
       (local_gl_embedding (ring_of_integers k) p
         (x:((num->A->bool)#(num->A->bool)->bool)^2^2))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC STF_LOCAL_AT_EMBED THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC STF_LEVEL_LOCAL_EMBED THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->bool)->bool`;
       `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `u:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` STRIP_ASSUME_TAC)
        THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_LEVEL_LOCAL_AT THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let STF_LEVEL_LOCAL_AT_INTEGRAL = prove
 (`!(k:A ring) s U u p.
     cbd_level k s U /\ u IN U /\ prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})
     ==> local_at k p u IN local_integral_set k p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `u:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   STF_LEVEL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` o el 3 o CONJUNCTS o
    MATCH_MP STF_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FINITE_LEVEL_ZERO_CARRIER_LOCAL] THEN
  DISCH_THEN(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[local_at; CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT]);;

let STF_LEVEL_LOCAL_IMAGE_OUTSIDE = prove
 (`!(k:A ring) s U p.
     cbd_level k s U /\ prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)}) /\ ~(p IN s)
     ==> IMAGE (local_at k p) U = local_integral_set k p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC
    `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool` o
    MATCH_MP STF_LEVEL_PRODUCT_FORM) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE] THEN X_GEN_TAC
    `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` STRIP_ASSUME_TAC)
       THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_LEVEL_LOCAL_AT_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    EXISTS_TAC
     `finite_gl_embedding (k:A ring)
       (local_gl_embedding (ring_of_integers k) p
         (x:((num->A->bool)#(num->A->bool)->bool)^2^2))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC STF_LOCAL_AT_EMBED THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC STF_LEVEL_LOCAL_EMBED THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->bool)->bool`;
       `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* The statement GPS_LEVEL_LOCAL.                                            *)

let GPS_LEVEL_LOCAL = prove
 (`!(k:A ring) s U p.
     number_field k /\ cbd_level k s U /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN s)
     ==> IMAGE (local_at k p) U = local_integral_set k p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC STF_LEVEL_LOCAL_IMAGE_OUTSIDE THEN
  EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let STF_LEVEL_LOCAL_SET = prove
 (`!(k:A ring) s U
   (Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool) p.
     number_field k /\ cbd_level k s U /\
     (!b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
         b IN group_carrier (general_linear_group
           (finite_adele_ring(ring_of_integers k)))
         ==> (finite_gl_embedding k b IN U <=>
              b IN finite_level_zero (ring_of_integers k)
                     (ring_carrier(ring_of_integers k)) /\
              !p. p IN s ==> (lambda i j. (b$i$j) p) IN Up p)) /\
     p IN s
     ==> compact_in (general_linear_topology
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))
         (adic_completion_field_topology (ring_of_integers k) p))
           {x | x IN local_integral_set k p /\ x IN Up p} /\
         open_in (general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers k) p)) (adic_completion_field_topology
             (ring_of_integers k) p))
           {x | x IN local_integral_set k p /\ x IN Up p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
    {ring_0(ring_of_integers k)})` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC STF_LEVEL_PRIMES THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`;
        `p:A->bool`] STF_LEVEL_LOCAL_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
      k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
    ASM_SIMP_TAC[STF_CONTINUOUS_LOCAL_AT] THEN
    MATCH_MP_TAC STF_LEVEL_COMPACT THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o MATCH_MP STF_LEVEL_FACTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ueq"))) THEN
  SUBGOAL_THEN
   `(!y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. y IN U ==> y IN t)
       /\
    (!y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. y IN t /\ y IN
        finite_adelic_gl_subgroup (k:A ring)
             ==> y IN U)`
   (CONJUNCTS_THEN2 (LABEL_TAC "ut") (LABEL_TAC "tu"))
  THENL
   [USE_THEN "ueq" SUBST1_TAC THEN SIMP_TAC[IN_INTER]; ALL_TAC] THEN
  REMOVE_THEN "ueq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `{x:((num->A->bool)#(num->A->bool)->bool)^2^2 | x IN local_integral_set k p
     /\ x IN Up p} =
    {x | x IN topspace(general_linear_topology
      (fraction_ring(adic_completion_ring (ring_of_integers k) p))
        (adic_completion_field_topology (ring_of_integers k) p)) /\
         finite_gl_embedding (k:A ring)
           (local_gl_embedding (ring_of_integers k) p x) IN t}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN EQ_TAC THEN
      STRIP_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[STF_LOCAL_INTEGRAL_SET_ID; SUBSET]; ALL_TAC] THEN
      USE_THEN "ut" MATCH_MP_TAC THEN
      MATCH_MP_TAC STF_LEVEL_LOCAL_EMBED THEN
      MAP_EVERY EXISTS_TAC
       [`s:(A->bool)->bool`;
         `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`] THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `finite_gl_embedding (k:A ring)
         (local_gl_embedding (ring_of_integers k) p
           (x:((num->A->bool)#(num->A->bool)->bool)^2^2)) IN U`
      ASSUME_TAC THENL
       [USE_THEN "tu" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
        `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`;
        `finite_gl_embedding (k:A ring)
          (local_gl_embedding (ring_of_integers k) p
            (x:((num->A->bool)#(num->A->bool)->bool)^2^2))`;
        `p:A->bool`] STF_LEVEL_LOCAL_AT) THEN
      ASM_SIMP_TAC[STF_LOCAL_AT_EMBED]];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
    k):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
        ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `general_linear_topology (finite_adele_ring(ring_of_integers k))
    (finite_adele_topology(ring_of_integers k)):(((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2)topology` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_LOCAL_GL_EMBEDDING; ETA_AX;
               STF_CONTINUOUS_FINITE_GL_EMBEDDING]);;

(* ------------------------------------------------------------------------- *)
(* The level unit is a pure test function (STF_LEVEL_UNIT_PURE): it is       *)
(* bi-invariant under the level, and it has the unit factorization with the  *)
(* finite factor the indicator of the finite part of the level and the local *)
(* components the indicators of the local images of the level.               *)
(* ------------------------------------------------------------------------- *)

let STF_FRAME_CLAUSES = GEN `k:A ring`
 (MATCH_MP GROUP_FRAME_CLAUSES
   (ISPEC `k:A ring` ADELE_GL2_GROUP_FRAME_EMBEDDINGS));;

let STF_LEVEL_UNIT_BI_INVARIANT = prove
 (`!(k:A ring) s U fa.
     cbd_level k s U ==> is_bi_invariant_under k U (cbd_level_unit k U fa)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[is_bi_invariant_under; cbd_level_unit;
              GSYM ring_matrix_map] THEN
  MAP_EVERY X_GEN_TAC [`x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `gx:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
          THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_LEVEL_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   STF_LEVEL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->complex)->
       complex)^2^2 = group_id (general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` STF_FRAME_CLAUSES) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_matrix_map SND (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
        (num->A->bool)# (num->A->bool)->bool)^2^2` o
      last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. z IN group_carrier
       (general_linear_group(adele_ring k))
            ==> (group_mul (general_linear_group(adele_ring k)) x z IN U <=> z
              IN U) /\
                (group_mul (general_linear_group(adele_ring k)) z x IN U <=> z
                  IN U)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBGROUP_MUL_CANCEL]; ALL_TAC] THEN
  ASM_SIMP_TAC[STF_FRAME_CLAUSES; GROUP_MUL; GROUP_MUL_LID;
               GROUP_MUL_RID]);;

let STF_LEVEL_LOCAL_IMAGE_COMPACT_OPEN = prove
 (`!(k:A ring) s U p.
     number_field k /\ cbd_level k s U /\ p IN s
     ==> compact_in (general_linear_topology
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))
         (adic_completion_field_topology (ring_of_integers k) p)) (IMAGE
           (local_at k p) U) /\
         open_in (general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers k) p)) (adic_completion_field_topology
             (ring_of_integers k) p)) (IMAGE (local_at k p) U)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC
    `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool` o
    MATCH_MP STF_LEVEL_PRODUCT_FORM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`;
      `p:A->bool`] STF_LEVEL_LOCAL_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC STF_LEVEL_LOCAL_SET THEN
  MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
  ASM_REWRITE_TAC[]);;

let STF_LEVEL_MEMBER_LOCAL = prove
 (`!(k:A ring) s U (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     cbd_level k s U /\ b IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k)))
     ==> (finite_gl_embedding k b IN U <=>
          (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
            {ring_0(ring_of_integers k)}) /\ ~(p IN s)
               ==> (lambda i j. (b$i$j) p) IN local_integral_set k p) /\
          (!p. p IN s
               ==> (lambda i j. (b$i$j) p) IN IMAGE (local_at k p) U))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC
    `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool` o
    MATCH_MP STF_LEVEL_PRODUCT_FORM) THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> IMAGE (local_at (k:A ring) p) U =
            {x:((num->A->bool)#(num->A->bool)->bool)^2^2 | x IN
              local_integral_set k p /\ x IN Up p}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC STF_LEVEL_LOCAL_IMAGE THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> prime_ideal (ring_of_integers (k:A ring)) p /\
            ~(p = {ring_0(ring_of_integers k)})`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC STF_LEVEL_PRIMES THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_LEVEL_ZERO_CARRIER_LOCAL; IN_ELIM_THM] THEN
  EQ_TAC THEN STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `q:A->bool` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `(q:A->bool) IN s` THEN ASM_SIMP_TAC[]);;

let STF_LEVEL_UNIT_FACTORIZATION = prove
 (`!(k:A ring) s U fa.
     number_field k /\ cbd_level k s U /\ is_arch_test_factor k fa
     ==> is_unit_factorization k s (cbd_level_unit k U fa) fa
           (\b. if b IN {b:((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)^2^2 | finite_gl_embedding k b IN U}
                then Cx(&1) else Cx(&0))
           (\p x. if x IN IMAGE (local_at k p) U then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (s:(A->bool)->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s U` THEN SIMP_TAC[cbd_level];
    ALL_TAC] THEN
  REWRITE_TAC[is_unit_factorization] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
     `U:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
      STF_LEVEL_FINITE_PART) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[is_fin_test_factor; LET_DEF; LET_END_DEF] THEN
    MATCH_MP_TAC CLOPEN_COMPACT_INDICATOR THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
         `p:A->bool`]
     STF_LEVEL_PRIMES) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
         `p:A->bool`]
     STF_LEVEL_LOCAL_IMAGE_COMPACT_OPEN) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC STF_LOCAL_INDICATOR_TEST_FN THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
         `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
     STF_LEVEL_MEMBER_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`\p:A->bool. ((lambda i j. ((b:((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2)$i$j)
         p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                   IMAGE (local_at (k:A ring) p) U`;
      `s:(A->bool)->bool`] CPRODUCT_INDICATOR) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
         `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
     STF_LEVEL_MEMBER_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:A->bool` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `gx:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
        THEN
    ASM_REWRITE_TAC[cbd_level_unit; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]]);;

let STF_LEVEL_UNIT_PURE = prove
 (`!(k:A ring) s U fa.
     number_field k /\ cbd_level k s U /\
     fa IN cbd_arch_algebra k (cbd_ktypes k)
     ==> cbd_pure_test_fn k (cbd_ktypes k) U s (cbd_level_unit k U fa) /\
         ?ff. is_unit_factorization k s (cbd_level_unit k U fa) fa ff
                (\p x. if x IN IMAGE (local_at k p) U then Cx(&1)
                       else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `is_arch_test_factor (k:A ring) fa` ASSUME_TAC THENL
   [MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `fa:((A->complex)->complex)^2^2->complex`]
   STF_LEVEL_UNIT_FACTORIZATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC
     `\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. if b IN
       {b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
         finite_gl_embedding (k:A ring) b IN U}
               then Cx(&1) else Cx(&0)` THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  SUBGOAL_THEN
   `FINITE (s:(A->bool)->bool) /\
    (!p. p IN s
         ==> prime_ideal (ring_of_integers (k:A ring)) p /\
             ~(p = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s U` THEN SIMP_TAC[cbd_level];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `fa:((A->complex)->complex)^2^2->complex`]
   STF_LEVEL_UNIT_CONTINUOUS_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[cbd_pure_test_fn; th]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STF_LEVEL_UNIT_BI_INVARIANT THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC
     [`fa:((A->complex)->complex)^2^2->complex`;
      `\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. if b IN
        {b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
          finite_gl_embedding (k:A ring) b IN U}
                then Cx(&1) else Cx(&0)`;
      `\(p:A->bool) (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
          if x IN IMAGE (local_at (k:A ring) p) U then Cx(&1)
          else Cx(&0)`] THEN
    ASM_REWRITE_TAC[]]);;

let STF_PURE_IMP_TEST_FN = prove
 (`!(k:A ring) chis U s f.
     cbd_pure_test_fn k chis U s f ==> cbd_test_fn k chis U s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_test_fn] THEN
  MAP_EVERY EXISTS_TAC [`1`; `\j:num. (f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{j | j < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_SING; ETA_AX]);;

let STF_LEVEL_UNIT_TEST_FN = prove
 (`!(k:A ring) s lev fa.
     number_field k /\ cbd_level k s lev /\
     fa IN cbd_arch_algebra k (cbd_ktypes k)
     ==> cbd_test_fn k (cbd_ktypes k) lev s (cbd_level_unit k lev fa)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC STF_PURE_IMP_TEST_FN THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `fa:((A->complex)->complex)^2^2->complex`]
   STF_LEVEL_UNIT_PURE) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Enlarging the finite set of places: a pure test function over s is one    *)
(* over every finite set of primes s1 containing s (the new components are   *)
(* the local units), and the level unit keeps its pinned components (outside *)
(* s the local image of a level is the local integral set).                  *)
(* ------------------------------------------------------------------------- *)

let STF_PURE_TEST_FN_EXTEND = prove
 (`!(k:A ring) chis U s s1 f.
     number_field k /\ FINITE s1 /\ s SUBSET s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     cbd_pure_test_fn k chis U s f
     ==> cbd_pure_test_fn k chis U s1 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`fa:((A->complex)->complex)^2^2->complex`; `ffn:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`fa:((A->complex)->complex)^2^2->complex`; `ffn:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2->complex`;
    `\p:A->bool.
        if p IN s then
          (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
        else (\x. if x IN local_integral_set (k:A ring) p then Cx(&1)
                  else Cx(&0))`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_UNIT_FACT_EXTEND THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->bool)->bool`;
     `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  ASM_SIMP_TAC[]);;

let STF_LEVEL_UNIT_PURE_EXTEND = prove
 (`!(k:A ring) s U s1 fa.
     number_field k /\ cbd_level k s U /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\
     FINITE s1 /\ s SUBSET s1 /\
     (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
     ==> cbd_pure_test_fn k (cbd_ktypes k) U s1 (cbd_level_unit k U fa) /\
         ?ff. is_unit_factorization k s1 (cbd_level_unit k U fa) fa ff
                (\p x. if x IN IMAGE (local_at k p) U then Cx(&1)
                       else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `fa:((A->complex)->complex)^2^2->complex`]
   STF_LEVEL_UNIT_PURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `ffn:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2->complex`)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STF_PURE_TEST_FN_EXTEND THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ffn:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2->complex` THEN
  MATCH_MP_TAC STF_UNIT_FACT_EXTEND THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->bool)->bool`;
    `\(p:A->bool) (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
        if x IN IMAGE (local_at (k:A ring) p) U then Cx(&1)
        else Cx(&0)`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`;
    `x:((num->A->bool)#(num->A->bool)->bool)^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `p:A->bool`]
   STF_LEVEL_LOCAL_IMAGE_OUTSIDE) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Recognition of pure test functions (STF_PURE_RECOGNIZE): a function with  *)
(* a unit factorization whose local components are bi-invariant under the    *)
(* local images of the level is bi-invariant under the level.                *)
(* ------------------------------------------------------------------------- *)

let STF_LOCAL_INTEGRAL_SET_SUBGROUP = prove
 (`!(k:A ring) p. local_integral_set k p subgroup_of general_linear_group
   (fraction_ring(adic_completion_ring (ring_of_integers k) p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN
  REWRITE_TAC[RING_HOMOMORPHISM_FRACTION_RING]);;

let STF_COMPONENT_HOMOMORPHISM = prove
 (`!(k:A ring) p.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
     ==> group_homomorphism (general_linear_group
       (finite_adele_ring(ring_of_integers k)),general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
           (\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. (lambda i
             j. (b$i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA; ETA_AX] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN ASM_REWRITE_TAC[]);;

let STF_COMPONENT_CLAUSES = prove
 (`!(k:A ring) p.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
     ==> (!b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. b IN
       group_carrier (general_linear_group (finite_adele_ring(ring_of_integers
         k)))
                   ==> ((lambda i j. (b$i$j)
                     p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                       group_carrier (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                           k) p)))) /\
         (!(b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
           (c:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
            b IN group_carrier (general_linear_group
              (finite_adele_ring(ring_of_integers k))) /\ c IN group_carrier
                (general_linear_group (finite_adele_ring(ring_of_integers k)))
            ==> ((lambda i j. ((group_mul (general_linear_group
              (finite_adele_ring(ring_of_integers k))) b c)$i$j)
                p):((num->A->bool)#(num->A->bool)->bool)^2^2) =
                group_mul (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                    (lambda i j. (b$i$j) p)
                                   (lambda i j. (c$i$j) p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP STF_COMPONENT_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

let STF_LEVEL_COMPONENT = prove
 (`!(k:A ring) s U (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) p.
     cbd_level k s U /\ finite_gl_embedding k b IN U /\ prime_ideal
       (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
     ==> ((lambda i j. (b$i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
       local_integral_set k p /\
         ((lambda i j. (b$i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
           IMAGE (local_at k p) U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(ISPEC `k:A ring` STF_LOCAL_AT_FINITE_GL_EMBEDDING)] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STF_LEVEL_LOCAL_AT_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

let STF_LEVEL_LOCAL_IMAGE_SUBGROUP = prove
 (`!(k:A ring) s U p.
     number_field k /\ cbd_level k s U /\ prime_ideal (ring_of_integers k) p /\
       ~(p = {ring_0(ring_of_integers k)})
     ==> IMAGE (local_at k p) U subgroup_of general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `general_linear_group(adele_ring (k:A
    ring)):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `local_at (k:A ring) p = ring_matrix_map (\a. SND a p)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; local_at; ring_matrix_map]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GL2_ADELE_LOCAL THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[STF_LEVEL_FACTS]]);;

let STF_LOCAL_INVARIANT_SIDES = prove
 (`!(k:A ring) s U p (fv:((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     number_field k /\ cbd_level k s U /\ prime_ideal (ring_of_integers k) p /\
       ~(p = {ring_0(ring_of_integers k)}) /\
     (!x y z. x IN group_carrier (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
              y IN IMAGE (local_at k p) U /\ z IN IMAGE (local_at k p) U
              ==> fv (group_mul (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p))) y
                  (group_mul (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                      p))) x z)) = fv x)
     ==> (!x y. x IN group_carrier (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\ y IN
         IMAGE (local_at k p) U
                ==> fv (group_mul (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                    y x) = fv x) /\
         (!x z. x IN group_carrier (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\ z
             IN IMAGE (local_at k p) U
                ==> fv (group_mul (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                    x z) = fv x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `p:A->bool`]
   STF_LEVEL_LOCAL_IMAGE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:((num->A->bool)#(num->A->bool)->bool)^2^2`;
     `y:((num->A->bool)#(num->A->bool)->bool)^2^2`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`x:((num->A->bool)#(num->A->bool)->bool)^2^2`;
       `y:((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `group_id (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring))
          (p:A->bool)))):((num->A->bool)#(num->A->bool)->bool)^2^2`]) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    MAP_EVERY X_GEN_TAC [`x:((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `z:((num->A->bool)#(num->A->bool)->bool)^2^2`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`x:((num->A->bool)#(num->A->bool)->bool)^2^2`; `group_id
       (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring))
           (p:A->bool)))):((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `z:((num->A->bool)#(num->A->bool)->bool)^2^2`]) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL]]);;

let STF_TENSOR_FIN_INVARIANT = prove
 (`!(k:A ring) s lev s1 (ffn:((A->bool)->(num->A->bool)#
   (num->A->bool)->bool)^2^2->complex) fs (xf:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2) (b:((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2).
     number_field k /\ cbd_level k s lev /\
     (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})) /\
     (!gx. gx IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
           (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
                ==> ((lambda i j. (gx$i$j)
                  p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                    local_integral_set k p)
           ==> ffn gx = cproduct s1 (\p. fs p (lambda i j. (gx$i$j) p))) /\
     (!gx. gx IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
           (?p. prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0(ring_of_integers k)}) /\ ~(p IN s1) /\
                ~(((lambda i j. (gx$i$j)
                  p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                  local_integral_set k p))
           ==> ffn gx = Cx(&0)) /\
     (!p. p IN s1
          ==> (!x y z. x IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
                       y IN IMAGE (local_at k p) lev /\
                       z IN IMAGE (local_at k p) lev
                       ==> fs p (group_mul (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                           k) p))) y
                                  (group_mul (general_linear_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers k) p))) x z)) = fs p
                                        x)) /\
     xf IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\ finite_gl_embedding k xf IN
         lev /\ b IN group_carrier (general_linear_group
           (finite_adele_ring(ring_of_integers k)))
     ==> ffn (group_mul (general_linear_group
       (finite_adele_ring(ring_of_integers k))) xf b) = ffn b /\
         ffn (group_mul (general_linear_group
           (finite_adele_ring(ring_of_integers k))) b xf) = ffn b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pr") (CONJUNCTS_THEN2 (LABEL_TAC "c4")
     (CONJUNCTS_THEN2 (LABEL_TAC "c5")
       (CONJUNCTS_THEN2 (LABEL_TAC "inv") STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `!p. p IN s1
        ==> (!x y. x IN group_carrier (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\ y IN
            IMAGE (local_at (k:A ring) p) lev
                   ==>
                     (fs:(A->bool)->((num->A->bool)#(num->A->bool)->
                       bool)^2^2->complex) p
                         (group_mul (general_linear_group
                           (fraction_ring(adic_completion_ring
                             (ring_of_integers k) p))) y x) = fs p x) /\
            (!x z. x IN group_carrier (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
                z IN IMAGE (local_at k p) lev
                   ==> fs p (group_mul (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers k)
                       p))) x z) = fs p x)`
  (LABEL_TAC "lr") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC STF_LOCAL_INVARIANT_SIDES THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "inv" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
     {ring_0(ring_of_integers k)})
        ==> ((lambda i j. ((xf:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
            local_integral_set k p /\
            ((lambda i j. (xf$i$j)
              p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN IMAGE (local_at
                k p) lev`
  (LABEL_TAC "xc") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC STF_LEVEL_COMPONENT THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
     {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
        ==> ((lambda i j. ((b:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
            local_integral_set k p`
  THENL
   [SUBGOAL_THEN
     `(!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
       {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
           ==> ((lambda i j. ((group_mul (general_linear_group
             (finite_adele_ring(ring_of_integers k)))
               (xf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
                 b)$i$j) p)
                :((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                  local_integral_set k p) /\
      (!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
        {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
           ==> ((lambda i j. ((group_mul (general_linear_group
             (finite_adele_ring(ring_of_integers k))) b
               (xf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2))$i$j)
                 p)
                :((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                  local_integral_set k p)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[STF_COMPONENT_CLAUSES] THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "c4" (fun th ->
      MP_TAC(SPEC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` th)
        THEN
      MP_TAC(SPEC `group_mul (general_linear_group
        (finite_adele_ring(ring_of_integers k))) (b:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2) xf` th) THEN
      MP_TAC(SPEC `group_mul (general_linear_group
        (finite_adele_ring(ring_of_integers k)))
          (xf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) b` th))
            THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT(DISCH_THEN(K ALL_TAC)) THEN
    CONJ_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[STF_COMPONENT_CLAUSES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!gx:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
        gx IN group_carrier (general_linear_group
          (finite_adele_ring(ring_of_integers k))) /\
        ~(((lambda i j. (gx$i$j) q):((num->A->bool)#(num->A->bool)->bool)^2^2)
          IN local_integral_set k q)
        ==> ffn gx = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "c5" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `q:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(((lambda i j. ((group_mul (general_linear_group
     (finite_adele_ring(ring_of_integers k))) (xf:((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2) b)$i$j)
         q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
      local_integral_set (k:A ring) q) /\
    ~(((lambda i j. ((group_mul (general_linear_group
      (finite_adele_ring(ring_of_integers k))) b
        (xf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2))$i$j)
          q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
      local_integral_set k q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[STF_COMPONENT_CLAUSES] THEN
    MP_TAC(ISPECL
     [`general_linear_group
        (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring))
            (q:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
      `local_integral_set (k:A ring) q`;
      `(lambda i j. ((xf:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (q:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `(lambda i j. ((b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (q:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`]
     IN_SUBGROUP_MUL_CANCEL) THEN
    MP_TAC(ISPECL
     [`general_linear_group
        (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring))
            (q:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
      `local_integral_set (k:A ring) q`;
      `(lambda i j. ((b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (q:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `(lambda i j. ((xf:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (q:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`]
     IN_SUBGROUP_MUL_CANCEL) THEN
    ASM_SIMP_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; STF_COMPONENT_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

let STF_UNIT_FACT_BI_INVARIANT = prove
 (`!(k:A ring) s lev s1 f fa ffn fs.
     number_field k /\ cbd_level k s lev /\
     (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})) /\
     is_unit_factorization k s1 f fa ffn fs /\
     (!p. p IN s1
          ==> (!x y z. x IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
                       y IN IMAGE (local_at k p) lev /\
                       z IN IMAGE (local_at k p) lev
                       ==> fs p (group_mul (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                           k) p))) y
                                  (group_mul (general_linear_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers k) p))) x z)) = fs p
                                        x))
     ==> is_bi_invariant_under k lev f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[is_bi_invariant_under] THEN
  MAP_EVERY X_GEN_TAC [`x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `gx:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
          THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o el 1 o CONJUNCTS o
    MATCH_MP STF_LEVEL_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   STF_LEVEL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->complex)->
       complex)^2^2 = group_id (general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` STF_FRAME_CLAUSES) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_matrix_map SND (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
        (num->A->bool)# (num->A->bool)->bool)^2^2` o
      last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
    THEN
  REWRITE_TAC[GSYM ring_matrix_map] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; STF_FRAME_CLAUSES; GROUP_MUL_LID;
               GROUP_MUL_RID] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `s1:(A->bool)->bool`;
    `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `ring_matrix_map SND (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
        (num->A->bool)# (num->A->bool)->bool)^2^2`;
    `ring_matrix_map SND (gx:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
        (num->A->bool)# (num->A->bool)->bool)^2^2`]
   STF_TENSOR_FIN_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[STF_FRAME_CLAUSES]);;

let STF_PURE_RECOGNIZE = prove
 (`!(k:A ring) s lev s1 f fa ff fs.
     number_field k /\ cbd_level k s lev /\ FINITE s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     is_unit_factorization k s1 f fa ff fs /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\
     (!g. ~(g IN group_carrier (general_linear_group(adele_ring k))) ==> f g =
       Cx(&0)) /\
     (!p. p IN s1
          ==> (!x y z. x IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
                       y IN IMAGE (local_at k p) lev /\
                       z IN IMAGE (local_at k p) lev
                       ==> fs p (group_mul (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                           k) p))) y
                                  (group_mul (general_linear_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers k) p))) x z)) = fs p
                                        x))
     ==> cbd_pure_test_fn k (cbd_ktypes k) lev s1 f`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `s1:(A->bool)->bool`; `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
        `fa:((A->complex)->complex)^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  STRIP_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`; `ffn:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
      STF_UNIT_FACT_CONTINUOUS_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
       STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
       ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `gx:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
        THEN
    ASM_CASES_TAC `(gx:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
        (general_linear_group(adele_ring k))` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC STF_UNIT_FACT_BI_INVARIANT THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->bool)->bool`; `s1:(A->bool)->bool`;
       `fa:((A->complex)->complex)^2^2->complex`;
      `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
        `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
          THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    MAP_EVERY EXISTS_TAC
     [`fa:((A->complex)->complex)^2^2->complex`;
       `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The restricted tensor of local test functions on GL2 of the finite        *)
(* adeles: compact sets that contain the boxes, local constancy, compact     *)
(* support.                                                                  *)
(* ------------------------------------------------------------------------- *)

let STF_TOPOLOGICAL_GROUP_FINITE = prove
 (`!k:A ring.
     number_field k ==> topological_group (general_linear_group
       (finite_adele_ring(ring_of_integers k)):(((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)^2^2)group) (general_linear_topology
           (finite_adele_ring(ring_of_integers k))
             (finite_adele_topology(ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring`
   (INST_TYPE [`:2`,`:N`] EXISTS_HAAR_MEASURE_GL_FINITE_ADELE)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[haar_measure]);;

let STF_FINITE_INTEGRAL_COMPACT = prove
 (`!k:A ring.
     number_field k
     ==> ?c. compact_in (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k))) c /\
             !b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
                b IN group_carrier (general_linear_group
                  (finite_adele_ring(ring_of_integers k))) /\
                b IN finite_level_zero (ring_of_integers k)
                       (ring_carrier(ring_of_integers k))
                ==> b IN c`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `IMAGE (ring_matrix_map SND:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->bool)->(num->
       A->bool)# (num->A->bool)->bool)^2^2)
      (adelic_level_one (k:A ring) (ring_carrier(ring_of_integers k)) INTER
       finite_adelic_gl_subgroup k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `general_linear_topology
     (adele_ring k) (adele_topology k):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
    ASM_SIMP_TAC[COMPACT_IN_ADELIC_LEVEL_ONE_FINITE_GL;
                 RING_IDEAL_CARRIER] THEN
    REWRITE_TAC[adele_ring; adele_topology] THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`;
      `finite_adele_ring(ring_of_integers (k:A ring))`;
      `infinite_adele_topology (k:A ring)`;
      `finite_adele_topology(ring_of_integers (k:A ring))`]
     (INST_TYPE [`:2`,`:N`]
        CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_FST_SND)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY;
                   DEDEKIND_RING_OF_INTEGERS] THEN
      MESON_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING; topological_ring];
      SIMP_TAC[]];
    X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      STRIP_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_INTER] THEN
    EXISTS_TAC `finite_gl_embedding (k:A ring) (b:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2)` THEN
    REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
    CONJ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[STF_FINITE_GL_EMBEDDING_IN_FINITE]] THEN
    REWRITE_TAC[adelic_level_one; IN_ELIM_THM; GSYM ring_matrix_map;
                FINITE_GL_EMBEDDING_COMPONENTS] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[ADELE_GL2_EMBEDDINGS_IN]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      FINITE_LEVEL_ZERO_SUBSET_LEVEL_ONE_CARRIER) THEN
    ASM_REWRITE_TAC[]]);;

let STF_LOCAL_EMBEDDING_COMPONENT = prove
 (`!(k:A ring) q p (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
     ==> ((lambda i j.
            ((local_gl_embedding (ring_of_integers k) q
              x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)$i$j) p)
          :((num->A->bool)#(num->A->bool)->bool)^2^2) =
         (if p = q then x else ring_matrix_1
           (fraction_ring(adic_completion_ring (ring_of_integers k) p)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA] THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT]);;

let STF_LOCAL_DIVIDE = prove
 (`!(k:A ring) q (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0(ring_of_integers k)})
       /\ b IN group_carrier (general_linear_group
         (finite_adele_ring(ring_of_integers k)))
     ==> ?b1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
            b1 IN group_carrier (general_linear_group
              (finite_adele_ring(ring_of_integers k))) /\
            group_mul (general_linear_group (finite_adele_ring(ring_of_integers
              k)))
              (local_gl_embedding (ring_of_integers k) q
                 ((lambda i j. (b$i$j)
                   q):((num->A->bool)#(num->A->bool)->bool)^2^2)) b1 = b /\
            ((lambda i j. (b1$i$j)
              q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                local_integral_set k q /\
            (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
              {ring_0(ring_of_integers k)}) /\ ~(p = q)
                 ==> ((lambda i j. (b1$i$j)
                   p):((num->A->bool)#(num->A->bool)->bool)^2^2) =
                     (lambda i j. (b$i$j) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((lambda i j. ((b:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2)$i$j)
       (q:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
    group_carrier(general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (q:A->bool))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[STF_COMPONENT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "in")
   (CONJUNCTS_THEN2 (LABEL_TAC "id")
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "mul")))) THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (finite_adele_ring(ring_of_integers k)))
      (local_gl_embedding (ring_of_integers (k:A ring)) q
         ((lambda i j. ((b:((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)^2^2)$i$j)
             (q:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2))
      (local_gl_embedding (ring_of_integers k) q
         (group_inv (general_linear_group (fraction_ring(adic_completion_ring
           (ring_of_integers (k:A ring)) (q:A->bool))))
            ((lambda i j. (b$i$j)
              q):((num->A->bool)#(num->A->bool)->bool)^2^2))):((A->bool)->
                (num->A->bool)# (num->A->bool)->bool)^2^2 =
    group_id (general_linear_group (finite_adele_ring(ring_of_integers k)))`
  ASSUME_TAC THENL
   [REMOVE_THEN "mul" (fun th ->
      ASM_SIMP_TAC[GSYM th; GROUP_INV; GROUP_MUL_RINV]);
    ALL_TAC] THEN
  REMOVE_THEN "mul" (K ALL_TAC) THEN
  EXISTS_TAC
   `group_mul (general_linear_group (finite_adele_ring(ring_of_integers k)))
      (local_gl_embedding (ring_of_integers (k:A ring)) q
         (group_inv (general_linear_group (fraction_ring(adic_completion_ring
           (ring_of_integers (k:A ring)) (q:A->bool))))
            ((lambda i j. ((b:((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)^2^2)$i$j)
                (q:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2)))
      (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LID];
    ASM_SIMP_TAC[STF_COMPONENT_CLAUSES; STF_LOCAL_EMBEDDING_COMPONENT;
                 GROUP_INV; GROUP_MUL_LINV; IN_SUBGROUP_ID;
                 STF_LOCAL_INTEGRAL_SET_SUBGROUP];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[STF_COMPONENT_CLAUSES; STF_LOCAL_EMBEDDING_COMPONENT;
                 GROUP_INV; GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP));
                 GROUP_MUL_LID]]);;

let STF_BOX_COMPACT = prove
 (`!(k:A ring) (c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool).
     number_field k
     ==> !t. FINITE t
             ==> (!p. p IN t ==> prime_ideal (ring_of_integers k) p /\ ~(p =
               {ring_0(ring_of_integers k)}) /\ compact_in
                 (general_linear_topology (fraction_ring(adic_completion_ring
                   (ring_of_integers k) p)) (adic_completion_field_topology
                     (ring_of_integers k) p)) (c p))
                 ==> ?cpt. compact_in (general_linear_topology
                   (finite_adele_ring(ring_of_integers k))
                     (finite_adele_topology(ring_of_integers k))) cpt /\
                           !b:((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool)^2^2.
                              b IN group_carrier (general_linear_group
                                (finite_adele_ring(ring_of_integers k))) /\
                              (!p. p IN t
                                   ==> ((lambda i j. (b$i$j)
                                     p):((num->A->bool)#(num->A->bool)->
                                       bool)^2^2) IN
                                       c p) /\
                              (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
                                {ring_0(ring_of_integers k)}) /\ ~(p IN t)
                                   ==> ((lambda i j. (b$i$j)
                                     p):((num->A->bool)#(num->A->bool)->
                                       bool)^2^2) IN
                                       local_integral_set k p)
                              ==> b IN cpt`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `c0:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2->bool` STRIP_ASSUME_TAC o
      MATCH_MP STF_FINITE_INTEGRAL_COMPACT) THEN
    EXISTS_TAC `c0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->bool`
      THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_LEVEL_ZERO_CARRIER_LOCAL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:A->bool`; `t:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
  EXISTS_TAC
   `IMAGE
     (\z:((num->A->bool)#(num->A->bool)->bool)^2^2#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2.
              group_mul (general_linear_group
                (finite_adele_ring(ring_of_integers k)))
                (local_gl_embedding (ring_of_integers (k:A ring)) q (FST z))
                (SND z))
          ((c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool) q
            CROSS c1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (general_linear_topology
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (q:A->bool))) (adic_completion_field_topology (ring_of_integers k) q))
          (general_linear_topology (finite_adele_ring(ring_of_integers k))
            (finite_adele_topology(ring_of_integers
              k))):(((num->A->bool)#(num->A->bool)->bool)^2^2#((A->bool)->
                (num->A->bool)# (num->A->bool)->bool)^2^2)topology` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_SIMP_TAC[STF_TOPOLOGICAL_GROUP_FINITE; CONTINUOUS_MAP_SND;
                 ETA_AX] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (q:A->bool)))
        (adic_completion_field_topology (ring_of_integers k)
          q):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_LOCAL_GL_EMBEDDING];
    ALL_TAC] THEN
  X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `b:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2`] STF_LOCAL_DIVIDE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY EXISTS_TAC
   [`(lambda i j. ((b:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2)$i$j)
       (q:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`;
         `b1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `p:A->bool = q` THENL
   [UNDISCH_TAC `(p:A->bool) IN t` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[IN_INSERT]]);;

let STF_TENSOR_LOCALLY_CONSTANT = prove
 (`!(k:A ring) s lev s1 (ffn:((A->bool)->(num->A->bool)#
   (num->A->bool)->bool)^2^2->complex) fs (b:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2).
     number_field k /\ cbd_level k s lev /\
     (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})) /\
     (!gx. gx IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
           (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
                ==> ((lambda i j. (gx$i$j)
                  p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                    local_integral_set k p)
           ==> ffn gx = cproduct s1 (\p. fs p (lambda i j. (gx$i$j) p))) /\
     (!gx. gx IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
           (?p. prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0(ring_of_integers k)}) /\ ~(p IN s1) /\
                ~(((lambda i j. (gx$i$j)
                  p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                  local_integral_set k p))
           ==> ffn gx = Cx(&0)) /\
     (!p. p IN s1
          ==> (!x y z. x IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
                       y IN IMAGE (local_at k p) lev /\
                       z IN IMAGE (local_at k p) lev
                       ==> fs p (group_mul (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                           k) p))) y
                                  (group_mul (general_linear_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers k) p))) x z)) = fs p
                                        x)) /\
     b IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k)))
     ==> ?v. open_in (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k))) v /\ b IN v /\ !h. h IN v
           ==> ffn h = ffn b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
    `lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC
   `left_coset (general_linear_group (finite_adele_ring(ring_of_integers k)))
     (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
      {x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
        finite_gl_embedding (k:A ring) x IN lev}` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group (finite_adele_ring(ring_of_integers
       k)):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group`;
         `general_linear_topology (finite_adele_ring(ring_of_integers k))
           (finite_adele_topology(ring_of_integers
             k)):(((A->bool)->(num->A->bool)#
               (num->A->bool)->bool)^2^2)topology`;
                 `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
      `{x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
        finite_gl_embedding (k:A ring) x IN lev}`]
     OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_SIMP_TAC[STF_TOPOLOGICAL_GROUP_FINITE];
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `group_id (general_linear_group
      (finite_adele_ring(ring_of_integers k))):((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2` THEN ASM_SIMP_TAC[GROUP_MUL_RID];
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `s1:(A->bool)->bool`; `ffn:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
          `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
     STF_TENSOR_FIN_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]]);;

let STF_TENSOR_COMPACT_SUPPORT = prove
 (`!(k:A ring) s1 (ffn:((A->bool)->(num->A->bool)#
   (num->A->bool)->bool)^2^2->complex)
     (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     number_field k /\ FINITE s1 /\
     (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})) /\
     (!p. p IN s1 ==> is_local_test_fn k p (fs p)) /\
     (!gx. gx IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
           (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
                ==> ((lambda i j. (gx$i$j)
                  p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                    local_integral_set k p)
           ==> ffn gx = cproduct s1 (\p. fs p (lambda i j. (gx$i$j) p))) /\
     (!gx. gx IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
           (?p. prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0(ring_of_integers k)}) /\ ~(p IN s1) /\
                ~(((lambda i j. (gx$i$j)
                  p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                  local_integral_set k p))
           ==> ffn gx = Cx(&0))
     ==> ?cpt. compact_in (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k))) cpt /\
               !b. b IN group_carrier (general_linear_group
                 (finite_adele_ring(ring_of_integers k))) /\ ~(b IN cpt) ==>
                   ffn b = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pr") (CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c4") (LABEL_TAC "c5")))))) THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    GEN `p:A->bool` o DISCH `(p:A->bool) IN s1` o
    CONJUNCT2 o UNDISCH o SPEC `p:A->bool`) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool` (LABEL_TAC
      "cs")) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `c:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`]
    STF_BOX_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s1:(A->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `cpt:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "box")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2` THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
     {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
        ==> ((lambda i j. ((b:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
            local_integral_set k p`
  THENL
   [ALL_TAC;
    USE_THEN "c5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP; GSYM CONJ_ASSOC]] THEN
  USE_THEN "c4" (MP_TAC o SPEC `b:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN
  USE_THEN "box" (MP_TAC o GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM] o
    SPEC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "cs" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[STF_COMPONENT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Existence of pure test functions with given components.                   *)
(* ------------------------------------------------------------------------- *)

let STF_PURE_EXISTS_GEN = prove
 (`!(k:A ring) s lev s1 fa fs.
     number_field k /\ cbd_level k s lev /\ FINITE s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\
     (!p. p IN s1
          ==> is_local_test_fn k p (fs p) /\
              (!x y z. x IN group_carrier (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  /\
                       y IN IMAGE (local_at k p) lev /\
                       z IN IMAGE (local_at k p) lev
                       ==> fs p (group_mul (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                           k) p))) y
                                  (group_mul (general_linear_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers k) p))) x z)) = fs p
                                        x))
     ==> ?f ffn. (!gx. ~(gx IN group_carrier (general_linear_group(adele_ring
       k))) ==> f gx = Cx(&0)) /\
                 is_unit_factorization k s1 f fa ffn fs /\
                 cbd_pure_test_fn k (cbd_ktypes k) lev s1 f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  REWRITE_TAC[FORALL_AND_THM;
              TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!p. p IN s1 ==> prime_ideal (ring_of_integers (k:A ring)) p /\
    ~(p = {ring_0(ring_of_integers k)})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC
   `ffn = \b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
            if !p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
              {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
                   ==> ((lambda i j. (b$i$j)
                     p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                       local_integral_set k p
            then cproduct s1
                   (\p.
                     (fs:(A->bool)->((num->A->bool)#(num->A->bool)->
                       bool)^2^2->complex) p
                          (lambda i j. (b$i$j) p))
            else Cx(&0)` THEN
  SUBGOAL_THEN
   `(!gx:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
        gx IN group_carrier (general_linear_group
          (finite_adele_ring(ring_of_integers k))) /\
        (!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
          {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
             ==> ((lambda i j. (gx$i$j)
               p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                 local_integral_set k p)
        ==> ffn gx =
            cproduct s1
             (\p.
               (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                 complex) p
                    (lambda i j. (gx$i$j) p))) /\
    (!gx:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
        gx IN group_carrier (general_linear_group
          (finite_adele_ring(ring_of_integers k))) /\
        (?p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
          {ring_0(ring_of_integers k)}) /\ ~(p IN s1) /\
             ~(((lambda i j. (gx$i$j)
               p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                 local_integral_set k p))
        ==> ffn gx = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ffn" THEN REWRITE_TAC[] THEN CONJ_TAC THEN
    X_GEN_TAC `gx:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC)) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:A->bool`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `is_fin_test_factor (k:A ring) (ffn:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2->complex)`
  ASSUME_TAC THENL
   [REWRITE_TAC[is_fin_test_factor; LET_DEF; LET_END_DEF;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
       DISCH_TAC THEN
      MATCH_MP_TAC STF_TENSOR_LOCALLY_CONSTANT THEN
      MAP_EVERY EXISTS_TAC
       [`s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `s1:(A->bool)->bool`;
        `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
          THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC STF_TENSOR_COMPACT_SUPPORT THEN
      MAP_EVERY EXISTS_TAC
       [`s1:(A->bool)->bool`;
         `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
           THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\gx:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. if gx IN
       group_carrier (general_linear_group(adele_ring k))
             then (fa:((A->complex)->complex)^2^2->complex) (lambda i j.
               FST(gx$i$j)) *
                  (ffn:((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)^2^2->complex) (lambda i j.
                      SND(gx$i$j))
             else Cx(&0)`;
    `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    ASM_REWRITE_TAC[is_unit_factorization] THEN CONJ_TAC THENL
     [MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
      EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    STRIP_TAC THEN MATCH_MP_TAC STF_PURE_RECOGNIZE THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->bool)->bool`; `fa:((A->complex)->complex)^2^2->complex`;
       `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
    ASM_REWRITE_TAC[]]);;

let STF_PURE_EXISTS = prove
 (`!(k:A ring) s lev s1 fa fs.
     number_field k /\ cbd_level k s lev /\
     FINITE s1 /\ s SUBSET s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\
     (!p. p IN s1
          ==> is_local_test_fn k p (fs p) /\
              (!x y z. x IN group_carrier (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  /\
                       y IN IMAGE (local_at k p) lev /\
                       z IN IMAGE (local_at k p) lev
                       ==> fs p (group_mul (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                           k) p))) y
                                  (group_mul (general_linear_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers k) p))) x z)) = fs p
                                        x))
     ==> ?f ffn. is_unit_factorization k s1 f fa ffn fs /\
                 cbd_pure_test_fn k (cbd_ktypes k) lev s1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `s1:(A->bool)->bool`; `fa:((A->complex)->complex)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
      STF_PURE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ffn:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2->complex` THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The components of a pure test function that is not 0 on GL2 are           *)
(* bi-invariant under the local images of the level (STF_PURE_COMPONENTS).   *)
(* ------------------------------------------------------------------------- *)

let STF_LEVEL_LOCAL_SECTION = prove
 (`!(k:A ring) s U p (y:((num->A->bool)#(num->A->bool)->bool)^2^2).
     cbd_level k s U /\ prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)}) /\ y IN IMAGE (local_at k p) U
     ==> finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) p y) IN U`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC
    `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool` o
    MATCH_MP STF_LEVEL_PRODUCT_FORM) THEN
  MATCH_MP_TAC STF_LEVEL_LOCAL_EMBED THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->bool)->bool`;
     `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC STF_LEVEL_LOCAL_AT_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`;
        `u:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`; `p:A->bool`]
     STF_LEVEL_LOCAL_AT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let STF_LOCAL_REPLACE = prove
 (`!(k:A ring) p (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
   (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
       /\ b IN group_carrier (general_linear_group
         (finite_adele_ring(ring_of_integers k))) /\ x IN group_carrier
           (general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers k) p)))
     ==> ?b1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
            b1 IN group_carrier (general_linear_group
              (finite_adele_ring(ring_of_integers k))) /\
            ((lambda i j. (b1$i$j)
              p):((num->A->bool)#(num->A->bool)->bool)^2^2) = x /\
            (!q. prime_ideal (ring_of_integers k) q /\ ~(q =
              {ring_0(ring_of_integers k)}) /\ ~(q = p)
                 ==> ((lambda i j. (b1$i$j)
                   q):((num->A->bool)#(num->A->bool)->bool)^2^2) =
                     (lambda i j. (b$i$j) q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((lambda i j. ((b:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2)$i$j)
       (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
    group_carrier(general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (p:A->bool))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[STF_COMPONENT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `?w:((num->A->bool)#(num->A->bool)->bool)^2^2.
       w IN group_carrier(general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
           (p:A->bool)))) /\
       group_mul (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring)) (p:A->bool)))) w
         ((lambda i j. ((b:((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)^2^2)$i$j)
             (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2) = x`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `group_mul (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (p:A->bool))))
         (x:((num->A->bool)#(num->A->bool)->bool)^2^2)
        (group_inv (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) (p:A->bool))))
           ((lambda i j. ((b:((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)^2^2)$i$j)
               (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2))` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_gl_embedding (ring_of_integers (k:A ring)) p
     (w:((num->A->bool)#(num->A->bool)->bool)^2^2) IN group_carrier
       (general_linear_group (finite_adele_ring(ring_of_integers k)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (general_linear_group (finite_adele_ring(ring_of_integers k)))
      (local_gl_embedding (ring_of_integers (k:A ring)) p
        (w:((num->A->bool)#(num->A->bool)->bool)^2^2))
      (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL];
    ASM_SIMP_TAC[STF_COMPONENT_CLAUSES; STF_LOCAL_EMBEDDING_COMPONENT];
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[STF_COMPONENT_CLAUSES; STF_LOCAL_EMBEDDING_COMPONENT;
                 GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP));
                 GROUP_MUL_LID]]);;

let STF_PURE_FIN_INVARIANT = prove
 (`!(k:A ring) lev s1 f fa ffn fs (a0:((A->complex)->complex)^2^2)
   (xf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
     (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     is_bi_invariant_under k lev f /\
     is_unit_factorization k s1 f fa ffn fs /\
     a0 IN group_carrier (general_linear_group(infinite_adele_ring k)) /\ ~(fa
       a0 = Cx(&0)) /\
     xf IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\ finite_gl_embedding k xf IN
         lev /\ b IN group_carrier (general_linear_group
           (finite_adele_ring(ring_of_integers k)))
     ==> ffn (group_mul (general_linear_group
       (finite_adele_ring(ring_of_integers k))) xf b) = ffn b /\
         ffn (group_mul (general_linear_group
           (finite_adele_ring(ring_of_integers k))) b xf) = ffn b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  REWRITE_TAC[GSYM ring_matrix_map] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring k)) (arch_gl_embedding (k:A
     ring) (a0:((A->complex)->complex)^2^2))
      (finite_gl_embedding k (b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)) IN group_carrier
          (general_linear_group(adele_ring k)) /\
    finite_gl_embedding k (xf:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2) IN group_carrier
        (general_linear_group(adele_ring k)) /\
    ring_matrix_map FST
      (group_mul (general_linear_group(adele_ring k)) (arch_gl_embedding k a0)
         (finite_gl_embedding k b)) = a0 /\
    ring_matrix_map SND
      (group_mul (general_linear_group(adele_ring k)) (arch_gl_embedding k a0)
         (finite_gl_embedding k b)) = b /\
    ring_matrix_map FST (finite_gl_embedding k xf) = group_id
      (general_linear_group(infinite_adele_ring k)) /\
    ring_matrix_map SND (finite_gl_embedding k xf) = xf`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[STF_FRAME_CLAUSES; GROUP_MUL; GROUP_MUL_RID;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`finite_gl_embedding (k:A ring) (xf:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2)`;
    `group_mul (general_linear_group(adele_ring k)) (arch_gl_embedding (k:A
      ring) (a0:((A->complex)->complex)^2^2))
       (finite_gl_embedding k (b:((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)^2^2))`] o
    GEN_REWRITE_RULE I [is_bi_invariant_under]) THEN
  ASM_SIMP_TAC[GROUP_MUL; STF_FRAME_CLAUSES; GROUP_MUL_LID;
               GROUP_MUL_RID] THEN
  ASM_SIMP_TAC[COMPLEX_EQ_MUL_LCANCEL]);;

let STF_TENSOR_SPLIT = prove
 (`!(k:A ring) s1 (ffn:((A->bool)->(num->A->bool)#
   (num->A->bool)->bool)^2^2->complex)
     (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
    (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
      (b1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     FINITE s1 /\ (!q. q IN s1 ==> prime_ideal (ring_of_integers k) q /\ ~(q =
       {ring_0(ring_of_integers k)})) /\
     (!gx. gx IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
           (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
                ==> ((lambda i j. (gx$i$j)
                  p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                    local_integral_set k p)
           ==> ffn gx = cproduct s1 (\p. fs p (lambda i j. (gx$i$j) p))) /\
     p IN s1 /\ b IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
     (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0(ring_of_integers
       k)}) /\ ~(q IN s1)
          ==> ((lambda i j. (b$i$j)
            q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set
              k q) /\
     b1 IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
     (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0(ring_of_integers
       k)}) /\ ~(q = p)
          ==> ((lambda i j. (b1$i$j)
            q):((num->A->bool)#(num->A->bool)->bool)^2^2) = (lambda i j.
              (b$i$j) q))
     ==> ffn b1 =
         fs p (lambda i j. (b1$i$j) p) *
         cproduct (s1 DELETE p) (\q. fs q (lambda i j. (b$i$j) q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2 (LABEL_TAC "c4") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "int")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")))))))) THEN
  USE_THEN "c4" (MP_TAC o SPEC `b1:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q:A->bool = p)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((q:A->bool) IN s1)` THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`\p:A->bool.
     (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
                   (lambda i j. ((b1:((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)^2^2)$i$j) p)`;
    `s1:(A->bool)->bool`; `p:A->bool`] CPRODUCT_DELETE_GEN) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
  X_GEN_TAC `q:A->bool` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  USE_THEN "eq" MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let STF_PURE_COMPONENTS_CORE = prove
 (`!(k:A ring) s lev s1 f fa ffn fs p (a0:((A->complex)->complex)^2^2)
   (b0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     number_field k /\ cbd_level k s lev /\ FINITE s1 /\
     (!q. q IN s1 ==> prime_ideal (ring_of_integers k) q /\ ~(q =
       {ring_0(ring_of_integers k)})) /\
     is_bi_invariant_under k lev f /\
     is_unit_factorization k s1 f fa ffn fs /\
     a0 IN group_carrier (general_linear_group(infinite_adele_ring k)) /\ ~(fa
       a0 = Cx(&0)) /\
     b0 IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\ ~(ffn b0 = Cx(&0)) /\ p IN
         s1
     ==> (!x y z. x IN group_carrier (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
                  y IN IMAGE (local_at k p) lev /\
                  z IN IMAGE (local_at k p) lev
                  ==> fs p (group_mul (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                      p))) y
                             (group_mul (general_linear_group
                               (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) p))) x z)) = fs p x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c4")
   (CONJUNCTS_THEN2 (LABEL_TAC "c5") (K ALL_TAC))) THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
    {ring_0(ring_of_integers k)})` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0(ring_of_integers
     k)}) /\ ~(q IN s1)
        ==> ((lambda i j. ((b0:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
            local_integral_set (k:A ring) q`
  (LABEL_TAC "int") THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `((lambda i j. ((b0:((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2)$i$j)
         (q:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
      local_integral_set (k:A ring) q` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((ffn:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2->complex) b0 = Cx(&0))` THEN
    REWRITE_TAC[] THEN USE_THEN "c5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `q:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `y:((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `z:((num->A->bool)#(num->A->bool)->bool)^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `p:A->bool`]
   STF_LEVEL_LOCAL_IMAGE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `(y:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
     group_carrier(general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (p:A->bool)))) /\
    (z:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
      group_carrier(general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) (p:A->bool))))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) p
        (y:((num->A->bool)#(num->A->bool)->bool)^2^2)) IN lev /\
    finite_gl_embedding k
      (local_gl_embedding (ring_of_integers k) p
        (z:((num->A->bool)#(num->A->bool)->bool)^2^2)) IN lev`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC STF_LEVEL_LOCAL_SECTION THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `b0:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2`; `x:((num->A->bool)#(num->A->bool)->bool)^2^2`]
    STF_LOCAL_REPLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "b1p") (LABEL_TAC "b1q")))) THEN
  SUBGOAL_THEN
   `local_gl_embedding (ring_of_integers (k:A ring)) p
     (y:((num->A->bool)#(num->A->bool)->bool)^2^2) IN group_carrier
       (general_linear_group (finite_adele_ring(ring_of_integers k))) /\
    local_gl_embedding (ring_of_integers k) p
      (z:((num->A->bool)#(num->A->bool)->bool)^2^2) IN group_carrier
        (general_linear_group (finite_adele_ring(ring_of_integers k))) /\
    group_mul (general_linear_group (finite_adele_ring(ring_of_integers k)))
      (b1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
      (local_gl_embedding (ring_of_integers k) p
        (z:((num->A->bool)#(num->A->bool)->bool)^2^2)) IN group_carrier
          (general_linear_group (finite_adele_ring(ring_of_integers k)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!t0 t1 t2 w c (u:complex) v.
        t2 = t1 /\ ~(t0 = Cx(&0)) /\ t0 = w * c /\ t1 = v * c /\ t2 = u * c
        ==> u = v`) THEN
  MAP_EVERY EXISTS_TAC
   [`(ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex) b0`;
     `(ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex) b1`;
    `(ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
       (group_mul (general_linear_group (finite_adele_ring(ring_of_integers
         k)))
          (local_gl_embedding (ring_of_integers (k:A ring)) p
            (y:((num->A->bool)#(num->A->bool)->bool)^2^2))
          (group_mul (general_linear_group (finite_adele_ring(ring_of_integers
            k))) (b1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
             (local_gl_embedding (ring_of_integers k) p
               (z:((num->A->bool)#(num->A->bool)->bool)^2^2))))`;
    `(fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
      (lambda i j. ((b0:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j) p)`;
    `cproduct (s1 DELETE p)
       (\q. (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
         q
              (lambda i j. ((b0:((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)^2^2)$i$j) q))`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
         `s1:(A->bool)->bool`; `f:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
        `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `a0:((A->complex)->complex)^2^2`;
      `local_gl_embedding (ring_of_integers (k:A ring)) p
        (z:((num->A->bool)#(num->A->bool)->bool)^2^2):((A->bool)->(num->A->
          bool)# (num->A->bool)->bool)^2^2`;
      `b1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
        STF_PURE_FIN_INVARIANT) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
         `s1:(A->bool)->bool`; `f:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
        `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `a0:((A->complex)->complex)^2^2`;
      `local_gl_embedding (ring_of_integers (k:A ring)) p
        (y:((num->A->bool)#(num->A->bool)->bool)^2^2):((A->bool)->(num->A->
          bool)# (num->A->bool)->bool)^2^2`;
      `group_mul (general_linear_group (finite_adele_ring(ring_of_integers k)))
        (b1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
         (local_gl_embedding (ring_of_integers (k:A ring)) p
           (z:((num->A->bool)#(num->A->bool)->bool)^2^2))`]
     STF_PURE_FIN_INVARIANT) THEN
    ASM_SIMP_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`k:A ring`; `s1:(A->bool)->bool`; `ffn:((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `p:A->bool`; `b0:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2`; `b0:((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)^2^2`]
     STF_TENSOR_SPLIT) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `s1:(A->bool)->bool`; `ffn:((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `p:A->bool`; `b0:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2`; `b1:((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)^2^2`]
     STF_TENSOR_SPLIT) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `s1:(A->bool)->bool`; `ffn:((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `p:A->bool`; `b0:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2`;
      `group_mul (general_linear_group (finite_adele_ring(ring_of_integers k)))
         (local_gl_embedding (ring_of_integers (k:A ring)) p
           (y:((num->A->bool)#(num->A->bool)->bool)^2^2))
         (group_mul (general_linear_group (finite_adele_ring(ring_of_integers
           k))) (b1:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
            (local_gl_embedding (ring_of_integers k) p
              (z:((num->A->bool)#(num->A->bool)->bool)^2^2)))`]
     STF_TENSOR_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_MUL; STF_COMPONENT_CLAUSES;
                 STF_LOCAL_EMBEDDING_COMPONENT;
                 GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP));
                 GROUP_MUL_LID; GROUP_MUL_RID]]);;

let STF_PURE_COMPONENTS = prove
 (`!(k:A ring) s lev s1 f fa ffn fs p.
     number_field k /\ cbd_level k s lev /\
     cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
     is_unit_factorization k s1 f fa ffn fs /\
     ~(!gx. gx IN group_carrier (general_linear_group(adele_ring k)) ==> f gx =
       Cx(&0)) /\
     p IN s1
     ==> (!x y z. x IN group_carrier (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
                  y IN IMAGE (local_at k p) lev /\
                  z IN IMAGE (local_at k p) lev
                  ==> fs p (group_mul (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                      p))) y
                             (group_mul (general_linear_group
                               (fraction_ring(adic_completion_ring
                                 (ring_of_integers k) p))) x z)) = fs p x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn])
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))))) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `gz:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` STRIP_ASSUME_TAC)
      THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr0")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `gz:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` o last o CONJUNCTS o
    GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  ASM_REWRITE_TAC[GSYM ring_matrix_map] THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC `~((f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) gz =
        Cx(&0))` THEN
    REWRITE_TAC[th; COMPLEX_ENTIRE; DE_MORGAN_THM]) THEN
  STRIP_TAC THEN MATCH_MP_TAC STF_PURE_COMPONENTS_CORE THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->bool)->bool`; `s1:(A->bool)->bool`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`; `ffn:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2->complex`;
    `ring_matrix_map FST (gz:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->complex)->
        complex)^2^2`;
    `ring_matrix_map SND (gz:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
        (num->A->bool)# (num->A->bool)->bool)^2^2`] THEN
  ASM_SIMP_TAC[STF_FRAME_CLAUSES; RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Replacing components of a pure test function (STF_PURE_REPLACE): the      *)
(* spherical functions are local test functions, the restricted tensor of    *)
(* local test functions is a finite test factor without any invariance, and  *)
(* a function with a unit factorization that is 0 on GL2 has a factor 0.     *)
(* ------------------------------------------------------------------------- *)

let STF_TOPOLOGICAL_GROUP_LOCAL = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})
     ==> topological_group (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k)
         p)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
           (general_linear_topology (fraction_ring(adic_completion_ring
             (ring_of_integers k) p)) (adic_completion_field_topology
               (ring_of_integers k) p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[haar_measure]);;

let STF_SPHERICAL_LOCAL_TEST_FN = prove
 (`!(k:A ring) p (fv:((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)}) /\ fv IN cbd_local_spherical k p
     ==> is_local_test_fn k p fv /\
         (!x y z. x IN group_carrier (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
                  y IN local_integral_set k p /\
                  z IN local_integral_set k p
                  ==> fv (group_mul (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                      p))) y (group_mul (general_linear_group
                        (fraction_ring(adic_completion_ring (ring_of_integers
                          k) p))) x z)) =
                      fv x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_local_spherical; hecke_functions; IN_ELIM_THM;
              COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "off")
     (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "fin")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STF_TOPOLOGICAL_GROUP_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    STF_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`x:((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `y:((num->A->bool)#(num->A->bool)->bool)^2^2`;
        `z:((num->A->bool)#(num->A->bool)->bool)^2^2`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL]] THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
    EXISTS_TAC
     `left_coset (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (p:A->bool))))
         (x:((num->A->bool)#(num->A->bool)->bool)^2^2)
        (local_integral_set (k:A ring) p)` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers (k:A ring))
           (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
        `general_linear_topology (fraction_ring(adic_completion_ring
          (ring_of_integers k) p)) (adic_completion_field_topology
            (ring_of_integers k)
              p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
                `x:((num->A->bool)#(num->A->bool)->bool)^2^2`;
        `local_integral_set (k:A ring) p`]
       OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC
        THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `UNIONS {left_coset (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (p:A->bool)))) x
              (local_integral_set (k:A ring) p) | x |
            x IN group_carrier (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                (p:A->bool)))) /\
            ~((fv:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) x =
              Cx(&0))}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
    ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN STRIP_TAC THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology (fraction_ring(adic_completion_ring
      (ring_of_integers k) p)) (adic_completion_field_topology
        (ring_of_integers k)
          p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology` THEN
            ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
    MP_TAC(ISPECL
     [`general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring))
         (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
      `general_linear_topology (fraction_ring(adic_completion_ring
        (ring_of_integers k) p)) (adic_completion_field_topology
          (ring_of_integers k)
            p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
              `x:((num->A->bool)#(num->A->bool)->bool)^2^2`]
     TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
      REWRITE_TAC[IN_UNIONS] THEN
    ONCE_REWRITE_TAC[TAUT `a /\ ~b ==> c <=> a /\ ~c ==> b`] THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `left_coset (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (p:A->bool))))
         (x:((num->A->bool)#(num->A->bool)->bool)^2^2)
        (local_integral_set (k:A ring) p)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC
       `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[]]]);;

let STF_CONTINUOUS_COMPONENT = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})
     ==> continuous_map (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k)),general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p))
           (\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. (lambda i
             j. (b$i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. (lambda i j.
     (b$i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2) =
    local_at (k:A ring) p o finite_gl_embedding k`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; STF_LOCAL_AT_FINITE_GL_EMBEDDING];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
    k):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
  ASM_SIMP_TAC[STF_CONTINUOUS_FINITE_GL_EMBEDDING;
               STF_CONTINUOUS_LOCAL_AT]);;

let STF_TENSOR_LOCALLY_CONSTANT_GEN = prove
 (`!(k:A ring) s lev s1 (ffn:((A->bool)->(num->A->bool)#
   (num->A->bool)->bool)^2^2->complex)
    (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
      (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     number_field k /\ cbd_level k s lev /\ FINITE s1 /\
     (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})) /\
     (!p. p IN s1 ==> is_local_test_fn k p (fs p)) /\
     (!gx. gx IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
           (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
                ==> ((lambda i j. (gx$i$j)
                  p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                    local_integral_set k p)
           ==> ffn gx = cproduct s1 (\p. fs p (lambda i j. (gx$i$j) p))) /\
     (!gx. gx IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k))) /\
           (?p. prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0(ring_of_integers k)}) /\ ~(p IN s1) /\
                ~(((lambda i j. (gx$i$j)
                  p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                  local_integral_set k p))
           ==> ffn gx = Cx(&0)) /\
     b IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k)))
     ==> ?v. open_in (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers k))) v /\ b IN v /\ !h. h IN v
           ==> ffn h = ffn b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
     (CONJUNCTS_THEN2 (LABEL_TAC "lt") (CONJUNCTS_THEN2 (LABEL_TAC "c4")
       (CONJUNCTS_THEN2 (LABEL_TAC "c5") ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `!p. p IN s1
        ==> ?vp. open_in (general_linear_topology
          (fraction_ring(adic_completion_ring (ring_of_integers k) p))
            (adic_completion_field_topology (ring_of_integers k) p)) vp /\
                 ((lambda i j. ((b:((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool)^2^2)$i$j)
                     p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN vp /\
                 (!x. x IN vp
                      ==>
                        (fs:(A->bool)->((num->A->bool)#(num->A->bool)->
                          bool)^2^2->complex) p x =
                          fs p (lambda i j. (b$i$j) p))`
  MP_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "lt" (MP_TAC o SPEC `p:A->bool`) THEN
    ASM_REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    DISCH_THEN(MP_TAC o
      SPEC `(lambda i j. ((b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2` o CONJUNCT1)
            THEN
    ASM_SIMP_TAC[STF_COMPONENT_CLAUSES];
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN
      `v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool` (LABEL_TAC
        "vs"))] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
    `lev:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!x q. finite_gl_embedding (k:A ring) x IN lev /\ prime_ideal
     (ring_of_integers k) q /\ ~(q = {ring_0(ring_of_integers k)})
          ==> (((lambda i j. ((group_mul (general_linear_group
            (finite_adele_ring(ring_of_integers k)))
              (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) x)$i$j)
                q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
               local_integral_set k q <=>
               ((lambda i j. (b$i$j)
                 q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                   local_integral_set k q)`
  (LABEL_TAC "intq") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
         `x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
      `q:A->bool`] STF_LEVEL_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[STF_COMPONENT_CLAUSES] THEN
    MP_TAC(ISPECL
     [`general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring))
         (q:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
      `local_integral_set (k:A ring) q`;
      `(lambda i j. ((b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (q:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `(lambda i j. ((x:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (q:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`]
     IN_SUBGROUP_MUL_CANCEL) THEN
    ASM_SIMP_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; STF_COMPONENT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in (general_linear_topology (finite_adele_ring(ring_of_integers k))
     (finite_adele_topology(ring_of_integers k)))
      (left_coset (general_linear_group (finite_adele_ring(ring_of_integers
        k))) (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
         {x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
           finite_gl_embedding (k:A ring) x IN lev}) /\
    b IN left_coset (general_linear_group (finite_adele_ring(ring_of_integers
      k))) (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
           {x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
             finite_gl_embedding (k:A ring) x IN lev}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group (finite_adele_ring(ring_of_integers
         k)):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group`;
           `general_linear_topology (finite_adele_ring(ring_of_integers k))
             (finite_adele_topology(ring_of_integers
               k)):(((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool)^2^2)topology`;
                   `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
        `{x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
          finite_gl_embedding (k:A ring) x IN lev}`]
       OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
      ASM_SIMP_TAC[STF_TOPOLOGICAL_GROUP_FINITE];
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `group_id (general_linear_group
        (finite_adele_ring(ring_of_integers k))):((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2` THEN
      ASM_SIMP_TAC[GROUP_MUL_RID]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0(ring_of_integers
     k)}) /\ ~(q IN s1)
        ==> ((lambda i j. ((b:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
            local_integral_set (k:A ring) q`
  THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP; GSYM CONJ_ASSOC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `left_coset (general_linear_group (finite_adele_ring(ring_of_integers k)))
       (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
        {x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
          finite_gl_embedding (k:A ring) x IN lev}` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
      DISCH_TAC THEN
    SUBGOAL_THEN
     `(ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
       (group_mul (general_linear_group (finite_adele_ring(ring_of_integers
         k))) (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) x) =
           Cx(&0) /\
      ffn b = Cx(&0)`
     (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN USE_THEN "c5" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    EXISTS_TAC `q:A->bool` THEN ASM_SIMP_TAC[]] THEN
  EXISTS_TAC
   `INTERS
     (left_coset (general_linear_group (finite_adele_ring(ring_of_integers k)))
       (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
        {x:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
          finite_gl_embedding (k:A ring) x IN lev} INSERT
      IMAGE (\p. {h:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 | h
        IN group_carrier (general_linear_group
          (finite_adele_ring(ring_of_integers k))) /\
                           ((lambda i j. (h$i$j)
                             p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                           (v:(A->bool)->((num->A->bool)#(num->A->bool)->
                             bool)^2^2->bool) p}) s1)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_INTERS THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY;
                 FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2. (lambda i j.
       (b$i$j) (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `general_linear_topology (finite_adele_ring(ring_of_integers k))
        (finite_adele_topology(ring_of_integers
          k)):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)topology`;
            `general_linear_topology (fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring)) (p:A->bool)))
                (adic_completion_field_topology (ring_of_integers k)
                  p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
      `(v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool) p`]
        OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[STF_CONTINUOUS_COMPONENT;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    REWRITE_TAC[IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    X_GEN_TAC `h:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "hv")) THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0(ring_of_integers
       k)}) /\ ~(q IN s1)
          ==> ((lambda i j. ((group_mul (general_linear_group
            (finite_adele_ring(ring_of_integers k)))
              (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) x)$i$j)
                q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
              local_integral_set (k:A ring) q`
    ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "vs" (fun vs ->
      ASM_SIMP_TAC[GROUP_MUL] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(SPEC `p:A->bool` vs)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_SIMP_TAC[]]);;

let STF_PRESCRIBED_COMPONENTS = prove
 (`!(k:A ring) (xs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2).
     !t. FINITE t
         ==> (!p. p IN t ==> prime_ideal (ring_of_integers k) p /\ ~(p =
           {ring_0(ring_of_integers k)}) /\ xs p IN group_carrier
             (general_linear_group (fraction_ring(adic_completion_ring
               (ring_of_integers k) p))))
             ==> ?b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
                    b IN group_carrier (general_linear_group
                      (finite_adele_ring(ring_of_integers k))) /\
                    (!p. p IN t ==> ((lambda i j. (b$i$j)
                      p):((num->A->bool)#(num->A->bool)->bool)^2^2) = xs p) /\
                    (!q. prime_ideal (ring_of_integers k) q /\ ~(q =
                      {ring_0(ring_of_integers k)}) /\ ~(q IN t)
                         ==> ((lambda i j. (b$i$j)
                           q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                             local_integral_set k q)`,
  MAP_EVERY X_GEN_TAC [`k:A ring`;
    `xs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2`] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    EXISTS_TAC `group_id (general_linear_group
      (finite_adele_ring(ring_of_integers k))):((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2` THEN REWRITE_TAC[GROUP_ID] THEN
    REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    SIMP_TAC[STF_IDENTITY_COMPONENT; STF_LOCAL_INTEGRAL_SET_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:A->bool`; `t:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "bt") (LABEL_TAC "bi")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:A->bool`; `b:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2`;
       `(xs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2) q`]
   STF_LOCAL_REPLACE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b1:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "b1q"))) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THENL
   [ASM_CASES_TAC `p:A->bool = q` THENL
     [UNDISCH_TAC `(p:A->bool) IN t` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[]]);;

let STF_UNIT_FACT_ZERO = prove
 (`!(k:A ring) s1 f fa ffn fs.
     FINITE s1 /\ (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})) /\
     is_unit_factorization k s1 f fa ffn fs /\
     (!gx. gx IN group_carrier (general_linear_group(adele_ring k)) ==> f gx =
       Cx(&0))
     ==> (!a. a IN group_carrier (general_linear_group(infinite_adele_ring k))
       ==> fa a = Cx(&0)) \/
         (?p. p IN s1 /\ !x. x IN group_carrier (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))) ==> fs
             p x = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fz")))) THEN
  MATCH_MP_TAC(TAUT `(~a /\ ~b ==> F) ==> a \/ b`) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP])
   (MP_TAC o REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`;
                          NOT_FORALL_THM; NOT_IMP; RIGHT_IMP_EXISTS_THM;
                          SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `xs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2` (LABEL_TAC "xs"))
      THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:((A->complex)->complex)^2^2` STRIP_ASSUME_TAC)
    THEN
  MP_TAC(ISPECL [`k:A ring`;
    `xs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2`]
    STF_PRESCRIBED_COMPONENTS) THEN
  DISCH_THEN(MP_TAC o SPEC `s1:(A->bool)->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "bx") (LABEL_TAC "bi")))) THEN
  SUBGOAL_THEN
   `(ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex) b =
    cproduct s1
     (\p. (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
       (lambda i j. ((b:((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)^2^2)$i$j) p))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [is_unit_factorization]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (group_mul (general_linear_group(adele_ring k)) (arch_gl_embedding (k:A
        ring) (a0:((A->complex)->complex)^2^2))
         (finite_gl_embedding k (b:((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)^2^2))) =
    fa a0 * ffn b`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      SPEC `group_mul (general_linear_group(adele_ring k)) (arch_gl_embedding
        (k:A ring) (a0:((A->complex)->complex)^2^2))
              (finite_gl_embedding k (b:((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)^2^2))` o
      last o CONJUNCTS o GEN_REWRITE_RULE I [is_unit_factorization]) THEN
    REWRITE_TAC[GSYM ring_matrix_map] THEN
    ASM_SIMP_TAC[STF_FRAME_CLAUSES; GROUP_MUL; GROUP_MUL_RID;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (group_mul (general_linear_group(adele_ring k)) (arch_gl_embedding (k:A
        ring) (a0:((A->complex)->complex)^2^2))
         (finite_gl_embedding k (b:((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)^2^2))) = Cx(&0)`
  SUBST1_TAC THENL
   [USE_THEN "fz" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[STF_FRAME_CLAUSES; GROUP_MUL];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

let STF_TENSOR_UNIT_FACTORIZATION = prove
 (`!(k:A ring) s lev s1 fa
   (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     number_field k /\ cbd_level k s lev /\ FINITE s1 /\
     (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})) /\
     is_arch_test_factor k fa /\
     (!p. p IN s1 ==> is_local_test_fn k p (fs p))
     ==> ?f ffn. (!gx. ~(gx IN group_carrier (general_linear_group(adele_ring
       k))) ==> f gx = Cx(&0)) /\
                 is_unit_factorization k s1 f fa ffn fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `ffn = \b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
            if !p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
              {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
                   ==> ((lambda i j. (b$i$j)
                     p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                       local_integral_set k p
            then cproduct s1
                   (\p.
                     (fs:(A->bool)->((num->A->bool)#(num->A->bool)->
                       bool)^2^2->complex) p
                          (lambda i j. (b$i$j) p))
            else Cx(&0)` THEN
  SUBGOAL_THEN
   `(!gx:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
        gx IN group_carrier (general_linear_group
          (finite_adele_ring(ring_of_integers k))) /\
        (!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
          {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
             ==> ((lambda i j. (gx$i$j)
               p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                 local_integral_set k p)
        ==> ffn gx =
            cproduct s1
             (\p.
               (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                 complex) p
                    (lambda i j. (gx$i$j) p))) /\
    (!gx:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
        gx IN group_carrier (general_linear_group
          (finite_adele_ring(ring_of_integers k))) /\
        (?p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
          {ring_0(ring_of_integers k)}) /\ ~(p IN s1) /\
             ~(((lambda i j. (gx$i$j)
               p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                 local_integral_set k p))
        ==> ffn gx = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ffn" THEN REWRITE_TAC[] THEN CONJ_TAC THEN
    X_GEN_TAC `gx:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC)) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:A->bool`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `is_fin_test_factor (k:A ring) (ffn:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2->complex)`
  ASSUME_TAC THENL
   [REWRITE_TAC[is_fin_test_factor; LET_DEF; LET_END_DEF;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
       DISCH_TAC THEN
      MATCH_MP_TAC STF_TENSOR_LOCALLY_CONSTANT_GEN THEN
      MAP_EVERY EXISTS_TAC
       [`s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `s1:(A->bool)->bool`;
        `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
          THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC STF_TENSOR_COMPACT_SUPPORT THEN
      MAP_EVERY EXISTS_TAC
       [`s1:(A->bool)->bool`;
         `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
           THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\gx:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. if gx IN
       group_carrier (general_linear_group(adele_ring k))
             then (fa:((A->complex)->complex)^2^2->complex) (lambda i j.
               FST(gx$i$j)) *
                  (ffn:((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)^2^2->complex) (lambda i j.
                      SND(gx$i$j))
             else Cx(&0)`;
    `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`] THEN
  CONJ_TAC THENL
   [SIMP_TAC[]; ASM_REWRITE_TAC[is_unit_factorization] THEN SIMP_TAC[]]);;

let STF_PURE_ZERO = prove
 (`!(k:A ring) s lev s1 f fa ffn fs.
     number_field k /\ cbd_level k s lev /\ FINITE s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     is_unit_factorization k s1 f fa ffn fs /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\
     (!gx. f gx = Cx(&0))
     ==> cbd_pure_test_fn k (cbd_ktypes k) lev s1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`; `ffn:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
      STF_UNIT_FACT_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[is_bi_invariant_under] THEN CONJ_TAC THENL
   [EXISTS_TAC `{}:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
       REWRITE_TAC[COMPACT_IN_EMPTY];
    MAP_EVERY EXISTS_TAC
     [`fa:((A->complex)->complex)^2^2->complex`;
       `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
    ASM_REWRITE_TAC[]]);;

let STF_UNIT_FACT_VANISH = prove
 (`!(k:A ring) s1 f fa ffn fs.
     FINITE s1 /\ (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0(ring_of_integers k)})) /\
     is_unit_factorization k s1 f fa ffn fs /\
     ((!a. a IN group_carrier (general_linear_group(infinite_adele_ring k)) ==>
       fa a = Cx(&0)) \/
      (?p. p IN s1 /\ !x. x IN group_carrier (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) p))) ==> fs p
          x = Cx(&0)))
     ==> !gx. gx IN group_carrier (general_linear_group(adele_ring k)) ==> f gx
       = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM ring_matrix_map] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c4")
   (CONJUNCTS_THEN2 (LABEL_TAC "c5") (LABEL_TAC "c6"))) THEN
  STRIP_TAC THEN X_GEN_TAC `gx:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[STF_FRAME_CLAUSES; COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
    {ring_0(ring_of_integers k)})` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex)
     (ring_matrix_map SND (gx:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) = Cx(&0)`
   (fun th -> ASM_SIMP_TAC[th; COMPLEX_MUL_RZERO]) THEN
  SUBGOAL_THEN `ring_matrix_map SND (gx:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->(num->
      A->bool)# (num->A->bool)->bool)^2^2 IN group_carrier
        (general_linear_group (finite_adele_ring(ring_of_integers k)))` MP_TAC
          THENL
   [ASM_SIMP_TAC[STF_FRAME_CLAUSES]; ALL_TAC] THEN
  SPEC_TAC(`ring_matrix_map SND (gx:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->(num->
      A->bool)# (num->A->bool)->bool)^2^2`,`b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2`) THEN
  X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    DISCH_TAC THEN
  ASM_CASES_TAC
   `!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0(ring_of_integers
     k)}) /\ ~(q IN s1)
        ==> ((lambda i j. ((b:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            q):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
            local_integral_set (k:A ring) q`
  THENL
   [USE_THEN "c4" (MP_TAC o SPEC `b:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN EXISTS_TAC `p:A->bool` THEN
    ASM_SIMP_TAC[STF_COMPONENT_CLAUSES];
    USE_THEN "c5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP; GSYM CONJ_ASSOC]]);;

let STF_PURE_REPLACE_LEVEL = prove
 (`!(k:A ring) s lev s1 f fa ffn fs fa' fs'.
     number_field k /\ cbd_level k s lev /\
     cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
     is_unit_factorization k s1 f fa ffn fs /\
     fa' IN cbd_arch_algebra k (cbd_ktypes k) /\
     ((!x. x IN group_carrier (general_linear_group(infinite_adele_ring k)) ==>
       fa x = Cx(&0))
      ==> (!x. x IN group_carrier (general_linear_group(infinite_adele_ring k))
        ==> fa' x = Cx(&0))) /\
     (!p. p IN s1
          ==> fs' p = fs p \/
              is_local_test_fn k p (fs' p) /\
              (!x y z. x IN group_carrier (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  /\
                       y IN IMAGE (local_at k p) lev /\
                       z IN IMAGE (local_at k p) lev
                       ==> fs' p (group_mul (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                           k) p))) y
                                   (group_mul (general_linear_group
                                     (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) p))) x z)) = fs' p
                                         x) /\
              ((!x. x IN group_carrier (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  ==> fs p x = Cx(&0))
               ==> (!x. x IN group_carrier (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                   ==> fs' p x = Cx(&0))))
     ==> ?f' ffn'.
            (!gx. ~(gx IN group_carrier (general_linear_group(adele_ring k)))
              ==> f' gx = Cx(&0)) /\
            is_unit_factorization k s1 f' fa' ffn' fs' /\
            cbd_pure_test_fn k (cbd_ktypes k) lev s1 f'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN
                MP_TAC(GEN_REWRITE_RULE I [cbd_pure_test_fn] th))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "az") (LABEL_TAC "rep"))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pr0") (K ALL_TAC))) THEN
  SUBGOAL_THEN `!p. p IN s1 ==> prime_ideal (ring_of_integers (k:A ring)) p /\
    ~(p = {ring_0(ring_of_integers k)})` (LABEL_TAC "pr") THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN s1
        ==> is_local_test_fn (k:A ring) p
              ((fs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                complex) p)`
  (LABEL_TAC "lt") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o
        GEN_REWRITE_RULE I [is_unit_factorization]) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `s1:(A->bool)->bool`; `fa':((A->complex)->complex)^2^2->complex`;
    `fs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
      STF_TENSOR_UNIT_FACTORIZATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f':(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ffn':((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `!gx:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. gx IN group_carrier
      (general_linear_group(adele_ring k)) ==> (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) gx =
          Cx(&0)`
  THENL
   [MATCH_MP_TAC STF_PURE_ZERO THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->bool)->bool`; `fa':((A->complex)->complex)^2^2->complex`;
       `ffn':((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    ASM_CASES_TAC `(gx:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
        (general_linear_group(adele_ring k))` THENL [ALL_TAC; ASM_SIMP_TAC[]]
          THEN
    UNDISCH_TAC `(gx:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
        (general_linear_group(adele_ring k))` THEN
          SPEC_TAC(`gx:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`,`gx:(((A->
              complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    MATCH_MP_TAC STF_UNIT_FACT_VANISH THEN
    MAP_EVERY EXISTS_TAC
     [`s1:(A->bool)->bool`; `fa':((A->complex)->complex)^2^2->complex`;
       `ffn':((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s1:(A->bool)->bool`; `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
        `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
        STF_UNIT_FACT_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_OR THEN CONJ_TAC THENL
     [USE_THEN "az" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "rep" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (MP_TAC o CONJUNCT2 o CONJUNCT2)) THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC STF_PURE_RECOGNIZE THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->bool)->bool`; `fa':((A->complex)->complex)^2^2->complex`;
     `ffn':((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `fs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  USE_THEN "rep" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (ASSUME_TAC o CONJUNCT1 o CONJUNCT2)) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_PURE_COMPONENTS THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->bool)->bool`; `s1:(A->bool)->bool`; `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
        `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`]
          THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

let STF_PURE_REPLACE = prove
 (`!(k:A ring) s lev s1 f fa ffn fs fa' fs'.
     number_field k /\ cbd_level k s lev /\
     cbd_pure_test_fn k (cbd_ktypes k) lev s1 f /\
     is_unit_factorization k s1 f fa ffn fs /\
     fa' IN cbd_arch_algebra k (cbd_ktypes k) /\
     ((!x. x IN group_carrier (general_linear_group(infinite_adele_ring k)) ==>
       fa x = Cx(&0))
      ==> (!x. x IN group_carrier (general_linear_group(infinite_adele_ring k))
        ==> fa' x = Cx(&0))) /\
     (!p. p IN s1
          ==> fs' p = fs p \/
              ~(p IN s) /\ fs' p IN cbd_local_spherical k p /\
              ((!x. x IN group_carrier (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  ==> fs p x = Cx(&0))
               ==> (!x. x IN group_carrier (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                   ==> fs' p x = Cx(&0))))
     ==> ?f' ffn'.
            (!gx. ~(gx IN group_carrier (general_linear_group(adele_ring k)))
              ==> f' gx = Cx(&0)) /\
            is_unit_factorization k s1 f' fa' ffn' fs' /\
            cbd_pure_test_fn k (cbd_ktypes k) lev s1 f'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "rep"))))))) THEN
  MATCH_MP_TAC STF_PURE_REPLACE_LEVEL THEN
  MAP_EVERY EXISTS_TAC
   [`s:(A->bool)->bool`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
       `fa:((A->complex)->complex)^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  USE_THEN "rep" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `p:A->bool`]
   STF_LEVEL_LOCAL_IMAGE_OUTSIDE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC STF_SPHERICAL_LOCAL_TEST_FN THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

the_interface := cbd_stf_testfn_saved_interface;;
type_invention_error := cbd_stf_testfn_saved_tie;;
