(* ========================================================================= *)
(* Langlands-Tunnell at 3: the convolution cbd_arch_conv and the left        *)
(* smearing of a continuous function on GL2 of the adeles by a continuous    *)
(* factor of compact support on GL2 of the infinite adeles (four analytic    *)
(* statements of the proof of the principle of Selberg,                      *)
(* FLT/cbd_ann_selberg.ml).                                                  *)
(*                                                                           *)
(* Notation: GA, GI = GL2 of the adeles, of the infinite adeles of a number  *)
(* field k, with their topologies; emb = arch_gl_embedding k : GI -> GA;     *)
(*   cbd_arch_conv k q f ga = INT f(ga * emb y) * q y dy     (ga in GA)      *)
(* for the Haar measure arch_haar_gl2 k of GI. The left smearing of f at g0  *)
(* by q is h |-> cbd_arch_conv k q (\u. f(u * h)) g0                         *)
(*            = INT f((g0 * emb y) * h) * q y dy.                            *)
(*                                                                           *)
(* THE THEOREMS (f continuous on GA; q, r continuous on GI and 0 off         *)
(* compact sets; g0, h in GA):                                               *)
(*   ARCH_CONV_CONTINUOUS        cbd_arch_conv k q f is continuous on GA.    *)
(*   ARCH_CONV_SMEAR_CONTINUOUS  the left smearing is continuous on GA.      *)
(*   ARCH_CONV_SMEAR_COMMUTE     the left smearing commutes with the         *)
(*                               convolution on the right: cbd_arch_conv k r *)
(*                               of the smearing of f, at h, is the smearing *)
(*                               of cbd_arch_conv k r f, at h (Fubini).      *)
(*   ARCH_CONV_SMEAR_LEFT_INVARIANT  if q(y * a) = q y for all y in GI then  *)
(*                               the smearing takes the same value at        *)
(*                               emb a * h and at h (the Haar measure of GI  *)
(*                               is right invariant).                        *)
(*                                                                           *)
(* THE FILE, in order.                                                       *)
(* 1. A constant factor on the right of a complex integral                   *)
(*    (MEASURE_INTEGRAL_COMPLEX_RMUL_GEN); integrals over the restriction of *)
(*    a Radon measure to a compact set (MEASURE_INTEGRAL_RESTRICT_MEASURE_   *)
(*    SUPPORT, RADON_MEASURE_RESTRICT_COMPACT_SUBTOPOLOGY); a parametric     *)
(*    integral of a continuous function that vanishes off a compact set in   *)
(*    the variable of integration is continuous (CONTINUOUS_MAP_RADON_       *)
(*    INTEGRAL_COMPACT_SUPPORT, from CONTINUOUS_MAP_PARAMETRIC_INTEGRAL_     *)
(*    COMPACT_CARRIER of FLT/spectralcuspintegral.ml); Fubini for a          *)
(*    continuous function with support in a product of compact sets and two  *)
(*    Radon measures on second countable spaces (RADON_MEASURE_ITERATED_     *)
(*    INTEGRAL_RESTRICT_COMPACT, RADON_MEASURE_FUBINI_COMPACT_SUPPORT, from  *)
(*    MEASURE_INTEGRABLE_PROD_COMPACT_CONTINUOUS and PROD_FUBINI_VECTOR,     *)
(*    PROD_FUBINI_VECTOR_SWAP of the tree); the inclusion arch_gl_embedding  *)
(*    k of GL_N of the infinite adeles is continuous (CONTINUOUS_MAP_ARCH_   *)
(*    GL_EMBEDDING).                                                         *)
(* 2. The facts on GA, GI and the embedding (CBDSM_SETUP), the               *)
(*    convolution as an integral (CBDSM_ARCH_CONV, CBDSM_CONV_MUL), the      *)
(*    joint continuity of the two integrands, the exchange of the two        *)
(*    integrations (CBDSM_FUBINI), and the four theorems.                    *)
(*                                                                           *)
(* The needs lines are those of FLT/cbd_real_casimir.ml and that file        *)
(* (the inclusion as a homomorphism: CRK_ARCH_EMBED_HOM; the Haar measure:   *)
(* CR_ARCH_HAAR_GL2 of FLT/cbd_real_adelic.ml). No definition, no            *)
(* axiom. Two type abbreviations are made for the text and removed at the    *)
(* end; the numeral priorities are pinned for the text, the interface and    *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let cbd_ann_smear_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := false;;
needs "FLT/convlevelcore.ml";;
type_invention_error := false;;
needs "FLT/casimirtranslate.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelarch.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_casimir.ml";;
type_invention_error := true;;

let cbd_ann_smear_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The adeles of k and the 2 x 2 matrices over the infinite adeles.          *)

new_type_abbrev("cbdsm_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("cbdsm_gi",`:((A->complex)->complex)^2^2`);;

(* ========================================================================= *)
(* Integrals for Radon measures and compact supports.                        *)
(*                                                                           *)
(* The file FLT/cbd_ann_kernel.ml of the same family (not a needs line       *)
(* here) has MEASURE_INTEGRAL_RESTRICT_ZERO_OFF (the statement of            *)
(* MEASURE_INTEGRAL_RESTRICT_MEASURE_SUPPORT below),                         *)
(* RADON_MEASURE_RESTRICT_CLOSED_COMPACT,                                    *)
(* CONTINUOUS_MAP_PARAMETRIC_INTEGRAL_COMPACT_SUPPORT and                    *)
(* PROD_FUBINI_CONTINUOUS_COMPACT_SUPPORT: the statements of the three       *)
(* theorems on Radon measures below with the further hypothesis that the     *)
(* compact sets are closed.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A constant factor on the right comes out of a complex integral, with no   *)
(* hypothesis.                                                               *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_COMPLEX_RMUL_GEN = prove
 (`!(m:A measure_space) (f:A->complex) a.
        measure_integral m (\x. f x * a) = measure_integral m f * a`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV) [COMPLEX_MUL_SYM] THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_SYM] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

(* ------------------------------------------------------------------------- *)
(* The integral over the restriction of a measure to a measurable set e of   *)
(* a function that vanishes off e is its integral (the vector form of        *)
(* MEASURE_REAL_INTEGRAL_RESTRICT of FLT/haarquotient.ml; the tree has       *)
(* it as a local lemma of several proofs).                                   *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_RESTRICT_MEASURE_SUPPORT = prove
 (`!(m:A measure_space) e (h:A->real^N).
        e IN measure_sets m /\
        (!x. x IN measure_carrier m /\ ~(x IN e) ==> h x = vec 0)
        ==> (measure_integrable (restrict_measure m e) h <=>
             measure_integrable m h) /\
            measure_integral (restrict_measure m e) h = measure_integral m h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (measure_real_integrable (restrict_measure (m:A measure_space) e)
           (\x. (h:A->real^N) x$i) <=>
         measure_real_integrable m (\x. h x$i)) /\
        measure_real_integral (restrict_measure m e) (\x. h x$i) =
        measure_real_integral m (\x. h x$i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`;
                   `\x. (h:A->real^N) x$i`]
      MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[VEC_COMPONENT];
    ASM_REWRITE_TAC[measure_integrable; measure_integral]]);;

(* ------------------------------------------------------------------------- *)
(* The restriction of a Radon measure to a compact set c: c is measurable    *)
(* and of finite measure, and the traces on c of the open sets and the open  *)
(* sets of the subtopology on c are measurable for the restriction           *)
(* (RADON_MEASURE_RESTRICT_COMPACT of FLT/cbd_real_conv.ml has a part).      *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_RESTRICT_COMPACT_SUBTOPOLOGY = prove
 (`!(top:A topology) (m:A measure_space) c.
        radon_measure top m /\ compact_in top c
        ==> measure_carrier m = topspace top /\
            c IN measure_sets m /\
            measure_carrier(restrict_measure m c) = c /\
            c IN measure_finite(restrict_measure m c) /\
            (!u. open_in (subtopology top c) u
                 ==> u IN measure_sets(restrict_measure m c)) /\
            (!u. open_in top u
                 ==> {x | x IN c /\ x IN u} IN
                     measure_sets(restrict_measure m c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `(c:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `c:A->bool`]
    RESTRICT_MEASURE_SUBTOPOLOGY_OPEN_SETS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[OPEN_IMP_BOREL_IN; COMPACT_IN_SUBSET_TOPSPACE];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
  X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `{x:A | x IN c /\ x IN u} = c INTER u` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC MEASURE_SETS_INTER THEN
  ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]);;

(* ------------------------------------------------------------------------- *)
(* A parametric integral for a Radon measure is continuous in the parameter  *)
(* when the integrand is continuous on the product and vanishes off a        *)
(* compact set in the variable of integration. From CONTINUOUS_MAP_          *)
(* PARAMETRIC_INTEGRAL_COMPACT_CARRIER of FLT/spectralcuspintegral.ml        *)
(* for the restricted measure.                                               *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_RADON_INTEGRAL_COMPACT_SUPPORT = prove
 (`!(topa:A topology) (topb:B topology) (m:B measure_space)
    (h:A#B->complex) c.
        radon_measure topb m /\ compact_in topb c /\
        continuous_map (prod_topology topa topb,euclidean) h /\
        (!x y. x IN topspace topa /\ y IN topspace topb /\ ~(y IN c)
               ==> h(x,y) = Cx(&0))
        ==> continuous_map (topa,euclidean)
              (\x. measure_integral m (\y. h(x,y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`topb:B topology`; `m:B measure_space`; `c:B->bool`]
    RADON_MEASURE_RESTRICT_COMPACT_SUBTOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x:A. measure_integral (restrict_measure (m:B measure_space) c)
            (\y:B. (h:A#B->complex)(x,y))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`m:B measure_space`; `c:B->bool`;
                   `\y:B. (h:A#B->complex)(x,y)`]
      MEASURE_INTEGRAL_RESTRICT_MEASURE_SUPPORT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    MATCH_MP_TAC CONTINUOUS_MAP_PARAMETRIC_INTEGRAL_COMPACT_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`topb:B topology`; `c:B->bool`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* An iterated integral for two Radon measures of a function that vanishes   *)
(* off a product ca x cb of compact sets is the iterated integral for the    *)
(* restrictions of the measures to ca and cb, and the inner integral is      *)
(* integrable for the one when it is for the other.                          *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_ITERATED_INTEGRAL_RESTRICT_COMPACT = prove
 (`!(topa:A topology) (topb:B topology) (ma:A measure_space)
    (mb:B measure_space) (h:A->B->complex) ca cb.
        radon_measure topa ma /\ radon_measure topb mb /\
        compact_in topa ca /\ compact_in topb cb /\
        (!x y. x IN topspace topa /\ y IN topspace topb /\
               ~(x IN ca /\ y IN cb)
               ==> h x y = Cx(&0))
        ==> (measure_integrable (restrict_measure ma ca)
              (\x. measure_integral (restrict_measure mb cb) (\y. h x y)) <=>
             measure_integrable ma
              (\x. measure_integral mb (\y. h x y))) /\
            measure_integral (restrict_measure ma ca)
             (\x. measure_integral (restrict_measure mb cb) (\y. h x y)) =
            measure_integral ma (\x. measure_integral mb (\y. h x y))`,
  let eqon = MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:A measure_space) (f:A->complex) v.
        (!x. x IN measure_carrier m ==> f x = v x)
        ==> measure_integral m f = measure_integral m v` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`topa:A topology`; `ma:A measure_space`; `ca:A->bool`]
    RADON_MEASURE_RESTRICT_COMPACT_SUBTOPOLOGY) THEN
  MP_TAC(ISPECL [`topb:B topology`; `mb:B measure_space`; `cb:B->bool`]
    RADON_MEASURE_RESTRICT_COMPACT_SUBTOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN topspace topa
          ==> measure_integral (restrict_measure (mb:B measure_space) cb)
                (\y:B. (h:A->B->complex) x y) =
              measure_integral mb (\y. h x y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`mb:B measure_space`; `cb:B->bool`;
                   `\y:B. (h:A->B->complex) x y`]
      MEASURE_INTEGRAL_RESTRICT_MEASURE_SUPPORT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ma:A measure_space`; `ca:A->bool`;
                 `\x:A. measure_integral (mb:B measure_space)
                          (\y:B. (h:A->B->complex) x y)`]
    MEASURE_INTEGRAL_RESTRICT_MEASURE_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `measure_integral (mb:B measure_space) (\y:B. vec 0:complex)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC eqon THEN ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[MEASURE_INTEGRAL_0]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure (ma:A measure_space) ca`;
    `\x:A. measure_integral (restrict_measure (mb:B measure_space) cb)
             (\y:B. (h:A->B->complex) x y)`;
    `\x:A. measure_integral (mb:B measure_space)
             (\y:B. (h:A->B->complex) x y)`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET];
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Fubini for two Radon measures on second countable spaces and a continuous *)
(* function that vanishes off a product of compact sets: the two inner       *)
(* integrals are integrable and the two iterated integrals agree.            *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_FUBINI_COMPACT_SUPPORT = prove
 (`!(topa:A topology) (topb:B topology) (ma:A measure_space)
    (mb:B measure_space) (h:A#B->complex) ca cb.
        radon_measure topa ma /\ radon_measure topb mb /\
        second_countable topa /\ second_countable topb /\
        compact_in topa ca /\ compact_in topb cb /\
        continuous_map (prod_topology topa topb,euclidean) h /\
        (!x y. x IN topspace topa /\ y IN topspace topb /\
               ~(x IN ca /\ y IN cb)
               ==> h(x,y) = Cx(&0))
        ==> measure_integrable ma (\x. measure_integral mb (\y. h(x,y))) /\
            measure_integrable mb (\y. measure_integral ma (\x. h(x,y))) /\
            measure_integral ma (\x. measure_integral mb (\y. h(x,y))) =
            measure_integral mb (\y. measure_integral ma (\x. h(x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`topa:A topology`; `ma:A measure_space`; `ca:A->bool`]
    RADON_MEASURE_RESTRICT_COMPACT_SUBTOPOLOGY) THEN
  MP_TAC(ISPECL [`topb:B topology`; `mb:B measure_space`; `cb:B->bool`]
    RADON_MEASURE_RESTRICT_COMPACT_SUBTOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`topa:A topology`; `topb:B topology`;
    `restrict_measure (ma:A measure_space) ca`;
    `restrict_measure (mb:B measure_space) cb`;
    `ca:A->bool`; `cb:B->bool`; `h:A#B->complex`]
   MEASURE_INTEGRABLE_PROD_COMPACT_CONTINUOUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN
    ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`topa:A topology`; `topb:B topology`; `ma:A measure_space`;
    `mb:B measure_space`; `\(x:A) (y:B). (h:A#B->complex)(x,y)`;
    `ca:A->bool`; `cb:B->bool`]
   RADON_MEASURE_ITERATED_INTEGRAL_RESTRICT_COMPACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))] THEN
  MP_TAC(ISPECL
   [`topb:B topology`; `topa:A topology`; `mb:B measure_space`;
    `ma:A measure_space`; `\(y:B) (x:A). (h:A#B->complex)(x,y)`;
    `cb:B->bool`; `ca:A->bool`]
   RADON_MEASURE_ITERATED_INTEGRAL_RESTRICT_COMPACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP PROD_FUBINI_VECTOR_SWAP) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP PROD_FUBINI_VECTOR) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inclusion of GL_N of the infinite adeles in GL_N of the adeles is     *)
(* continuous (the case N = 2 is also GPSU_CONTINUOUS_ARCH_GL_EMBEDDING and  *)
(* A1D_CONTINUOUS_ARCH_GL_EMBEDDING).                                        *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_ARCH_GL_EMBEDDING = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),
              general_linear_topology (adele_ring k) (adele_topology k))
             (arch_gl_embedding k
              :((A->complex)->complex)^N^N->cbdsm_ad^N^N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `infinite_adele_topology (k:A ring)`;
    `finite_adele_topology(ring_of_integers (k:A ring))`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(((A->complex)->complex)^N^N)topology`;
    `\a:((A->complex)->complex)^N^N. a`;
    `\a:((A->complex)->complex)^N^N.
       (ring_matrix_1 (finite_adele_ring(ring_of_integers (k:A ring)))
        :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)`]
   CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR) THEN
  REWRITE_TAC[GSYM adele_ring; GSYM adele_topology; CONTINUOUS_MAP_ID;
              CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY];
      ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
      DISJ2_TAC THEN
      REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)); GROUP_ID]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  SIMP_TAC[arch_gl_embedding; CART_EQ; LAMBDA_BETA;
           RING_MATRIX_1_COMPONENT]);;

(* ========================================================================= *)
(* The convolution cbd_arch_conv and the left smearing.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* What the proofs use of GL2 of the adeles, of GL2 of the infinite adeles   *)
(* with its Haar measure arch_haar_gl2 k, and of the inclusion.              *)
(* ------------------------------------------------------------------------- *)

let CBDSM_SETUP = prove
 (`!k:A ring.
        number_field k
        ==> topological_group
             (general_linear_group(adele_ring k):(cbdsm_ad^2^2)group)
             (general_linear_topology (adele_ring k) (adele_topology k)) /\
            radon_measure
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)) (arch_haar_gl2 k) /\
            second_countable
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k):(cbdsm_gi)topology) /\
            measure_carrier(arch_haar_gl2 k) =
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),
              general_linear_topology (adele_ring k) (adele_topology k))
             (arch_gl_embedding k:cbdsm_gi->cbdsm_ad^2^2) /\
            (!y:cbdsm_gi.
                y IN group_carrier(general_linear_group(infinite_adele_ring k))
                ==> arch_gl_embedding k y IN
                    group_carrier(general_linear_group(adele_ring k))) /\
            (!y z:cbdsm_gi.
             y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
             z IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> arch_gl_embedding k
                   (ring_matrix_mul (infinite_adele_ring k) y z) =
                 ring_matrix_mul (adele_ring k)
                   (arch_gl_embedding k y) (arch_gl_embedding k z))`,
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GL2_ADELE_RING THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP CR_ARCH_HAAR_GL2) THEN
    SIMP_TAC[haar_measure];
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 TOPSPACE_INFINITE_ADELE_TOPOLOGY];
    MATCH_MP_TAC CR_ARCH_HAAR_GL2_CARRIER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_ARCH_GL_EMBEDDING THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPEC `k:A ring` CRK_ARCH_EMBED_HOM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    MP_TAC(ISPEC `k:A ring` CRK_ARCH_EMBED_HOM) THEN
    REWRITE_TAC[group_homomorphism; glmul] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution at a point of GL2 of the adeles as an integral, and at a  *)
(* product x * h with the product moved into the integrand.                  *)
(* ------------------------------------------------------------------------- *)

let CBDSM_ARCH_CONV = prove
 (`!(k:A ring) (q:cbdsm_gi->complex) (f:cbdsm_ad^2^2->complex) ga.
        ga IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_arch_conv k q f ga =
            measure_integral (arch_haar_gl2 k)
             (\y. f(ring_matrix_mul (adele_ring k) ga
                      (arch_gl_embedding k y)) * q y)`,
  SIMP_TAC[cbd_arch_conv]);;

let CBDSM_CONV_MUL = prove
 (`!(k:A ring) (r:cbdsm_gi->complex) (f:cbdsm_ad^2^2->complex) x h.
        number_field k /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        h IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_arch_conv k r f (ring_matrix_mul (adele_ring k) x h) =
            measure_integral (arch_haar_gl2 k)
             (\z. f(ring_matrix_mul (adele_ring k) x
                      (ring_matrix_mul (adele_ring k) h
                         (arch_gl_embedding k z))) * r z)`,
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and eqon = MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:A measure_space) (f:A->complex) v.
        (!x. x IN measure_carrier m ==> f x = v x)
        ==> measure_integral m f = measure_integral m v` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSM_SETUP) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (x:cbdsm_ad^2^2) h IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM glmul] THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CBDSM_ARCH_CONV] THEN
  MATCH_MP_TAC eqon THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:cbdsm_gi` THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM glmul] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integrands of the convolution and of the left smearing are jointly    *)
(* continuous in the point and the variable of integration.                  *)
(* ------------------------------------------------------------------------- *)

let CBDSM_CONV_INTEGRAND_CONTINUOUS = prove
 (`!(k:A ring) (q:cbdsm_gi->complex) (f:cbdsm_ad^2^2->complex).
        number_field k /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) q
        ==> continuous_map
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)),
              euclidean)
             (\p. f(ring_matrix_mul (adele_ring k) (FST p)
                      (arch_gl_embedding k (SND p))) * q(SND p))`,
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSM_SETUP) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(cbdsm_ad^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM glmul] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_OF_SND; ETA_AX];
    ASM_REWRITE_TAC[CONTINUOUS_MAP_OF_SND]]);;

let CBDSM_SMEAR_INTEGRAND_CONTINUOUS = prove
 (`!(k:A ring) (q:cbdsm_gi->complex) (f:cbdsm_ad^2^2->complex) g0.
        number_field k /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) q /\
        g0 IN group_carrier(general_linear_group(adele_ring k))
        ==> continuous_map
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)),
              euclidean)
             (\p. f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_mul (adele_ring k) g0
                         (arch_gl_embedding k (SND p)))
                      (FST p)) * q(SND p))`,
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSM_SETUP) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
      :(cbdsm_ad^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM glmul] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_OF_SND; CONTINUOUS_MAP_CONST; ETA_AX;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ASM_REWRITE_TAC[CONTINUOUS_MAP_OF_SND]]);;

(* ------------------------------------------------------------------------- *)
(* The exchange of the two integrations: the integrand                       *)
(*   f((g0 * emb y) * (h * emb z)) * q y * r z                               *)
(* is continuous on GI x GI and vanishes off cs x cr.                        *)
(* ------------------------------------------------------------------------- *)

let CBDSM_FUBINI = prove
 (`!(k:A ring) (q:cbdsm_gi->complex) (f:cbdsm_ad^2^2->complex) cs
    (r:cbdsm_gi->complex) cr g0 h.
        number_field k /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) q /\
        compact_in (general_linear_topology (infinite_adele_ring k)
                      (infinite_adele_topology k)) cs /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
             ~(y IN cs) ==> q y = Cx(&0)) /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) r /\
        compact_in (general_linear_topology (infinite_adele_ring k)
                      (infinite_adele_topology k)) cr /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
             ~(y IN cr) ==> r y = Cx(&0)) /\
        g0 IN group_carrier(general_linear_group(adele_ring k)) /\
        h IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integral (arch_haar_gl2 k)
             (\z. measure_integral (arch_haar_gl2 k)
                   (\y. f(ring_matrix_mul (adele_ring k)
                           (ring_matrix_mul (adele_ring k) g0
                              (arch_gl_embedding k y))
                           (ring_matrix_mul (adele_ring k) h
                              (arch_gl_embedding k z))) * q y) * r z) =
            measure_integral (arch_haar_gl2 k)
             (\y. measure_integral (arch_haar_gl2 k)
                   (\z. f(ring_matrix_mul (adele_ring k)
                           (ring_matrix_mul (adele_ring k) g0
                              (arch_gl_embedding k y))
                           (ring_matrix_mul (adele_ring k) h
                              (arch_gl_embedding k z))) * r z) * q y)`,
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSM_SETUP) THEN
  MP_TAC(ISPECL
   [`general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(cbdsm_gi)topology`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(cbdsm_gi)topology`;
    `arch_haar_gl2 (k:A ring)`; `arch_haar_gl2 (k:A ring)`;
    `\p:cbdsm_gi#cbdsm_gi.
        ((f:cbdsm_ad^2^2->complex)
         (ring_matrix_mul (adele_ring (k:A ring))
           (ring_matrix_mul (adele_ring k) g0 (arch_gl_embedding k (FST p)))
           (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k (SND p)))) *
         (q:cbdsm_gi->complex) (FST p)) * (r:cbdsm_gi->complex) (SND p)`;
    `cs:cbdsm_gi->bool`; `cr:cbdsm_gi->bool`]
   RADON_MEASURE_FUBINI_COMPACT_SUPPORT) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_OF_SND] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_OF_FST] THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
      EXISTS_TAC
       `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
        :(cbdsm_ad^2^2)topology` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM glmul] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_OF_FST;
                      CONTINUOUS_MAP_OF_SND; ETA_AX;
                      TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      MAP_EVERY X_GEN_TAC [`y:cbdsm_gi`; `z:cbdsm_gi`] THEN
      REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO]];
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2)] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_RMUL_GEN] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_RMUL_GEN] THEN
  AP_TERM_TAC THEN ABS_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The convolution of a continuous function with a continuous factor of      *)
(* compact support is continuous.                                            *)
(* ------------------------------------------------------------------------- *)

let ARCH_CONV_CONTINUOUS = prove
 (`!(k:A ring) q f cs.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclidean) f /\
     continuous_map
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k),euclidean) q /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) cs /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN cs) ==> q y = Cx(&0))
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) (cbd_arch_conv k q f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSM_SETUP) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\ga:cbdsm_ad^2^2.
        measure_integral (arch_haar_gl2 (k:A ring))
         (\y. (f:cbdsm_ad^2^2->complex)
              (ring_matrix_mul (adele_ring k) ga (arch_gl_embedding k y)) *
              (q:cbdsm_gi->complex) y)` THEN
  CONJ_TAC THENL
   [SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; CBDSM_ARCH_CONV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(cbdsm_ad^2^2)topology`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(cbdsm_gi)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `\p:cbdsm_ad^2^2#cbdsm_gi.
        (f:cbdsm_ad^2^2->complex)
        (ring_matrix_mul (adele_ring (k:A ring)) (FST p)
           (arch_gl_embedding k (SND p))) * (q:cbdsm_gi->complex) (SND p)`;
    `cs:cbdsm_gi->bool`]
   CONTINUOUS_MAP_RADON_INTEGRAL_COMPACT_SUPPORT) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDSM_CONV_INTEGRAND_CONTINUOUS THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The left smearing of a continuous function is continuous.                 *)
(* ------------------------------------------------------------------------- *)

let ARCH_CONV_SMEAR_CONTINUOUS = prove
 (`!(k:A ring) q f cs g0.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclidean) f /\
     continuous_map
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k),euclidean) q /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) cs /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN cs) ==> q y = Cx(&0)) /\
     g0 IN group_carrier(general_linear_group(adele_ring k))
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean)
          (\h. cbd_arch_conv k q
                 (\u. f(ring_matrix_mul (adele_ring k) u h)) g0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSM_SETUP) THEN
  ASM_SIMP_TAC[CBDSM_ARCH_CONV] THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(cbdsm_ad^2^2)topology`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(cbdsm_gi)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `\p:cbdsm_ad^2^2#cbdsm_gi.
        (f:cbdsm_ad^2^2->complex)
        (ring_matrix_mul (adele_ring (k:A ring))
           (ring_matrix_mul (adele_ring k) g0 (arch_gl_embedding k (SND p)))
           (FST p)) * (q:cbdsm_gi->complex) (SND p)`;
    `cs:cbdsm_gi->bool`]
   CONTINUOUS_MAP_RADON_INTEGRAL_COMPACT_SUPPORT) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDSM_SMEAR_INTEGRAND_CONTINUOUS THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The left smearing commutes with the convolution on the right (Fubini).    *)
(* ------------------------------------------------------------------------- *)

let ARCH_CONV_SMEAR_COMMUTE = prove
 (`!(k:A ring) q f cs r cr g0 h.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclidean) f /\
     continuous_map
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k),euclidean) q /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) cs /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN cs) ==> q y = Cx(&0)) /\
     continuous_map
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k),euclidean) r /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) cr /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN cr) ==> r y = Cx(&0)) /\
     g0 IN group_carrier(general_linear_group(adele_ring k)) /\
     h IN group_carrier(general_linear_group(adele_ring k))
     ==> cbd_arch_conv k r
          (\h'. cbd_arch_conv k q
                  (\u. f(ring_matrix_mul (adele_ring k) u h')) g0) h =
         cbd_arch_conv k q
          (\u. cbd_arch_conv k r f (ring_matrix_mul (adele_ring k) u h))
          g0`,
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and eqon = MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:A measure_space) (f:A->complex) v.
        (!x. x IN measure_carrier m ==> f x = v x)
        ==> measure_integral m f = measure_integral m v` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSM_SETUP) THEN
  ASM_SIMP_TAC[CBDSM_ARCH_CONV] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:cbdsm_gi->complex`; `f:cbdsm_ad^2^2->complex`;
    `cs:cbdsm_gi->bool`; `r:cbdsm_gi->complex`; `cr:cbdsm_gi->bool`;
    `g0:cbdsm_ad^2^2`; `h:cbdsm_ad^2^2`] CBDSM_FUBINI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC eqon THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:cbdsm_gi` THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CBDSM_CONV_MUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM glmul] THEN MATCH_MP_TAC GROUP_MUL THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The left smearing by a factor that is invariant under the right           *)
(* translation by a is invariant under the left translation by emb a: the    *)
(* Haar measure of GL2 of the infinite adeles is right invariant             *)
(* (INFINITE_ADELE_GL2_HAAR_RIGHT_INVARIANT, FLT/gl2_unimodular.ml).         *)
(* ------------------------------------------------------------------------- *)

let ARCH_CONV_SMEAR_LEFT_INVARIANT = prove
 (`!(k:A ring) q f cs g0 a h.
     number_field k /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclidean) f /\
     continuous_map
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k),euclidean) q /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) cs /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN cs) ==> q y = Cx(&0)) /\
     g0 IN group_carrier(general_linear_group(adele_ring k)) /\
     a IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> q(ring_matrix_mul (infinite_adele_ring k) y a) = q y) /\
     h IN group_carrier(general_linear_group(adele_ring k))
     ==> cbd_arch_conv k q
          (\u. f(ring_matrix_mul (adele_ring k) u
                   (ring_matrix_mul (adele_ring k)
                      (arch_gl_embedding k a) h))) g0 =
         cbd_arch_conv k q
          (\u. f(ring_matrix_mul (adele_ring k) u h)) g0`,
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and eqon = MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:A measure_space) (f:A->complex) v.
        (!x. x IN measure_carrier m ==> f x = v x)
        ==> measure_integral m f = measure_integral m v`
  and assoc = GROUP_RULE
   `!G (x:A) y z w.
        x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G /\ w IN group_carrier G
        ==> group_mul G (group_mul G x y) (group_mul G z w) =
            group_mul G (group_mul G x (group_mul G y z)) w` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSM_SETUP) THEN
  SUBGOAL_THEN
   `pushforward_measure
     (\y:cbdsm_gi.
        group_mul (general_linear_group(infinite_adele_ring (k:A ring))) y a)
     (group_carrier(general_linear_group(infinite_adele_ring k)))
     (arch_haar_gl2 k) = arch_haar_gl2 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `arch_haar_gl2 (k:A ring)`]
      INFINITE_ADELE_GL2_HAAR_RIGHT_INVARIANT) THEN
    ASM_SIMP_TAC[CR_ARCH_HAAR_GL2] THEN
    REWRITE_TAC[right_invariant_measure] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CBDSM_ARCH_CONV] THEN
  MP_TAC(ISPECL
   [`\y:cbdsm_gi.
        group_mul (general_linear_group(infinite_adele_ring (k:A ring))) y a`;
    `group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))
     :cbdsm_gi->bool`;
    `arch_haar_gl2 (k:A ring)`;
    `\y:cbdsm_gi.
        (f:cbdsm_ad^2^2->complex)
        (ring_matrix_mul (adele_ring (k:A ring))
           (ring_matrix_mul (adele_ring k) g0 (arch_gl_embedding k y)) h) *
        (q:cbdsm_gi->complex) y`]
   MEASURE_INTEGRAL_PUSHFORWARD_EQ_SELF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC eqon THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:cbdsm_gi` THEN DISCH_TAC THEN
  REWRITE_TAC[glmul] THEN ASM_SIMP_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM glmul] THEN MATCH_MP_TAC assoc THEN ASM_SIMP_TAC[]);;

remove_type_abbrev "cbdsm_ad";;
remove_type_abbrev "cbdsm_gi";;
the_interface := cbd_ann_smear_saved_interface;;
type_invention_error := cbd_ann_smear_saved_tie;;
