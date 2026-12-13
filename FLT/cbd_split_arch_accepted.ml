(* ========================================================================= *)
(* The named partner at the split complex places: accepted factors and the   *)
(* flat (Langlands-Tunnell).                                                 *)
(*                                                                           *)
(* For a cyclic extension l of k of prime degree, k without real places,     *)
(* with an embedding of l into the infinite adeles of k over k:              *)
(*                                                                           *)
(*   LS_K3_ACCEPTED: the named partner                                       *)
(*     cbd_split_arch_partner (k,l) h sg pa of an accepted archimedean       *)
(*     factor pa over l (cbd_arch_accepted l) is an accepted factor over k.  *)
(*                                                                           *)
(*   LS_K3_PARTNER_FLAT: for a finite sum                                    *)
(*     pa of pure tensors over l (cbd_arch_tensors l) the flat of pa, that   *)
(*     is y |-> cnj(pa(y^-1)) times the power -md of the infinite idele norm *)
(*     of det y, 0 off GL2, is such a sum, and its named partner is the flat *)
(*     over k of the named partner of pa.                                    *)
(*                                                                           *)
(* Method. The scale of the fibre integral (LS_K3_SCALE of                   *)
(* FLT/cbd_split_arch.ml) gives that the partner of an accepted factor is a  *)
(* bi-invariant element of the algebra; the partner is linear on the         *)
(* bi-invariant elements of the algebra, whatever the scale                  *)
(* (LSKF_PARTNER_LINEAR of that file; both in LSKA_PARTNER_FACTS). Every     *)
(* place of k has at least two places of                                     *)
(* l above it (LSKT_PLACE_ABOVE_FACTS), so an accepted factor over l is a    *)
(* finite sum of pure tensors with smooth, compactly supported components    *)
(* invariant under U(2) on both sides. Such a sum is a bi-invariant element  *)
(* of the algebra (LSKA_TENSORS_ALGEBRA: each summand is a test factor of    *)
(* the trivial type), the partner is additive over it                        *)
(* (LSKA_PARTNER_TENSOR_SUM), the partner of a pure tensor is a positive     *)
(* constant times the pure tensor of the iterated convolutions of the        *)
(* components at the places above each place (LS_K3_TENSOR of                *)
(* FLT/cbd_split_arch_partner.ml), the class of the components is closed     *)
(* under convolution (CR_CONV_CLASS_C) and under scalar multiples, and the   *)
(* constant goes into the component at one place (LSKA_TENSOR_SCALAR).       *)
(* For the flat: the infinite idele norm is the product over the places of   *)
(* the squares of the absolute values (INFINITE_IDELE_NORM_PLACES) and the   *)
(* inverse is taken place by place, so the flat of a pure tensor is the pure *)
(* tensor of the flats ph |-> (c |-> cnj(ph(c^-1)) (|det c|^2)^(-md)) of the *)
(* components (LSKA_TENSOR_FLAT). On GL2(C) the flat of a convolution is the *)
(* convolution of the flats in the other order (LSKA_FLAT_CONV: left         *)
(* invariance of the Haar measure, for any two functions); the flat keeps    *)
(* the class of the components (CR_GL2C_FLAT_SMOOTH_COMPACT of               *)
(* FLT/cbd_real_flat_smooth.ml; CRS_FLAT_U2_C of FLT/cbd_real_partner.ml),   *)
(* on which the convolution is commutative (LSKT_GL2C_CONV_COMM), so the     *)
(* flat of the iterated convolution is the iterated convolution of the flats *)
(* (LSKA_FLAT_ITLIST); the constant of LS_K3_TENSOR is real.                 *)
(*                                                                           *)
(* The file uses CR_GL2C_FLAT_SMOOTH_COMPACT (FLT/cbd_real_flat_smooth.ml).  *)
(* The file sets the numeral priorities after its needs lines and restores   *)
(* the interface at the end.                                                 *)
(* ========================================================================= *)

let cbd_split_arch_accepted_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_arch_partner.ml";;

(* CR_GL2C_FLAT_SMOOTH_COMPACT.                                              *)
type_invention_error := false;;
needs "FLT/cbd_real_flat_smooth.ml";;
type_invention_error := true;;

let cbd_split_arch_accepted_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Part 0. General lemmas.                                                   *)
(* ========================================================================= *)

(* Sums of vectors over an initial segment of the natural numbers (the form  *)
(* of SUM_CLAUSES_NUMSEG_LT of iterate.ml; for Multivariate/vectors.ml).     *)

let VSUM_CLAUSES_NUMSEG_LT = prove
 (`(!f:num->real^N. vsum {i | i < 0} f = vec 0) /\
   (!(f:num->real^N) k.
        vsum {i | i < SUC k} f = vsum {i | i < k} f + f k)`,
  REWRITE_TAC[NUMSEG_CLAUSES_LT; VSUM_CLAUSES] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC VECTOR_ADD_SYM);;

(* ------------------------------------------------------------------------- *)
(* Conjugation under the integral. By the convention that a function which   *)
(* is not integrable has integral 0 the rule holds for every function. These *)
(* three lemmas are MEASURE_REAL_INTEGRABLE_NEG_EQ, MEASURE_INTEGRABLE_CNJ   *)
(* and MEASURE_INTEGRAL_CNJ of FLT/cbd_hs_kernel.ml, a file whose            *)
(* closure is not loaded here; they are proved again, with the proofs of     *)
(* that file, under local names.                                             *)
(* ------------------------------------------------------------------------- *)

let LSKA_MEASURE_REAL_INTEGRABLE_NEG_EQ = prove
 (`!(m:A measure_space) (f:A->real).
     measure_real_integrable m (\x. --(f x)) <=> measure_real_integrable m f`,
  REPEAT GEN_TAC THEN EQ_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_NEG) THEN
  SIMP_TAC[REAL_NEG_NEG; ETA_AX]);;

let LSKA_MEASURE_INTEGRABLE_CNJ = prove
 (`!(m:A measure_space) (f:A->complex).
     measure_integrable m (\x. cnj(f x)) <=> measure_integrable m f`,
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
              GSYM IM_DEF; RE_CNJ; IM_CNJ;
              LSKA_MEASURE_REAL_INTEGRABLE_NEG_EQ]);;

let LSKA_MEASURE_INTEGRAL_CNJ = prove
 (`!(m:A measure_space) (f:A->complex).
     measure_integral m (\x. cnj(f x)) = cnj(measure_integral m f)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[measure_integral; LSKA_MEASURE_INTEGRABLE_CNJ;
                    COMPLEX_VEC_0; CNJ_CX]] THEN
  SUBGOAL_THEN `measure_integrable m (\x:A. cnj((f:A->complex) x))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LSKA_MEASURE_INTEGRABLE_CNJ]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF;
              RE_CNJ; IM_CNJ] THEN
  REWRITE_TAC[RE_DEF; IM_DEF] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH;
               MEASURE_REAL_INTEGRAL_NEG]);;

(* ========================================================================= *)
(* Part 1. The named partner of an accepted factor: LS_K3_ACCEPTED.          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The named partner takes the accepted factors of l to bi-invariant         *)
(* elements of the algebra of k (the first clause of LS_K3_SCALE at the      *)
(* chosen embedding), and it is linear on the bi-invariant elements of the   *)
(* algebra of l (LSKF_PARTNER_LINEAR: they are test factors).                *)
(* ------------------------------------------------------------------------- *)

let LSKA_PARTNER_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota)
     ==> (!pa. pa IN cbd_arch_accepted l
               ==> cbd_split_arch_partner (k,l) h sg pa IN
                   cbd_arch_algebra k (cbd_ktypes k) /\
                   arch_bi_invariant k
                     (cbd_split_arch_partner (k,l) h sg pa)) /\
         (!pa qa c1 c2.
               pa IN cbd_arch_algebra l (cbd_ktypes l) /\
               arch_bi_invariant l pa /\
               qa IN cbd_arch_algebra l (cbd_ktypes l) /\
               arch_bi_invariant l qa
               ==> cbd_split_arch_partner (k,l) h sg
                     (\x. c1 * pa x + c2 * qa x) =
                   (\x. c1 * cbd_split_arch_partner (k,l) h sg pa x +
                        c2 * cbd_split_arch_partner (k,l) h sg qa x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `@iota:B->(A->complex)->complex.
          arch_algebra_embedding (k:A ring,l:B ring) h iota`]
      LS_K3_SCALE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let sth = SELECT_RULE th in
      let stm = rand(lhand(concl sth)) in
      let cs = CONJUNCTS sth in
      SUBGOAL_THEN
       (mk_eq(`cbd_split_arch_scale (k:A ring,l:B ring) (h:A->B) (sg:B->B)
                 (@iota. arch_algebra_embedding (k,l) h iota)`,stm))
       (fun eq -> REWRITE_TAC[cbd_split_arch_partner; eq]) THENL
       [REWRITE_TAC[cbd_split_arch_scale]; ALL_TAC] THEN
      GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP (el 1 cs)) THEN
      SIMP_TAC[]);
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_CYCLIC_FACTS) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC LSKF_PARTNER_LINEAR THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `cbd_ktypes (l:B ring)` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lists of the places of l above each place of k, without repetition and    *)
(* not empty (LSKA_PLACES_LISTS), and the class of the components under the  *)
(* iterated convolution over such a list (LSKA_ITLIST_CLASS): these two      *)
(* lemmas are proved in FLT/cbd_split_arch.ml, where the scale needs them.   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A finite sum of pure tensors with components of the class is a            *)
(* bi-invariant element of the archimedean algebra: each summand is a test   *)
(* factor of the trivial type (LSKT_TENSOR_TEST_FACTOR,                      *)
(* LSKT_TENSOR_BI_FINITE), so the sum has the form of cbd_arch_algebra with  *)
(* the same number of summands.                                              *)
(* ------------------------------------------------------------------------- *)

let LSKA_TENSORS_ALGEBRA = prove
 (`!(k:A ring) fa.
     number_field k /\ real_infinite_places k = {} /\
     fa IN cbd_arch_tensors k
     ==> fa IN cbd_arch_algebra k (cbd_ktypes k) /\ arch_bi_invariant k fa`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num`
     (X_CHOOSE_THEN `fam:num->(A->real)->complex^2^2->complex`
       (CONJUNCTS_THEN2 (LABEL_TAC "fam") SUBST1_TAC))))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`m:num`;
      `\j:num. cbd_arch_pure_tensor (k:A ring)
                 ((fam:num->(A->real)->complex^2^2->complex) j)`] THEN
    REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    EXISTS_TAC `cbd_weight_type (k:A ring) (&0)` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[cbd_ktypes] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      REWRITE_TAC[IN_INSERT];
      MATCH_MP_TAC LSKT_TENSOR_TEST_FACTOR THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
      USE_THEN "fam" (MP_TAC o SPECL [`j:num`; `w:A->real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      MATCH_MP_TAC LSKT_TENSOR_BI_FINITE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
      MATCH_MP_TAC CR_U2_IMP_SU2_BI_INVARIANT THEN
      USE_THEN "fam" (MP_TAC o SPECL [`j:num`; `w:A->real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> arch_bi_invariant (k:A ring)
              (cbd_arch_pure_tensor k
                 ((fam:num->(A->real)->complex^2^2->complex) j))`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC LSKT_TENSOR_BI_INVARIANT THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o SPECL [`j:num`; `w:A->real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "bi") THEN
  MAP_EVERY X_GEN_TAC
   [`y:((A->complex)->complex)^2^2`; `m1:((A->complex)->complex)^2^2`;
    `m2:((A->complex)->complex)^2^2`] THEN
  STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REMOVE_THEN "bi" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Scalar multiples: the class of the components is closed under them, and a *)
(* scalar multiple of a pure tensor is the pure tensor with the component at *)
(* one place multiplied by the scalar.                                       *)
(* ------------------------------------------------------------------------- *)

let LSKA_CLASS_SCALAR = prove
 (`!(c:complex) (ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> smooth_compact_gl2c (\x. c * ph x) /\
         cbd_real_u2_bi_invariant (\x. c * ph x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ph:complex^2^2->complex`; `ph:complex^2^2->complex`; `c:complex`;
      `Cx(&0)`] CR_SMOOTH_COMPACT_GL2C_LINEAR);
    MP_TAC(ISPECL
     [`ph:complex^2^2->complex`; `ph:complex^2^2->complex`; `c:complex`;
      `Cx(&0)`] CR_U2_BI_INVARIANT_LINEAR_COMBINATION)] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]);;

let LSKA_TENSOR_SCALAR = prove
 (`!(k:A ring) (f:(A->real)->complex^2^2->complex) (c:complex) v0.
     number_field k /\ v0 IN infinite_places k
     ==> cbd_arch_pure_tensor k
           (\v. if v = v0 then (\y. c * f v y) else f v) =
         (\x. c * cbd_arch_pure_tensor k f x)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  REWRITE_TAC[cbd_arch_pure_tensor] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  TRANS_TAC EQ_TRANS
   `cproduct (infinite_places (k:A ring))
      (\w. (if w = v0 then c else Cx(&1)) *
           (f:(A->real)->complex^2^2->complex) w
             ((lambda i j. ((x:((A->complex)->complex)^2^2)$i$j)
                           (infinite_place_embedding k w)):complex^2^2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID];
    ASM_SIMP_TAC[CPRODUCT_MUL; FINITE_INFINITE_PLACES; CPRODUCT_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* A map that is linear on the bi-invariant elements of the algebra of l is  *)
(* additive over finite sums of pure tensors with components of the class.   *)
(* ------------------------------------------------------------------------- *)

let LSKA_PARTNER_TENSOR_SUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     number_field l /\ real_infinite_places l = {} /\
     (!pa qa c1 c2.
         pa IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pa /\
         qa IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l qa
         ==> cbd_split_arch_partner (k,l) h sg (\x. c1 * pa x + c2 * qa x) =
             (\x. c1 * cbd_split_arch_partner (k,l) h sg pa x +
                  c2 * cbd_split_arch_partner (k,l) h sg qa x))
     ==> !m (fam:num->(B->real)->complex^2^2->complex).
            (!j w. j < m /\ w IN infinite_places l
                   ==> smooth_compact_gl2c (fam j w) /\
                       cbd_real_u2_bi_invariant (fam j w))
            ==> cbd_split_arch_partner (k,l) h sg
                  (\x. vsum {j | j < m}
                         (\j. cbd_arch_pure_tensor l (fam j) x)) =
                (\x. vsum {j | j < m}
                       (\j. cbd_split_arch_partner (k,l) h sg
                              (cbd_arch_pure_tensor l (fam j)) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "lin"))) THEN
  SUBGOAL_THEN
   `!m (fam:num->(B->real)->complex^2^2->complex).
        (!j w. j < m /\ w IN infinite_places (l:B ring)
               ==> smooth_compact_gl2c (fam j w) /\
                   cbd_real_u2_bi_invariant (fam j w))
        ==> (\x. vsum {j | j < m} (\j. cbd_arch_pure_tensor l (fam j) x)) IN
            cbd_arch_algebra l (cbd_ktypes l) /\
            arch_bi_invariant l
              (\x. vsum {j | j < m} (\j. cbd_arch_pure_tensor l (fam j) x))`
  (LABEL_TAC "alg") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LSKA_TENSORS_ALGEBRA THEN
    ASM_REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`m:num`; `fam:num->(B->real)->complex^2^2->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THEN X_GEN_TAC `fam:num->(B->real)->complex^2^2->complex` THENL
   [DISCH_THEN(K ALL_TAC) THEN
    USE_THEN "alg" (MP_TAC o SPECL
     [`0`; `fam:num->(B->real)->complex^2^2->complex`]) THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG_LT; LT; COMPLEX_VEC_0] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    USE_THEN "lin" (MP_TAC o SPECL
     [`\x:((B->complex)->complex)^2^2. Cx(&0)`;
      `\x:((B->complex)->complex)^2^2. Cx(&0)`; `Cx(&0)`; `Cx(&0)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "cl") THEN
  SUBGOAL_THEN
   `!j w. j < m /\ w IN infinite_places (l:B ring)
          ==> smooth_compact_gl2c
                ((fam:num->(B->real)->complex^2^2->complex) j w) /\
              cbd_real_u2_bi_invariant (fam j w)`
  (LABEL_TAC "clm") THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `w:B->real`] THEN STRIP_TAC THEN
    USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `fam:num->(B->real)->complex^2^2->complex`) THEN
  ANTS_TAC THENL [USE_THEN "clm" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "ih")] THEN
  USE_THEN "alg" (MP_TAC o SPECL
   [`m:num`; `fam:num->(B->real)->complex^2^2->complex`]) THEN
  ANTS_TAC THENL [USE_THEN "clm" ACCEPT_TAC; DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(fam:num->(B->real)->complex^2^2->complex) m`]
   LS_ARCH_TENSOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT];
    DISCH_THEN STRIP_ASSUME_TAC] THEN
  USE_THEN "lin" (MP_TAC o SPECL
   [`\x:((B->complex)->complex)^2^2.
        vsum {j | j < m}
             (\j. cbd_arch_pure_tensor (l:B ring)
                    ((fam:num->(B->real)->complex^2^2->complex) j) x)`;
    `cbd_arch_pure_tensor (l:B ring)
       ((fam:num->(B->real)->complex^2^2->complex) m)`;
    `Cx(&1)`; `Cx(&1)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID; VSUM_CLAUSES_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* The named partner of a finite sum of pure tensors over l with components  *)
(* of the class is such a sum over k.                                        *)
(* ------------------------------------------------------------------------- *)

let LSKA_PARTNER_TENSORS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) pa.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     pa IN cbd_arch_tensors l
     ==> cbd_split_arch_partner (k,l) h sg pa IN cbd_arch_tensors k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `fam:num->(B->real)->complex^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") SUBST1_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_CYCLIC_FACTS) THEN
  SUBGOAL_THEN `real_infinite_places (l:B ring) = {}` ASSUME_TAC THENL
   [REWRITE_TAC[LSKT_REAL_PLACES_EMPTY] THEN
    MATCH_MP_TAC REAL_EMBEDDINGS_EMPTY_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[GSYM LSKT_REAL_PLACES_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `?v0:A->real. v0 IN infinite_places k` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY; infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSKA_PARTNER_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lin" o CONJUNCT2) THEN
  X_CHOOSE_TAC `mh:(complex^2^2)measure_space`
    EXISTS_HAAR_MEASURE_GL2_COMPLEX THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `mh:(complex^2^2)measure_space`] LS_K3_TENSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ten"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSKA_PLACES_LISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:(A->real)->(B->real)list`
    (LABEL_TAC "ws")) THEN
  SUBGOAL_THEN
   `!j v. j < m /\ v IN infinite_places (k:A ring)
          ==> smooth_compact_gl2c
                (ITLIST (\w acc. cbd_real_gl2c_conv mh
                           ((fam:num->(B->real)->complex^2^2->complex) j w)
                           acc)
                        (TL ((ws:(A->real)->(B->real)list) v))
                        (fam j (HD (ws v)))) /\
              cbd_real_u2_bi_invariant
                (ITLIST (\w acc. cbd_real_gl2c_conv mh (fam j w) acc)
                        (TL (ws v)) (fam j (HD (ws v))))`
  (LABEL_TAC "clG") THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `v:A->real`] THEN STRIP_TAC THEN
    USE_THEN "ws" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`mh:(complex^2^2)measure_space`;
      `(fam:num->(B->real)->complex^2^2->complex) j`;
      `(ws:(A->real)->(B->real)list) v`] LSKA_ITLIST_CLASS) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->real` THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM IN_SET_OF_LIST] THEN
    ASM_REWRITE_TAC[places_above; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "fam" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`;
    `\(j:num) (v:A->real).
        if v = v0
        then (\y:complex^2^2.
                Cx c *
                ITLIST (\w acc. cbd_real_gl2c_conv mh
                          ((fam:num->(B->real)->complex^2^2->complex) j w)
                          acc)
                       (TL ((ws:(A->real)->(B->real)list) v))
                       (fam j (HD (ws v))) y)
        else ITLIST (\w acc. cbd_real_gl2c_conv mh (fam j w) acc)
                    (TL (ws v)) (fam j (HD (ws v)))`] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `v:A->real`] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`Cx c`;
        `ITLIST (\w acc. cbd_real_gl2c_conv mh
                   ((fam:num->(B->real)->complex^2^2->complex) j w) acc)
                (TL ((ws:(A->real)->(B->real)list) v))
                (fam j (HD (ws v)))`] LSKA_CLASS_SCALAR);
      ALL_TAC] THEN
    USE_THEN "clG" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSKA_PARTNER_TENSOR_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "lin" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m:num`; `fam:num->(B->real)->complex^2^2->complex`]) THEN
  ANTS_TAC THENL [USE_THEN "fam" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  USE_THEN "ten" (MP_TAC o SPECL
   [`(fam:num->(B->real)->complex^2^2->complex) j`;
    `ws:(A->real)->(B->real)list`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
      USE_THEN "fam" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      USE_THEN "ws" (MP_TAC o SPEC `v:A->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\v:A->real.
        ITLIST (\w acc. cbd_real_gl2c_conv mh
                  ((fam:num->(B->real)->complex^2^2->complex) j w) acc)
               (TL ((ws:(A->real)->(B->real)list) v))
               (fam j (HD (ws v)))`;
    `Cx c`; `v0:A->real`] LSKA_TENSOR_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LS_K3_ACCEPTED. The clause "one                                           *)
(* infinite place" of cbd_arch_accepted l cannot hold: every place of k has  *)
(* the two different places W v 0 and W v 1 of l above it.                   *)
(* ------------------------------------------------------------------------- *)

let LS_K3_ACCEPTED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) pa.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     pa IN cbd_arch_accepted l
     ==> cbd_split_arch_partner (k,l) h sg pa IN cbd_arch_accepted k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2
      (fun th -> ASSUME_TAC th THEN
                 X_CHOOSE_TAC `iota:B->(A->complex)->complex` th)
      MP_TAC))) THEN
  REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "or"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSKA_PARTNER_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `pa:((B->complex)->complex)^2^2->complex` o
    CONJUNCT1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN DISJ2_TAC THEN
  MATCH_MP_TAC LSKA_PARTNER_TENSORS THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "or" (DISJ_CASES_THEN2
    (X_CHOOSE_TAC `w0:B->real`) ACCEPT_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_CYCLIC_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`] LSKT_PLACE_ABOVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(A->real)->num->(B->real)`
   (CONJUNCTS_THEN2 (LABEL_TAC "W1") (CONJUNCTS_THEN2 (LABEL_TAC "W2")
     (LABEL_TAC "W3")))) THEN
  USE_THEN "W3" (MP_TAC o SPEC `w0:B->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->real` (X_CHOOSE_THEN `j:num`
    STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "W1" (fun th ->
    MP_TAC(SPECL [`v:A->real`; `0`] th) THEN
    MP_TAC(SPECL [`v:A->real`; `1`] th)) THEN
  ASM_REWRITE_TAC[LE_0; IN_SING; ARITH_RULE `1 <= SUC n`] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "W2" (MP_TAC o SPECL
   [`v:A->real`; `0`; `v:A->real`; `1`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_0; ARITH_RULE `1 <= SUC n`];
    REWRITE_TAC[ARITH_EQ]]);;

(* ========================================================================= *)
(* Part 2. The named partner and the flat: LS_K3_PARTNER_FLAT.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Inverses and determinants of products in GL2(C), as the flat of a         *)
(* convolution needs them.                                                   *)
(* ------------------------------------------------------------------------- *)

let LSKA_GL2C_FLAT_ALGEBRA = prove
 (`!(y:complex^2^2) (z:complex^2^2).
     ~(ring_matrix_det complex_ring y = Cx(&0)) /\
     ~(ring_matrix_det complex_ring z = Cx(&0))
     ==> ~(ring_matrix_det complex_ring
             (ring_matrix_mul complex_ring
                (ring_matrix_inv complex_ring y) z) = Cx(&0)) /\
         ring_matrix_inv complex_ring
           (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y) z) =
         ring_matrix_mul complex_ring (ring_matrix_inv complex_ring z) y /\
         norm(ring_matrix_det complex_ring z) pow 2 =
         norm(ring_matrix_det complex_ring y) pow 2 *
         norm(ring_matrix_det complex_ring
               (ring_matrix_mul complex_ring
                  (ring_matrix_inv complex_ring y) z)) pow 2 /\
         ring_matrix_inv complex_ring (ring_matrix_mul complex_ring z y) =
         ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
                                      (ring_matrix_inv complex_ring z) /\
         ring_matrix_mul complex_ring (ring_matrix_inv complex_ring z)
                                      (ring_matrix_mul complex_ring z y) = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CR_CONV_GL2C_IN_CARRIER] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det complex_ring (ring_matrix_inv complex_ring y) *
    ring_matrix_det complex_ring (y:complex^2^2) = Cx(&1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_RING_MATRIX_DET_MUL_2] THEN
    ASM_SIMP_TAC[CR_GL2C_MUL_LINV] THEN
    REWRITE_TAC[COMPLEX_RING_MATRIX_1_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL; GROUP_INV; GROUP_INV_INV;
               GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP;
              COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_NORM_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `norm:complex->real` o
    check (is_eq o concl)) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The flat of a convolution on GL2(C) is the convolution of the flats in    *)
(* the other order (left invariance of the Haar measure; no condition on the *)
(* two functions: both sides are 0 at the singular matrices, and the rules   *)
(* for the integral that are used hold for every function).                  *)
(* ------------------------------------------------------------------------- *)

let LSKA_FLAT_CONV = prove
 (`!(mh:(complex^2^2)measure_space) (md:real)
    (a:complex^2^2->complex) (b:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) mh
     ==> (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
              else cnj(cbd_real_gl2c_conv mh a b
                         (ring_matrix_inv complex_ring c)) *
                   Cx((norm(ring_matrix_det complex_ring c) pow 2)
                      rpow (--md))) =
         cbd_real_gl2c_conv mh
           (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                else cnj(b(ring_matrix_inv complex_ring c)) *
                     Cx((norm(ring_matrix_det complex_ring c) pow 2)
                        rpow (--md)))
           (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                else cnj(a(ring_matrix_inv complex_ring c)) *
                     Cx((norm(ring_matrix_det complex_ring c) pow 2)
                        rpow (--md)))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:complex^2^2` THEN REWRITE_TAC[cbd_real_gl2c_conv] THEN
  ASM_CASES_TAC `ring_matrix_det complex_ring (z:complex^2^2) = Cx(&0)` THEN
  ASM_REWRITE_TAC[] THENL
   [CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `measure_integral (mh:(complex^2^2)measure_space)
        (\y:complex^2^2. Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CR_CONV_INTEGRAL_EQ_C THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:complex^2^2` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_MUL_RZERO];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral (mh:(complex^2^2)measure_space)
      (\y:complex^2^2.
          (b:complex^2^2->complex) (ring_matrix_inv complex_ring y) *
          (a:complex^2^2->complex)
            (ring_matrix_mul complex_ring
               (ring_matrix_inv complex_ring z) y)) =
    measure_integral mh
      (\y. a y *
           b (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
                (ring_matrix_inv complex_ring z)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group complex_ring:(complex^2^2)group`;
      `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
      `mh:(complex^2^2)measure_space`;
      `\y:complex^2^2.
          (b:complex^2^2->complex) (ring_matrix_inv complex_ring y) *
          (a:complex^2^2->complex)
            (ring_matrix_mul complex_ring
               (ring_matrix_inv complex_ring z) y)`;
      `z:complex^2^2`] HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE) THEN
    ASM_REWRITE_TAC[CR_CONV_GL2C_IN_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CR_CONV_INTEGRAL_EQ_C THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:complex^2^2` THEN
    REWRITE_TAC[CR_CONV_GL2C_IN_CARRIER; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`u:complex^2^2`; `z:complex^2^2`]
      LSKA_GL2C_FLAT_ALGEBRA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]) THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `Cx((norm(ring_matrix_det complex_ring (z:complex^2^2)) pow 2)
       rpow (--md)) *
    cnj(measure_integral (mh:(complex^2^2)measure_space)
          (\y:complex^2^2.
              (b:complex^2^2->complex) (ring_matrix_inv complex_ring y) *
              (a:complex^2^2->complex)
                (ring_matrix_mul complex_ring
                   (ring_matrix_inv complex_ring z) y)))` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM; ALL_TAC] THEN
  REWRITE_TAC[GSYM LSKA_MEASURE_INTEGRAL_CNJ;
              GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC CR_CONV_INTEGRAL_EQ_C THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:complex^2^2` THEN REWRITE_TAC[CR_CONV_GL2C_IN_CARRIER] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`y:complex^2^2`; `z:complex^2^2`]
    LSKA_GL2C_FLAT_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  ASM_REWRITE_TAC[RPOW_MUL; CX_MUL; CNJ_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The flat keeps the class of the components (CR_GL2C_FLAT_SMOOTH_COMPACT   *)
(* of FLT/cbd_real_flat_smooth.ml; CRS_FLAT_U2_C), and the flat of an        *)
(* iterated convolution of functions of the class is the iterated            *)
(* convolution of the flats (LSKA_FLAT_CONV and the commutativity            *)
(* LSKT_GL2C_CONV_COMM).                                                     *)
(* ------------------------------------------------------------------------- *)

let LSKA_FLAT_CLASS = prove
 (`!(md:real) (ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> smooth_compact_gl2c
           (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                else cnj(ph(ring_matrix_inv complex_ring c)) *
                     Cx((norm(ring_matrix_det complex_ring c) pow 2)
                        rpow (--md))) /\
         cbd_real_u2_bi_invariant
           (\c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                else cnj(ph(ring_matrix_inv complex_ring c)) *
                     Cx((norm(ring_matrix_det complex_ring c) pow 2)
                        rpow (--md)))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CR_GL2C_FLAT_SMOOTH_COMPACT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CRS_FLAT_U2_C THEN ASM_REWRITE_TAC[]]);;

let LSKA_FLAT_ITLIST = prove
 (`!(mh:(complex^2^2)measure_space) (md:real) (f:W->complex^2^2->complex)
    (b0:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) mh /\
     smooth_compact_gl2c b0 /\ cbd_real_u2_bi_invariant b0
     ==> !ws. (!w. MEM w ws
                   ==> smooth_compact_gl2c (f w) /\
                       cbd_real_u2_bi_invariant (f w))
              ==> (\c. if ring_matrix_det complex_ring c = Cx(&0)
                       then Cx(&0)
                       else cnj(ITLIST
                                  (\w acc. cbd_real_gl2c_conv mh (f w) acc)
                                  ws b0 (ring_matrix_inv complex_ring c)) *
                            Cx((norm(ring_matrix_det complex_ring c) pow 2)
                               rpow (--md))) =
                  ITLIST
                   (\w acc.
                      cbd_real_gl2c_conv mh
                       (\c. if ring_matrix_det complex_ring c = Cx(&0)
                            then Cx(&0)
                            else cnj(f w (ring_matrix_inv complex_ring c)) *
                                 Cx((norm(ring_matrix_det complex_ring c)
                                     pow 2) rpow (--md)))
                       acc)
                   ws
                   (\c. if ring_matrix_det complex_ring c = Cx(&0)
                        then Cx(&0)
                        else cnj(b0 (ring_matrix_inv complex_ring c)) *
                             Cx((norm(ring_matrix_det complex_ring c) pow 2)
                                rpow (--md)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN DISCH_THEN(LABEL_TAC "cl") THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c ((f:W->complex^2^2->complex) h) /\
    cbd_real_u2_bi_invariant (f h) /\
    (!w. MEM w t
         ==> smooth_compact_gl2c (f w) /\ cbd_real_u2_bi_invariant (f w))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c
      (ITLIST (\w acc. cbd_real_gl2c_conv mh
                 ((f:W->complex^2^2->complex) w) acc) t b0) /\
    cbd_real_u2_bi_invariant
      (ITLIST (\w acc. cbd_real_gl2c_conv mh (f w) acc) t b0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[] (ISPECL
     [`cbd_real_gl2c_conv (mh:(complex^2^2)measure_space)`;
      `\ph:complex^2^2->complex.
          smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph`;
      `f:W->complex^2^2->complex`] ITLIST_OP_CLOSED)) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[CR_CONV_CLASS_C]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mh:(complex^2^2)measure_space`; `md:real`;
    `(f:W->complex^2^2->complex) h`;
    `ITLIST (\w acc. cbd_real_gl2c_conv mh
               ((f:W->complex^2^2->complex) w) acc) t
            (b0:complex^2^2->complex)`] LSKA_FLAT_CONV) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC LSKT_GL2C_CONV_COMM THEN
  MP_TAC(ISPECL [`md:real`; `(f:W->complex^2^2->complex) h`]
    LSKA_FLAT_CLASS) THEN
  MP_TAC(ISPECL
   [`md:real`;
    `ITLIST (\w acc. cbd_real_gl2c_conv mh
               ((f:W->complex^2^2->complex) w) acc) t
            (b0:complex^2^2->complex)`] LSKA_FLAT_CLASS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The matrix of an element of GL2 of the infinite adeles at an embedding:   *)
(* it is invertible, the matrix of the inverse is its inverse, and its       *)
(* determinant is the value of the determinant.                              *)
(* ------------------------------------------------------------------------- *)

let LSKA_EVAL_FACTS = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2) (s:A->complex).
     s IN complex_embeddings k /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ~(ring_matrix_det complex_ring
             ((lambda i j. (y$i$j) s):complex^2^2) = Cx(&0)) /\
         ((lambda i j.
             ((ring_matrix_inv (infinite_adele_ring k) y)$i$j) s)
          :complex^2^2) =
         ring_matrix_inv complex_ring (lambda i j. (y$i$j) s) /\
         (ring_matrix_det (infinite_adele_ring k) y) s =
         ring_matrix_det complex_ring ((lambda i j. (y$i$j) s):complex^2^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_INFINITE_ADELE_EVAL) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM CR_CONV_GL2C_IN_CARRIER] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `infinite_adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MATRIX_MAP_INV THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `complex_ring`;
      `\z:(A->complex)->complex. z (s:A->complex)`;
      `y:((A->complex)->complex)^2^2`] RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The flat of a pure tensor over a field without real places is the pure    *)
(* tensor of the flats of the components: the infinite idele norm is the     *)
(* product over the places of the squares (INFINITE_IDELE_NORM_PLACES), and  *)
(* the inverse is taken place by place.                                      *)
(* ------------------------------------------------------------------------- *)

let LSKA_TENSOR_FLAT = prove
 (`!(k:A ring) (md:real) (f:(A->real)->complex^2^2->complex).
     number_field k /\ real_infinite_places k = {}
     ==> (\y. if y IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then cnj(cbd_arch_pure_tensor k f
                         (group_inv
                            (general_linear_group(infinite_adele_ring k))
                            y)) *
                   Cx(infinite_idele_norm k
                        (ring_matrix_det (infinite_adele_ring k) y)
                      rpow (--md))
              else Cx(&0)) =
         cbd_arch_pure_tensor k
           (\v c. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                  else cnj(f v (ring_matrix_inv complex_ring c)) *
                       Cx((norm(ring_matrix_det complex_ring c) pow 2)
                          rpow (--md)))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN
  REWRITE_TAC[cbd_arch_pure_tensor] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
              (y:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE(infinite_places (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_matrix_det (infinite_adele_ring (k:A ring))
       (y:((A->complex)->complex)^2^2)`] INFINITE_IDELE_NORM_PLACES) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET; NOT_IN_EMPTY] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CNJ_CPRODUCT; RPOW_PRODUCT; CX_PRODUCT;
               GSYM CPRODUCT_MUL] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `y:((A->complex)->complex)^2^2`;
    `infinite_place_embedding (k:A ring) w`] LSKA_EVAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))]);;

(* Pure tensors whose components agree at the infinite places are equal.     *)

let LSKA_TENSOR_EQ = prove
 (`!(k:A ring) (f:(A->real)->complex^2^2->complex) f'.
     (!v. v IN infinite_places k ==> f v = f' v)
     ==> cbd_arch_pure_tensor k f = cbd_arch_pure_tensor k f'`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  REWRITE_TAC[cbd_arch_pure_tensor] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The flat of a real multiple of a finite sum of pure tensors, and the      *)
(* named partner of a finite sum of pure tensors.                            *)
(* ------------------------------------------------------------------------- *)

let LSKA_TENSORS_FLAT = prove
 (`!(k:A ring) (md:real) (c:real) (m:num)
    (fam:num->(A->real)->complex^2^2->complex).
     number_field k /\ real_infinite_places k = {}
     ==> (\y. if y IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then cnj(vsum {j | j < m}
                         (\j. Cx c *
                              cbd_arch_pure_tensor k (fam j)
                                (group_inv
                                   (general_linear_group
                                      (infinite_adele_ring k)) y))) *
                   Cx(infinite_idele_norm k
                        (ring_matrix_det (infinite_adele_ring k) y)
                      rpow (--md))
              else Cx(&0)) =
         (\x. vsum {j | j < m}
                (\j. Cx c *
                     cbd_arch_pure_tensor k
                       (\v c'. if ring_matrix_det complex_ring c' = Cx(&0)
                               then Cx(&0)
                               else cnj(fam j v
                                          (ring_matrix_inv complex_ring c')) *
                                    Cx((norm(ring_matrix_det complex_ring c')
                                        pow 2) rpow (--md)))
                       x))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [SIMP_TAC[CNJ_VSUM; GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[CNJ_MUL; CNJ_CX; GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `md:real`;
      `(fam:num->(A->real)->complex^2^2->complex) j`] LSKA_TENSOR_FLAT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `y:((A->complex)->complex)^2^2`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[cbd_arch_pure_tensor] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]);;

let LSKA_PARTNER_SUM_FORMULA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (mh:(complex^2^2)measure_space).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) mh
     ==> ?c. &0 < c /\
             !m (fam:num->(B->real)->complex^2^2->complex) ws.
                (!j w. j < m /\ w IN infinite_places l
                       ==> smooth_compact_gl2c (fam j w) /\
                           cbd_real_u2_bi_invariant (fam j w)) /\
                (!v. v IN infinite_places k
                     ==> set_of_list (ws v) = places_above (k,l) h v /\
                         PAIRWISE (\w w'. ~(w = w')) (ws v))
                ==> cbd_split_arch_partner (k,l) h sg
                      (\x. vsum {j | j < m}
                             (\j. cbd_arch_pure_tensor l (fam j) x)) =
                    (\x. vsum {j | j < m}
                           (\j. Cx c *
                                cbd_arch_pure_tensor k
                                  (\v. ITLIST
                                         (\w acc. cbd_real_gl2c_conv mh
                                                    (fam j w) acc)
                                         (TL (ws v)) (fam j (HD (ws v))))
                                  x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_CYCLIC_FACTS) THEN
  SUBGOAL_THEN `real_infinite_places (l:B ring) = {}` ASSUME_TAC THENL
   [REWRITE_TAC[LSKT_REAL_PLACES_EMPTY] THEN
    MATCH_MP_TAC REAL_EMBEDDINGS_EMPTY_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[GSYM LSKT_REAL_PLACES_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSKA_PARTNER_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lin" o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `mh:(complex^2^2)measure_space`] LS_K3_TENSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ten")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`m:num`; `fam:num->(B->real)->complex^2^2->complex`;
    `ws:(A->real)->(B->real)list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "ws")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSKA_PARTNER_TENSOR_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "lin" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m:num`; `fam:num->(B->real)->complex^2^2->complex`]) THEN
  ANTS_TAC THENL [USE_THEN "fam" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  USE_THEN "ten" (MP_TAC o SPECL
   [`(fam:num->(B->real)->complex^2^2->complex) j`;
    `ws:(A->real)->(B->real)list`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
      USE_THEN "fam" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "ws" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* LS_K3_PARTNER_FLAT. The flat over l of a finite sum of pure tensors is    *)
(* the sum of the pure tensors of the flats of the components                *)
(* (LSKA_TENSORS_FLAT), the named partner of both sums is given by           *)
(* LSKA_PARTNER_SUM_FORMULA with the same real constant, and the flat of     *)
(* the iterated convolution at a place of k is the iterated convolution of   *)
(* the flats (LSKA_FLAT_ITLIST).                                             *)
(* ------------------------------------------------------------------------- *)

let LS_K3_PARTNER_FLAT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (md:real) pa.
   cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
   (?iota. arch_algebra_embedding (k,l) h iota) /\
   pa IN cbd_arch_tensors l
   ==> (\y. if y IN group_carrier (general_linear_group(infinite_adele_ring
       l):(((B->complex)->complex)^2^2)group)
             then cnj((pa)(group_inv (general_linear_group(infinite_adele_ring
                 l):(((B->complex)->complex)^2^2)group) y)) *
                  Cx(infinite_idele_norm l (ring_matrix_det
                      (infinite_adele_ring l) y) rpow (--(md)))
             else Cx(&0)) IN cbd_arch_tensors l /\
       cbd_split_arch_partner (k,l) h sg (\y. if y IN group_carrier
           (general_linear_group(infinite_adele_ring
           l):(((B->complex)->complex)^2^2)group)
             then cnj((pa)(group_inv (general_linear_group(infinite_adele_ring
                 l):(((B->complex)->complex)^2^2)group) y)) *
                  Cx(infinite_idele_norm l (ring_matrix_det
                      (infinite_adele_ring l) y) rpow (--(md)))
             else Cx(&0)) =
       (\y. if y IN group_carrier (general_linear_group(infinite_adele_ring
           k):(((A->complex)->complex)^2^2)group)
             then cnj((cbd_split_arch_partner (k,l) h sg pa)(group_inv
                 (general_linear_group(infinite_adele_ring
                 k):(((A->complex)->complex)^2^2)group) y)) *
                  Cx(infinite_idele_norm k (ring_matrix_det
                      (infinite_adele_ring k) y) rpow (--(md)))
             else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `fam:num->(B->real)->complex^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") SUBST1_TAC))) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_CYCLIC_FACTS) THEN
  SUBGOAL_THEN `real_infinite_places (l:B ring) = {}` ASSUME_TAC THENL
   [REWRITE_TAC[LSKT_REAL_PLACES_EMPTY] THEN
    MATCH_MP_TAC REAL_EMBEDDINGS_EMPTY_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[GSYM LSKT_REAL_PLACES_EMPTY];
    ALL_TAC] THEN
  X_CHOOSE_TAC `mh:(complex^2^2)measure_space`
    EXISTS_HAAR_MEASURE_GL2_COMPLEX THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `mh:(complex^2^2)measure_space`] LSKA_PARTNER_SUM_FORMULA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sum"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSKA_PLACES_LISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:(A->real)->(B->real)list`
    (LABEL_TAC "ws")) THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> set_of_list ((ws:(A->real)->(B->real)list) v) =
            places_above (k,l) (h:A->B) v /\
            PAIRWISE (\w w'. ~(w = w')) (ws v)`
  (LABEL_TAC "ws2") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "ws" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j w. j < m /\ w IN infinite_places (l:B ring)
          ==> smooth_compact_gl2c
                (\c'. if ring_matrix_det complex_ring c' = Cx(&0)
                      then Cx(&0)
                      else cnj((fam:num->(B->real)->complex^2^2->complex)
                                 j w (ring_matrix_inv complex_ring c')) *
                           Cx((norm(ring_matrix_det complex_ring c') pow 2)
                              rpow (--md))) /\
              cbd_real_u2_bi_invariant
                (\c'. if ring_matrix_det complex_ring c' = Cx(&0)
                      then Cx(&0)
                      else cnj(fam j w (ring_matrix_inv complex_ring c')) *
                           Cx((norm(ring_matrix_det complex_ring c') pow 2)
                              rpow (--md)))`
  (LABEL_TAC "famb") THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `w:B->real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`md:real`; `(fam:num->(B->real)->complex^2^2->complex) j w`]
     LSKA_FLAT_CLASS) THEN
    ANTS_TAC THENL
     [USE_THEN "fam" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `md:real`; `&1`; `m:num`;
    `fam:num->(B->real)->complex^2^2->complex`] LSKA_TENSORS_FLAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`m:num`;
      `\(j:num) (v:B->real) (c':complex^2^2).
          if ring_matrix_det complex_ring c' = Cx(&0) then Cx(&0)
          else cnj((fam:num->(B->real)->complex^2^2->complex) j v
                     (ring_matrix_inv complex_ring c')) *
               Cx((norm(ring_matrix_det complex_ring c') pow 2)
                  rpow (--md))`] THEN
    REWRITE_TAC[] THEN USE_THEN "famb" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "sum" (MP_TAC o SPECL
   [`m:num`; `fam:num->(B->real)->complex^2^2->complex`;
    `ws:(A->real)->(B->real)list`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "fam" ACCEPT_TAC; USE_THEN "ws2" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "sum" (MP_TAC o SPECL
   [`m:num`;
    `\(j:num) (v:B->real) (c':complex^2^2).
        if ring_matrix_det complex_ring c' = Cx(&0) then Cx(&0)
        else cnj((fam:num->(B->real)->complex^2^2->complex) j v
                   (ring_matrix_inv complex_ring c')) *
             Cx((norm(ring_matrix_det complex_ring c') pow 2)
                rpow (--md))`;
    `ws:(A->real)->(B->real)list`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "famb" ACCEPT_TAC; USE_THEN "ws2" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `md:real`; `c:real`; `m:num`;
    `\(j:num) (v:A->real).
        ITLIST (\w acc. cbd_real_gl2c_conv mh
                  ((fam:num->(B->real)->complex^2^2->complex) j w) acc)
               (TL ((ws:(A->real)->(B->real)list) v))
               (fam j (HD (ws v)))`] LSKA_TENSORS_FLAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN
  MATCH_MP_TAC LSKA_TENSOR_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  USE_THEN "ws" (MP_TAC o SPEC `v:A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `!w. MEM w ((ws:(A->real)->(B->real)list) v)
        ==> smooth_compact_gl2c
              ((fam:num->(B->real)->complex^2^2->complex) j w) /\
            cbd_real_u2_bi_invariant (fam j w)`
  MP_TAC THENL
   [X_GEN_TAC `w:B->real` THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM IN_SET_OF_LIST] THEN
    ASM_REWRITE_TAC[places_above; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "fam" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`(ws:(A->real)->(B->real)list) v`,`wl:(B->real)list`) THEN
  X_GEN_TAC `wl:(B->real)list` THEN
  DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `w0:B->real` (X_CHOOSE_THEN `wt:(B->real)list`
      SUBST1_TAC))
   (ISPEC `wl:(B->real)list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL; HD; TL; MEM] THEN
  DISCH_THEN(LABEL_TAC "cls") THEN
  MP_TAC(ISPECL
   [`mh:(complex^2^2)measure_space`; `md:real`;
    `(fam:num->(B->real)->complex^2^2->complex) j`;
    `(fam:num->(B->real)->complex^2^2->complex) j w0`]
   LSKA_FLAT_ITLIST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "cls" MATCH_MP_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `wt:(B->real)list`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    USE_THEN "cls" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_split_arch_accepted_saved_interface;;
type_invention_error := cbd_split_arch_accepted_saved_tie;;
