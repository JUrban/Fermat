(* ========================================================================= *)
(* Langlands-Tunnell at 3: the fibre integral at the split complex places    *)
(* and its scale.                                                            *)
(*                                                                           *)
(* For a cyclic extension l/k of number fields of prime degree d, k without  *)
(* real places, and an embedding iota of l into the infinite adeles of k     *)
(* (arch_algebra_embedding), GL2 of the infinite adeles of l is a product of *)
(* d copies of GL2 of the infinite adeles of k (the point                    *)
(* cbd_split_arch_point of FLT/cbd_defs.ml), and the base change of an       *)
(* archimedean test factor phia of l is its fibre integral                   *)
(*   cbd_split_arch_bc (k,l) h sg iota a phia g =                            *)
(*     Cx a * integral over x_0 .. x_{d-2} of                                *)
(*              phia(point(x_0, .., x_{d-2}, (x_0 * .. * x_{d-2})^-1 * g)).  *)
(* The file proves the statements                                            *)
(*   LS_K3_SCALE       there is a > 0 such that on the factors that the      *)
(*                     companion accepts over l (cbd_arch_accepted l; here   *)
(*                     they are finite sums of pure tensors) the map         *)
(*                     phia |-> bc a phia has values in the algebra of k     *)
(*                     that are bi-invariant and match; is linear; takes     *)
(*                     convolutions to convolutions;                         *)
(*   LSKF_PARTNER_LINEAR   the partner cbd_split_arch_partner is linear on   *)
(*                     all test factors (for whatever constant is chosen).   *)
(*                                                                           *)
(* PART I: Fubini for continuous functions with compact support on products  *)
(* of second countable groups with Haar measures; the product measure        *)
(* pi_measure split at its first coordinate; the fibre integral of a         *)
(* function of tuples as the density of its push-forward under the product   *)
(* map; the riffle lemma PI_MEASURE_RIFFLE_INTEGRAL; the multiplicativity    *)
(* of the fibre integral PI_MEASURE_FIBRE_INTEGRAL_CONVOLUTION and its       *)
(* invariance under rotation of the coordinates                              *)
(* PI_MEASURE_FIBRE_INTEGRAL_ROTATION, for functions invariant in every      *)
(* coordinate under a set with the Gelfand property; the Gelfand trick for   *)
(* functions of two variables ANTI_INVOLUTION_HAAR_SWAP.                     *)
(*                                                                           *)
(* PART II (the scale): the constant a is the ratio cK of the Haar measure   *)
(* of l to the product measure in the coordinates (SPM_K3_PUSH_SCALE).       *)
(* Clause 1 (LSKF_BC_PARTNER): every place of k has several places of l      *)
(* above it, so an accepted factor is a finite sum of pure tensors; the      *)
(* fibre integral is additive (LSKF_BC_VSUM) and takes a pure tensor to a    *)
(* multiple of a pure tensor over k (LS_K3_BC_TENSOR of                      *)
(* FLT/cbd_split_tensors.ml), so it is a test factor over k                  *)
(* (LSKF_BC_TENSORS_TEST_FACTOR); it is bi-invariant and matches by the      *)
(* lemmas of FLT/archsplitorbit.ml and FLT/archsplitrealconj.ml              *)
(* for a test factor over l (SPM_K3_BI, SPM_K3_ORBITAL, SPM_K3_NONORM).      *)
(* Clause 2 is the linearity of the integral; clause 3 is PART I for GL2 of  *)
(* the infinite adeles of k with the anti-involution arch_theta of           *)
(* FLT/convantiinvol.ml (LSKF_HAAR_FACTS, LSKF_BC_CONVOLUTION).              *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 47 theorems of this file are kept.  *)



let cbd_split_arch_saved_tie = !type_invention_error;;
(* The definitions of cyclic base change for GL2 and the files               *)
(* FLT/archsplit*.ml.                                                        *)
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/archsplitk3.ml";;
type_invention_error := false;;
(* The Gelfand trick (arch_theta), unimodularity, compact products.          *)
type_invention_error := false;;
needs "FLT/convantiinvol.ml";;
type_invention_error := false;;
needs "FLT/gl2_unimodular.ml";;
type_invention_error := false;;
needs "FLT/fundomain.ml";;
(* The elements of the archimedean algebra are test factors; the algebra is  *)
(* closed under convolution; general lemmas on fibre integrals.              *)
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_tensor.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
(* The Casimir operator on the algebra (ARCH_LEFT_CASIMIR_BAR_EQ_ALGEBRA).   *)
(* No statement of this file reads it.                                       *)
type_invention_error := false;;
needs "FLT/cbd_split_casimir.ml";;
(* The Casimir operator of pure tensors (ANN_ARCH_CASIMIR_CUTOFF). No        *)
(* statement of this file reads it.                                          *)
type_invention_error := false;;
needs "FLT/cbd_ann_cutoff.ml";;
(* Pure tensors at the complex places: the fibre integral of a pure tensor   *)
(* (LS_K3_BC_TENSOR), the places above a place (LSKT_SPLIT_PLACES,           *)
(* LSKT_PLACE_ABOVE_FACTS), pure tensors as test factors                     *)
(* (LSKT_TENSOR_TEST_FACTOR).                                                *)
type_invention_error := false;;
needs "FLT/cbd_split_tensors.ml";;
needs "Library/galois_lemmas.ml";;
type_invention_error := true;;

let cbd_split_arch_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART I. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Fubini for continuous functions with compact support on a product of two  *)
(* or three second countable groups with Haar measures.                      *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_FUBINI_COMPACT_SUPPORT = prove
 (`!(G:A group) (H:B group) top top' m1 m2 (f:A#B->complex) c1 c2.
     haar_measure G top m1 /\ haar_measure H top' m2 /\
     second_countable top /\ second_countable top' /\
     continuous_map (prod_topology top top',euclidean) f /\
     compact_in top c1 /\ compact_in top' c2 /\
     (!x y. x IN group_carrier G /\ y IN group_carrier H /\
            ~(x IN c1 /\ y IN c2) ==> f(x,y) = Cx(&0))
     ==> measure_integrable (prod_measure m1 m2) f /\
         measure_integrable m1 (\x. measure_integral m2 (\y. f(x,y))) /\
         measure_integrable m2 (\y. measure_integral m1 (\x. f(x,y))) /\
         measure_integral m1 (\x. measure_integral m2 (\y. f(x,y))) =
         measure_integral (prod_measure m1 m2) f /\
         measure_integral m2 (\y. measure_integral m1 (\x. f(x,y))) =
         measure_integral (prod_measure m1 m2) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`prod_group (G:A group) (H:B group)`;
      `prod_topology (top:A topology) (top':B topology)`;
      `(c1:A->bool) CROSS (c2:B->bool)`] THEN
    ASM_SIMP_TAC[HAAR_MEASURE_PROD_GROUP] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[COMPACT_IN_CROSS];
      REWRITE_TAC[FORALL_PAIR_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m1:A measure_space`]
        HAAR_MEASURE_TOPSPACE) THEN
      MP_TAC(ISPECL [`H:B group`; `top':B topology`; `m2:B measure_space`]
        HAAR_MEASURE_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `f:A#B->complex`] PROD_FUBINI_VECTOR) THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `f:A#B->complex`] PROD_FUBINI_VECTOR_SWAP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let HAAR_MEASURE_INTEGRABLE_TRIPLE_COMPACT_SUPPORT = prove
 (`!(G1:A group) (G2:B group) (G3:C group) tp1 tp2 tp3 m1 m2 m3
    (f:A#B#C->complex) c1 c2 c3.
     haar_measure G1 tp1 m1 /\ haar_measure G2 tp2 m2 /\
     haar_measure G3 tp3 m3 /\
     second_countable tp1 /\ second_countable tp2 /\
     second_countable tp3 /\
     continuous_map
       (prod_topology tp1 (prod_topology tp2 tp3),euclidean) f /\
     compact_in tp1 c1 /\ compact_in tp2 c2 /\ compact_in tp3 c3 /\
     (!x y z. x IN group_carrier G1 /\ y IN group_carrier G2 /\
              z IN group_carrier G3 /\ ~(x IN c1 /\ y IN c2 /\ z IN c3)
              ==> f(x,y,z) = Cx(&0))
     ==> measure_integrable (prod_measure m1 (prod_measure m2 m3)) f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`prod_group (G1:A group) (prod_group (G2:B group) (G3:C group))`;
    `prod_topology (tp1:A topology)
       (prod_topology (tp2:B topology) (tp3:C topology))`;
    `(c1:A->bool) CROSS ((c2:B->bool) CROSS (c3:C->bool))`] THEN
  ASM_SIMP_TAC[HAAR_MEASURE_PROD_GROUP; SECOND_COUNTABLE_PROD_TOPOLOGY] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[COMPACT_IN_CROSS];
    REWRITE_TAC[FORALL_PAIR_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
    MP_TAC(ISPECL [`G1:A group`; `tp1:A topology`; `m1:A measure_space`]
      HAAR_MEASURE_TOPSPACE) THEN
    MP_TAC(ISPECL [`G2:B group`; `tp2:B topology`; `m2:B measure_space`]
      HAAR_MEASURE_TOPSPACE) THEN
    MP_TAC(ISPECL [`G3:C group`; `tp3:C topology`; `m3:C measure_space`]
      HAAR_MEASURE_TOPSPACE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Tuples indexed by 0..n: putting a new first coordinate in front ("cons"). *)
(* The pi measure of SUC n copies is the product of the measure and the pi   *)
(* measure of n copies under this map: PI_MEASURE_CONS of                    *)
(* FLT/measureproduct.ml in the form of integrals.                           *)
(* ------------------------------------------------------------------------- *)

let CARTESIAN_PRODUCT_CONS = prove
 (`!(u:A->bool) n a x.
     a IN u /\ x IN cartesian_product (0..n) (\j. u)
     ==> (\j. if j = 0 then a else x(j - 1)) IN
         cartesian_product (0..SUC n) (\j. u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG;
              LE_0] THEN
  STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[LE_0] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let CARTESIAN_PRODUCT_CONS_TAIL = prove
 (`!(u:A->bool) n x.
     x IN cartesian_product (0..SUC n) (\j. u)
     ==> x 0 IN u /\
         RESTRICTION (0..n) (\j. x(j + 1)) IN
         cartesian_product (0..n) (\j. u) /\
         (\j. if j = 0 then x 0
              else RESTRICTION (0..n) (\j. x(j + 1)) (j - 1)) = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG;
              LE_0; RESTRICTION; FUN_EQ_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[LE_0] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [AP_TERM_TAC THEN ASM_ARITH_TAC;
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC]]);;

let PI_MEASURE_INTEGRAL_CONS = prove
 (`!(m:A measure_space) n (f:(num->A)->complex).
     sigma_finite_measure m
     ==> (measure_integrable (prod_measure m (pi_measure n m))
            (\p. f(\j. if j = 0 then FST p else SND p (j - 1))) <=>
          measure_integrable (pi_measure (SUC n) m) f) /\
         measure_integral (prod_measure m (pi_measure n m))
            (\p. f(\j. if j = 0 then FST p else SND p (j - 1))) =
         measure_integral (pi_measure (SUC n) m) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`n:num`; `m:A measure_space`] PI_MEASURE_CONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`\x:num->A. x 0,RESTRICTION (0..n) (\j. x(j + 1))`;
    `measure_carrier (m:A measure_space) CROSS
     cartesian_product (0..n) (\j:num. measure_carrier m)`;
    `pi_measure (SUC n) (m:A measure_space)`;
    `\p:A#(num->A). (f:(num->A)->complex)
        (\j. if j = 0 then FST p else SND p (j - 1))`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PI_MEASURE_CARRIER; IN_CROSS] THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP CARTESIAN_PRODUCT_CONS_TAIL) THEN
    SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN
  REWRITE_TAC[PI_MEASURE_CARRIER; o_THM] THEN
  X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CARTESIAN_PRODUCT_CONS_TAIL) THEN
  SIMP_TAC[]);;

(* The same for an integrable function, as an iterated integral.             *)

let PI_MEASURE_INTEGRAL_CONS_ITERATED = prove
 (`!(m:A measure_space) n (f:(num->A)->complex).
     sigma_finite_measure m /\
     measure_integrable (pi_measure (SUC n) m) f
     ==> measure_integrable m
           (\a. measure_integral (pi_measure n m)
                  (\x. f(\j. if j = 0 then a else x(j - 1)))) /\
         measure_integral m
           (\a. measure_integral (pi_measure n m)
                  (\x. f(\j. if j = 0 then a else x(j - 1)))) =
         measure_integral (pi_measure (SUC n) m) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `n:num`; `f:(num->A)->complex`]
    PI_MEASURE_INTEGRAL_CONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `pi_measure n (m:A measure_space)`;
    `\p:A#(num->A). (f:(num->A)->complex)
        (\j. if j = 0 then FST p else SND p (j - 1))`]
   PROD_FUBINI_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Products of tuples of group elements and the fibre integral               *)
(*   h |-> integral of P(x 0,..,x n,(x 0 * .. * x n)^-1 * h) dx              *)
(* of a function P of n + 2 group variables (FLT/twistedorbital.ml,          *)
(* archsplitorbit.ml; general lemmas in FLT/cbd_split_tensor.ml):            *)
(* invariance under conjugation.                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_PRODUCT_LIST_OF_SEQ_LMUL = prove
 (`!(G:A group) c m k.
     (!i. i <= m ==> c i IN group_carrier G) /\ k IN group_carrier G
     ==> ITLIST (group_mul G)
           (list_of_seq (\j. if j = 0 then group_mul G k (c j) else c j)
                        (SUC m)) (group_id G) =
         group_mul G k
           (ITLIST (group_mul G) (list_of_seq c (SUC m)) (group_id G))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `c:num->A`; `m:num`]
    GROUP_PRODUCT_LIST_OF_SEQ_CONS) THEN
  MP_TAC(ISPECL
   [`G:A group`;
    `\j. if j = 0 then group_mul G k ((c:num->A) j) else c j`; `m:num`]
    GROUP_PRODUCT_LIST_OF_SEQ_CONS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; LE_0];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  ASM_SIMP_TAC[LE_0] THEN
  MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let PI_MEASURE_INTEGRAL_LMUL_FIRST = prove
 (`!(G:A group) (m:A measure_space) n k (f:(num->A)->complex).
     left_invariant_measure G m /\ k IN group_carrier G
     ==> measure_integral (pi_measure n m)
           (\x. f(\j. if j = 0 then group_mul G k (x j) else x j)) =
         measure_integral (pi_measure n m) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`product_group (0..n) (\j:num. (G:A group))`;
    `pi_measure n (m:A measure_space)`;
    `RESTRICTION (0..n) (\i:num. if i = 0 then k else group_id (G:A group))`;
    `f:(num->A)->complex`] SPM_LINV_INTEGRAL) THEN
  ASM_SIMP_TAC[LEFT_INVARIANT_PI_MEASURE] THEN ANTS_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GROUP_ID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:B measure_space) (f:B->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  REWRITE_TAC[PI_MEASURE_CARRIER] THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  X_GEN_TAC `x:num->A` THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG;
              LE_0] THEN
  STRIP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PRODUCT_GROUP; FUN_EQ_THM; RESTRICTION; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `j:num` THEN ASM_CASES_TAC `(j:num) <= n` THEN
  ASM_CASES_TAC `j = 0` THEN ASM_SIMP_TAC[GROUP_MUL_LID; LE_0] THEN
  ASM_MESON_TAC[LE_0]);;

let PI_MEASURE_FIBRE_INTEGRAL_CONJUGATION = prove
 (`!(G:A group) (m:A measure_space) n (P:(num->A)->complex) k u.
     left_invariant_measure G m /\
     k IN group_carrier G /\ u IN group_carrier G /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
          ==> P(\j. if j = 0 then group_mul G k (x j) else x j) = P x) /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
          ==> P(\j. if j = SUC n then group_mul G (x j) k else x j) = P x)
     ==> measure_integral (pi_measure n m)
           (\x. P(\j. if j = SUC n
                      then group_mul G
                             (group_inv G
                               (ITLIST (group_mul G) (list_of_seq x (n + 1))
                                       (group_id G)))
                             (group_mul G (group_mul G k u) (group_inv G k))
                      else x j)) =
         measure_integral (pi_measure n m)
           (\x. P(\j. if j = SUC n
                      then group_mul G
                             (group_inv G
                               (ITLIST (group_mul G) (list_of_seq x (n + 1))
                                       (group_id G))) u
                      else x j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `m:A measure_space`; `n:num`; `k:A`;
    `\x. (P:(num->A)->complex)
         (\j. if j = SUC n
              then group_mul G
                     (group_inv G
                       (ITLIST (group_mul G) (list_of_seq x (n + 1))
                               (group_id G)))
                     (group_mul G (group_mul G k u) (group_inv G k))
              else x j)`] PI_MEASURE_INTEGRAL_LMUL_FIRST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:B measure_space) (f:B->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  REWRITE_TAC[PI_MEASURE_CARRIER] THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. i <= n ==> (x:num->A) i IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:num->A) IN cartesian_product (0..n) (\j. group_carrier G)` THEN
    SIMP_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = ITLIST (group_mul G) (list_of_seq (x:num->A) (n + 1))
               (group_id (G:A group))` THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ITLIST (group_mul G)
      (list_of_seq (\j. if j = 0 then group_mul G k ((x:num->A) j) else x j)
                   (n + 1)) (group_id G) = group_mul G k (a:A)`
  SUBST1_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[GSYM ADD1] THEN
    MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = \j. if j = SUC n then group_mul G (group_inv G a) (u:A)
            else (x:num->A) j` THEN
  SUBGOAL_THEN
   `(y:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    MP_TAC(ISPECL [`group_carrier (G:A group)`; `n:num`; `x:num->A`;
                   `group_mul G (group_inv G a) (u:A)`] LST_SNOC_IN) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  ABBREV_TAC
   `y1 = \j. if j = SUC n then group_mul G ((y:num->A) j) (group_inv G k)
             else y j` THEN
  SUBGOAL_THEN
   `(y1:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)` THEN
    EXPAND_TAC "y1" THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG;
                LE_0] THEN
    STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; LE_REFL] THEN
    ASM_SMT_TAC[LE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `(P:(num->A)->complex) y1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `(P:(num->A)->complex)
      (\j. if j = 0 then group_mul G k ((y1:num->A) j) else y1 j)` THEN
    CONJ_TAC THENL [AP_TERM_TAC; ASM_SIMP_TAC[]] THEN
    MAP_EVERY EXPAND_TAC ["y1"; "y"] THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j = SUC n` THEN
    ASM_REWRITE_TAC[NOT_SUC] THEN
    MAP_EVERY UNDISCH_TAC
     [`(a:A) IN group_carrier G`; `(k:A) IN group_carrier G`;
      `(u:A) IN group_carrier G`] THEN
    REPEAT DISCH_TAC THEN GROUP_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `y1:num->A` o check (fun th ->
      can (find_term (fun t -> t = `SUC n`)) (concl th) &&
      is_forall(concl th) && not(is_imp(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    EXPAND_TAC "y1" THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:num->A) (SUC n) IN group_carrier G` MP_TAC THENL
     [UNDISCH_TAC
       `(y:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)`
      THEN SIMP_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0;
                    LE_REFL];
      ALL_TAC] THEN
    UNDISCH_TAC `(k:A) IN group_carrier G` THEN
    SPEC_TAC(`(y:num->A) (SUC n)`,`b:A`) THEN GEN_TAC THEN
    REPEAT DISCH_TAC THEN GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The fibre integral is the density of the image of P dx under the product  *)
(* map (x 0,..,x (n+1)) |-> x 0 * .. * x (n+1): integrals against functions  *)
(* of the product.                                                           *)
(* ------------------------------------------------------------------------- *)

let PI_MEASURE_SNOC_PRODUCT = prove
 (`!(G:A group) n (x:num->A) (c:A).
     x IN cartesian_product (0..n) (\j. group_carrier G) /\
     c IN group_carrier G
     ==> ITLIST (group_mul G)
           (list_of_seq (\j. if j = SUC n then c else x j) (SUC n + 1))
           (group_id G) =
         group_mul G
           (ITLIST (group_mul G) (list_of_seq x (n + 1)) (group_id G)) c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i <= n ==> (x:num->A) i IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:num->A) IN cartesian_product (0..n) (\j. group_carrier G)` THEN
    SIMP_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD1] THEN
  MP_TAC(ISPECL
   [`G:A group`; `\j. if j = SUC n then (c:A) else (x:num->A) j`; `SUC n`]
   GROUP_PRODUCT_LIST_OF_SEQ_SUC) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC LIST_OF_SEQ_EQ_ON THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let PI_MEASURE_PRODUCT_INTEGRAL_FIBRE = prove
 (`!(G:A group) top (m:A measure_space) n (P:(num->A)->complex) sp psi.
     haar_measure G top m /\ second_countable top /\
     continuous_map (product_topology (0..SUC n) (\j. top),euclidean) P /\
     compact_in (product_topology (0..SUC n) (\j. top)) sp /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
          ~(x IN sp) ==> P x = Cx(&0)) /\
     continuous_map (top,euclidean) psi
     ==> measure_integral (pi_measure (SUC n) m)
           (\t. psi(ITLIST (group_mul G) (list_of_seq t (SUC n + 1))
                           (group_id G)) * P t) =
         measure_integral m
           (\u. psi u *
                measure_integral (pi_measure n m)
                  (\x. P(\j. if j = SUC n
                             then group_mul G
                                    (group_inv G
                                      (ITLIST (group_mul G)
                                         (list_of_seq x (n + 1))
                                         (group_id G))) u
                             else x j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\ left_invariant_measure G m /\
    measure_carrier m = group_carrier G /\ topspace top = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group;
             radon_measure];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = \t. (psi:A->complex)
            (ITLIST (group_mul G) (list_of_seq t (SUC n + 1)) (group_id G)) *
            (P:(num->A)->complex) t` THEN
  SUBGOAL_THEN
   `haar_measure (product_group (0..SUC n) (\j:num. (G:A group)))
      (product_topology (0..SUC n) (\j:num. top)) (pi_measure (SUC n) m) /\
    haar_measure (product_group (0..n) (\j:num. (G:A group)))
      (product_topology (0..n) (\j:num. top)) (pi_measure n m) /\
    second_countable (product_topology (0..n) (\j:num. (top:A topology)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SPM_PI_MEASURE_HAAR] THEN
    MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (product_topology (0..SUC n) (\j:num. top),top)
      (\t:num->A. ITLIST (group_mul G) (list_of_seq t (SUC n + 1))
                         (group_id G))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SPM_ITLIST_GROUP_MUL_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; GROUP_ID] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC n`; `j:num`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (pi_measure (SUC n) m) (f:(num->A)->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`product_group (0..SUC n) (\j:num. (G:A group))`;
      `product_topology (0..SUC n) (\j:num. (top:A topology))`;
      `sp:(num->A)->bool`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "f" THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  (* (a) the snoc form of the pi measure *)
  MP_TAC(ISPECL
   [`\p:(num->A)#A. \j:num. if j = SUC n then SND p else FST p j`;
    `cartesian_product (0..SUC n)
       (\j:num. measure_carrier (m:A measure_space))`;
    `prod_measure (pi_measure n m) (m:A measure_space)`;
    `f:(num->A)->complex`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
  REWRITE_TAC[GSYM(CONJUNCT2 pi_measure)] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS;
                PI_MEASURE_CARRIER] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LST_SNOC_IN];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
  (* (b) Fubini *)
  MP_TAC(ISPECL
   [`pi_measure n (m:A measure_space)`; `m:A measure_space`;
    `(f:(num->A)->complex) o
     (\p:(num->A)#A. \j:num. if j = SUC n then SND p else FST p j)`]
   PROD_FUBINI_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[o_THM] THEN
  (* (c) the inner substitution *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral (pi_measure n m)
     (\x:num->A. measure_integral m
        (\u. (psi:A->complex) u *
             (P:(num->A)->complex)
               (\j. if j = SUC n
                    then group_mul G
                           (group_inv G
                             (ITLIST (group_mul G) (list_of_seq x (n + 1))
                                     (group_id G))) u
                    else x j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN X_GEN_TAC `x:num->A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    ABBREV_TAC
     `a = ITLIST (group_mul G) (list_of_seq (x:num->A) (n + 1))
                 (group_id (G:A group))` THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN
      MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
      UNDISCH_TAC
       `(x:num->A) IN cartesian_product (0..n) (\j. group_carrier G)` THEN
      SIMP_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:A group`; `m:A measure_space`; `group_inv G (a:A)`;
      `\c:A. (f:(num->A)->complex) (\j. if j = SUC n then c else x j)`]
     SPM_LINV_INTEGRAL) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `n:num`; `x:num->A`;
                   `group_mul G (group_inv G a) (u:A)`]
      PI_MEASURE_SNOC_PRODUCT) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  (* (d) Fubini for the fibre form *)
  MP_TAC(ISPECL
   [`product_group (0..n) (\j:num. (G:A group))`; `G:A group`;
    `product_topology (0..n) (\j:num. (top:A topology))`; `top:A topology`;
    `pi_measure n (m:A measure_space)`; `m:A measure_space`;
    `\z:(num->A)#A. (psi:A->complex) (SND z) *
        (P:(num->A)->complex)
          (\j. if j = SUC n
               then group_mul G
                      (group_inv G
                        (ITLIST (group_mul G) (list_of_seq (FST z) (n + 1))
                                (group_id G))) (SND z)
               else FST z j)`;
    `cartesian_product (0..n)
       (\j. IMAGE (\y:num->A. y j) (sp:(num->A)->bool))`;
    `IMAGE (\t:num->A. ITLIST (group_mul G) (list_of_seq t (SUC n + 1))
                              (group_id G)) sp`]
   HAAR_MEASURE_FUBINI_COMPACT_SUPPORT) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `top:A topology` THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_SND];
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `n:num`]
          LST_SNOC_CONT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`prod_topology (product_topology (0..n) (\j:num. top))
                         (top:A topology)`;
          `product_topology (0..SUC n) (\j:num. (top:A topology))`;
          `euclidean:complex topology`;
          `\z:(num->A)#A. \j. if j = SUC n
               then group_mul G
                      (group_inv G
                        (ITLIST (group_mul G) (list_of_seq (FST z) (n + 1))
                                (group_id G))) (SND z)
               else FST z j`;
          `P:(num->A)->complex`] CONTINUOUS_MAP_COMPOSE) THEN
        ASM_REWRITE_TAC[o_DEF]];
      MP_TAC(ISPECL
       [`\j:num. (top:A topology)`; `n:num`; `sp:(num->A)->bool`]
       COMPACT_IN_PRODUCT_SUPPORT_BOX) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:num->A`; `u:A`] THEN
      REWRITE_TAC[PRODUCT_GROUP] THEN STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING `b = Cx(&0) ==> a * b = Cx(&0)`) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (fun t -> t = `sp:(num->A)->bool`)) (concl th) &&
        is_forall(concl th))) THEN
      ABBREV_TAC
       `a = ITLIST (group_mul G) (list_of_seq (x:num->A) (n + 1))
                   (group_id (G:A group))` THEN
      SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
       [EXPAND_TAC "a" THEN
        MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
        UNDISCH_TAC
         `(x:num->A) IN cartesian_product (0..n) (\j. group_carrier G)` THEN
        SIMP_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`group_carrier (G:A group)`; `n:num`; `x:num->A`;
                     `group_mul G (group_inv G a) (u:A)`] LST_SNOC_IN) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN STRIP_TAC THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\j:num. (top:A topology)`; `n:num`; `sp:(num->A)->bool`]
         COMPACT_IN_PRODUCT_SUPPORT_BOX) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC
         `\j. if j = SUC n then group_mul G (group_inv G a) (u:A)
              else (x:num->A) j` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC
         `\j. if j = SUC n then group_mul G (group_inv G a) (u:A)
              else (x:num->A) j` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `n:num`; `x:num->A`;
                       `group_mul G (group_inv G a) (u:A)`]
          PI_MEASURE_SNOC_PRODUCT) THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID]]];
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)));
                  GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))])] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

(* The density exists for every number of coordinates (for one coordinate    *)
(* it is the function itself), is continuous with compact support, and is    *)
(* invariant under conjugation by the elements of a set ks under which the   *)
(* function is left invariant in the first and right invariant in the last   *)
(* coordinate.                                                               *)

let PI_MEASURE_PRODUCT_INTEGRAL_DENSITY = prove
 (`!(G:A group) top (m:A measure_space) ks N (P:(num->A)->complex) sp.
     haar_measure G top m /\ second_countable top /\
     ks SUBSET group_carrier G /\
     continuous_map (product_topology (0..N) (\j. top),euclidean) P /\
     compact_in (product_topology (0..N) (\j. top)) sp /\
     (!x. x IN cartesian_product (0..N) (\j. group_carrier G) /\
          ~(x IN sp) ==> P x = Cx(&0)) /\
     (!k x. k IN ks /\ x IN cartesian_product (0..N) (\j. group_carrier G)
            ==> P(\j. if j = 0 then group_mul G k (x j) else x j) = P x /\
                P(\j. if j = N then group_mul G (x j) k else x j) = P x)
     ==> ?p c. continuous_map (top,euclidean) p /\
               compact_in top c /\
               (!u. u IN group_carrier G /\ ~(u IN c) ==> p u = Cx(&0)) /\
               (!k u. k IN ks /\ u IN group_carrier G
                      ==> p(group_mul G (group_mul G k u) (group_inv G k)) =
                          p u) /\
               (!psi. continuous_map (top,euclidean) psi
                      ==> measure_integral (pi_measure N m)
                            (\t. psi(ITLIST (group_mul G)
                                       (list_of_seq t (N + 1)) (group_id G)) *
                                 P t) =
                          measure_integral m (\u. psi u * p u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\ left_invariant_measure G m /\
    measure_carrier m = group_carrier G /\ topspace top = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group;
             radon_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k:A. k IN ks ==> k IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  DISJ_CASES_TAC(SPEC `N:num` num_CASES) THENL
   [(* one coordinate *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ABBREV_TAC `tup = \(u:A) (j:num). if j = 0 then u else ARB` THEN
    SUBGOAL_THEN
     `!u:A. u IN group_carrier G
            ==> (tup u:num->A) IN
                cartesian_product (0..0) (\j. group_carrier G)`
    ASSUME_TAC THENL
     [EXPAND_TAC "tup" THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG;
                  LE; LE_0] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (top,product_topology (0..0) (\j:num. top))
        (tup:A->num->A)`
    ASSUME_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  IN_NUMSEG; LE; LE_0] THEN
      EXPAND_TAC "tup" THEN
      REWRITE_TAC[IN_EXTENSIONAL; IN_NUMSEG; LE; LE_0] THEN
      SIMP_TAC[CONTINUOUS_MAP_ID; ETA_AX];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`\u:A. (P:(num->A)->complex) (tup u)`;
      `IMAGE (\y:num->A. y 0) sp`] THEN
    REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology (0..0) (\j:num. (top:A topology))` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `product_topology (0..0) (\j:num. (top:A topology))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..0`; `0`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[IN_NUMSEG; LE_REFL];
      X_GEN_TAC `u:A` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[CONTRAPOS_THM; IN_IMAGE] THEN DISCH_TAC THEN
      EXISTS_TAC `(tup:A->num->A) u` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "tup" THEN REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`k:A`; `u:A`] THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `(k:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`k:A`; `(tup:A->num->A) (group_mul G u (group_inv G k))`] o
        check (fun th -> can (find_term (fun t -> t = `ks:A->bool`)) (concl th)
                 && length(fst(strip_forall(concl th))) = 2)) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      MATCH_MP_TAC(MESON[]
       `x1 = y1 /\ x2 = y2
        ==> (R:(num->A)->complex) x1 = c /\ R x2 = c ==> R y1 = R y2`) THEN
      EXPAND_TAC "tup" THEN REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN
      X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      GROUP_TAC;
      X_GEN_TAC `psi:A->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[CONJUNCT1 pi_measure] THEN
      MP_TAC(ISPECL
       [`\a:A. \j:num. if j = 0 then a else ARB`;
        `cartesian_product (0..0)
           (\j:num. measure_carrier (m:A measure_space))`;
        `m:A measure_space`;
        `\t. (psi:A->complex)
               (ITLIST (group_mul G) (list_of_seq t (0 + 1)) (group_id G)) *
             (P:(num->A)->complex) t`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG;
                    LE; LE_0] THEN SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `!(m:B measure_space) (f:B->complex) f'.
          (!x. x IN measure_carrier m ==> f x = f' x)
          ==> measure_integral m f = measure_integral m f'`) THEN
      ASM_REWRITE_TAC[o_THM] THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(tup:A->num->A) u 0 = u` ASSUME_TAC THENL
       [EXPAND_TAC "tup" THEN REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ADD_CLAUSES; num_CONV `1`; list_of_seq; APPEND; ITLIST] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID]];
    ALL_TAC] THEN
  (* at least two coordinates *)
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`\u:A. measure_integral (pi_measure n m)
            (\x. (P:(num->A)->complex)
                 (\j. if j = SUC n
                      then group_mul G
                             (group_inv G
                               (ITLIST (group_mul G) (list_of_seq x (n + 1))
                                       (group_id G))) u
                      else x j))`;
    `IMAGE (\t:num->A. ITLIST (group_mul G) (list_of_seq t (n + 2))
                              (group_id G)) sp`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; `n:num`;
      `P:(num->A)->complex`; `sp:(num->A)->bool`] LST_FIBRE_CONT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SPM_ITLIST_GROUP_MUL_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; GROUP_ID] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC n`; `j:num`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    X_GEN_TAC `u:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC LST_FIBRE_SUPPORT THEN
    EXISTS_TAC `sp:(num->A)->bool` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`k:A`; `u:A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC PI_MEASURE_FIBRE_INTEGRAL_CONJUGATION THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `psi:A->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC PI_MEASURE_PRODUCT_INTEGRAL_FIBRE THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `sp:(num->A)->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A tactic for goals continuous_map (top1,top2) (\z. ..) built from         *)
(* projections of pairs, products in the complex numbers, the operations of  *)
(* a topological group (an assumption topological_group G top), maps with a  *)
(* continuity assumption, and the further lemmas given as the argument.      *)
(* ------------------------------------------------------------------------- *)

let LSKF_CONT_TAC (extra:thm list) : tactic =
  let compose_tac : tactic = fun (asl,w) ->
    let pr,lam = dest_comb w in
    let z,body = dest_abs lam in
    let h,arg = dest_comb body in
    if not(free_in z arg) || free_in z h then failwith "compose_tac" else
    let th = snd(find (fun (_,th) ->
               let c = concl th in
               is_comb c && aconv (rand c) h &&
               (try fst(dest_const(fst(strip_comb c))) = "continuous_map"
                with Failure _ -> false)) asl) in
    let t1 = fst(dest_pair(rand pr))
    and t2,t3 = dest_pair(rand(rator(concl th))) in
    let ith = ISPECL [t1; t2; t3; mk_abs(z,arg); h] CONTINUOUS_MAP_COMPOSE in
    let ith' = CONV_RULE(RAND_CONV(RAND_CONV
                 (REWR_CONV o_DEF THENC ABS_CONV(RAND_CONV BETA_CONV)))) ith in
    (MATCH_MP_TAC ith' THEN CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th]) (asl,w) in
  REPEAT(FIRST
   ([FIRST_ASSUM ACCEPT_TAC;
     MATCH_ACCEPT_TAC CONTINUOUS_MAP_ID;
     MATCH_ACCEPT_TAC(REWRITE_RULE[GSYM ETA_AX] CONTINUOUS_MAP_FST);
     MATCH_ACCEPT_TAC(REWRITE_RULE[GSYM ETA_AX] CONTINUOUS_MAP_SND);
     MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC;
     GEN_REWRITE_TAC I [CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC;
     GEN_REWRITE_TAC I [CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
     ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID; TOPSPACE_EUCLIDEAN;
                  IN_UNIV] THEN NO_TAC;
     MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC];
     MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC];
     CHANGED_TAC(REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND;
                             CONTINUOUS_MAP_ID])] @
    map (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC) extra @
    map (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) extra @
    [compose_tac]));;

(* Discharge the antecedent of an implication that has been pushed onto the  *)
(* goal by MP_TAC, with the tactic given, unless rewriting has already       *)
(* removed it.                                                               *)

let LSKF_ANTS_TAC (tac:tactic) : tactic =
  fun (asl,w) ->
    if is_imp w && is_imp(lhand w)
    then (ANTS_TAC THENL [tac; ALL_TAC]) (asl,w)
    else ALL_TAC (asl,w);;

(* Abbreviate a function given as `f = \x. body` and also assume the applied *)
(* form !x. body = f x, which ASM_REWRITE_TAC then uses to fold; and a       *)
(* discharge of an antecedent folded by the most recent such equation.       *)

let LSKF_ABBREV_FUN_TAC (tm:term) : tactic =
  let nm = fst(dest_var(lhs tm)) in
  ABBREV_TAC tm THEN
  FIRST_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    if is_abs l && is_var r && fst(dest_var r) = nm
    then let v = bndvar l in ASSUME_TAC(GEN v (BETA_RULE(AP_THM th v)))
    else failwith "LSKF_ABBREV_FUN_TAC");;

let LSKF_FOLD_DISCH_TAC : tactic =
  DISCH_THEN(fun th ->
    FIRST_ASSUM(fun fold ->
      if is_forall(concl fold) && is_eq(snd(dest_forall(concl fold)))
      then STRIP_ASSUME_TAC(REWRITE_RULE[fold] th)
      else failwith "LSKF_FOLD_DISCH_TAC"));;

(* ------------------------------------------------------------------------- *)
(* Integrals of products against functions of the product of the two         *)
(* variables, and their exchange when convolutions of invariant functions    *)
(* commute (the Gelfand property, as a hypothesis for functions of two       *)
(* variables).                                                               *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_INTEGRAL_PRODUCT_CONVOLUTION = prove
 (`!(G:A group) top (m:A measure_space) (q:A->complex) p psi cq cp.
     haar_measure G top m /\ second_countable top /\
     continuous_map (top,euclidean) q /\ continuous_map (top,euclidean) p /\
     continuous_map (top,euclidean) psi /\
     compact_in top cq /\ compact_in top cp /\
     (!x. x IN group_carrier G /\ ~(x IN cq) ==> q x = Cx(&0)) /\
     (!x. x IN group_carrier G /\ ~(x IN cp) ==> p x = Cx(&0))
     ==> measure_integral m
           (\b. measure_integral m
                  (\u. psi(group_mul G b u) * q b * p u)) =
         measure_integral m
           (\c. psi c *
                measure_integral m
                  (\b. q b * p(group_mul G (group_inv G b) c)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\ left_invariant_measure G m /\
    measure_carrier m = group_carrier G /\ topspace top = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group;
             radon_measure];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral m
     (\b:A. measure_integral m
        (\c. (psi:A->complex) c * q b *
             p(group_mul G (group_inv G b) c)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:A group`; `m:A measure_space`; `group_inv G (b:A)`;
      `\u:A. (psi:A->complex)(group_mul G b u) * q b * p u`]
     SPM_LINV_INTEGRAL) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `G:A group`; `top:A topology`; `top:A topology`;
    `m:A measure_space`; `m:A measure_space`;
    `\z:A#A. (psi:A->complex) (SND z) * q (FST z) *
             p(group_mul G (group_inv G (FST z)) (SND z))`;
    `cq:A->bool`; `group_setmul G (cq:A->bool) cp`]
   HAAR_MEASURE_FUBINI_COMPACT_SUPPORT) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPACT_IN_GROUP_SETMUL] THEN CONJ_TAC THENL
     [LSKF_CONT_TAC[];
      MAP_EVERY X_GEN_TAC [`b:A`; `c:A`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(b:A) IN cq` THENL
       [ALL_TAC; ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]] THEN
      MATCH_MP_TAC(COMPLEX_RING `d = Cx(&0) ==> a * b * d = Cx(&0)`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[IN_GROUP_SETMUL] THEN
      MAP_EVERY EXISTS_TAC
       [`b:A`; `group_mul G (group_inv G b) (c:A)`] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID]];
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)));
                  GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))])] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

let HAAR_MEASURE_INTEGRAL_PRODUCT_SWAP = prove
 (`!(G:A group) top (m:A measure_space) ks (q:A->complex) p psi cq cp.
     haar_measure G top m /\ second_countable top /\
     (!(ph:A->A->complex) x.
         (!k a b. k IN ks /\ a IN group_carrier G /\ b IN group_carrier G
                  ==> ph (group_mul G (group_mul G k a) (group_inv G k)) b =
                      ph a b /\
                      ph a (group_mul G (group_mul G k b) (group_inv G k)) =
                      ph a b) /\
         x IN group_carrier G
         ==> measure_integral m
               (\y. ph y (group_mul G (group_inv G y) x)) =
             measure_integral m
               (\y. ph (group_mul G (group_inv G y) x) y)) /\
     continuous_map (top,euclidean) q /\ continuous_map (top,euclidean) p /\
     continuous_map (top,euclidean) psi /\
     compact_in top cq /\ compact_in top cp /\
     (!x. x IN group_carrier G /\ ~(x IN cq) ==> q x = Cx(&0)) /\
     (!x. x IN group_carrier G /\ ~(x IN cp) ==> p x = Cx(&0)) /\
     (!k u. k IN ks /\ u IN group_carrier G
            ==> q(group_mul G (group_mul G k u) (group_inv G k)) = q u) /\
     (!k u. k IN ks /\ u IN group_carrier G
            ==> p(group_mul G (group_mul G k u) (group_inv G k)) = p u)
     ==> measure_integral m
           (\b. measure_integral m
                  (\u. psi(group_mul G b u) * q b * p u)) =
         measure_integral m
           (\b. measure_integral m
                  (\u. psi(group_mul G u b) * q b * p u))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\ left_invariant_measure G m /\
    measure_carrier m = group_carrier G /\ topspace top = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group;
             radon_measure];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `q:A->complex`;
    `p:A->complex`; `psi:A->complex`; `cq:A->bool`; `cp:A->bool`]
   HAAR_MEASURE_INTEGRAL_PRODUCT_CONVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral m
     (\b:A. measure_integral m
        (\u. (psi:A->complex)(group_mul G b u) * p b * q u))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; `p:A->complex`;
      `q:A->complex`; `psi:A->complex`; `cp:A->bool`; `cq:A->bool`]
     HAAR_MEASURE_INTEGRAL_PRODUCT_CONVOLUTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`\(a:A) (b:A). (q:A->complex) a * p b`; `c:A`] o
      check (fun th -> is_forall(concl th) &&
                       type_of(fst(dest_forall(concl th))) =
                       `:A->A->complex`)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `G:A group`; `top:A topology`; `top:A topology`;
    `m:A measure_space`; `m:A measure_space`;
    `\z:A#A. (psi:A->complex)(group_mul G (FST z) (SND z)) * p (FST z) *
             q (SND z)`;
    `cp:A->bool`; `cq:A->bool`]
   HAAR_MEASURE_FUBINI_COMPACT_SUPPORT) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [LSKF_CONT_TAC[];
      MAP_EVERY X_GEN_TAC [`b:A`; `c:A`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(b:A) IN cp` THENL
       [ALL_TAC; ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]] THEN
      MATCH_MP_TAC(COMPLEX_RING `d = Cx(&0) ==> a * b * d = Cx(&0)`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)));
                  GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))])] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The cons map of tuples is continuous; a compact set of tuples lies over a *)
(* compact set of first coordinates and a compact box of the others.         *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_TUPLE_CONS = prove
 (`!(top:A topology) n.
     continuous_map
       (prod_topology top (product_topology (0..n) (\j. top)),
        product_topology (0..SUC n) (\j. top))
       (\z j. if j = 0 then FST z else SND z (j - 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_PROD_TOPOLOGY;
                FORALL_PAIR_THM; IN_CROSS; TOPSPACE_PRODUCT_TOPOLOGY;
                cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG;
                LE_0] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
     [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z:A#(num->A). SND z (k - 1)) = (\x:num->A. x (k - 1)) o SND`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology (0..n) (\j:num. (top:A topology))` THEN
    REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
    MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..n`; `k - 1`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC]);;

let CONTINUOUS_MAP_TUPLE_CONS_TAIL = prove
 (`!(top:A topology) n a.
     a IN topspace top
     ==> continuous_map
           (product_topology (0..n) (\j. top),
            product_topology (0..SUC n) (\j. top))
           (\x j. if j = 0 then a else x (j - 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`product_topology (0..n) (\j:num. (top:A topology))`;
    `prod_topology (top:A topology) (product_topology (0..n) (\j:num. top))`;
    `product_topology (0..SUC n) (\j:num. (top:A topology))`;
    `\x:num->A. (a:A),x`;
    `\(z:A#(num->A)) (j:num). if j = 0 then FST z else SND z (j - 1)`]
   CONTINUOUS_MAP_COMPOSE) THEN
  REWRITE_TAC[CONTINUOUS_MAP_TUPLE_CONS; o_DEF; FST; SND] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_CONST;
                  CONTINUOUS_MAP_ID]);;

let CONTINUOUS_MAP_TUPLE_CONS_HEAD = prove
 (`!(top:A topology) n x.
     x IN topspace(product_topology (0..n) (\j. top))
     ==> continuous_map
           (top,product_topology (0..SUC n) (\j. top))
           (\a j. if j = 0 then a else x (j - 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`top:A topology`;
    `prod_topology (top:A topology) (product_topology (0..n) (\j:num. top))`;
    `product_topology (0..SUC n) (\j:num. (top:A topology))`;
    `\a:A. a,(x:num->A)`;
    `\(z:A#(num->A)) (j:num). if j = 0 then FST z else SND z (j - 1)`]
   CONTINUOUS_MAP_COMPOSE) THEN
  REWRITE_TAC[CONTINUOUS_MAP_TUPLE_CONS; o_DEF; FST; SND] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_CONST;
                  CONTINUOUS_MAP_ID]);;

let COMPACT_IN_PRODUCT_CONS_BOX = prove
 (`!(top:A topology) n sp.
     compact_in (product_topology (0..SUC n) (\j. top)) sp
     ==> compact_in top (IMAGE (\y. y 0) sp) /\
         compact_in (product_topology (0..n) (\j. top))
           (cartesian_product (0..n)
              (\j. IMAGE (\y:num->A. y (j + 1)) sp)) /\
         (!a x. x IN topspace(product_topology (0..n) (\j. top)) /\
                (\j. if j = 0 then a else x(j - 1)) IN sp
                ==> a IN IMAGE (\y. y 0) sp /\
                    x IN cartesian_product (0..n)
                           (\j. IMAGE (\y:num->A. y (j + 1)) sp))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i <= SUC n
        ==> compact_in top (IMAGE (\y:num->A. y i) sp)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC n`; `i:num`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LE_0] THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`a:A`; `x:num->A`] THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM;
                IN_NUMSEG; LE_0; IN_IMAGE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `\j. if j = 0 then (a:A) else x(j - 1)` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      EXISTS_TAC `\j. if j = 0 then (a:A) else x(j - 1)` THEN
      ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB]]]);;

(* ------------------------------------------------------------------------- *)
(* Functions psi(w(al x,be y)) * P(al x) * Q(be y) of two variables, for     *)
(* continuous P and Q that vanish off sp and sq: continuous, and zero off a  *)
(* box.                                                                      *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_PRODUCT_FORM_SUPPORT = prove
 (`!(topx:B topology) (topy:C topology) (toph:D topology) (top:A topology)
    al be (P:D->complex) Q psi w sp sq cx cy.
     continuous_map (topx,toph) al /\ continuous_map (topy,toph) be /\
     continuous_map (toph,euclidean) P /\
     continuous_map (toph,euclidean) Q /\
     continuous_map (prod_topology toph toph,top) w /\
     continuous_map (top,euclidean) psi /\
     (!t. t IN topspace toph /\ ~(t IN sp) ==> P t = Cx(&0)) /\
     (!t. t IN topspace toph /\ ~(t IN sq) ==> Q t = Cx(&0)) /\
     (!x. x IN topspace topx /\ al x IN sp ==> x IN cx) /\
     (!y. y IN topspace topy /\ be y IN sq ==> y IN cy)
     ==> continuous_map (prod_topology topx topy,euclidean)
           (\z. psi(w(al(FST z),be(SND z))) * P(al(FST z)) *
                Q(be(SND z))) /\
         (!x y. x IN topspace topx /\ y IN topspace topy /\
                ~(x IN cx /\ y IN cy)
                ==> psi(w(al x,be y)) * P(al x) * Q(be y) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [LSKF_CONT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN topspace topx ==> (al:B->D) x IN topspace toph) /\
    (!y:C. y IN topspace topy ==> (be:C->D) y IN topspace toph)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[continuous_map]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:C`] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(P:D->complex) ((al:B->D) x) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]);
    SUBGOAL_THEN `(Q:D->complex) ((be:C->D) y) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO])] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integrals over pairs of tuples of functions psi(w(t,s)) * P t * Q s:      *)
(* splitting off the first coordinates a of t and b of s, in the orders      *)
(* (a,b,t',s') and (a,s',b,t') of the iterated integrals.                    *)
(* ------------------------------------------------------------------------- *)

let PI_MEASURE_PRODUCT_FORM_CONS = prove
 (`!(G:A group) top (m:A measure_space) N (P:(num->A)->complex) Q psi w
    sp sq.
     haar_measure G top m /\ second_countable top /\
     continuous_map (product_topology (0..SUC N) (\j. top),euclidean) P /\
     continuous_map (product_topology (0..SUC N) (\j. top),euclidean) Q /\
     compact_in (product_topology (0..SUC N) (\j. top)) sp /\
     compact_in (product_topology (0..SUC N) (\j. top)) sq /\
     (!x. x IN cartesian_product (0..SUC N) (\j. group_carrier G) /\
          ~(x IN sp) ==> P x = Cx(&0)) /\
     (!x. x IN cartesian_product (0..SUC N) (\j. group_carrier G) /\
          ~(x IN sq) ==> Q x = Cx(&0)) /\
     continuous_map
       (prod_topology (product_topology (0..SUC N) (\j. top))
                      (product_topology (0..SUC N) (\j. top)),top) w /\
     continuous_map (top,euclidean) psi
     ==> measure_integral (pi_measure (SUC N) m)
           (\t. measure_integral (pi_measure (SUC N) m)
                  (\s. psi(w(t,s)) * P t * Q s)) =
         measure_integral m
          (\a. measure_integral m
            (\b. measure_integral (pi_measure N m)
              (\t. measure_integral (pi_measure N m)
                (\s. psi(w((\j. if j = 0 then a else t(j - 1)),
                           (\j. if j = 0 then b else s(j - 1)))) *
                     P(\j. if j = 0 then a else t(j - 1)) *
                     Q(\j. if j = 0 then b else s(j - 1)))))) /\
         measure_integral (pi_measure (SUC N) m)
           (\t. measure_integral (pi_measure (SUC N) m)
                  (\s. psi(w(t,s)) * P t * Q s)) =
         measure_integral m
          (\a. measure_integral (pi_measure N m)
            (\s. measure_integral m
              (\b. measure_integral (pi_measure N m)
                (\t. psi(w((\j. if j = 0 then a else t(j - 1)),
                           (\j. if j = 0 then b else s(j - 1)))) *
                     P(\j. if j = 0 then a else t(j - 1)) *
                     Q(\j. if j = 0 then b else s(j - 1))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\ left_invariant_measure G m /\
    measure_carrier m = group_carrier G /\ topspace top = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group;
             radon_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `sigma_finite_measure (m:A measure_space)` ASSUME_TAC THENL
   [ASM_SMT_TAC[HAAR_MEASURE_GROUP_MAPS_MEASURABLE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_measure (product_group (0..SUC N) (\j:num. (G:A group)))
      (product_topology (0..SUC N) (\j:num. top)) (pi_measure (SUC N) m) /\
    haar_measure (product_group (0..N) (\j:num. (G:A group)))
      (product_topology (0..N) (\j:num. top)) (pi_measure N m) /\
    second_countable
      (product_topology (0..SUC N) (\j:num. (top:A topology))) /\
    second_countable (product_topology (0..N) (\j:num. (top:A topology))) /\
    topspace (product_topology (0..SUC N) (\j:num. (top:A topology))) =
    cartesian_product (0..SUC N) (\j. group_carrier G) /\
    topspace (product_topology (0..N) (\j:num. (top:A topology))) =
    cartesian_product (0..N) (\j. group_carrier (G:A group))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SPM_PI_MEASURE_HAAR; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF] THEN
    CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a:A. a IN group_carrier G
           ==> continuous_map
                 (product_topology (0..N) (\j:num. top),
                  product_topology (0..SUC N) (\j:num. top))
                 (\x:num->A. \j. if j = 0 then a else x (j - 1))) /\
    continuous_map
      (prod_topology top (product_topology (0..N) (\j:num. top)),
       product_topology (0..SUC N) (\j:num. top))
      (\(z:A#(num->A)) (j:num). if j = 0 then FST z else SND z (j - 1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_TUPLE_CONS] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_TUPLE_CONS_TAIL];
    ALL_TAC] THEN
  ABBREV_TAC `toph = product_topology (0..SUC N) (\j:num. (top:A topology))`
  THEN
  ABBREV_TAC `topt = product_topology (0..N) (\j:num. (top:A topology))` THEN
  MP_TAC(ISPECL [`top:A topology`; `N:num`; `sp:(num->A)->bool`]
    COMPACT_IN_PRODUCT_CONS_BOX) THEN
  MP_TAC(ISPECL [`top:A topology`; `N:num`; `sq:(num->A)->bool`]
    COMPACT_IN_PRODUCT_CONS_BOX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `cq0 = IMAGE (\y:num->A. y 0) sq` THEN
  ABBREV_TAC
   `cqt = cartesian_product (0..N) (\j. IMAGE (\y:num->A. y (j + 1)) sq)` THEN
  ABBREV_TAC `cp0 = IMAGE (\y:num->A. y 0) sp` THEN
  ABBREV_TAC
   `cpt = cartesian_product (0..N) (\j. IMAGE (\y:num->A. y (j + 1)) sp)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "boxq"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "boxp"))) THEN
  (* the function on pairs of tuples *)
  MP_TAC(ISPECL
   [`toph:(num->A)topology`; `toph:(num->A)topology`;
    `toph:(num->A)topology`; `top:A topology`;
    `\t:num->A. t`; `\t:num->A. t`; `P:(num->A)->complex`;
    `Q:(num->A)->complex`; `psi:A->complex`; `w:(num->A)#(num->A)->A`;
    `sp:(num->A)->bool`; `sq:(num->A)->bool`; `sp:(num->A)->bool`;
    `sq:(num->A)->bool`] CONTINUOUS_MAP_PRODUCT_FORM_SUPPORT) THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
  LSKF_ANTS_TAC(ASM_SMT_TAC[]) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`product_group (0..SUC N) (\j:num. (G:A group))`;
    `product_group (0..SUC N) (\j:num. (G:A group))`;
    `toph:(num->A)topology`; `toph:(num->A)topology`;
    `pi_measure (SUC N) (m:A measure_space)`;
    `pi_measure (SUC N) (m:A measure_space)`;
    `\z:(num->A)#(num->A). (psi:A->complex)(w(FST z,SND z)) *
                           P(FST z) * Q(SND z)`;
    `sp:(num->A)->bool`; `sq:(num->A)->bool`]
   HAAR_MEASURE_FUBINI_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[FST; SND; PRODUCT_GROUP] THEN
  LSKF_ANTS_TAC(ASM_MESON_TAC[]) THEN STRIP_TAC THEN
  (* B1: the first coordinate of t *)
  MP_TAC(ISPECL
   [`m:A measure_space`; `N:num`;
    `\t:num->A. measure_integral (pi_measure (SUC N) m)
                  (\s:num->A. (psi:A->complex)(w(t,s)) * P t * Q s)`]
   PI_MEASURE_INTEGRAL_CONS_ITERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  (* the functions with the first coordinate a of t fixed *)
  SUBGOAL_THEN
   `!a:A. a IN group_carrier G
      ==> (!t:num->A. t IN cartesian_product (0..N) (\j. group_carrier G)
             ==> measure_integral (pi_measure (SUC N) m)
                   (\s. (psi:A->complex)
                          ((w:(num->A)#(num->A)->A)
                             ((\j. if j = 0 then a else t(j - 1)),s)) *
                        (P:(num->A)->complex)
                          (\j. if j = 0 then a else t(j - 1)) *
                        (Q:(num->A)->complex) s) =
                 measure_integral m
                  (\b. measure_integral (pi_measure N m)
                    (\s. psi(w((\j. if j = 0 then a else t(j - 1)),
                               (\j. if j = 0 then b else s(j - 1)))) *
                         P(\j. if j = 0 then a else t(j - 1)) *
                         Q(\j. if j = 0 then b else s(j - 1))))) /\
          measure_integrable
            (prod_measure (pi_measure N m) (prod_measure m (pi_measure N m)))
            (\z. psi(w((\j. if j = 0 then a else FST z (j - 1)),
                       (\j. if j = 0 then FST(SND z)
                            else SND(SND z) (j - 1)))) *
                 P(\j. if j = 0 then a else FST z (j - 1)) *
                 Q(\j. if j = 0 then FST(SND z) else SND(SND z) (j - 1))) /\
          measure_integral (pi_measure N m)
           (\t. measure_integral (pi_measure (SUC N) m)
                  (\s. psi(w((\j. if j = 0 then a else t(j - 1)),s)) *
                       P(\j. if j = 0 then a else t(j - 1)) * Q s)) =
          measure_integral (pi_measure (SUC N) m)
           (\s. measure_integral (pi_measure N m)
                  (\t. psi(w((\j. if j = 0 then a else t(j - 1)),s)) *
                       P(\j. if j = 0 then a else t(j - 1)) * Q s)) /\
          measure_integrable (pi_measure (SUC N) m)
           (\s. measure_integral (pi_measure N m)
                  (\t. psi(w((\j. if j = 0 then a else t(j - 1)),s)) *
                       P(\j. if j = 0 then a else t(j - 1)) * Q s))`
  (LABEL_TAC "fixa") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x:num->A. x IN topspace topt /\
                 (\j. if j = 0 then (a:A) else x (j - 1)) IN sp
                 ==> x IN cpt`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "boxp" (MP_TAC o SPECL [`a:A`; `x:num->A`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [(* B2 *)
      X_GEN_TAC `t:num->A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`m:A measure_space`; `N:num`;
        `\s:num->A. (psi:A->complex)
                      (w((\j. if j = 0 then a else t(j - 1)),s)) *
                    P(\j. if j = 0 then (a:A) else t(j - 1)) * Q s`]
       PI_MEASURE_INTEGRAL_CONS_ITERATED) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ALL_TAC; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN REFL_TAC] THEN
      MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
      MAP_EVERY EXISTS_TAC
       [`product_group (0..SUC N) (\j:num. (G:A group))`;
        `toph:(num->A)topology`; `sq:(num->A)->bool`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`toph:(num->A)topology`;
          `prod_topology (toph:(num->A)topology) toph`;
          `euclidean:complex topology`;
          `\s:num->A. (\j. if j = 0 then (a:A) else (t:num->A)(j - 1)),s`;
          `\z:(num->A)#(num->A). (psi:A->complex)(w z) *
                                 P(FST z) * Q(SND z)`]
         CONTINUOUS_MAP_COMPOSE) THEN
        ASM_REWRITE_TAC[o_DEF; FST; SND; CONTINUOUS_MAP_PAIRED;
                        CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
        DISCH_THEN MATCH_MP_TAC THEN DISJ2_TAC THEN
        MATCH_MP_TAC CARTESIAN_PRODUCT_CONS THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC(COMPLEX_RING `d = Cx(&0) ==> a * b * d = Cx(&0)`) THEN
        ASM_SMT_TAC[]];
      (* integrability on the triple product *)
      MP_TAC(ISPECL
       [`topt:(num->A)topology`;
        `prod_topology (top:A topology) (topt:(num->A)topology)`;
        `toph:(num->A)topology`; `top:A topology`;
        `\x:num->A. \j. if j = 0 then (a:A) else x (j - 1)`;
        `\(z:A#(num->A)) (j:num). if j = 0 then FST z else SND z (j - 1)`;
        `P:(num->A)->complex`; `Q:(num->A)->complex`; `psi:A->complex`;
        `w:(num->A)#(num->A)->A`; `sp:(num->A)->bool`; `sq:(num->A)->bool`;
        `cpt:(num->A)->bool`; `(cq0:A->bool) CROSS (cqt:(num->A)->bool)`]
       CONTINUOUS_MAP_PRODUCT_FORM_SUPPORT) THEN
      ASM_SIMP_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[FORALL_PAIR_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS;
                        FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`b:A`; `y:num->A`] THEN STRIP_TAC THEN
        USE_THEN "boxq" (MP_TAC o SPECL [`b:A`; `y:num->A`]) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[FORALL_PAIR_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_TRIPLE_COMPACT_SUPPORT THEN
      MAP_EVERY EXISTS_TAC
       [`product_group (0..N) (\j:num. (G:A group))`; `G:A group`;
        `product_group (0..N) (\j:num. (G:A group))`;
        `topt:(num->A)topology`; `top:A topology`; `topt:(num->A)topology`;
        `cpt:(num->A)->bool`; `cq0:A->bool`; `cqt:(num->A)->bool`] THEN
      ASM_REWRITE_TAC[PRODUCT_GROUP] THEN
      REWRITE_TAC[FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`x:num->A`; `b:A`; `y:num->A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:num->A`; `b:A`; `y:num->A`]) THEN
      ASM_REWRITE_TAC[FST; SND];
      ALL_TAC; ALL_TAC] THEN
    (* A2 and the integrability for A3: Fubini on (t',s) *)
    MP_TAC(ISPECL
     [`topt:(num->A)topology`; `toph:(num->A)topology`;
      `toph:(num->A)topology`; `top:A topology`;
      `\x:num->A. \j. if j = 0 then (a:A) else x (j - 1)`;
      `\t:num->A. t`;
      `P:(num->A)->complex`; `Q:(num->A)->complex`; `psi:A->complex`;
      `w:(num->A)#(num->A)->A`; `sp:(num->A)->bool`; `sq:(num->A)->bool`;
      `cpt:(num->A)->bool`; `sq:(num->A)->bool`]
     CONTINUOUS_MAP_PRODUCT_FORM_SUPPORT) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_ID] THEN
    LSKF_ANTS_TAC(ASM_MESON_TAC[]) THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`product_group (0..N) (\j:num. (G:A group))`;
      `product_group (0..SUC N) (\j:num. (G:A group))`;
      `topt:(num->A)topology`; `toph:(num->A)topology`;
      `pi_measure N (m:A measure_space)`;
      `pi_measure (SUC N) (m:A measure_space)`;
      `\z:(num->A)#(num->A).
          (psi:A->complex)(w((\j. if j = 0 then a else FST z (j - 1)),SND z)) *
          P(\j. if j = 0 then (a:A) else FST z (j - 1)) * Q(SND z)`;
      `cpt:(num->A)->bool`; `sq:(num->A)->bool`]
     HAAR_MEASURE_FUBINI_COMPACT_SUPPORT) THEN
    ASM_REWRITE_TAC[FST; SND; PRODUCT_GROUP] THEN
    (LSKF_ANTS_TAC(ASM_MESON_TAC[]) THEN SIMP_TAC[]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* NF-A *)
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "fixa" (MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    MP_TAC(ISPECL
     [`m:A measure_space`; `N:num`;
      `\s:num->A. measure_integral (pi_measure N m)
         (\t. (psi:A->complex)(w((\j. if j = 0 then a else t(j - 1)),s)) *
              P(\j. if j = 0 then (a:A) else t(j - 1)) * Q s)`]
     PI_MEASURE_INTEGRAL_CONS_ITERATED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    (* A4: Fubini on (s',t') *)
    SUBGOAL_THEN
     `(!x:num->A. x IN topspace topt /\
                  (\j. if j = 0 then (a:A) else x (j - 1)) IN sp
                  ==> x IN cpt) /\
      (!x:num->A. x IN topspace topt /\
                  (\j. if j = 0 then (b:A) else x (j - 1)) IN sq
                  ==> x IN cqt)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [USE_THEN "boxp" (MP_TAC o SPECL [`a:A`; `x:num->A`]);
        USE_THEN "boxq" (MP_TAC o SPECL [`b:A`; `x:num->A`])] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`topt:(num->A)topology`; `topt:(num->A)topology`;
      `toph:(num->A)topology`; `top:A topology`;
      `\x:num->A. \j. if j = 0 then (a:A) else x (j - 1)`;
      `\x:num->A. \j. if j = 0 then (b:A) else x (j - 1)`;
      `P:(num->A)->complex`; `Q:(num->A)->complex`; `psi:A->complex`;
      `w:(num->A)#(num->A)->A`; `sp:(num->A)->bool`; `sq:(num->A)->bool`;
      `cpt:(num->A)->bool`; `cqt:(num->A)->bool`]
     CONTINUOUS_MAP_PRODUCT_FORM_SUPPORT) THEN
    ASM_SIMP_TAC[] THEN
    LSKF_ANTS_TAC(ASM_MESON_TAC[]) THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`product_group (0..N) (\j:num. (G:A group))`;
      `product_group (0..N) (\j:num. (G:A group))`;
      `topt:(num->A)topology`; `topt:(num->A)topology`;
      `pi_measure N (m:A measure_space)`;
      `pi_measure N (m:A measure_space)`;
      `\z:(num->A)#(num->A).
          (psi:A->complex)(w((\j. if j = 0 then a else FST z (j - 1)),
                             (\j. if j = 0 then b else SND z (j - 1)))) *
          P(\j. if j = 0 then (a:A) else FST z (j - 1)) *
          Q(\j. if j = 0 then (b:A) else SND z (j - 1))`;
      `cpt:(num->A)->bool`; `cqt:(num->A)->bool`]
     HAAR_MEASURE_FUBINI_COMPACT_SUPPORT) THEN
    ASM_REWRITE_TAC[FST; SND; PRODUCT_GROUP] THEN
    (LSKF_ANTS_TAC(ASM_MESON_TAC[]) THEN SIMP_TAC[]);
    (* NF-B *)
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "fixa" (MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (K ALL_TAC))) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `measure_integral (pi_measure N m)
       (\t:num->A. measure_integral m
         (\b:A. measure_integral (pi_measure N m)
           (\s:num->A.
              (psi:A->complex)
                (w((\j. if j = 0 then a else t(j - 1)),
                   (\j. if j = 0 then b else s(j - 1)))) *
              P(\j. if j = 0 then a else t(j - 1)) *
              Q(\j. if j = 0 then b else s(j - 1)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `!(m:B measure_space) (f:B->complex) f'.
          (!x. x IN measure_carrier m ==> f x = f' x)
          ==> measure_integral m f = measure_integral m f'`) THEN
      ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_TRIPLE_COMM) THEN
      REWRITE_TAC[FST; SND]]]);;

(* ------------------------------------------------------------------------- *)
(* The riffle: for P and Q invariant in every coordinate under a set ks for  *)
(* which convolutions of invariant functions commute, the integral of        *)
(* psi(t 0 * s 0 * .. * t N * s N) * P t * Q s over pairs of tuples is that  *)
(* of psi((t 0 * .. * t N) * (s 0 * .. * s N)) * P t * Q s. Induction on N   *)
(* by the cons forms, the density of P with its first coordinate fixed, and  *)
(* HAAR_MEASURE_INTEGRAL_PRODUCT_SWAP.                                       *)
(* ------------------------------------------------------------------------- *)

let PI_MEASURE_RIFFLE_INTEGRAL = prove
 (`!(G:A group) top (m:A measure_space) ks.
     haar_measure G top m /\ second_countable top /\
     ks SUBSET group_carrier G /\
     (!(ph:A->A->complex) x.
         (!k a b. k IN ks /\ a IN group_carrier G /\ b IN group_carrier G
                  ==> ph (group_mul G (group_mul G k a) (group_inv G k)) b =
                      ph a b /\
                      ph a (group_mul G (group_mul G k b) (group_inv G k)) =
                      ph a b) /\
         x IN group_carrier G
         ==> measure_integral m
               (\y. ph y (group_mul G (group_inv G y) x)) =
             measure_integral m
               (\y. ph (group_mul G (group_inv G y) x) y))
     ==> !N (P:(num->A)->complex) Q psi sp sq.
           continuous_map (product_topology (0..N) (\j. top),euclidean) P /\
           continuous_map (product_topology (0..N) (\j. top),euclidean) Q /\
           compact_in (product_topology (0..N) (\j. top)) sp /\
           compact_in (product_topology (0..N) (\j. top)) sq /\
           (!x. x IN cartesian_product (0..N) (\j. group_carrier G) /\
                ~(x IN sp) ==> P x = Cx(&0)) /\
           (!x. x IN cartesian_product (0..N) (\j. group_carrier G) /\
                ~(x IN sq) ==> Q x = Cx(&0)) /\
           (!k i x. k IN ks /\ i <= N /\
                    x IN cartesian_product (0..N) (\j. group_carrier G)
                    ==> P(\j. if j = i then group_mul G k (x j) else x j) =
                        P x /\
                        P(\j. if j = i then group_mul G (x j) k else x j) =
                        P x) /\
           (!k i x. k IN ks /\ i <= N /\
                    x IN cartesian_product (0..N) (\j. group_carrier G)
                    ==> Q(\j. if j = i then group_mul G k (x j) else x j) =
                        Q x /\
                        Q(\j. if j = i then group_mul G (x j) k else x j) =
                        Q x) /\
           continuous_map (top,euclidean) psi
           ==> measure_integral (pi_measure N m)
                 (\t. measure_integral (pi_measure N m)
                    (\s. psi(ITLIST (group_mul G)
                               (list_of_seq (\j. group_mul G (t j) (s j))
                                            (N + 1)) (group_id G)) *
                         P t * Q s)) =
               measure_integral (pi_measure N m)
                 (\t. measure_integral (pi_measure N m)
                    (\s. psi(group_mul G
                              (ITLIST (group_mul G) (list_of_seq t (N + 1))
                                      (group_id G))
                              (ITLIST (group_mul G) (list_of_seq s (N + 1))
                                      (group_id G))) *
                         P t * Q s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\ left_invariant_measure G m /\
    measure_carrier m = group_carrier G /\ topspace top = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group;
             radon_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k:A. k IN ks ==> k IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [(* one coordinate: the two integrands agree *)
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN X_GEN_TAC `t:num->A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN X_GEN_TAC `s:num->A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(t:num->A) 0 IN group_carrier G /\
                  (s:num->A) 0 IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(t:num->A) IN cartesian_product (0..0) (\j. group_carrier G)`;
        `(s:num->A) IN cartesian_product (0..0) (\j. group_carrier G)`] THEN
      SIMP_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES; num_CONV `1`; list_of_seq; APPEND; ITLIST] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "ih") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topspace (product_topology (0..SUC N) (\j:num. (top:A topology))) =
    cartesian_product (0..SUC N) (\j. group_carrier G) /\
    topspace (product_topology (0..N) (\j:num. (top:A topology))) =
    cartesian_product (0..N) (\j. group_carrier (G:A group))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF]; ALL_TAC] THEN
  ABBREV_TAC `toph = product_topology (0..SUC N) (\j:num. (top:A topology))`
  THEN
  ABBREV_TAC `topt = product_topology (0..N) (\j:num. (top:A topology))` THEN
  (* continuity of the coordinates and of the three words *)
  SUBGOAL_THEN
   `!j. j <= SUC N
        ==> continuous_map (prod_topology toph toph,top)
              (\z:(num->A)#(num->A). FST z j) /\
            continuous_map (prod_topology toph toph,top)
              (\z:(num->A)#(num->A). SND z j)`
  (LABEL_TAC "coord") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\z:(num->A)#(num->A). FST z j) = (\x:num->A. x j) o FST /\
      (\z:(num->A)#(num->A). SND z j) = (\x:num->A. x j) o SND`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `toph:(num->A)topology` THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND] THEN
    EXPAND_TAC "toph" THEN
    MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC N`; `j:num`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `w0 = \z:(num->A)#(num->A).
           ITLIST (group_mul G)
             (list_of_seq (\j. group_mul G (FST z j) (SND z j)) (SUC N + 1))
             (group_id G)` THEN
  ABBREV_TAC
   `w1 = \z:(num->A)#(num->A).
           group_mul G
             (ITLIST (group_mul G) (list_of_seq (FST z) (SUC N + 1))
                     (group_id G))
             (ITLIST (group_mul G) (list_of_seq (SND z) (SUC N + 1))
                     (group_id G))` THEN
  ABBREV_TAC
   `w2 = \z:(num->A)#(num->A).
           group_mul G (group_mul G (FST z 0) (SND z 0))
             (group_mul G
               (ITLIST (group_mul G) (list_of_seq (\j. FST z (j + 1)) (N + 1))
                       (group_id G))
               (ITLIST (group_mul G) (list_of_seq (\j. SND z (j + 1)) (N + 1))
                       (group_id G)))` THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology toph toph,top)
      (w0:(num->A)#(num->A)->A) /\
    continuous_map (prod_topology toph toph,top)
      (w1:(num->A)#(num->A)->A) /\
    continuous_map (prod_topology toph toph,top)
      (w2:(num->A)#(num->A)->A)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w0"; "w1"; "w2"] THEN
    SUBGOAL_THEN
     `(!j. j < SUC N + 1
           ==> continuous_map (prod_topology toph toph,top)
                 (\z:(num->A)#(num->A). FST z j) /\
               continuous_map (prod_topology toph toph,top)
                 (\z:(num->A)#(num->A). SND z j)) /\
      (!j. j < N + 1
           ==> continuous_map (prod_topology toph toph,top)
                 (\z:(num->A)#(num->A). FST z (j + 1)) /\
               continuous_map (prod_topology toph toph,top)
                 (\z:(num->A)#(num->A). SND z (j + 1))) /\
      continuous_map (prod_topology toph toph,top)
        (\z:(num->A)#(num->A). FST z 0) /\
      continuous_map (prod_topology toph toph,top)
        (\z:(num->A)#(num->A). SND z 0)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(X_GEN_TAC `j:num` THEN DISCH_TAC) THENL
       [USE_THEN "coord" (MP_TAC o SPEC `j:num`);
        USE_THEN "coord" (MP_TAC o SPEC `j + 1`);
        USE_THEN "coord" (MP_TAC o SPEC `0`);
        USE_THEN "coord" (MP_TAC o SPEC `0`)] THEN
      (ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
           CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC]) THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC SPM_ITLIST_GROUP_MUL_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; GROUP_ID] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    TRY(MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the three cons forms *)
  MAP_EVERY (fun w ->
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; `N:num`;
      `P:(num->A)->complex`; `Q:(num->A)->complex`; `psi:A->complex`;
      w; `sp:(num->A)->bool`; `sq:(num->A)->bool`]
     PI_MEASURE_PRODUCT_FORM_CONS))
   [`w1:(num->A)#(num->A)->A`; `w2:(num->A)#(num->A)->A`;
    `w0:(num->A)#(num->A)->A`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a0") (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a2") (LABEL_TAC "b2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "b1")) THEN
  SUBGOAL_THEN
   `!t s:num->A.
      (w0:(num->A)#(num->A)->A)(t,s) =
      ITLIST (group_mul G)
        (list_of_seq (\j. group_mul G (t j) (s j)) (SUC N + 1))
        (group_id G) /\
      (w1:(num->A)#(num->A)->A)(t,s) =
      group_mul G
        (ITLIST (group_mul G) (list_of_seq t (SUC N + 1)) (group_id G))
        (ITLIST (group_mul G) (list_of_seq s (SUC N + 1)) (group_id G))`
   (fun th -> REWRITE_TAC[GSYM th]) THENL
   [MAP_EVERY EXPAND_TAC ["w0"; "w1"] THEN REWRITE_TAC[FST; SND; ETA_AX];
    ALL_TAC] THEN
  USE_THEN "a0" SUBST1_TAC THEN USE_THEN "b1" SUBST1_TAC THEN
  (* the tuples with a first coordinate in front *)
  MP_TAC(ISPECL [`top:A topology`; `N:num`; `sp:(num->A)->bool`]
    COMPACT_IN_PRODUCT_CONS_BOX) THEN
  MP_TAC(ISPECL [`top:A topology`; `N:num`; `sq:(num->A)->bool`]
    COMPACT_IN_PRODUCT_CONS_BOX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `cq0 = IMAGE (\y:num->A. y 0) sq` THEN
  ABBREV_TAC
   `cqt = cartesian_product (0..N) (\j. IMAGE (\y:num->A. y (j + 1)) sq)` THEN
  ABBREV_TAC `cp0 = IMAGE (\y:num->A. y 0) sp` THEN
  ABBREV_TAC
   `cpt = cartesian_product (0..N) (\j. IMAGE (\y:num->A. y (j + 1)) sp)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "boxq"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "boxp"))) THEN
  SUBGOAL_THEN
   `!(R:(num->A)->complex) sr (c0:A->bool) cr (a:A).
      continuous_map (toph,euclidean) R /\
      (!x. x IN cartesian_product (0..SUC N) (\j. group_carrier G) /\
           ~(x IN sr) ==> R x = Cx(&0)) /\
      (!k i x. k IN ks /\ i <= SUC N /\
               x IN cartesian_product (0..SUC N) (\j. group_carrier G)
               ==> R(\j. if j = i then group_mul G k (x j) else x j) = R x /\
                   R(\j. if j = i then group_mul G (x j) k else x j) = R x) /\
      (!a x. x IN cartesian_product (0..N) (\j. group_carrier G) /\
             (\j. if j = 0 then a else x(j - 1)) IN sr
             ==> a IN c0 /\ x IN cr) /\
      a IN group_carrier G
      ==> continuous_map (topt,euclidean)
            (\x. R(\j. if j = 0 then a else x(j - 1))) /\
          (!x. x IN cartesian_product (0..N) (\j. group_carrier G) /\
               ~(x IN cr) ==> R(\j. if j = 0 then a else x(j - 1)) = Cx(&0)) /\
          (!k i x. k IN ks /\ i <= N /\
                   x IN cartesian_product (0..N) (\j. group_carrier G)
                   ==> R(\j. if j = 0 then a
                             else (\j. if j = i then group_mul G k (x j)
                                       else x j) (j - 1)) =
                       R(\j. if j = 0 then a else x(j - 1)) /\
                       R(\j. if j = 0 then a
                             else (\j. if j = i then group_mul G (x j) k
                                       else x j) (j - 1)) =
                       R(\j. if j = 0 then a else x(j - 1)))`
  (LABEL_TAC "slice") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`topt:(num->A)topology`; `toph:(num->A)topology`;
        `euclidean:complex topology`;
        `\x:num->A. \j. if j = 0 then (a:A) else x (j - 1)`;
        `R:(num->A)->complex`] CONTINUOUS_MAP_COMPOSE) THEN
      ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXPAND_TAC ["toph"; "topt"] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_TUPLE_CONS_TAIL THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CARTESIAN_PRODUCT_CONS] THEN ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`k:A`; `i:num`; `x:num->A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`k:A`; `i + 1`; `\j. if j = 0 then (a:A) else x(j - 1)`] o
       check (fun th -> can (find_term (fun t -> t = `ks:A->bool`))
                            (concl th) &&
                        length(fst(strip_forall(concl th))) = 3)) THEN
      ASM_SIMP_TAC[CARTESIAN_PRODUCT_CONS; ARITH_RULE
       `i + 1 <= SUC N <=> i <= N`] THEN
      MATCH_MP_TAC(MESON[]
       `x1 = y1 /\ x2 = y2
        ==> (R:(num->A)->complex) x1 = c /\ R x2 = c
            ==> R y1 = c /\ R y2 = c`) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN
      ASM_CASES_TAC `j = 0` THEN
      ASM_REWRITE_TAC[ARITH_RULE `~(0 = i + 1)`] THEN
      ASM_SIMP_TAC[ADD_SUB;
                   ARITH_RULE `~(j = 0) ==> (j = i + 1 <=> j - 1 = i)`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:A) (t:num->A).
       a IN group_carrier G /\
       t IN cartesian_product (0..N) (\j. group_carrier G)
       ==> (\j. if j = 0 then a else t(j - 1)) IN
           cartesian_product (0..SUC N) (\j. group_carrier G) /\
           ITLIST (group_mul G)
            (list_of_seq (\j. if j = 0 then a else t(j - 1)) (SUC N + 1))
            (group_id G) =
           group_mul G a
            (ITLIST (group_mul G) (list_of_seq t (N + 1)) (group_id G)) /\
           ITLIST (group_mul G) (list_of_seq t (N + 1)) (group_id G) IN
           group_carrier G /\
           (!i. i <= N ==> t i IN group_carrier G)`
  (LABEL_TAC "cons") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CARTESIAN_PRODUCT_CONS] THEN
    SUBGOAL_THEN `!i. i <= N ==> (t:num->A) i IN group_carrier G`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(t:num->A) IN cartesian_product (0..N) (\j. group_carrier G)` THEN
      SIMP_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `SUC N + 1 = SUC(N + 1)`] THEN
      MP_TAC(ISPECL
       [`G:A group`; `\j. if j = 0 then (a:A) else t(j - 1)`; `N + 1`]
       GROUP_PRODUCT_LIST_OF_SEQ_CONS) THEN
      REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB; ETA_AX] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral m
     (\a:A. measure_integral m
       (\b:A. measure_integral (pi_measure N m)
         (\t:num->A. measure_integral (pi_measure N m)
           (\s:num->A.
              (psi:A->complex)
                ((w2:(num->A)#(num->A)->A)
                   ((\j. if j = 0 then a else t(j - 1)),
                    (\j. if j = 0 then b else s(j - 1)))) *
              P(\j. if j = 0 then a else t(j - 1)) *
              Q(\j. if j = 0 then b else s(j - 1))))))` THEN
  CONJ_TAC THENL
   [(* the induction hypothesis under the two outer integrals *)
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "ih" (MP_TAC o SPECL
     [`\x:num->A. (P:(num->A)->complex)(\j. if j = 0 then (a:A)
                                            else x(j - 1))`;
      `\x:num->A. (Q:(num->A)->complex)(\j. if j = 0 then (b:A)
                                            else x(j - 1))`;
      `\u:A. (psi:A->complex)(group_mul G (group_mul G a b) u)`;
      `cpt:(num->A)->bool`; `cqt:(num->A)->bool`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REMOVE_THEN "slice" (fun th ->
        MP_TAC(SPECL
         [`P:(num->A)->complex`; `sp:(num->A)->bool`; `cp0:A->bool`;
          `cpt:(num->A)->bool`; `a:A`] th) THEN
        MP_TAC(SPECL
         [`Q:(num->A)->complex`; `sq:(num->A)->bool`; `cq0:A->bool`;
          `cqt:(num->A)->bool`; `b:A`] th)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN LSKF_CONT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `x1 = y1 /\ x2 = y2 ==> y1 = y2 ==> x1:complex = x2`) THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN X_GEN_TAC `t:num->A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN X_GEN_TAC `s:num->A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "cons" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (CONJ
        (ASSUME `(a:A) IN group_carrier G`)
        (ASSUME `(t:num->A) IN
                 cartesian_product (0..N) (\j. group_carrier G)`))) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (CONJ
        (ASSUME `(b:A) IN group_carrier G`)
        (ASSUME `(s:num->A) IN
                 cartesian_product (0..N) (\j. group_carrier G)`)))) THENL
     [EXPAND_TAC "w0" THEN REWRITE_TAC[FST; SND] THEN
      REWRITE_TAC[ARITH_RULE `SUC N + 1 = SUC(N + 1)`] THEN
      MP_TAC(ISPECL
       [`G:A group`;
        `\j. group_mul G ((\j. if j = 0 then (a:A) else t(j - 1)) j)
                         ((\j. if j = 0 then (b:A) else s(j - 1)) j)`;
        `N + 1`] GROUP_PRODUCT_LIST_OF_SEQ_CONS) THEN
      REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      EXPAND_TAC "w2" THEN
      REWRITE_TAC[FST; SND; ADD_EQ_0; ARITH_EQ; ADD_SUB; ETA_AX]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral m
     (\a:A. measure_integral (pi_measure N m)
       (\s:num->A. measure_integral m
         (\b:A. measure_integral (pi_measure N m)
           (\t:num->A.
              (psi:A->complex)
                ((w2:(num->A)#(num->A)->A)
                   ((\j. if j = 0 then a else t(j - 1)),
                    (\j. if j = 0 then b else s(j - 1)))) *
              P(\j. if j = 0 then a else t(j - 1)) *
              Q(\j. if j = 0 then b else s(j - 1))))))` THEN
  CONJ_TAC THENL
   [USE_THEN "a2" (SUBST1_TAC o SYM) THEN USE_THEN "b2" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the exchange of b with the product of t under the outer integrals *)
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:B measure_space) (f:B->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:B measure_space) (f:B->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN X_GEN_TAC `s:num->A` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  REMOVE_THEN "slice" (MP_TAC o SPECL
   [`P:(num->A)->complex`; `sp:(num->A)->bool`; `cp0:A->bool`;
    `cpt:(num->A)->bool`; `a:A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `ks:A->bool`;
    `N:num`;
    `\x:num->A. (P:(num->A)->complex)(\j. if j = 0 then (a:A)
                                          else x(j - 1))`;
    `cpt:(num->A)->bool`] PI_MEASURE_PRODUCT_INTEGRAL_DENSITY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k:A`; `x:num->A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM((fun th ->
        MP_TAC(SPECL [`k:A`; `0`; `x:num->A`] th) THEN
        MP_TAC(SPECL [`k:A`; `N:num`; `x:num->A`] th)) o
      check (fun th -> length(fst(strip_forall(concl th))) = 3 &&
                       can (find_term (fun t -> t = `a:A`)) (concl th))) THEN
    ASM_REWRITE_TAC[LE_0; LE_REFL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->complex` (X_CHOOSE_THEN `cp:A->bool`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `c = ITLIST (group_mul G) (list_of_seq (s:num->A) (N + 1))
               (group_id (G:A group))` THEN
  ABBREV_TAC
   `q = \b:A. (Q:(num->A)->complex)(\j. if j = 0 then b else s(j - 1))` THEN
  SUBGOAL_THEN `(c:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(wd:(num->A)#(num->A)->A) (v:A->A->A).
       (!b t. b IN group_carrier G /\
              t IN cartesian_product (0..N) (\j. group_carrier G)
              ==> wd((\j. if j = 0 then a else t(j - 1)),
                     (\j. if j = 0 then b else s(j - 1))) =
                  v b (ITLIST (group_mul G) (list_of_seq t (N + 1))
                              (group_id G))) /\
       (!b. b IN group_carrier G
            ==> continuous_map (top,euclidean)
                  (\u. (psi:A->complex)(v b u) * q b))
       ==> measure_integral m
            (\b:A. measure_integral (pi_measure N m)
              (\t:num->A.
                 psi(wd((\j. if j = 0 then a else t(j - 1)),
                        (\j. if j = 0 then b else s(j - 1)))) *
                 P(\j. if j = 0 then a else t(j - 1)) *
                 Q(\j. if j = 0 then b else s(j - 1)))) =
           measure_integral m
            (\b. measure_integral m (\u. psi(v b u) * q b * p u))`
  (LABEL_TAC "dens") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\u:A. (psi:A->complex)(v (b:A) u) * q b` o
      check (fun th -> is_forall(concl th) &&
                       fst(dest_var(fst(dest_forall(concl th)))) = "psi"))
    THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN X_GEN_TAC `t:num->A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "q" THEN REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  USE_THEN "dens" (MP_TAC o SPECL
   [`w2:(num->A)#(num->A)->A`;
    `\(b:A) (u:A). group_mul G (group_mul G a b) (group_mul G u (c:A))`]) THEN
  USE_THEN "dens" (MP_TAC o SPECL
   [`w1:(num->A)#(num->A)->A`;
    `\(b:A) (u:A). group_mul G (group_mul G a u) (group_mul G b (c:A))`]) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `continuous_map (top,euclidean) (q:A->complex) /\
    (!x. x IN group_carrier G /\ ~(x IN cq0) ==> q x = Cx(&0)) /\
    (!k u. k IN ks /\ u IN group_carrier G
           ==> q(group_mul G (group_mul G k u) (group_inv G k)) = q u)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`top:A topology`; `toph:(num->A)topology`;
        `euclidean:complex topology`;
        `\b:A. \j. if j = 0 then b else (s:num->A) (j - 1)`;
        `Q:(num->A)->complex`] CONTINUOUS_MAP_COMPOSE) THEN
      ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXPAND_TAC ["toph"] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_TUPLE_CONS_HEAD THEN
      ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF];
      X_GEN_TAC `b:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CARTESIAN_PRODUCT_CONS] THEN DISCH_TAC THEN
      REMOVE_THEN "boxq" (MP_TAC o SPECL [`b:A`; `s:num->A`]) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`k:A`; `u:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(k:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`k:A`; `0`;
        `\j. if j = 0 then group_mul G u (group_inv G (k:A))
             else (s:num->A)(j - 1)`] o
       check (fun th -> length(fst(strip_forall(concl th))) = 3 &&
                        can (find_term (fun t -> t = `Q:(num->A)->complex`))
                            (concl th))) THEN
      ASM_SIMP_TAC[LE_0; CARTESIAN_PRODUCT_CONS; GROUP_MUL; GROUP_INV] THEN
      MATCH_MP_TAC(MESON[]
       `x1 = y1 /\ x2 = y2
        ==> (R:(num->A)->complex) x1 = c /\ R x2 = c ==> R y1 = R y2`) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(k:A) IN group_carrier G`; `(u:A) IN group_carrier G`] THEN
      REPEAT DISCH_TAC THEN GROUP_TAC];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`b:A`; `t:num->A`] THEN STRIP_TAC THEN
      EXPAND_TAC "w1" THEN REWRITE_TAC[FST; SND] THEN
      USE_THEN "cons" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (CONJ
          (ASSUME `(a:A) IN group_carrier G`)
          (ASSUME `(t:num->A) IN
                   cartesian_product (0..N) (\j. group_carrier G)`))) THEN
        STRIP_ASSUME_TAC(MATCH_MP th (CONJ
          (ASSUME `(b:A) IN group_carrier G`)
          (ASSUME `(s:num->A) IN
                   cartesian_product (0..N) (\j. group_carrier G)`)))) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `b:A` THEN DISCH_TAC THEN LSKF_CONT_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`b:A`; `t:num->A`] THEN STRIP_TAC THEN
      EXPAND_TAC "w2" THEN
      REWRITE_TAC[FST; SND; ADD_EQ_0; ARITH_EQ; ADD_SUB; ETA_AX] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `b:A` THEN DISCH_TAC THEN LSKF_CONT_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `ks:A->bool`;
    `q:A->complex`; `p:A->complex`;
    `\v:A. (psi:A->complex)(group_mul G a (group_mul G v c))`;
    `cq0:A->bool`; `cp:A->bool`] HAAR_MEASURE_INTEGRAL_PRODUCT_SWAP) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [LSKF_CONT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `x1 = y1 /\ x2 = y2 ==> y1 = y2 ==> x1:complex = x2`) THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:B measure_space) (f:B->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:B measure_space) (f:B->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(a:A) IN group_carrier G`; `(b:A) IN group_carrier G`;
    `(u:A) IN group_carrier G`; `(c:A) IN group_carrier G`] THEN
  REPEAT DISCH_TAC THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The convolution of two continuous functions with compact support on a     *)
(* group with a Haar measure is continuous with compact support; two         *)
(* continuous functions with compact support that have the same integrals    *)
(* against all continuous functions are equal.                               *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_CONVOLUTION_CONTINUOUS_COMPACT_SUPPORT = prove
 (`!(G:A group) top (m:A measure_space) (f1:A->complex) f2 c1 c2.
     haar_measure G top m /\
     continuous_map (top,euclidean) f1 /\
     continuous_map (top,euclidean) f2 /\
     compact_in top c1 /\ compact_in top c2 /\
     (!x. x IN group_carrier G /\ ~(x IN c1) ==> f1 x = Cx(&0)) /\
     (!x. x IN group_carrier G /\ ~(x IN c2) ==> f2 x = Cx(&0))
     ==> continuous_map (top,euclidean)
           (\x. measure_integral m
                  (\y. f1 y * f2(group_mul G (group_inv G y) x))) /\
         compact_in top (group_setmul G c1 c2) /\
         (!x. x IN group_carrier G /\ ~(x IN group_setmul G c1 c2)
              ==> measure_integral m
                    (\y. f1 y * f2(group_mul G (group_inv G y) x)) =
                  Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\ left_invariant_measure G m /\
    measure_carrier m = group_carrier G /\ topspace top = group_carrier G /\
    (!c. compact_in top c ==> c IN measure_finite m)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group;
             radon_measure];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`m:A measure_space`; `top:A topology`; `top:A topology`;
      `\z:A#A. (f1:A->complex) (FST z) *
               f2(group_mul G (group_inv G (FST z)) (SND z))`;
      `c1:A->bool`] MEASURE_INTEGRAL_CONTINUOUS_PARAMETER) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [LSKF_CONT_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
      MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`; `c1:A->bool`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [LSKF_CONT_TAC[];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO]]];
    ASM_SIMP_TAC[COMPACT_IN_GROUP_SETMUL];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\y:A. (f1:A->complex) y * f2(group_mul G (group_inv G y) x)`]
     MEASURE_INTEGRAL_ZERO_ON) THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(y:A) IN c1` THENL
     [ALL_TAC; ASM_SIMP_TAC[COMPLEX_MUL_LZERO]] THEN
    MATCH_MP_TAC(COMPLEX_RING `b = Cx(&0) ==> a * b = Cx(&0)`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~((x:A) IN group_setmul G c1 c2)` THEN
    REWRITE_TAC[IN_GROUP_SETMUL] THEN
    MAP_EVERY EXISTS_TAC [`y:A`; `group_mul G (group_inv G y) (x:A)`] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID]]);;

let HAAR_MEASURE_CONTINUOUS_EQ_OF_INTEGRALS = prove
 (`!(G:A group) top (m:A measure_space) (f1:A->complex) f2 c1 c2.
     haar_measure G top m /\
     continuous_map (top,euclidean) f1 /\
     continuous_map (top,euclidean) f2 /\
     compact_in top c1 /\ compact_in top c2 /\
     (!x. x IN group_carrier G /\ ~(x IN c1) ==> f1 x = Cx(&0)) /\
     (!x. x IN group_carrier G /\ ~(x IN c2) ==> f2 x = Cx(&0)) /\
     (!psi. continuous_map (top,euclidean) psi
            ==> measure_integral m (\x. psi x * f1 x) =
                measure_integral m (\x. psi x * f2 x))
     ==> !x. x IN group_carrier G ==> f1 x = f2 x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier m = group_carrier (G:A group) /\
    topspace top = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group;
             radon_measure];
    ALL_TAC] THEN
  ABBREV_TAC `d = \x:A. (f1:A->complex) x - f2 x` THEN
  SUBGOAL_THEN `continuous_map (top,euclidean) (d:A->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (top,euclidean) (\x:A. cnj((d:A->complex) x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->complex c.
       continuous_map (top,euclidean) f /\ compact_in top c /\
       (!x. x IN group_carrier G /\ ~(x IN c) ==> f x = Cx(&0))
       ==> measure_integrable m (\x. cnj((d:A->complex) x) * f x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`; `c:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`f1:A->complex`; `c1:A->bool`] th) THEN
    MP_TAC(SPECL [`f2:A->complex`; `c2:A->bool`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `\x:A. cnj((d:A->complex) x) * f1 x`;
    `\x:A. cnj((d:A->complex) x) * f2 x`] MEASURE_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. cnj((d:A->complex) x)` o
    check (fun th -> is_forall(concl th) &&
                     fst(dest_var(fst(dest_forall(concl th)))) = "psi")) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VECTOR_SUB_REFL; GSYM COMPLEX_SUB_LDISTRIB] THEN
  SUBGOAL_THEN
   `(\x:A. cnj((d:A->complex) x) * (f1 x - f2 x)) =
    (\x. Cx(norm(d x) pow 2))`
  SUBST1_TAC THENL
   [EXPAND_TAC "d" THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_CNJ; CX_POW];
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_CX; COMPLEX_VEC_0; CX_INJ] THEN
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
              GSYM IM_DEF; RE_CX; IM_CX] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm((d:A->complex) x) pow 2`]
    MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
  REWRITE_TAC[measure_ae; REAL_POW_EQ_0; COMPLEX_NORM_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `nl:A->bool` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `x0:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`;
    `{x:A | x IN topspace top /\
            (d:A->complex) x IN ((:complex) DELETE Cx(&0))}`]
   HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `group_carrier (G:A group) = topspace top` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:complex topology` THEN
    ASM_REWRITE_TAC[GSYM OPEN_IN] THEN
    SIMP_TAC[OPEN_DELETE; OPEN_UNIV];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM; IN_DELETE; IN_UNIV] THEN
    EXISTS_TAC `x0:A` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "d" THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_0];
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `nl:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DELETE; IN_UNIV] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fibre integral is multiplicative: the fibre integral of a convolution *)
(* of P and Q on the group of tuples is the convolution of the fibre         *)
(* integrals, for P and Q invariant in every coordinate under a set ks with  *)
(* the Gelfand property (PI_MEASURE_RIFFLE_INTEGRAL, the density, and the    *)
(* uniqueness lemma).                                                        *)
(* ------------------------------------------------------------------------- *)

let PI_MEASURE_FIBRE_INTEGRAL_CONVOLUTION = prove
 (`!(G:A group) top (m:A measure_space) ks n (P:(num->A)->complex) Q sp sq.
     haar_measure G top m /\ second_countable top /\
     ks SUBSET group_carrier G /\
     (!(ph:A->A->complex) x.
         (!k a b. k IN ks /\ a IN group_carrier G /\ b IN group_carrier G
                  ==> ph (group_mul G (group_mul G k a) (group_inv G k)) b =
                      ph a b /\
                      ph a (group_mul G (group_mul G k b) (group_inv G k)) =
                      ph a b) /\
         x IN group_carrier G
         ==> measure_integral m
               (\y. ph y (group_mul G (group_inv G y) x)) =
             measure_integral m
               (\y. ph (group_mul G (group_inv G y) x) y)) /\
     continuous_map (product_topology (0..SUC n) (\j. top),euclidean) P /\
     continuous_map (product_topology (0..SUC n) (\j. top),euclidean) Q /\
     compact_in (product_topology (0..SUC n) (\j. top)) sp /\
     compact_in (product_topology (0..SUC n) (\j. top)) sq /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
          ~(x IN sp) ==> P x = Cx(&0)) /\
     (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
          ~(x IN sq) ==> Q x = Cx(&0)) /\
     (!k i x. k IN ks /\ i <= SUC n /\
              x IN cartesian_product (0..SUC n) (\j. group_carrier G)
              ==> P(\j. if j = i then group_mul G k (x j) else x j) = P x /\
                  P(\j. if j = i then group_mul G (x j) k else x j) = P x) /\
     (!k i x. k IN ks /\ i <= SUC n /\
              x IN cartesian_product (0..SUC n) (\j. group_carrier G)
              ==> Q(\j. if j = i then group_mul G k (x j) else x j) = Q x /\
                  Q(\j. if j = i then group_mul G (x j) k else x j) = Q x)
     ==> !u0. u0 IN group_carrier G
              ==> measure_integral (pi_measure n m)
                   (\x. measure_integral (pi_measure (SUC n) m)
                     (\t. P t *
                          Q(group_mul (product_group (0..SUC n) (\j. G))
                             (group_inv (product_group (0..SUC n) (\j. G)) t)
                             (\j. if j = SUC n
                                  then group_mul G
                                        (group_inv G
                                          (ITLIST (group_mul G)
                                             (list_of_seq x (n + 1))
                                             (group_id G))) u0
                                  else x j)))) =
                  measure_integral m
                   (\u. measure_integral (pi_measure n m)
                         (\x. P(\j. if j = SUC n
                                    then group_mul G
                                          (group_inv G
                                            (ITLIST (group_mul G)
                                               (list_of_seq x (n + 1))
                                               (group_id G))) u
                                    else x j)) *
                        measure_integral (pi_measure n m)
                         (\x. Q(\j. if j = SUC n
                                    then group_mul G
                                          (group_inv G
                                            (ITLIST (group_mul G)
                                               (list_of_seq x (n + 1))
                                               (group_id G)))
                                          (group_mul G (group_inv G u) u0)
                                    else x j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\ left_invariant_measure G m /\
    measure_carrier m = group_carrier G /\ topspace top = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group;
             radon_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_measure (product_group (0..SUC n) (\j:num. (G:A group)))
      (product_topology (0..SUC n) (\j:num. top)) (pi_measure (SUC n) m) /\
    second_countable
      (product_topology (0..SUC n) (\j:num. (top:A topology))) /\
    group_carrier (product_group (0..SUC n) (\j:num. (G:A group))) =
    cartesian_product (0..SUC n) (\j. group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SPM_PI_MEASURE_HAAR; PRODUCT_GROUP; o_DEF] THEN
    MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_NUMSEG];
    ALL_TAC] THEN
  ABBREV_TAC `gh = product_group (0..SUC n) (\j:num. (G:A group))` THEN
  ABBREV_TAC `toph = product_topology (0..SUC n) (\j:num. (top:A topology))`
  THEN
  ABBREV_TAC `mh = pi_measure (SUC n) (m:A measure_space)` THEN
  SUBGOAL_THEN
   `topological_group (gh:(num->A)group) toph /\
    left_invariant_measure gh mh /\
    measure_carrier mh = group_carrier gh /\ topspace toph = group_carrier gh`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (gh:(num->A)group) toph mh` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group;
             radon_measure];
    ALL_TAC] THEN
  ABBREV_TAC
   `prd = \t:num->A. ITLIST (group_mul G) (list_of_seq t (SUC n + 1))
                            (group_id G)` THEN
  SUBGOAL_THEN `continuous_map (toph,top) (prd:(num->A)->A)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["prd"; "toph"] THEN
    MATCH_MP_TAC SPM_ITLIST_GROUP_MUL_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; GROUP_ID] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC n`; `j:num`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:num->A. t IN group_carrier gh ==> (prd t:A) IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "prd" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
    UNDISCH_TAC
     `(t:num->A) IN cartesian_product (0..SUC n) (\j. group_carrier G)` THEN
    SIMP_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the convolution R on the group of tuples *)
  LSKF_ABBREV_FUN_TAC
   `R = \x:num->A. measure_integral mh
          (\t. (P:(num->A)->complex) t *
               Q(group_mul gh (group_inv gh t) x))` THEN
  MP_TAC(ISPECL
   [`gh:(num->A)group`; `toph:(num->A)topology`; `mh:(num->A)measure_space`;
    `P:(num->A)->complex`; `Q:(num->A)->complex`; `sp:(num->A)->bool`;
    `sq:(num->A)->bool`]
   HAAR_MEASURE_CONVOLUTION_CONTINUOUS_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `sr = group_setmul gh (sp:(num->A)->bool) sq` THEN
  STRIP_TAC THEN
  (* the three fibre integrals *)
  SUBGOAL_THEN
   `!(ft:(num->A)->complex) st.
      continuous_map (toph,euclidean) ft /\ compact_in toph st /\
      (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
           ~(x IN st) ==> ft x = Cx(&0))
      ==> continuous_map (top,euclidean)
           (\u. measure_integral (pi_measure n m)
                 (\x. ft(\j. if j = SUC n
                            then group_mul G
                                  (group_inv G
                                    (ITLIST (group_mul G)
                                       (list_of_seq x (n + 1))
                                       (group_id G))) u
                            else x j))) /\
          compact_in top (IMAGE (prd:(num->A)->A) st) /\
          (!u. u IN group_carrier G /\ ~(u IN IMAGE prd st)
               ==> measure_integral (pi_measure n m)
                    (\x. ft(\j. if j = SUC n
                               then group_mul G
                                     (group_inv G
                                       (ITLIST (group_mul G)
                                          (list_of_seq x (n + 1))
                                          (group_id G))) u
                               else x j)) = Cx(&0)) /\
          (!psi. continuous_map (top,euclidean) psi
                 ==> measure_integral mh (\t. psi(prd t) * ft t) =
                     measure_integral m
                      (\u. psi u *
                           measure_integral (pi_measure n m)
                            (\x. ft(\j. if j = SUC n
                                       then group_mul G
                                             (group_inv G
                                               (ITLIST (group_mul G)
                                                  (list_of_seq x (n + 1))
                                                  (group_id G))) u
                                       else x j))))`
  (LABEL_TAC "fib") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`G:A group`; `top:A topology`; `m:A measure_space`; `n:num`;
        `ft:(num->A)->complex`; `st:(num->A)->bool`] LST_FIBRE_CONT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `toph:(num->A)topology` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `u:A` THEN STRIP_TAC THEN
      MATCH_MP_TAC LST_FIBRE_SUPPORT THEN
      EXISTS_TAC `st:(num->A)->bool` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      EXPAND_TAC "prd" THEN
      REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`];
      X_GEN_TAC `psi:A->complex` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["prd"; "mh"] THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC PI_MEASURE_PRODUCT_INTEGRAL_FIBRE THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `st:(num->A)->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "fib" (fun th ->
    MP_TAC(SPECL [`R:(num->A)->complex`; `sr:(num->A)->bool`] th) THEN
    MP_TAC(SPECL [`P:(num->A)->complex`; `sp:(num->A)->bool`] th) THEN
    MP_TAC(SPECL [`Q:(num->A)->complex`; `sq:(num->A)->bool`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  LSKF_ABBREV_FUN_TAC
   `q = \u:A. measure_integral (pi_measure n m)
        (\x. (Q:(num->A)->complex)
             (\j. if j = SUC n
                  then group_mul G
                        (group_inv G
                          (ITLIST (group_mul G) (list_of_seq x (n + 1))
                                  (group_id G))) u
                  else x j))` THEN
  LSKF_FOLD_DISCH_TAC THEN
  LSKF_ABBREV_FUN_TAC
   `p = \u:A. measure_integral (pi_measure n m)
        (\x. (P:(num->A)->complex)
             (\j. if j = SUC n
                  then group_mul G
                        (group_inv G
                          (ITLIST (group_mul G) (list_of_seq x (n + 1))
                                  (group_id G))) u
                  else x j))` THEN
  LSKF_FOLD_DISCH_TAC THEN
  LSKF_ABBREV_FUN_TAC
   `f1 = \u:A. measure_integral (pi_measure n m)
        (\x. (R:(num->A)->complex)
             (\j. if j = SUC n
                  then group_mul G
                        (group_inv G
                          (ITLIST (group_mul G) (list_of_seq x (n + 1))
                                  (group_id G))) u
                  else x j))` THEN
  LSKF_FOLD_DISCH_TAC THEN
  ABBREV_TAC `cp = IMAGE (prd:(num->A)->A) sp` THEN
  ABBREV_TAC `cq = IMAGE (prd:(num->A)->A) sq` THEN
  ABBREV_TAC `cr = IMAGE (prd:(num->A)->A) sr` THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`;
    `p:A->complex`; `q:A->complex`; `cp:A->bool`; `cq:A->bool`]
   HAAR_MEASURE_CONVOLUTION_CONTINUOUS_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  LSKF_ABBREV_FUN_TAC
   `f2 = \u0:A. measure_integral m
          (\u. (p:A->complex) u * q(group_mul G (group_inv G u) u0))` THEN
  LSKF_FOLD_DISCH_TAC THEN
  SUBGOAL_THEN `!u0:A. u0 IN group_carrier G ==> (f1:A->complex) u0 = f2 u0`
  MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HAAR_MEASURE_CONTINUOUS_EQ_OF_INTEGRALS THEN
  MAP_EVERY EXISTS_TAC
   [`top:A topology`; `m:A measure_space`; `cr:A->bool`;
    `group_setmul G (cp:A->bool) cq`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `psi:A->complex` THEN DISCH_TAC THEN
  (* the left side: to the riffle form *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral mh
     (\t:num->A. measure_integral mh
        (\s:num->A.
           (psi:A->complex)
             (ITLIST (group_mul G)
                (list_of_seq (\j. group_mul G (t j) (s j)) (SUC n + 1))
                (group_id G)) * P t * Q s))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `psi:A->complex` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "psi" &&
      can (find_term (fun t -> t = `R:(num->A)->complex`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "R" THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    MP_TAC(ISPECL
     [`gh:(num->A)group`; `gh:(num->A)group`; `toph:(num->A)topology`;
      `toph:(num->A)topology`; `mh:(num->A)measure_space`;
      `mh:(num->A)measure_space`;
      `\z:(num->A)#(num->A).
          (psi:A->complex)(prd(FST z)) *
          P(SND z) * Q(group_mul gh (group_inv gh (SND z)) (FST z))`;
      `sr:(num->A)->bool`; `sp:(num->A)->bool`]
     HAAR_MEASURE_FUBINI_COMPACT_SUPPORT) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [LSKF_CONT_TAC[];
        MAP_EVERY X_GEN_TAC [`x:num->A`; `t:num->A`] THEN STRIP_TAC THEN
        ASM_CASES_TAC `(t:num->A) IN sp` THENL
         [ALL_TAC;
          SUBGOAL_THEN `(P:(num->A)->complex) t = Cx(&0)`
           (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO])
          THEN ASM_SMT_TAC[]] THEN
        MATCH_MP_TAC(COMPLEX_RING `d = Cx(&0) ==> a * b * d = Cx(&0)`) THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term (fun t -> t = `sq:(num->A)->bool`)) (concl th) &&
          is_forall(concl th) && not(is_conj(concl th)))) THEN
        SUBGOAL_THEN
         `group_mul gh (group_inv gh t) (x:num->A) IN group_carrier gh`
        ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
        CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "sr" THEN
        REWRITE_TAC[IN_GROUP_SETMUL] THEN
        MAP_EVERY EXISTS_TAC
         [`t:num->A`; `group_mul gh (group_inv gh t) (x:num->A)`] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)));
                  GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))]) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num->A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`gh:(num->A)group`; `mh:(num->A)measure_space`; `t:num->A`;
      `\x:num->A. (psi:A->complex)(prd x) *
                  P (t:num->A) * Q(group_mul gh (group_inv gh t) x)`]
     SPM_LINV_INTEGRAL) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:num->A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul gh (group_inv gh t) (group_mul gh t (s:num->A)) = s`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MAP_EVERY EXPAND_TAC ["prd"; "gh"] THEN
    REWRITE_TAC[PRODUCT_GROUP] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC LIST_OF_SEQ_EQ_ON THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the riffle *)
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `ks:A->bool`]
   PI_MEASURE_RIFFLE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`SUC n`; `P:(num->A)->complex`; `Q:(num->A)->complex`;
    `psi:A->complex`; `sp:(num->A)->bool`; `sq:(num->A)->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  LSKF_ANTS_TAC(RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_MESON_TAC[]) THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!t:num->A. ITLIST (group_mul G) (list_of_seq t (SUC n + 1))
                      (group_id G) = prd t`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "prd" THEN REWRITE_TAC[]; ALL_TAC] THEN
  (* the right side *)
  CONV_TAC SYM_CONV THEN EXPAND_TAC "f2" THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `p:A->complex`;
    `q:A->complex`; `psi:A->complex`; `cp:A->bool`; `cq:A->bool`]
   HAAR_MEASURE_INTEGRAL_PRODUCT_CONVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral m
     (\b:A. measure_integral mh
        (\s:num->A. (psi:A->complex)(group_mul G b (prd s)) *
                    p b * Q s))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\v:A. (psi:A->complex)(group_mul G b v) * p b` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "psi" &&
      can (find_term (fun t -> t = `Q:(num->A)->complex`)) (concl th))) THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    LSKF_ANTS_TAC(LSKF_CONT_TAC[]) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `gh:(num->A)group`; `top:A topology`;
    `toph:(num->A)topology`; `m:A measure_space`;
    `mh:(num->A)measure_space`;
    `\z:A#(num->A). (psi:A->complex)(group_mul G (FST z) (prd(SND z))) *
                    p (FST z) * Q (SND z)`;
    `cp:A->bool`; `sq:(num->A)->bool`]
   HAAR_MEASURE_FUBINI_COMPACT_SUPPORT) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [LSKF_CONT_TAC[];
      MAP_EVERY X_GEN_TAC [`b:A`; `s:num->A`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(b:A) IN cp` THENL
       [MATCH_MP_TAC(COMPLEX_RING `d = Cx(&0) ==> a * b * d = Cx(&0)`) THEN
        ASM_SMT_TAC[];
        SUBGOAL_THEN `(p:A->complex) b = Cx(&0)`
         (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO])
        THEN ASM_SMT_TAC[]]];
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)));
                  GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))])] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral mh
     (\s:num->A. measure_integral mh
        (\t:num->A. (psi:A->complex)(group_mul G (prd t) (prd s)) *
                    P t * Q s))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:num->A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\v:A. (psi:A->complex)(group_mul G v (prd (s:num->A))) * Q s` o
     check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "psi" &&
      can (find_term (fun t -> t = `P:(num->A)->complex`)) (concl th))) THEN
    REWRITE_TAC[] THEN
    LSKF_ANTS_TAC(LSKF_CONT_TAC[]) THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    MATCH_MP_TAC(MESON[] `x1 = y1 /\ x2 = y2 ==> x1 = x2 ==> y1:complex = y2`)
    THEN CONJ_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  (* Fubini on pairs of tuples for the block form *)
  MP_TAC(ISPECL
   [`toph:(num->A)topology`; `toph:(num->A)topology`;
    `toph:(num->A)topology`; `top:A topology`;
    `\t:num->A. t`; `\t:num->A. t`; `P:(num->A)->complex`;
    `Q:(num->A)->complex`; `psi:A->complex`;
    `\z:(num->A)#(num->A). group_mul G ((prd:(num->A)->A)(FST z))
                                       (prd(SND z))`;
    `sp:(num->A)->bool`; `sq:(num->A)->bool`; `sp:(num->A)->bool`;
    `sq:(num->A)->bool`] CONTINUOUS_MAP_PRODUCT_FORM_SUPPORT) THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; FST; SND] THEN
  LSKF_ANTS_TAC(CONJ_TAC THENL [LSKF_CONT_TAC[]; SIMP_TAC[]]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`gh:(num->A)group`; `gh:(num->A)group`; `toph:(num->A)topology`;
    `toph:(num->A)topology`; `mh:(num->A)measure_space`;
    `mh:(num->A)measure_space`;
    `\z:(num->A)#(num->A).
        (psi:A->complex)(group_mul G (prd(FST z)) (prd(SND z))) *
        P(FST z) * Q(SND z)`;
    `sp:(num->A)->bool`; `sq:(num->A)->bool`]
   HAAR_MEASURE_FUBINI_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  (LSKF_ANTS_TAC(ASM_MESON_TAC[]) THEN SIMP_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The Gelfand trick for functions of two variables: the form                *)
(* ANTI_INVOLUTION_HAAR_CONV_KER_COMM of FLT/convantiinvol.ml with           *)
(* ph a b in the place of P a * Q b, for ph invariant under conjugation in   *)
(* each variable separately.                                                 *)
(* ------------------------------------------------------------------------- *)

let ANTI_INVOLUTION_HAAR_SWAP = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (theta:A->A)
    (sc:A->bool) (ph:A->A->complex) (x:A).
     haar_measure G top m /\ second_countable top /\
     right_invariant_measure G m /\ continuous_map (top,top) theta /\
     (!x. x IN group_carrier G ==> theta x IN group_carrier G) /\
     (!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> theta(group_mul G x y) = group_mul G (theta y) (theta x)) /\
     (!x. x IN group_carrier G ==> theta(theta x) = x) /\
     sc SUBSET group_carrier G /\
     (!x. x IN group_carrier G
          ==> ?k. k IN sc /\
                  theta x = group_mul G (group_mul G k x) (group_inv G k)) /\
     (!k a b. k IN sc /\ a IN group_carrier G /\ b IN group_carrier G
              ==> ph (group_mul G (group_mul G k a) (group_inv G k)) b =
                  ph a b /\
                  ph a (group_mul G (group_mul G k b) (group_inv G k)) =
                  ph a b) /\
     x IN group_carrier G
     ==> measure_integral m (\y. ph y (group_mul G (group_inv G y) x)) =
         measure_integral m (\y. ph (group_mul G (group_inv G y) x) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group) /\
                left_invariant_measure G m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure G top (m:A measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k:A. k IN sc ==> k IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `theta:A->A`] ANTI_INVOLUTION_GROUP_ID_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `theta:A->A`]
    HAAR_MEASURE_PUSHFORWARD_ANTI_INVOLUTION_EQ_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`]
    HAAR_MEASURE_PUSHFORWARD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a b:A. a IN group_carrier G /\ b IN group_carrier G
            ==> (ph:A->A->complex) (theta a) (theta b) = ph a b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `a:A` th) THEN MP_TAC(SPEC `b:A` th) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `kb:A` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `ka:A` STRIP_ASSUME_TAC) THEN
      ASSUME_TAC th) THEN
    FIRST_X_ASSUM((fun th ->
        MP_TAC(SPECL [`ka:A`; `a:A`;
                      `group_mul G (group_mul G kb b) (group_inv G kb):A`] th)
        THEN MP_TAC(SPECL [`kb:A`; `a:A`; `b:A`] th)) o
      check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  (* the right side at theta x *)
  SUBGOAL_THEN
   `!z:A. z IN group_carrier G
          ==> measure_integral m
                (\y. (ph:A->A->complex) y (group_mul G (group_inv G y) z)) =
              measure_integral m
                (\y. ph (group_mul G (group_inv G y) (theta z)) y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `measure_integral m
       (\y:A. (ph:A->A->complex) (theta y)
                (group_mul G (theta z) (group_inv G (theta y))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `!(m:B measure_space) (f:B->complex) f'.
          (!x. x IN measure_carrier m ==> f x = f' x)
          ==> measure_integral m f = measure_integral m f'`) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`y:A`; `group_mul G (group_inv G y) (z:A)`] o
        check (fun th -> is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 2 &&
          can (find_term (fun t -> t = `ph:A->A->complex`)) (concl th) &&
          not(can (find_term (fun t -> t = `sc:A->bool`)) (concl th)))) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REFL_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`theta:A->A`; `group_carrier (G:A group)`; `m:A measure_space`;
      `\y:A. (ph:A->A->complex) y
               (group_mul G (theta (z:A)) (group_inv G y))`]
     MEASURE_INTEGRAL_PUSHFORWARD_EQ_SELF) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`group_inv (G:A group)`; `group_carrier (G:A group)`;
      `m:A measure_space`;
      `\y:A. (ph:A->A->complex) y
               (group_mul G (theta (z:A)) (group_inv G y))`]
     MEASURE_INTEGRAL_PUSHFORWARD_EQ_SELF) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`G:A group`; `m:A measure_space`; `group_inv G ((theta:A->A) z)`;
      `\y:A. (ph:A->A->complex) (group_inv G y)
               (group_mul G (theta (z:A)) (group_inv G (group_inv G y)))`]
     GRP_LINV_INTEGRAL) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(theta:A->A) z IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    BINOP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(theta:A->A) z IN group_carrier G`; `(y:A) IN group_carrier G`] THEN
    SPEC_TAC(`(theta:A->A) z`,`tz:A`) THEN GEN_TAC THEN
    REPEAT DISCH_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP th
    (ASSUME `(x:A) IN group_carrier G`)]) THEN
  (* conjugation invariance of the right side *)
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `(k:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `hh = \y:A. (ph:A->A->complex)
           (group_mul G (group_inv G y)
              (group_mul G (group_mul G k x) (group_inv G k))) y` THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral m
     (\y:A. (hh:A->complex)
            (group_mul G (group_mul G k y) (group_inv G k)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\y:A. group_mul G y (group_inv G (k:A))`; `group_carrier (G:A group)`;
      `m:A measure_space`; `hh:A->complex`]
     MEASURE_INTEGRAL_PUSHFORWARD_EQ_SELF) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      UNDISCH_TAC `right_invariant_measure G (m:A measure_space)` THEN
      REWRITE_TAC[right_invariant_measure] THEN
      DISCH_THEN(MP_TAC o SPEC `group_inv G (k:A)` o CONJUNCT2) THEN
      ASM_SIMP_TAC[GROUP_INV];
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`G:A group`; `m:A measure_space`; `k:A`;
      `\y:A. (hh:A->complex) (group_mul G y (group_inv G k))`]
     GRP_LINV_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:B measure_space) (f:B->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  EXPAND_TAC "hh" THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_INV_CONJ_MUL_CONJ] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`k:A`; `group_mul G (group_inv G y) (x:A)`;
                  `group_mul G (group_mul G k y) (group_inv G k):A`] th) THEN
    MP_TAC(SPECL [`k:A`; `group_mul G (group_inv G y) (x:A)`; `y:A`] th)) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* ========================================================================= *)
(* PART II. The fibre integral at the split complex places.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the lemmas SPM_K3_.. from cbd_cyclic_extension, the     *)
(* point and the fibre integral of FLT/cbd_defs.ml in the form of            *)
(* FLT/archsplitk3.ml (degree n + 2: n + 1 variables, the last               *)
(* coordinate is SUC n).                                                     *)
(* ------------------------------------------------------------------------- *)

let LSKF_CYCLIC_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     cbd_cyclic_extension (k,l) h sg
     ==> ?n. number_field k /\ number_field l /\
             finite_extension (k,l) h /\ galois_extension (k,l) h /\
             extension_degree (k,l) h = n + 2 /\ prime(n + 2) /\
             ring_homomorphism (k,l) h /\
             sg IN group_carrier(galois_group (k,l) h) /\
             ~(sg = group_id(galois_group (k,l) h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(sg = group_id(galois_group (k:A ring,l:B ring) h))`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `finite_extension (k:A ring,l:B ring) h` ASSUME_TAC THENL
     [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `extension_degree (k:A ring,l:B ring) h`]
      GALOIS_GROUP_PRIME_DEGREE_NONTRIVIAL) THEN
    MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`;
                   `{group_id (galois_group (k:A ring,l:B ring) h)}`]
      TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    SPM_K3_SETUP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `~(sg = group_id(galois_group (k:A ring,l:B ring) h))` THEN
    REWRITE_TAC[GALOIS_GROUP];
    ALL_TAC] THEN
  STRIP_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

let LSKF_POINT_EXPLICIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (iota:B->(A->complex)->complex) n.
     extension_degree (k,l) h = n + 2
     ==> cbd_split_arch_point (k,l) h sg iota =
         (\t:num->((A->complex)->complex)^2^2.
            (lambda i i'. RESTRICTION (complex_embeddings l)
               (\gm. ((t (@j. j <= SUC n /\
                  gm = RESTRICTION (ring_carrier l)
                        (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                             (RESTRICTION (ring_carrier k) (gm o h)))))$i$i')
                    (RESTRICTION (ring_carrier k) (gm o h)))):
            ((B->complex)->complex)^2^2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; cbd_split_arch_point] THEN
  ASM_REWRITE_TAC[ARITH_RULE `(n + 2) - 1 = SUC n`]);;

let LSKF_BC_EXPLICIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (iota:B->(A->complex)->complex) n a
    (phia:((B->complex)->complex)^2^2->complex).
     extension_degree (k,l) h = n + 2
     ==> cbd_split_arch_bc (k,l) h sg iota a phia =
         (\gm. if gm IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
              then Cx a *
                   measure_integral (pi_measure n (arch_haar_gl2 k))
                    (\x. phia(cbd_split_arch_point (k,l) h sg iota
                      (\j. if j = SUC n
                           then group_mul
                                 (general_linear_group(infinite_adele_ring k))
                                 (group_inv
                                   (general_linear_group
                                     (infinite_adele_ring k))
                                   (ITLIST
                                     (group_mul
                                       (general_linear_group
                                         (infinite_adele_ring k)))
                                     (list_of_seq x (n + 1))
                                     (group_id
                                       (general_linear_group
                                         (infinite_adele_ring k)))))
                                 gm
                           else x j)))
              else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_split_arch_bc] THEN
  ASM_REWRITE_TAC[ARITH_RULE `(n + 2) - 2 = n /\ (n + 2) - 1 = SUC n`] THEN
  REWRITE_TAC[MESON[ADD1]
   `!x:num->((A->complex)->complex)^2^2.
      list_of_seq x (SUC n) = list_of_seq x (n + 1)`]);;

(* ------------------------------------------------------------------------- *)
(* The Haar measure of GL2 of the infinite adeles: second countable,         *)
(* unimodular, and the Gelfand property for functions of two variables that  *)
(* are invariant under conjugation by the matrices that are row isometries   *)
(* at every embedding (the group of arch_bi_invariant), from the             *)
(* anti-involution arch_theta of FLT/convantiinvol.ml.                       *)
(* ------------------------------------------------------------------------- *)

let LSKF_HAAR_FACTS = prove
 (`!k:A ring.
     number_field k
     ==> haar_measure (general_linear_group(infinite_adele_ring k))
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k))
           (arch_haar_gl2 k) /\
         second_countable
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k)
            :(((A->complex)->complex)^2^2)topology) /\
         {m:((A->complex)->complex)^2^2 |
              m IN group_carrier
                    (general_linear_group(infinite_adele_ring k)) /\
              !e. e IN complex_embeddings k
                  ==> complex_row_isometry
                        ((lambda i j. (m$i$j) e):complex^2^2)} SUBSET
         group_carrier(general_linear_group(infinite_adele_ring k)) /\
         (!(ph:((A->complex)->complex)^2^2->((A->complex)->complex)^2^2
                ->complex) x.
             (!km a b.
                 km IN {m | m IN group_carrier
                              (general_linear_group(infinite_adele_ring k)) /\
                            !e. e IN complex_embeddings k
                                ==> complex_row_isometry
                                      ((lambda i j. (m$i$j) e):complex^2^2)} /\
                 a IN group_carrier
                        (general_linear_group(infinite_adele_ring k)) /\
                 b IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
                 ==> ph (group_mul
                          (general_linear_group(infinite_adele_ring k))
                          (group_mul
                            (general_linear_group(infinite_adele_ring k))
                            km a)
                          (group_inv
                            (general_linear_group(infinite_adele_ring k))
                            km)) b = ph a b /\
                     ph a (group_mul
                            (general_linear_group(infinite_adele_ring k))
                            (group_mul
                              (general_linear_group(infinite_adele_ring k))
                              km b)
                            (group_inv
                              (general_linear_group(infinite_adele_ring k))
                              km)) = ph a b) /\
             x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> measure_integral (arch_haar_gl2 k)
                   (\y. ph y (group_mul
                               (general_linear_group(infinite_adele_ring k))
                               (group_inv
                                 (general_linear_group(infinite_adele_ring k))
                                 y) x)) =
                 measure_integral (arch_haar_gl2 k)
                   (\y. ph (group_mul
                             (general_linear_group(infinite_adele_ring k))
                             (group_inv
                               (general_linear_group(infinite_adele_ring k))
                               y) x) y))`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `gk = general_linear_group(infinite_adele_ring (k:A ring))
         :(((A->complex)->complex)^2^2)group` THEN
  ABBREV_TAC
   `tk = general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k)
         :(((A->complex)->complex)^2^2)topology` THEN
  SUBGOAL_THEN
   `haar_measure (gk:(((A->complex)->complex)^2^2)group) tk
      (arch_haar_gl2 k) /\
    second_countable (tk:(((A->complex)->complex)^2^2)topology)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gk"; "tk"] THEN
    ASM_SIMP_TAC[SPM_ARCH_HAAR_GL2; SPM_K3_GL_SC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC]
  THEN REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ABBREV_TAC
   `gens = UNIONS (IMAGE (\w. IMAGE (arch_inf_gl_incl_at (k:A ring) w)
                                    (arch_row_isometry0 k w))
                         (infinite_places k))` THEN
  SUBGOAL_THEN
   `!t:((A->complex)->complex)^2^2.
       t IN gens
       ==> t IN group_carrier gk /\
           !e. e IN complex_embeddings (k:A ring)
               ==> complex_row_isometry ((lambda i j. (t$i$j) e):complex^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "gens" THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:complex^2^2` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))))
    THEN EXPAND_TAC "gk" THEN
    ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL; SPM_K3_INCL_ISO];
    ALL_TAC] THEN
  MATCH_MP_TAC ANTI_INVOLUTION_HAAR_SWAP THEN
  MAP_EVERY EXISTS_TAC
   [`tk:(((A->complex)->complex)^2^2)topology`;
    `arch_theta (k:A ring)`;
    `group_carrier(subgroup_generated
       (gk:(((A->complex)->complex)^2^2)group) gens)`] THEN
  ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  MAP_EVERY EXPAND_TAC ["gk"; "tk"] THEN
  ASM_SIMP_TAC[INFINITE_ADELE_GL2_HAAR_RIGHT_INVARIANT;
               CONTINUOUS_MAP_ARCH_THETA; ARCH_THETA_IN_GL; ARCH_THETA_MUL;
               ARCH_THETA_THETA; SPM_ARCH_HAAR_GL2] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `y:((A->complex)->complex)^2^2`]
      ARCH_THETA_CONJ_DATUM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `km:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(km:((A->complex)->complex)^2^2) IN group_carrier gk /\
      arch_theta (k:A ring) y IN group_carrier gk`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "gk" THEN ASM_SIMP_TAC[ARCH_THETA_IN_GL] THEN
      ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> t = `arch_theta (k:A ring)`)) (concl th))) THEN
    MAP_EVERY UNDISCH_TAC
     [`(km:((A->complex)->complex)^2^2) IN group_carrier gk`;
      `arch_theta (k:A ring) y IN group_carrier gk`] THEN
    SPEC_TAC(`arch_theta (k:A ring) y`,
             `ty:((A->complex)->complex)^2^2`) THEN
    GEN_TAC THEN REPEAT DISCH_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`km:((A->complex)->complex)^2^2`; `a:((A->complex)->complex)^2^2`;
    `b:((A->complex)->complex)^2^2`] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`gk:(((A->complex)->complex)^2^2)group`;
      `gens:((A->complex)->complex)^2^2->bool`;
      `\a:((A->complex)->complex)^2^2.
         (ph:((A->complex)->complex)^2^2->((A->complex)->complex)^2^2
             ->complex) a b`]
     CONJ_INVARIANT_SUBGROUP_GENERATED);
    MP_TAC(ISPECL
     [`gk:(((A->complex)->complex)^2^2)group`;
      `gens:((A->complex)->complex)^2^2->bool`;
      `\b:((A->complex)->complex)^2^2.
         (ph:((A->complex)->complex)^2^2->((A->complex)->complex)^2^2
             ->complex) a b`]
     CONJ_INVARIANT_SUBGROUP_GENERATED)] THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [REPEAT STRIP_TAC THEN
     FIRST_X_ASSUM(fun th -> MP_TAC(SPECL
       [`t:((A->complex)->complex)^2^2`; `y:((A->complex)->complex)^2^2`;
        `b:((A->complex)->complex)^2^2`] th) THEN
       MP_TAC(SPECL
       [`t:((A->complex)->complex)^2^2`; `a:((A->complex)->complex)^2^2`;
        `y:((A->complex)->complex)^2^2`] th)) THEN
     RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
     MAP_EVERY EXPAND_TAC ["gk"] THEN ASM_SIMP_TAC[] THEN
     ASM_MESON_TAC[];
     DISCH_THEN MATCH_MP_TAC THEN
     MAP_EVERY EXPAND_TAC ["gk"] THEN ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Multiplication of one coordinate of a tuple in the product group.         *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_GROUP_MUL_COORDINATE = prove
 (`!(G:A group) n i k x.
     i <= n /\ k IN group_carrier G /\
     x IN cartesian_product (0..n) (\j. group_carrier G)
     ==> RESTRICTION (0..n) (\j. if j = i then k else group_id G) IN
         cartesian_product (0..n) (\j. group_carrier G) /\
         group_mul (product_group (0..n) (\j. G))
           (RESTRICTION (0..n) (\j. if j = i then k else group_id G)) x =
         (\j. if j = i then group_mul G k (x j) else x j) /\
         group_mul (product_group (0..n) (\j. G)) x
           (RESTRICTION (0..n) (\j. if j = i then k else group_id G)) =
         (\j. if j = i then group_mul G (x j) k else x j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_NUMSEG;
              LE_0] THEN
  STRIP_TAC THEN
  REWRITE_TAC[PRODUCT_GROUP; FUN_EQ_THM; RESTRICTION; IN_NUMSEG; LE_0] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `j:num` THENL
   [SIMP_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC; ALL_TAC] THEN
  (ASM_CASES_TAC `(j:num) <= n` THEN ASM_REWRITE_TAC[] THENL
    [COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
     SUBGOAL_THEN `~(j:num = i)` ASSUME_TAC THENL
      [DISCH_THEN SUBST_ALL_TAC THEN
       FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
       ASM_REWRITE_TAC[];
       ASM_SIMP_TAC[]]]));;

(* ------------------------------------------------------------------------- *)
(* The point of FLT/cbd_defs.ml as coordinates: continuous, a                *)
(* homomorphism of the product group onto GL2 of the infinite adeles of l,   *)
(* proper, and inverse to the map th of the files FLT/archsplit*.ml          *)
(* (from SPM_THETA_GL_ISO, SPM_THETA_GL_HOMEO, SPM_K3_PSI_CONT,              *)
(* SPM_K3_PSI_TH).                                                           *)
(* ------------------------------------------------------------------------- *)

let LSKF_COORDINATES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h))
     ==> continuous_map
           (product_topology (0..SUC n)
              (\j. general_linear_topology (infinite_adele_ring k)
                     (infinite_adele_topology k)),
            general_linear_topology (infinite_adele_ring l)
              (infinite_adele_topology l))
           (cbd_split_arch_point (k,l) h sg iota) /\
         (!x. x IN cartesian_product (0..SUC n)
                (\j. group_carrier
                       (general_linear_group(infinite_adele_ring k)))
              ==> cbd_split_arch_point (k,l) h sg iota x IN
                  group_carrier
                    (general_linear_group(infinite_adele_ring l))) /\
         (!x y. x IN cartesian_product (0..SUC n)
                  (\j. group_carrier
                         (general_linear_group(infinite_adele_ring k))) /\
                y IN cartesian_product (0..SUC n)
                  (\j. group_carrier
                         (general_linear_group(infinite_adele_ring k)))
                ==> cbd_split_arch_point (k,l) h sg iota
                      (group_mul
                        (product_group (0..SUC n)
                          (\j. general_linear_group(infinite_adele_ring k)))
                        x y) =
                    group_mul (general_linear_group(infinite_adele_ring l))
                      (cbd_split_arch_point (k,l) h sg iota x)
                      (cbd_split_arch_point (k,l) h sg iota y)) /\
         (!x. x IN cartesian_product (0..SUC n)
                (\j. group_carrier
                       (general_linear_group(infinite_adele_ring k)))
              ==> cbd_split_arch_point (k,l) h sg iota
                    (group_inv
                      (product_group (0..SUC n)
                        (\j. general_linear_group(infinite_adele_ring k)))
                      x) =
                  group_inv (general_linear_group(infinite_adele_ring l))
                    (cbd_split_arch_point (k,l) h sg iota x)) /\
         (!s. compact_in
                (general_linear_topology (infinite_adele_ring l)
                   (infinite_adele_topology l)) s
              ==> ?sp. compact_in
                         (product_topology (0..SUC n)
                           (\j. general_linear_topology
                                  (infinite_adele_ring k)
                                  (infinite_adele_topology k))) sp /\
                       !x. x IN cartesian_product (0..SUC n)
                             (\j. group_carrier
                                (general_linear_group
                                   (infinite_adele_ring k))) /\
                           cbd_split_arch_point (k,l) h sg iota x IN s
                           ==> x IN sp) /\
         (!z. z IN group_carrier
                     (general_linear_group(infinite_adele_ring l))
              ==> RESTRICTION (0..SUC n)
                    (\j. ring_matrix_map
                           (\y. RESTRICTION (complex_embeddings k)
                                  (\f. y (RESTRICTION (ring_carrier l)
                                     (\x. iota (group_pow
                                                 (galois_group(k,l) h)
                                                 sg j x) f)))) z) IN
                  cartesian_product (0..SUC n)
                    (\j. group_carrier
                           (general_linear_group(infinite_adele_ring k))) /\
                  cbd_split_arch_point (k,l) h sg iota
                   (RESTRICTION (0..SUC n)
                    (\j. ring_matrix_map
                           (\y. RESTRICTION (complex_embeddings k)
                                  (\f. y (RESTRICTION (ring_carrier l)
                                     (\x. iota (group_pow
                                                 (galois_group(k,l) h)
                                                 sg j x) f)))) z)) = z) /\
         (!x. x IN cartesian_product (0..SUC n)
                (\j. group_carrier
                       (general_linear_group(infinite_adele_ring k)))
              ==> RESTRICTION (0..SUC n)
                    (\j. ring_matrix_map
                           (\y. RESTRICTION (complex_embeddings k)
                                  (\f. y (RESTRICTION (ring_carrier l)
                                     (\x. iota (group_pow
                                                 (galois_group(k,l) h)
                                                 sg j x) f))))
                           (cbd_split_arch_point (k,l) h sg iota x)) = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `iota:B->(A->complex)->complex`; `n:num`]
    LSKF_POINT_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `ps = \t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings (l:B ring))
           (\gm. ((t (@j. j <= SUC n /\
              gm = RESTRICTION (ring_carrier l)
                    (\x. (iota:B->(A->complex)->complex)
                         (group_pow (galois_group(k,l) (h:A->B))
                           (sg:B->B) j x)
                         (RESTRICTION (ring_carrier (k:A ring))
                            (gm o h)))))$i$i')
                (RESTRICTION (ring_carrier k) (gm o h)))):
        ((B->complex)->complex)^2^2` THEN
  ABBREV_TAC
   `th = \m:((B->complex)->complex)^2^2. RESTRICTION (0..SUC n)
           (\j. ring_matrix_map
                  (\y. RESTRICTION (complex_embeddings (k:A ring))
                         (\f. y (RESTRICTION (ring_carrier (l:B ring))
          (\x. (iota:B->(A->complex)->complex)
                 (group_pow (galois_group(k,l) (h:A->B)) (sg:B->B) j x)
                 f)))) m)` THEN
  SUBGOAL_THEN
   `!z:((B->complex)->complex)^2^2.
      RESTRICTION (0..SUC n)
       (\j. ring_matrix_map
              (\y. RESTRICTION (complex_embeddings (k:A ring))
                     (\f. y (RESTRICTION (ring_carrier (l:B ring))
                        (\x. (iota:B->(A->complex)->complex)
                               (group_pow (galois_group(k,l) (h:A->B))
                                          (sg:B->B) j x) f)))) z) =
      (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) z`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "th" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `gk = general_linear_group(infinite_adele_ring (k:A ring))
         :(((A->complex)->complex)^2^2)group` THEN
  ABBREV_TAC
   `gl = general_linear_group(infinite_adele_ring (l:B ring))
         :(((B->complex)->complex)^2^2)group` THEN
  ABBREV_TAC
   `tk = general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k)
         :(((A->complex)->complex)^2^2)topology` THEN
  ABBREV_TAC
   `tl = general_linear_topology (infinite_adele_ring (l:B ring))
           (infinite_adele_topology l)
         :(((B->complex)->complex)^2^2)topology` THEN
  SUBGOAL_THEN
   `topspace tk = group_carrier (gk:(((A->complex)->complex)^2^2)group) /\
    topspace tl = group_carrier (gl:(((B->complex)->complex)^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tk"; "tl"; "gk"; "gl"] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    (INST_TYPE [`:2`,`:N`] SPM_THETA_GL_HOMEO)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    (INST_TYPE [`:2`,`:N`] SPM_THETA_GL_ISO)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    SPM_K3_PSI_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!z:((B->complex)->complex)^2^2.
       z IN group_carrier gl
       ==> (ps:(num->((A->complex)->complex)^2^2)->
                ((B->complex)->complex)^2^2) (th z) = z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2`;
      `ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2`]
      SPM_K3_PSI_TH) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
      (product_group (0..SUC n)
         (\j:num. (gk:(((A->complex)->complex)^2^2)group))) =
    cartesian_product (0..SUC n) (\j. group_carrier gk)`
  ASSUME_TAC THENL [REWRITE_TAC[PRODUCT_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z:((B->complex)->complex)^2^2.
       z IN group_carrier gl
       ==> (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
           z IN cartesian_product (0..SUC n) (\j. group_carrier gk)) /\
    (!x:num->((A->complex)->complex)^2^2.
       x IN cartesian_product (0..SUC n) (\j. group_carrier gk)
       ==> ?z. z IN group_carrier gl /\ th z = x)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "IMAGE")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->((A->complex)->complex)^2^2.
       x IN cartesian_product (0..SUC n) (\j. group_carrier gk)
       ==> (ps:(num->((A->complex)->complex)^2^2)->
                ((B->complex)->complex)^2^2) x IN group_carrier gl /\
           (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
           (ps x) = x`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`x:num->((A->complex)->complex)^2^2`;
      `y:num->((A->complex)->complex)^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`product_group (0..SUC n)
         (\j:num. (gk:(((A->complex)->complex)^2^2)group))`;
      `x:num->((A->complex)->complex)^2^2`;
      `y:num->((A->complex)->complex)^2^2`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism])
    THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      let b = snd(strip_forall(concl th)) in
      is_imp b && is_eq(rand b) && is_var(lhs(rand b)) &&
      is_var(rhs(rand b)))) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    X_GEN_TAC `x:num->((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`product_group (0..SUC n)
         (\j:num. (gk:(((A->complex)->complex)^2^2)group))`;
      `x:num->((A->complex)->complex)^2^2`] GROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism])
    THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      let b = snd(strip_forall(concl th)) in
      is_imp b && is_eq(rand b) && is_var(lhs(rand b)) &&
      is_var(rhs(rand b)))) THEN
    ASM_SIMP_TAC[GROUP_INV];
    X_GEN_TAC `s:((B->complex)->complex)^2^2->bool` THEN DISCH_TAC THEN
    EXISTS_TAC
     `IMAGE (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
            s` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `tl:(((B->complex)->complex)^2^2)topology` THEN
      ASM_SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `(ps:(num->((A->complex)->complex)^2^2)->
            ((B->complex)->complex)^2^2) x` THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A test factor of l in coordinates: continuous with compact support, and   *)
(* invariant in every coordinate under the row isometries of k if it is      *)
(* bi-invariant.                                                             *)
(* ------------------------------------------------------------------------- *)

let LSKF_NICE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (phia:((B->complex)->complex)^2^2->complex).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     is_arch_test_factor l phia
     ==> continuous_map
           (product_topology (0..SUC n)
              (\j. general_linear_topology (infinite_adele_ring k)
                     (infinite_adele_topology k)),euclidean)
           (\t. phia(cbd_split_arch_point (k,l) h sg iota t)) /\
         ?sp. compact_in
                (product_topology (0..SUC n)
                   (\j. general_linear_topology (infinite_adele_ring k)
                          (infinite_adele_topology k))) sp /\
              !x. x IN cartesian_product (0..SUC n)
                    (\j. group_carrier
                           (general_linear_group(infinite_adele_ring k))) /\
                  ~(x IN sp)
                  ==> phia(cbd_split_arch_point (k,l) h sg iota x) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    LSKF_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:((B->complex)->complex)^2^2->bool` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology (infinite_adele_ring (l:B ring))
      (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology` THEN
    ASM_REWRITE_TAC[ETA_AX];
    FIRST_X_ASSUM(MP_TAC o SPEC `c:((B->complex)->complex)^2^2->bool` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "compact_in"))
            (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `sp:(num->((A->complex)->complex)^2^2)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]]);;

let LSKF_POINT_ROW_ISOMETRY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (t:num->((A->complex)->complex)^2^2) e.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     (!j e'. j <= SUC n /\ e' IN complex_embeddings k
             ==> complex_row_isometry
                   ((lambda a b. ((t j)$a$b) e'):complex^2^2)) /\
     e IN complex_embeddings l
     ==> complex_row_isometry
           ((lambda a b.
               ((cbd_split_arch_point (k,l) h sg iota t)$a$b) e)
            :complex^2^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `iota:B->(A->complex)->complex`; `n:num`]
    LSKF_POINT_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`; `e:B->complex`]
    SPM_EMB_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SELECT_RULE)) THEN
  ABBREV_TAC
   `jj0 = @j. j <= SUC n /\
              e = RESTRICTION (ring_carrier (l:B ring))
                    (\x. (iota:B->(A->complex)->complex)
                         (group_pow (galois_group(k,l) (h:A->B))
                           (sg:B->B) j x)
                         (RESTRICTION (ring_carrier (k:A ring)) (e o h)))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `((lambda a b.
        (((lambda i i'. RESTRICTION (complex_embeddings (l:B ring))
           (\gm. (((t:num->((A->complex)->complex)^2^2)
                  (@j. j <= SUC n /\
              gm = RESTRICTION (ring_carrier l)
                    (\x. (iota:B->(A->complex)->complex)
                         (group_pow (galois_group(k,l) (h:A->B))
                           (sg:B->B) j x)
                         (RESTRICTION (ring_carrier (k:A ring))
                            (gm o h)))))$i$i')
                (RESTRICTION (ring_carrier k) (gm o h)))):
          ((B->complex)->complex)^2^2)$a$b) e):complex^2^2) =
    (lambda a b. ((t (jj0:num))$a$b)
                 (RESTRICTION (ring_carrier k) ((e:B->complex) o h)))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    ASM_REWRITE_TAC[RESTRICTION];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let LSKF_INVARIANT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (phia:((B->complex)->complex)^2^2->complex).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     arch_bi_invariant l phia
     ==> !km i x.
           km IN {m | m IN group_carrier
                          (general_linear_group(infinite_adele_ring k)) /\
                      !e. e IN complex_embeddings k
                          ==> complex_row_isometry
                                ((lambda i j. (m$i$j) e):complex^2^2)} /\
           i <= SUC n /\
           x IN cartesian_product (0..SUC n)
                 (\j. group_carrier
                        (general_linear_group(infinite_adele_ring k)))
           ==> phia(cbd_split_arch_point (k,l) h sg iota
                     (\j. if j = i
                          then group_mul
                                (general_linear_group(infinite_adele_ring k))
                                km (x j)
                          else x j)) =
               phia(cbd_split_arch_point (k,l) h sg iota x) /\
               phia(cbd_split_arch_point (k,l) h sg iota
                     (\j. if j = i
                          then group_mul
                                (general_linear_group(infinite_adele_ring k))
                                (x j) km
                          else x j)) =
               phia(cbd_split_arch_point (k,l) h sg iota x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    LSKF_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `pt = cbd_split_arch_point (k:A ring,l:B ring) h sg iota` THEN
  ABBREV_TAC
   `gk = general_linear_group(infinite_adele_ring (k:A ring))
         :(((A->complex)->complex)^2^2)group` THEN
  ABBREV_TAC
   `gl = general_linear_group(infinite_adele_ring (l:B ring))
         :(((B->complex)->complex)^2^2)group` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`gk:(((A->complex)->complex)^2^2)group`; `SUC n`; `i:num`;
    `km:((A->complex)->complex)^2^2`;
    `x:num->((A->complex)->complex)^2^2`] PRODUCT_GROUP_MUL_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `dl = RESTRICTION (0..SUC n)
          (\j. if j = i then (km:((A->complex)->complex)^2^2)
               else group_id gk)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))) THEN
  ASM_SIMP_TAC[] THEN
  (* the image of dl is a row isometry at every embedding of l *)
  SUBGOAL_THEN
   `(pt:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2) dl
    IN group_carrier gl /\
    !e. e IN complex_embeddings (l:B ring)
        ==> complex_row_isometry
             ((lambda a b. ((pt dl:((B->complex)->complex)^2^2)$a$b) e)
              :complex^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
    EXPAND_TAC "pt" THEN MATCH_MP_TAC LSKF_POINT_ROW_ISOMETRY THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `e':A->complex`] THEN STRIP_TAC THEN
    EXPAND_TAC "dl" THEN ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN EXPAND_TAC "gk" THEN
    MATCH_MP_TAC COMPLEX_ROW_ISOMETRY_INFINITE_ADELE_GL_ID THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings (l:B ring)
        ==> complex_row_isometry
             ((lambda a b.
                 ((group_id gl:((B->complex)->complex)^2^2)$a$b) e)
              :complex^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "gl" THEN
    REWRITE_TAC[COMPLEX_ROW_ISOMETRY_INFINITE_ADELE_GL_ID];
    ALL_TAC] THEN
  UNDISCH_TAC
   `arch_bi_invariant (l:B ring)
      (phia:((B->complex)->complex)^2^2->complex)` THEN
  REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM;
              GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`(pt:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
       x`;
      `(pt:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
       dl`;
      `group_id gl:((B->complex)->complex)^2^2`]);
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`(pt:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
       x`;
      `group_id gl:((B->complex)->complex)^2^2`;
      `(pt:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)
       dl`])] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID; GROUP_MUL_LID; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The fibre integral is linear (clause 2 of LS_K3_SCALE, for every          *)
(* constant).                                                                *)
(* ------------------------------------------------------------------------- *)

let LSKF_BC_LINEAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n a
    (phia:((B->complex)->complex)^2^2->complex) psia c1 c2.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     is_arch_test_factor l phia /\ is_arch_test_factor l psia
     ==> cbd_split_arch_bc (k,l) h sg iota a
           (\x. c1 * phia x + c2 * psia x) =
         (\x. c1 * cbd_split_arch_bc (k,l) h sg iota a phia x +
              c2 * cbd_split_arch_bc (k,l) h sg iota a psia x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `iota:B->(A->complex)->complex`; `n:num`; `a:real`]
    LSKF_BC_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `u:((A->complex)->complex)^2^2` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
  MP_TAC(ISPEC `k:A ring` LSKF_HAAR_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!(fa:((B->complex)->complex)^2^2->complex) c.
       is_arch_test_factor l fa
       ==> measure_integrable (pi_measure n (arch_haar_gl2 (k:A ring)))
            (\x. c * fa(cbd_split_arch_point (k,l) h sg iota
              (\j. if j = SUC n
                   then group_mul
                         (general_linear_group(infinite_adele_ring k))
                         (group_inv
                           (general_linear_group(infinite_adele_ring k))
                           (ITLIST
                             (group_mul
                               (general_linear_group(infinite_adele_ring k)))
                             (list_of_seq x (n + 1))
                             (group_id
                               (general_linear_group
                                 (infinite_adele_ring k)))))
                         u
                   else x j)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `fa:((B->complex)->complex)^2^2->complex`] LSKF_NICE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `sp:(num->((A->complex)->complex)^2^2)->bool`
       STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`general_linear_group(infinite_adele_ring (k:A ring))
       :(((A->complex)->complex)^2^2)group`;
      `general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k)
       :(((A->complex)->complex)^2^2)topology`;
      `arch_haar_gl2 (k:A ring)`; `n:num`;
      `\t:num->((A->complex)->complex)^2^2.
          (c:complex) *
          (fa:((B->complex)->complex)^2^2->complex)
            (cbd_split_arch_point (k,l) h sg iota t)`;
      `sp:(num->((A->complex)->complex)^2^2)->bool`] LST_FIBRE_CONT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
      DISCH_THEN(MP_TAC o SPEC `u:((A->complex)->complex)^2^2` o CONJUNCT1)
      THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`psia:((B->complex)->complex)^2^2->complex`; `c2:complex`]
      th) THEN
    MP_TAC(SPECL [`phia:((B->complex)->complex)^2^2->complex`; `c1:complex`]
      th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(fun th1 -> FIRST_X_ASSUM(fun th2 ->
    if concl th1 = concl th2 then failwith "same" else
    MP_TAC(MATCH_MP MEASURE_INTEGRAL_ADD (CONJ th2 th1)))) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The fibre integral is additive over finite sums of test factors (for      *)
(* every constant): LSKF_BC_LINEAR, by induction on the number of terms.     *)
(* ------------------------------------------------------------------------- *)

let LSKF_BC_VSUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n a
    (tj:num->((B->complex)->complex)^2^2->complex) m.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     (!j. j < m ==> is_arch_test_factor l (tj j))
     ==> cbd_split_arch_bc (k,l) h sg iota a
           (\x. vsum {j | j < m} (\j. tj j x)) =
         (\x. vsum {j | j < m}
                (\j. cbd_split_arch_bc (k,l) h sg iota a (tj j) x))`,
  REPLICATE_TAC 8 GEN_TAC THEN INDUCT_TAC THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "tf" (last(CONJUNCTS th)) THEN STRIP_ASSUME_TAC th) THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`; `a:real`;
      `\x:((B->complex)->complex)^2^2. Cx(&0)`;
      `\x:((B->complex)->complex)^2^2. Cx(&0)`; `Cx(&0)`; `Cx(&0)`]
      LSKF_BC_LINEAR) THEN
    ASM_REWRITE_TAC[IS_ARCH_TEST_FACTOR_ZERO] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> is_arch_test_factor (l:B ring)
              ((tj:num->((B->complex)->complex)^2^2->complex) j)`
  (LABEL_TAC "lo") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "tf" MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "lo" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ih")] THEN
  SUBGOAL_THEN `{j:num | j < SUC m} = m INSERT {j | j < m}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`; `a:real`;
    `(tj:num->((B->complex)->complex)^2^2->complex) m`;
    `\x:((B->complex)->complex)^2^2.
        vsum {j | j < m}
             (\j. (tj:num->((B->complex)->complex)^2^2->complex) j x)`;
    `Cx(&1)`; `Cx(&1)`] LSKF_BC_LINEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "tf" MATCH_MP_TAC THEN ARITH_TAC;
      MP_TAC(ISPECL
       [`l:B ring`; `tj:num->((B->complex)->complex)^2^2->complex`;
        `\j:num. Cx(&1)`; `m:num`] IS_ARCH_TEST_FACTOR_VSUM) THEN
      REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS]];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ih" SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lists of the places of l above each place of k: without repetition, not   *)
(* empty (the orbit of sg at the place: LSKT_SPLIT_PLACES).                  *)
(* ------------------------------------------------------------------------- *)

let LSKA_PLACES_LISTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota)
     ==> ?ws. !v. v IN infinite_places k
                  ==> set_of_list (ws v) = places_above (k,l) h v /\
                      PAIRWISE (\w w'. ~(w = w')) (ws v) /\
                      ~(ws v = [])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `iota:B->(A->complex)->complex`))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LSKT_CYCLIC_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`] LSKT_SPLIT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(A->real)->num->(B->real)`
   (CONJUNCTS_THEN2 (LABEL_TAC "P1") (CONJUNCTS_THEN2 (LABEL_TAC "P2")
     (CONJUNCTS_THEN2 (LABEL_TAC "P3") (K ALL_TAC))))) THEN
  X_CHOOSE_THEN `jl:num` (X_CHOOSE_THEN `lq:num list` STRIP_ASSUME_TAC)
   (SPEC `n:num` LSKT_ORBIT_LIST) THEN
  EXISTS_TAC
   `\v:A->real. MAP ((W:(A->real)->num->(B->real)) v) (CONS jl lq)` THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_SET_OF_LIST; MEM_MAP] THEN
    X_GEN_TAC `w:B->real` THEN ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `j:num`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "P1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      USE_THEN "P3" (MP_TAC o SPECL [`v:A->real`; `w:B->real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[PAIRWISE_MAP] THEN MATCH_MP_TAC PAIRWISE_IMPLIES THEN
    EXISTS_TAC `\i j:num. ~(i = j)` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
    USE_THEN "P2" (MP_TAC o SPECL [`v:A->real`; `i:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    REWRITE_TAC[MAP; NOT_CONS_NIL]]);;

(* ------------------------------------------------------------------------- *)
(* The class of the components (smooth, compact support, invariant under     *)
(* U(2) on both sides) is closed under the iterated convolution over a list  *)
(* that is not empty.                                                        *)
(* ------------------------------------------------------------------------- *)

let LSKA_ITLIST_CLASS = prove
 (`!(mh:(complex^2^2)measure_space) (f:W->complex^2^2->complex)
    (ws:W list).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) mh /\
     ~(ws = []) /\
     (!w. MEM w ws
          ==> smooth_compact_gl2c (f w) /\ cbd_real_u2_bi_invariant (f w))
     ==> smooth_compact_gl2c
           (ITLIST (\w acc. cbd_real_gl2c_conv mh (f w) acc)
                   (TL ws) (f (HD ws))) /\
         cbd_real_u2_bi_invariant
           (ITLIST (\w acc. cbd_real_gl2c_conv mh (f w) acc)
                   (TL ws) (f (HD ws)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ws:W list` list_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:W` (X_CHOOSE_THEN `t:W list`
    SUBST_ALL_TAC)) THEN
  REWRITE_TAC[HD; TL] THEN
  MP_TAC(REWRITE_RULE[] (ISPECL
   [`cbd_real_gl2c_conv (mh:(complex^2^2)measure_space)`;
    `\ph:complex^2^2->complex.
        smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph`;
    `f:W->complex^2^2->complex`] ITLIST_OP_CLOSED)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[CR_CONV_CLASS_C]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MEM]) THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fibre integral of a finite sum of pure tensors over l is a test       *)
(* factor over k, for every constant: it is additive (LSKF_BC_VSUM), on a    *)
(* pure tensor it is a constant times the pure tensor over k of the iterated *)
(* convolutions along lists of the places above (LS_K3_BC_TENSOR), whose     *)
(* components are smooth of compact support (LSKA_ITLIST_CLASS), and such    *)
(* pure tensors are test factors (LSKT_TENSOR_TEST_FACTOR).                  *)
(* ------------------------------------------------------------------------- *)

let LSKF_BC_TENSORS_TEST_FACTOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg a
    (phia:((B->complex)->complex)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     arch_algebra_embedding (k,l) h iota /\
     phia IN cbd_arch_tensors l
     ==> is_arch_test_factor k (cbd_split_arch_bc (k,l) h sg iota a phia)`,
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
  X_CHOOSE_TAC `mh:(complex^2^2)measure_space`
    EXISTS_HAAR_MEASURE_GL2_COMPLEX THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `iota:B->(A->complex)->complex`; `mh:(complex^2^2)measure_space`]
    LS_K3_BC_TENSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ten"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSKA_PLACES_LISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `iota:B->(A->complex)->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:(A->real)->(B->real)list`
    (LABEL_TAC "ws")) THEN
  (* the components over k are smooth of compact support *)
  SUBGOAL_THEN
   `!j v. j < m /\ v IN infinite_places (k:A ring)
          ==> smooth_compact_gl2c
                (ITLIST (\w acc. cbd_real_gl2c_conv mh
                           ((fam:num->(B->real)->complex^2^2->complex) j w)
                           acc)
                        (TL ((ws:(A->real)->(B->real)list) v))
                        (fam j (HD (ws v))))`
  (LABEL_TAC "clG") THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `v:A->real`] THEN STRIP_TAC THEN
    USE_THEN "ws" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`mh:(complex^2^2)measure_space`;
      `(fam:num->(B->real)->complex^2^2->complex) j`;
      `(ws:(A->real)->(B->real)list) v`] LSKA_ITLIST_CLASS) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->real` THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM IN_SET_OF_LIST] THEN
    ASM_REWRITE_TAC[places_above; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "fam" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the fibre integral of the sum, term by term *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`; `a:real`;
    `\j:num. cbd_arch_pure_tensor (l:B ring)
               ((fam:num->(B->real)->complex^2^2->complex) j)`;
    `m:num`] LSKF_BC_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC LSKT_TENSOR_TEST_FACTOR THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o SPECL [`j:num`; `w:B->real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(\x. vsum {j | j < m}
           (\j. cbd_split_arch_bc (k:A ring,l:B ring) h sg iota a
                  (cbd_arch_pure_tensor l
                     ((fam:num->(B->real)->complex^2^2->complex) j)) x)) =
    (\x. vsum {j | j < m}
           (\j. Cx(a * c) *
                cbd_arch_pure_tensor k
                  (\v. ITLIST (\w acc. cbd_real_gl2c_conv mh (fam j w) acc)
                              (TL ((ws:(A->real)->(B->real)list) v))
                              (fam j (HD (ws v))))
                  x))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "ten" (MP_TAC o SPECL
     [`a:real`; `(fam:num->(B->real)->complex^2^2->complex) j`;
      `ws:(A->real)->(B->real)list`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
        USE_THEN "fam" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
        USE_THEN "ws" (MP_TAC o SPEC `v:A->real`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  (* a finite sum of multiples of test factors *)
  MP_TAC(ISPECL
   [`k:A ring`;
    `\j:num. cbd_arch_pure_tensor (k:A ring)
       (\v. ITLIST (\w acc. cbd_real_gl2c_conv mh
                      ((fam:num->(B->real)->complex^2^2->complex) j w) acc)
                   (TL ((ws:(A->real)->(B->real)list) v))
                   (fam j (HD (ws v))))`;
    `\j:num. Cx(a * c)`; `m:num`] IS_ARCH_TEST_FACTOR_VSUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC LSKT_TENSOR_TEST_FACTOR THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  USE_THEN "clG" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fibre integral with the constant cK of SPM_K3_PUSH_SCALE (the ratio   *)
(* of the Haar measure of l to the product measure in the coordinates): for  *)
(* a factor that the companion accepts over l it is in the algebra of k,     *)
(* bi-invariant, and matches. It is a test factor over k because an accepted *)
(* factor is here a finite sum of pure tensors                               *)
(* (LSKF_BC_TENSORS_TEST_FACTOR).                                            *)
(* ------------------------------------------------------------------------- *)

let LSKF_BC_PARTNER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n cK
    (phia:((B->complex)->complex)^2^2->complex).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     &0 < cK /\
     (!G:(num->((A->complex)->complex)^2^2)->complex.
          borel_measurable_map
            (product_topology (0..SUC n)
               (\j. general_linear_topology (infinite_adele_ring k)
                      (infinite_adele_topology k)
                    :(((A->complex)->complex)^2^2)topology),euclidean) G
          ==> (measure_integrable (arch_haar_gl2 l)
                 (G o (\m. RESTRICTION (0..SUC n)
                        (\j. ring_matrix_map
                               (\z. RESTRICTION (complex_embeddings k)
                                      (\f. z (RESTRICTION (ring_carrier l)
                                         (\x. iota (group_pow
                                                (galois_group(k,l) h)
                                                sg j x) f)))) m))) <=>
               measure_integrable
                 (pi_measure (SUC n) (arch_haar_gl2 k)) G) /\
              measure_integral (arch_haar_gl2 l)
                (G o (\m. RESTRICTION (0..SUC n)
                        (\j. ring_matrix_map
                               (\z. RESTRICTION (complex_embeddings k)
                                      (\f. z (RESTRICTION (ring_carrier l)
                                         (\x. iota (group_pow
                                                (galois_group(k,l) h)
                                                sg j x) f)))) m))) =
              cK % measure_integral
                     (pi_measure (SUC n) (arch_haar_gl2 k)) G) /\
     real_infinite_places k = {} /\ cbd_cyclic_extension (k,l) h sg /\
     phia IN cbd_arch_accepted l
     ==> cbd_split_arch_bc (k,l) h sg iota cK phia IN
         cbd_arch_algebra k (cbd_ktypes k) /\
         arch_bi_invariant k (cbd_split_arch_bc (k,l) h sg iota cK phia) /\
         are_matching_arch (k,l) h sg phia
           (cbd_split_arch_bc (k,l) h sg iota cK phia)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* an accepted factor over l: in the algebra, bi-invariant, and a finite   *)
  (* sum of pure tensors (l has more than one infinite place)                *)
  SUBGOAL_THEN
   `(phia:((B->complex)->complex)^2^2->complex) IN
    cbd_arch_algebra l (cbd_ktypes l) /\
    arch_bi_invariant l phia /\
    ((?w. infinite_places (l:B ring) = {w}) \/ phia IN cbd_arch_tensors l)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "or")))
  THENL
   [UNDISCH_TAC
     `(phia:((B->complex)->complex)^2^2->complex) IN cbd_arch_accepted l` THEN
    REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(phia:((B->complex)->complex)^2^2->complex) IN cbd_arch_tensors l`
  ASSUME_TAC THENL
   [REMOVE_THEN "or" (DISJ_CASES_THEN2
      (X_CHOOSE_TAC `w0:B->real`) ACCEPT_TAC) THEN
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
      REWRITE_TAC[ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_arch_test_factor l (phia:((B->complex)->complex)^2^2->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `cbd_ktypes (l:B ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the fibre integral is a test factor over k: kept as an antecedent of   *)
  (* the goal while the fibre integral is written out                       *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `cK:real`;
                 `phia:((B->complex)->complex)^2^2->complex`]
    LSKF_BC_TENSORS_TEST_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `iota:B->(A->complex)->complex`; `n:num`; `cK:real`;
                 `phia:((B->complex)->complex)^2^2->complex`]
    LSKF_BC_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `iota:B->(A->complex)->complex`; `n:num`]
    LSKF_POINT_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `th = (\m:((B->complex)->complex)^2^2. RESTRICTION (0..SUC n)
           (\j. ring_matrix_map
                  (\z. RESTRICTION (complex_embeddings (k:A ring))
                         (\f. z (RESTRICTION (ring_carrier (l:B ring))
          (\x. (iota:B->(A->complex)->complex)
                 (group_pow (galois_group(k,l) (h:A->B)) (sg:B->B) j x)
                 f)))) m))` THEN
  ABBREV_TAC
   `ps = (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings (l:B ring))
           (\gm. ((t (@j. j <= SUC n /\
              gm = RESTRICTION (ring_carrier l)
                    (\x. (iota:B->(A->complex)->complex)
                         (group_pow (galois_group(k,l) (h:A->B))
                           (sg:B->B) j x)
                         (RESTRICTION (ring_carrier (k:A ring))
                            (gm o h)))))$i$i')
                (RESTRICTION (ring_carrier k) (gm o h)))):
        ((B->complex)->complex)^2^2)` THEN
  ABBREV_TAC
   `f = (\gm:((A->complex)->complex)^2^2.
          measure_integral (pi_measure n (arch_haar_gl2 (k:A ring)))
           (\x. (phia:((B->complex)->complex)^2^2->complex)
             ((ps:(num->((A->complex)->complex)^2^2)->
                  ((B->complex)->complex)^2^2)
              (\j. if j = SUC n
                   then group_mul (general_linear_group(infinite_adele_ring k))
                     (group_inv (general_linear_group(infinite_adele_ring k))
                       (ITLIST (group_mul
                         (general_linear_group(infinite_adele_ring k)))
                         (list_of_seq x (n + 1))
                         (group_id (general_linear_group(infinite_adele_ring
                           k))))) gm
                   else x j))))` THEN
  SUBGOAL_THEN
   `!gm:((A->complex)->complex)^2^2.
      (f:((A->complex)->complex)^2^2->complex) gm =
          measure_integral (pi_measure n (arch_haar_gl2 (k:A ring)))
           (\x. (phia:((B->complex)->complex)^2^2->complex)
             ((ps:(num->((A->complex)->complex)^2^2)->
                  ((B->complex)->complex)^2^2)
              (\j. if j = SUC n
                   then group_mul (general_linear_group(infinite_adele_ring k))
                     (group_inv (general_linear_group(infinite_adele_ring k))
                       (ITLIST (group_mul
                         (general_linear_group(infinite_adele_ring k)))
                         (list_of_seq x (n + 1))
                         (group_id (general_linear_group(infinite_adele_ring
                           k))))) gm
                   else x j)))`
  ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC[]; ALL_TAC]
  THEN
  SUBGOAL_THEN
   `(\gm:((A->complex)->complex)^2^2.
       if gm IN group_carrier(general_linear_group(infinite_adele_ring
                 (k:A ring)))
       then Cx cK *
            measure_integral (pi_measure n (arch_haar_gl2 k))
             (\x. (phia:((B->complex)->complex)^2^2->complex)
               ((ps:(num->((A->complex)->complex)^2^2)->
                    ((B->complex)->complex)^2^2)
                (\j. if j = SUC n
                     then group_mul
                            (general_linear_group(infinite_adele_ring k))
                       (group_inv (general_linear_group(infinite_adele_ring k))
                         (ITLIST (group_mul
                           (general_linear_group(infinite_adele_ring k)))
                           (list_of_seq x (n + 1))
                           (group_id
                             (general_linear_group(infinite_adele_ring
                             k))))) gm
                     else x j)))
       else Cx(&0)) =
    (\gm. if gm IN group_carrier(general_linear_group(infinite_adele_ring k))
         then Cx cK * (f:((A->complex)->complex)^2^2->complex) gm
         else Cx(&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `fa = (\gm:((A->complex)->complex)^2^2.
      if gm IN group_carrier(general_linear_group(infinite_adele_ring
                (k:A ring)))
      then Cx cK * (f:((A->complex)->complex)^2^2->complex) gm
      else Cx(&0))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(!gm. gm IN group_carrier(general_linear_group(infinite_adele_ring
                (k:A ring)))
         ==> (fa:((A->complex)->complex)^2^2->complex) gm =
             Cx cK * (f:((A->complex)->complex)^2^2->complex) gm) /\
    (!gm. ~(gm IN group_carrier(general_linear_group(infinite_adele_ring k)))
         ==> fa gm = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fa" THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` SPM_K3_HAAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `are_matching_arch (k,l) h (sg:B->B)
      (phia:((B->complex)->complex)^2^2->complex)
      (fa:((A->complex)->complex)^2^2->complex)`
  ASSUME_TAC THENL
   [REWRITE_TAC[are_matching_arch; are_matching_on] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`d:((B->complex)->complex)^2^2`;
       `c:((A->complex)->complex)^2^2`; `y:((B->complex)->complex)^2^2`;
       `nu1:(((A->complex)->complex)^2^2)measure_space`;
       `nu2:(((B->complex)->complex)^2^2)measure_space`;
       `z:complex`; `z':complex`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
        `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
        `th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2`;
        `ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2`;
        `(ring_matrix_map (\z. RESTRICTION (complex_embeddings (l:B ring))
           (\e. z(RESTRICTION (ring_carrier l) (e o (sg:B->B)))))):
           ((B->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
        `(ring_matrix_map (\a. RESTRICTION (complex_embeddings (l:B ring))
           (\e. a(RESTRICTION (ring_carrier (k:A ring)) (e o (h:A->B)))))):
           ((A->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
        `phia:((B->complex)->complex)^2^2->complex`;
        `f:((A->complex)->complex)^2^2->complex`;
        `fa:((A->complex)->complex)^2^2->complex`; `cK:real`;
        `d:((B->complex)->complex)^2^2`; `c:((A->complex)->complex)^2^2`;
        `y:((B->complex)->complex)^2^2`;
        `nu1:(((A->complex)->complex)^2^2)measure_space`;
        `nu2:(((B->complex)->complex)^2^2)measure_space`;
        `z:complex`; `z':complex`] SPM_K3_ORBITAL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`c:((A->complex)->complex)^2^2`;
        `nu1:(((A->complex)->complex)^2^2)measure_space`; `z:complex`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
        `iota:B->(A->complex)->complex`; `sg:B->B`;
        `n:num`; `c:((A->complex)->complex)^2^2`] SPM_K3_NONORM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:((B->complex)->complex)^2^2`
        STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `sigma_norm_pow (general_linear_group(infinite_adele_ring l))
        (ring_matrix_map (\z. RESTRICTION (complex_embeddings l) (\e.
          z(RESTRICTION (ring_carrier l) (e o sg))))) (n + 2)
            (d:((B->complex)->complex)^2^2) IN
              group_carrier(general_linear_group(infinite_adele_ring l))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
        EXISTS_TAC `infinite_adele_ring(l:B ring)` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SPM_SIGMA_ADELE_HOM THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun t -> is_neg(concl t) &&
        is_exists(rand(concl t)))) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN MAP_EVERY EXISTS_TAC
        [`d:((B->complex)->complex)^2^2`;
         `group_id(general_linear_group(infinite_adele_ring (l:B
           ring))):((B->complex)->complex)^2^2`] THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `arch_bi_invariant k (fa:((A->complex)->complex)^2^2->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fa" THEN MATCH_MP_TAC SPM_K3_BI_SCALE THEN
    MATCH_MP_TAC SPM_K3_BI THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`;
      `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
      `ps:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2`;
      `phia:((B->complex)->complex)^2^2->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* membership in the algebra of k: one summand of the trivial type *)
  REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  EXISTS_TAC `1` THEN
  EXISTS_TAC `\j:num. (fa:((A->complex)->complex)^2^2->complex)` THEN
  REWRITE_TAC[ARITH_RULE `j < 1 <=> j = 0`; SING_GSPEC; VSUM_SING; ETA_AX] THEN
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `cbd_weight_type (k:A ring) (&0)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[cbd_ktypes] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    REWRITE_TAC[IN_INSERT];
    ASM_REWRITE_TAC[cbd_weight_type; NOT_IN_EMPTY;
                    GSYM arch_type_trivial] THEN
    MATCH_MP_TAC IS_ARCH_FACTOR_BI_FINITE_ARCH_TYPE_TRIVIAL THEN
    ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The convolution of two bi-invariant functions on GL2 of the infinite      *)
(* adeles is bi-invariant.                                                   *)
(* ------------------------------------------------------------------------- *)

let LSKF_ARCH_CONVOLUTION_BI_INVARIANT = prove
 (`!(l:B ring) (phia:((B->complex)->complex)^2^2->complex) psia.
     number_field l /\ arch_bi_invariant l phia /\ arch_bi_invariant l psia
     ==> arch_bi_invariant l (cbd_arch_convolution l phia psia)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM;
              GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  ABBREV_TAC
   `gl = general_linear_group(infinite_adele_ring (l:B ring))
         :(((B->complex)->complex)^2^2)group` THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`x:((B->complex)->complex)^2^2`; `m1:((B->complex)->complex)^2^2`;
    `m2:((B->complex)->complex)^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_id gl IN group_carrier (gl:(((B->complex)->complex)^2^2)group) /\
    !e. e IN complex_embeddings (l:B ring)
        ==> complex_row_isometry
             ((lambda a b.
                 ((group_id gl:((B->complex)->complex)^2^2)$a$b) e)
              :complex^2^2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_ID] THEN EXPAND_TAC "gl" THEN
    REWRITE_TAC[COMPLEX_ROW_ISOMETRY_INFINITE_ADELE_GL_ID];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` SPM_K3_HAAR) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REWRITE_TAC[cbd_arch_convolution;
              GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  MP_TAC(ISPECL
   [`gl:(((B->complex)->complex)^2^2)group`; `arch_haar_gl2 (l:B ring)`;
    `m1:((B->complex)->complex)^2^2`;
    `\y:((B->complex)->complex)^2^2.
        (phia:((B->complex)->complex)^2^2->complex) y *
        psia(group_mul gl (group_inv gl y)
               (group_mul gl (group_mul gl m1 x) m2))`]
   SPM_LINV_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:B measure_space) (f:B->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN BINOP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`y:((B->complex)->complex)^2^2`; `m1:((B->complex)->complex)^2^2`;
      `group_id gl:((B->complex)->complex)^2^2`] o
     check (fun th -> can (find_term (fun t -> t =
       `phia:((B->complex)->complex)^2^2->complex`)) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`group_mul gl (group_inv gl y) (x:((B->complex)->complex)^2^2)`;
      `group_id gl:((B->complex)->complex)^2^2`;
      `m2:((B->complex)->complex)^2^2`] o
     check (fun th -> can (find_term (fun t -> t =
       `psia:((B->complex)->complex)^2^2->complex`)) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL; GROUP_INV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(x:((B->complex)->complex)^2^2) IN group_carrier gl`;
      `(y:((B->complex)->complex)^2^2) IN group_carrier gl`;
      `(m1:((B->complex)->complex)^2^2) IN group_carrier gl`;
      `(m2:((B->complex)->complex)^2^2) IN group_carrier gl`] THEN
    REPEAT DISCH_TAC THEN GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The fibre integral with the constant cK takes convolutions to             *)
(* convolutions, on bi-invariant test factors (clause 3 of LS_K3_SCALE):     *)
(* the convolution on GL2 of the infinite adeles of l is cK times the        *)
(* convolution on the group of tuples (SPM_K3_PUSH_SCALE), and the fibre     *)
(* integral is multiplicative (PI_MEASURE_FIBRE_INTEGRAL_CONVOLUTION).       *)
(* ------------------------------------------------------------------------- *)

let LSKF_BC_CONVOLUTION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n cK
    (phia:((B->complex)->complex)^2^2->complex) psia.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     (!G:(num->((A->complex)->complex)^2^2)->complex.
          borel_measurable_map
            (product_topology (0..SUC n)
               (\j. general_linear_topology (infinite_adele_ring k)
                      (infinite_adele_topology k)
                    :(((A->complex)->complex)^2^2)topology),euclidean) G
          ==> (measure_integrable (arch_haar_gl2 l)
                 (G o (\m. RESTRICTION (0..SUC n)
                        (\j. ring_matrix_map
                               (\z. RESTRICTION (complex_embeddings k)
                                      (\f. z (RESTRICTION (ring_carrier l)
                                         (\x. iota (group_pow
                                                (galois_group(k,l) h)
                                                sg j x) f)))) m))) <=>
               measure_integrable
                 (pi_measure (SUC n) (arch_haar_gl2 k)) G) /\
              measure_integral (arch_haar_gl2 l)
                (G o (\m. RESTRICTION (0..SUC n)
                        (\j. ring_matrix_map
                               (\z. RESTRICTION (complex_embeddings k)
                                      (\f. z (RESTRICTION (ring_carrier l)
                                         (\x. iota (group_pow
                                                (galois_group(k,l) h)
                                                sg j x) f)))) m))) =
              cK % measure_integral
                     (pi_measure (SUC n) (arch_haar_gl2 k)) G) /\
     is_arch_test_factor l phia /\ is_arch_test_factor l psia /\
     arch_bi_invariant l phia /\ arch_bi_invariant l psia
     ==> cbd_split_arch_bc (k,l) h sg iota cK
           (cbd_arch_convolution l phia psia) =
         cbd_arch_convolution k
           (cbd_split_arch_bc (k,l) h sg iota cK phia)
           (cbd_split_arch_bc (k,l) h sg iota cK psia)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `iota:B->(A->complex)->complex`; `n:num`; `cK:real`]
    LSKF_BC_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  GEN_REWRITE_TAC RAND_CONV [cbd_arch_convolution] THEN
  REWRITE_TAC[FUN_EQ_THM;
              GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  X_GEN_TAC `u:((A->complex)->complex)^2^2` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `pt = cbd_split_arch_point (k:A ring,l:B ring) h sg iota` THEN
  ABBREV_TAC
   `gk = general_linear_group(infinite_adele_ring (k:A ring))
         :(((A->complex)->complex)^2^2)group` THEN
  ABBREV_TAC
   `gl = general_linear_group(infinite_adele_ring (l:B ring))
         :(((B->complex)->complex)^2^2)group` THEN
  ABBREV_TAC
   `tk = general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k)
         :(((A->complex)->complex)^2^2)topology` THEN
  ABBREV_TAC
   `tl = general_linear_topology (infinite_adele_ring (l:B ring))
           (infinite_adele_topology l)
         :(((B->complex)->complex)^2^2)topology` THEN
  ABBREV_TAC
   `gh = product_group (0..SUC n)
           (\j:num. (gk:(((A->complex)->complex)^2^2)group))` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    LSKF_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LSKF_HAAR_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` SPM_K3_HAAR) THEN
  MP_TAC(ISPEC `k:A ring` SPM_K3_HAAR) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (gl:(((B->complex)->complex)^2^2)group) tl /\
    topspace tl = group_carrier gl /\
    continuous_map (tl,euclidean)
      (phia:((B->complex)->complex)^2^2->complex) /\
    continuous_map (tl,euclidean)
      (psia:((B->complex)->complex)^2^2->complex)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gl"; "tl"] THEN
    ASM_SIMP_TAC[K3X_TG; TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SPM_K3_TF_CONT];
    ALL_TAC] THEN
  (* the convolution of l in coordinates *)
  SUBGOAL_THEN
   `!t:num->((A->complex)->complex)^2^2.
       t IN cartesian_product (0..SUC n) (\j. group_carrier gk)
       ==> cbd_arch_convolution (l:B ring) phia psia
             ((pt:(num->((A->complex)->complex)^2^2)->
                  ((B->complex)->complex)^2^2) t) =
           Cx cK *
           measure_integral (pi_measure (SUC n) (arch_haar_gl2 (k:A ring)))
            (\s. phia(pt s) *
                 psia(pt(group_mul gh (group_inv gh s) t)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:num->((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[cbd_arch_convolution;
                GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
    THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\s:num->((A->complex)->complex)^2^2.
        (phia:((B->complex)->complex)^2^2->complex)
          ((pt:(num->((A->complex)->complex)^2^2)->
               ((B->complex)->complex)^2^2) s) *
        psia(group_mul gl (group_inv gl (pt s)) (pt t))` o
     check (fun th -> is_forall(concl th) &&
       fst(dest_var(fst(dest_forall(concl th)))) = "G")) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      LSKF_CONT_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[COMPLEX_CMUL] THEN
    MATCH_MP_TAC(MESON[]
     `x1 = y1 /\ x2 = y2 ==> x1 = c * x2 ==> y1:complex = c * y2`) THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[PI_MEASURE_CARRIER; o_THM] THENL
     [X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `s:num->((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `group_inv gh (s:num->((A->complex)->complex)^2^2) IN
        cartesian_product (0..SUC n) (\j. group_carrier gk)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`gh:(num->((A->complex)->complex)^2^2)group`;
          `s:num->((A->complex)->complex)^2^2`] GROUP_INV) THEN
        EXPAND_TAC "gh" THEN REWRITE_TAC[PRODUCT_GROUP] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the left side *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `Cx cK *
    measure_integral (pi_measure n (arch_haar_gl2 (k:A ring)))
     (\x. Cx cK *
          measure_integral (pi_measure (SUC n) (arch_haar_gl2 k))
           (\s. (phia:((B->complex)->complex)^2^2->complex)
                  ((pt:(num->((A->complex)->complex)^2^2)->
                       ((B->complex)->complex)^2^2) s) *
                psia(pt(group_mul gh (group_inv gh s)
                   (\j. if j = SUC n
                        then group_mul gk
                              (group_inv gk
                                (ITLIST (group_mul gk)
                                   (list_of_seq x (n + 1)) (group_id gk)))
                              u
                        else x j)))))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN
    X_GEN_TAC `x:num->((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`group_carrier (gk:(((A->complex)->complex)^2^2)group)`; `n:num`;
      `x:num->((A->complex)->complex)^2^2`;
      `group_mul gk
         (group_inv gk
           (ITLIST (group_mul gk)
              (list_of_seq (x:num->((A->complex)->complex)^2^2) (n + 1))
              (group_id gk))) u`] LST_SNOC_IN) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_INV THEN
    MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
    UNDISCH_TAC
     `(x:num->((A->complex)->complex)^2^2) IN
      cartesian_product (0..n) (\j. group_carrier gk)` THEN
    SIMP_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the right side *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral (arch_haar_gl2 (k:A ring))
     (\y. Cx cK * Cx cK *
          measure_integral (pi_measure n (arch_haar_gl2 k))
           (\x. (phia:((B->complex)->complex)^2^2->complex)
                 ((pt:(num->((A->complex)->complex)^2^2)->
                      ((B->complex)->complex)^2^2)
                  (\j. if j = SUC n
                       then group_mul gk
                             (group_inv gk
                               (ITLIST (group_mul gk)
                                  (list_of_seq x (n + 1)) (group_id gk))) y
                       else x j))) *
          measure_integral (pi_measure n (arch_haar_gl2 k))
           (\x. (psia:((B->complex)->complex)^2^2->complex)
                 (pt
                  (\j. if j = SUC n
                       then group_mul gk
                             (group_inv gk
                               (ITLIST (group_mul gk)
                                  (list_of_seq x (n + 1)) (group_id gk)))
                             (group_mul gk (group_inv gk y) u)
                       else x j))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN CONV_TAC COMPLEX_RING] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; GSYM COMPLEX_MUL_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  (* the multiplicativity of the fibre integral *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
    `phia:((B->complex)->complex)^2^2->complex`] LSKF_NICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
    `psia:((B->complex)->complex)^2^2->complex`] LSKF_NICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
    `phia:((B->complex)->complex)^2^2->complex`] LSKF_INVARIANT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
    `psia:((B->complex)->complex)^2^2->complex`] LSKF_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `sq:(num->((A->complex)->complex)^2^2)->bool`
     STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `sp:(num->((A->complex)->complex)^2^2)->bool`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`gk:(((A->complex)->complex)^2^2)group`;
    `tk:(((A->complex)->complex)^2^2)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `{m:((A->complex)->complex)^2^2 |
        m IN group_carrier gk /\
        !e. e IN complex_embeddings (k:A ring)
            ==> complex_row_isometry ((lambda i j. (m$i$j) e):complex^2^2)}`;
    `n:num`;
    `\t:num->((A->complex)->complex)^2^2.
        (phia:((B->complex)->complex)^2^2->complex)
        ((pt:(num->((A->complex)->complex)^2^2)->
             ((B->complex)->complex)^2^2) t)`;
    `\t:num->((A->complex)->complex)^2^2.
        (psia:((B->complex)->complex)^2^2->complex)
        ((pt:(num->((A->complex)->complex)^2^2)->
             ((B->complex)->complex)^2^2) t)`;
    `sp:(num->((A->complex)->complex)^2^2)->bool`;
    `sq:(num->((A->complex)->complex)^2^2)->bool`]
   PI_MEASURE_FIBRE_INTEGRAL_CONVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `u:((A->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LS_K3_SCALE: a constant a > 0 for which a times the fibre integral takes  *)
(* the factors that the companion accepts over l to matching bi-invariant    *)
(* elements of the algebra of k, linearly and compatibly with convolution.   *)
(* The constant is the ratio cK of SPM_K3_PUSH_SCALE.                        *)
(* ------------------------------------------------------------------------- *)

let LS_K3_SCALE = prove
 (`!(k:A ring) (l:B ring) h sg (iota:B->(A->complex)->complex).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     arch_algebra_embedding (k,l) h iota
     ==> ?a. &0 < a /\
             (!phia. phia IN cbd_arch_accepted l
                     ==> cbd_split_arch_bc (k,l) h sg iota a phia IN
                         cbd_arch_algebra k (cbd_ktypes k) /\
                         arch_bi_invariant k
                           (cbd_split_arch_bc (k,l) h sg iota a phia) /\
                         are_matching_arch (k,l) h sg phia
                           (cbd_split_arch_bc (k,l) h sg iota a phia)) /\
             (!phia psia c1 c2.
                 phia IN cbd_arch_accepted l /\ psia IN cbd_arch_accepted l
                 ==> cbd_split_arch_bc (k,l) h sg iota a
                       (\x. c1 * phia x + c2 * psia x) =
                     (\x. c1 * cbd_split_arch_bc (k,l) h sg iota a phia x +
                          c2 * cbd_split_arch_bc (k,l) h sg iota a psia x)) /\
             (!phia psia.
                 phia IN cbd_arch_accepted l /\ psia IN cbd_arch_accepted l
                 ==> cbd_arch_convolution l phia psia IN
                     cbd_arch_algebra l (cbd_ktypes l) /\
                     arch_bi_invariant l (cbd_arch_convolution l phia psia) /\
                     cbd_split_arch_bc (k,l) h sg iota a
                       (cbd_arch_convolution l phia psia) =
                     cbd_arch_convolution k
                       (cbd_split_arch_bc (k,l) h sg iota a phia)
                       (cbd_split_arch_bc (k,l) h sg iota a psia))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC o
    MATCH_MP LSKF_CYCLIC_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
    `\m:((B->complex)->complex)^2^2. RESTRICTION (0..SUC n)
        (\j. ring_matrix_map
               (\z. RESTRICTION (complex_embeddings (k:A ring))
                      (\f. z (RESTRICTION (ring_carrier (l:B ring))
                         (\x. (iota:B->(A->complex)->complex)
                              (group_pow (galois_group(k,l) (h:A->B))
                                 (sg:B->B) j x) f)))) m)`]
    (INST_TYPE [`:2`,`:M`] SPM_K3_PUSH_SCALE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cK:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `cK:real` THEN ASM_REWRITE_TAC[] THEN
  (* an accepted factor is a bi-invariant element of the algebra, hence a   *)
  (* test factor                                                             *)
  SUBGOAL_THEN
   `!fa:((B->complex)->complex)^2^2->complex.
       fa IN cbd_arch_accepted l
       ==> fa IN cbd_arch_algebra l (cbd_ktypes l) /\
           arch_bi_invariant l fa /\ is_arch_test_factor l fa`
  (LABEL_TAC "acc") THENL
   [GEN_TAC THEN REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `cbd_ktypes (l:B ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LSKF_BC_PARTNER THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LSKF_BC_LINEAR THEN
    EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "acc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
        `(phia:((B->complex)->complex)^2^2->complex) IN
         cbd_arch_accepted l`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
        `(psia:((B->complex)->complex)^2^2->complex) IN
         cbd_arch_accepted l`))) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `&1`;
        `phia:((B->complex)->complex)^2^2->complex`;
        `psia:((B->complex)->complex)^2^2->complex`]
        STFC_ARCH_ALGEBRA_CONVOLUTION) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX];
      MATCH_MP_TAC LSKF_ARCH_CONVOLUTION_BI_INVARIANT THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC LSKF_BC_CONVOLUTION THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The partner is linear on test factors: the fibre integral is linear for   *)
(* every constant (LSKF_BC_LINEAR), so the linearity does not depend on the  *)
(* choice of the scale.                                                      *)
(* ------------------------------------------------------------------------- *)

let LSKF_PARTNER_LINEAR = prove
 (`!(k:A ring) (l:B ring) h sg
    (phia:((B->complex)->complex)^2^2->complex)
    (psia:((B->complex)->complex)^2^2->complex) (c1:complex) (c2:complex).
     cbd_cyclic_extension (k,l) h sg /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     is_arch_test_factor l phia /\ is_arch_test_factor l psia
     ==> cbd_split_arch_partner (k,l) h sg (\x. c1 * phia x + c2 * psia x) =
         (\x. c1 * cbd_split_arch_partner (k,l) h sg phia x +
              c2 * cbd_split_arch_partner (k,l) h sg psia x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (ASSUME_TAC o SELECT_RULE) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC o
    MATCH_MP LSKF_CYCLIC_FACTS) THEN
  REWRITE_TAC[cbd_split_arch_partner] THEN
  MATCH_MP_TAC LSKF_BC_LINEAR THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

the_interface := cbd_split_arch_saved_interface;;
type_invention_error := cbd_split_arch_saved_tie;;
