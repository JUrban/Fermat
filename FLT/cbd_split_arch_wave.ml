(* ========================================================================= *)
(* The designated partner at the split archimedean places commutes with the  *)
(* wave operator (Langlands-Tunnell).                                        *)
(*                                                                           *)
(* LS_K3_WAVE. k and l number fields without real places, l cyclic of prime  *)
(* degree over k with an embedding of the archimedean algebras, v an         *)
(* infinite place of k, w a place of l above v, r positive and pb a factor   *)
(* that the companion accepts over l. Then                                   *)
(*   cbd_split_arch_partner (k,l) h sg (cbd_arch_wave l w c r pb) =          *)
(*   cbd_arch_wave k v c r (cbd_split_arch_partner (k,l) h sg pb),           *)
(* an equation of functions (both sides are 0 off GL2 of the infinite        *)
(* adeles of k). It is the twin for the wave operator of the statement on    *)
(* the Casimir operator (LS_K3_CASIMIR_ACCEPTED of                           *)
(* FLT/cbd_split_arch_casimir.ml).                                           *)
(*                                                                           *)
(* How. l has more than one infinite place (two places above v, since v is   *)
(* not real: LSKW_PLACES_ABOVE_TWO), so an accepted pb is a finite sum of    *)
(* pure tensors of functions on GL2(C) that are smooth, of compact support   *)
(* and invariant under U(2) on both sides. The wave operator at w acts on    *)
(* the factor at w of each tensor (CBDANN3_WAVE_TENSORS,                     *)
(* FLT/cbd_ann_complex.ml). The partner is additive on finite sums of        *)
(* pure tensors (the fibre integral is linear for every constant:            *)
(* LSKF_PARTNER_LINEAR, with LS_ARCH_TENSOR: LSKW_PARTNER_VSUM)              *)
(* and takes a pure tensor to a constant times the pure tensor of the        *)
(* iterated convolutions along ANY list of the places above each place of k  *)
(* (LS_K3_TENSOR). Take lists with w at the head of the list at v            *)
(* (LSKW_PLACE_LISTS): the factor at w is then the seed of the iterated      *)
(* convolution at v, and the wave operator read at r times the argument      *)
(* passes from the seed through the fold (LSKW_FOLD_WAVE, by                 *)
(* CBDANN3_WAVE_CONV_FACTOR, which rests on CR_WAVE_CONVOLUTION of           *)
(* FLT/cbd_real_wave.ml); the factors at the other places of k do not        *)
(* see w. On the side of k the wave operator at v acts on the factor at v    *)
(* of each multiple of a pure tensor (LSKW_WAVE_SCALED_TENSORS).             *)
(*                                                                           *)
(* The file uses LSKF_PARTNER_LINEAR (FLT/cbd_split_arch.ml); LS_K3_TENSOR   *)
(* (FLT/cbd_split_arch_partner.ml); LS_ARCH_TENSOR                           *)
(* (FLT/cbd_split_tensors.ml). PART 1 holds five general lemmas (lists,      *)
(* folds, infinite places of number fields). Lemmas of this file have the    *)
(* prefix LSKW_.                                                             *)
(* ========================================================================= *)

let cbd_split_arch_wave_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_complex.ml";;
(* LS_ARCH_TENSOR.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_split_tensors.ml";;
(* LSKF_PARTNER_LINEAR.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_split_arch.ml";;
(* LS_K3_TENSOR.                                                             *)
type_invention_error := false;;
needs "FLT/cbd_split_arch_partner.ml";;
type_invention_error := true;;

let cbd_split_arch_wave_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. General lemmas (no notion of this proof).                         *)
(* ========================================================================= *)

(* The list of a finite set has no repetition.                               *)

let PAIRWISE_DISTINCT_LIST_OF_SET = prove
 (`!s:A->bool. FINITE s ==> PAIRWISE (\x y. ~(x = y)) (list_of_set s)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM HAS_SIZE_SET_OF_LIST] THEN
  ASM_SIMP_TAC[SET_OF_LIST_OF_SET; LENGTH_LIST_OF_SET; HAS_SIZE]);;

(* A property of the seed that every step of a fold preserves holds for the  *)
(* fold.                                                                     *)

let ITLIST_INVARIANT = prove
 (`!(P:B->bool) (f:A->B->B) (l:A list) (b:B).
     P b /\ (!x y. MEM x l /\ P y ==> P (f x y))
     ==> P (ITLIST f l b)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [SIMP_TAC[ITLIST]; POP_ASSUM(LABEL_TAC "ih")] THEN
  X_GEN_TAC `b:B` THEN REWRITE_TAC[ITLIST; MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b") (LABEL_TAC "st")) THEN
  USE_THEN "st" MATCH_MP_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN USE_THEN "st" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* A map d that commutes with every step f x of a fold (on the values with   *)
(* the invariant P) passes from the seed through the fold.                   *)

let ITLIST_COMMUTING_MAP = prove
 (`!(P:B->bool) (f:A->B->B) (d:B->B) (l:A list) (b:B).
     P b /\
     (!x y. MEM x l /\ P y ==> P (f x y)) /\
     (!x y. MEM x l /\ P y ==> f x (d y) = d (f x y))
     ==> ITLIST f l (d b) = d (ITLIST f l b)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST]; POP_ASSUM(LABEL_TAC "ih")] THEN
  X_GEN_TAC `b:B` THEN REWRITE_TAC[ITLIST; MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b")
    (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "com"))) THEN
  SUBGOAL_THEN
   `ITLIST (f:A->B->B) t ((d:B->B) b) = d (ITLIST f t b)`
  SUBST1_TAC THENL
   [USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "inv" MATCH_MP_TAC; USE_THEN "com" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "com" MATCH_MP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC ITLIST_INVARIANT THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN USE_THEN "inv" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* An infinite place is determined by its values on the field: the           *)
(* embeddings are extensional on the carrier.                                *)

let INFINITE_PLACES_EQ_ON_CARRIER = prove
 (`!(k:A ring) (v:A->real) (v':A->real).
     v IN infinite_places k /\ v' IN infinite_places k /\
     (!x. x IN ring_carrier k ==> v x = v' x)
     ==> v = v'`,
  GEN_TAC THEN
  REWRITE_TAC[infinite_places; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_IMAGE] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  X_GEN_TAC `s':A->complex` THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_SIMP_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM;
                              EXTENSIONAL]) THEN
  ASM_SIMP_TAC[]);;

(* An infinite place of l lies above one infinite place of k.                *)

let PLACES_ABOVE_UNIQUE_BELOW = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->real) (v':A->real) (w:B->real).
     v IN infinite_places k /\ v' IN infinite_places k /\
     w IN places_above (k,l) h v /\ w IN places_above (k,l) h v'
     ==> v = v'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[places_above; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `v':A->real`]
    INFINITE_PLACES_EQ_ON_CARRIER) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* PART 2. Places above a place that is not real.                            *)
(* ========================================================================= *)

(* Over a place of a number field without real places there are two          *)
(* different places of an extension of degree at least 2: two embeddings     *)
(* above an embedding gk (COMPLEX_EMBEDDINGS_ABOVE_HAS_SIZE) with the same   *)
(* absolute value are equal, since gk is not real. (The exact count is       *)
(* INFINITE_PLACES_ABOVE_HAS_SIZE of FLT/cbd_ann_lower_kernel.ml, a          *)
(* file that uses this one.)                                                 *)

let LSKW_PLACES_ABOVE_TWO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->real).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     real_infinite_places k = {} /\ 2 <= extension_degree (k,l) h /\
     v IN infinite_places k
     ==> ?w1 w2. w1 IN places_above (k,l) h v /\
                 w2 IN places_above (k,l) h v /\ ~(w1 = w2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[real_infinite_places; IMAGE_EQ_EMPTY; infinite_places;
              IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nk") (CONJUNCTS_THEN2
   (LABEL_TAC "nl") (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2
     (LABEL_TAC "nr") (CONJUNCTS_THEN2 (LABEL_TAC "deg")
       (X_CHOOSE_THEN `s:A->complex`
         (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "s")))))))) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:A->complex`]
    COMPLEX_EMBEDDINGS_ABOVE_HAS_SIZE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "card")) THEN
  SUBGOAL_THEN
   `?(t1:B->complex) (t2:B->complex).
        (t1 IN complex_embeddings l /\
         RESTRICTION (ring_carrier (k:A ring)) (t1 o (h:A->B)) =
         (s:A->complex)) /\
        (t2 IN complex_embeddings l /\
         RESTRICTION (ring_carrier k) (t2 o h) = s) /\
        ~(t1 = t2)`
  (X_CHOOSE_THEN `t1:B->complex` (X_CHOOSE_THEN `t2:B->complex`
    (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (LABEL_TAC "t1") (LABEL_TAC "r1"))
      (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 (LABEL_TAC "t2") (LABEL_TAC "r2"))
        (LABEL_TAC "ne"))))) THENL
   [MP_TAC(ISPEC
     `{t | t IN complex_embeddings (l:B ring) /\
           RESTRICTION (ring_carrier (k:A ring)) (t o (h:A->B)) =
           (s:A->complex)}` CARD_LE_1) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(extension_degree (k:A ring,l:B ring) (h:A->B) <= 1)`
     (fun th -> REWRITE_TAC[th])
    THENL [USE_THEN "deg" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\y:B. norm((t1:B->complex) y)`; `\y:B. norm((t2:B->complex) y)`] THEN
  REWRITE_TAC[places_above; IN_ELIM_THM; infinite_places] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `t1:B->complex` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "r1" (MP_TAC o C AP_THM `x:A`) THEN
    REWRITE_TAC[RESTRICTION; o_THM] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `t2:B->complex` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "r2" (MP_TAC o C AP_THM `x:A`) THEN
    REWRITE_TAC[RESTRICTION; o_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ne" MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `t2:B->complex`; `t1:B->complex`]
    COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(s:A->complex) IN real_embeddings k` MP_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[NOT_IN_EMPTY]] THEN
  REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN
  CONJ_TAC THENL [USE_THEN "s" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:A`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "r1" (MP_TAC o C AP_THM `x:A`) THEN
  USE_THEN "r2" (MP_TAC o C AP_THM `x:A`) THEN
  REWRITE_TAC[RESTRICTION; o_THM] THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[REAL_CNJ]);;

(* ========================================================================= *)
(* PART 3. Iterated convolutions on GL2(C) of functions that are smooth, of  *)
(* compact support and invariant under U(2) on both sides: the class of the  *)
(* fold, and the wave operator (read at r times the argument) passing from   *)
(* the seed through the fold.                                                *)
(* ========================================================================= *)

(* Folds with step functions that agree on the members of the list. (This    *)
(* is ITLIST_EQ_MEM of FLT/cbd_lp_pullback.ml, a file that is not            *)
(* loaded here.)                                                             *)

let LSKW_ITLIST_EQ = prove
 (`!(f:A->B->B) (f':A->B->B) (l:A list) (b:B).
     (!x y. MEM x l ==> f' x y = f x y)
     ==> ITLIST f' l b = ITLIST f l b`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; MEM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* The wave operator read at r times the argument goes to either factor of   *)
(* a convolution (CBDANN3_WAVE_CONV_FACTOR without the constant).            *)

let LSKW_WAVE_CONV = prove
 (`!(hm:(complex^2^2)measure_space) (c:real) (r:real)
    (ph:complex^2^2->complex) (ps:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm /\ &0 < r /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps
     ==> cbd_real_gl2c_conv hm
           (\m. cbd_real_wave c ph ((lambda i j. Cx r * m$i$j):complex^2^2))
           ps =
         (\m. cbd_real_wave c (cbd_real_gl2c_conv hm ph ps)
                ((lambda i j. Cx r * m$i$j):complex^2^2)) /\
         cbd_real_gl2c_conv hm ph
           (\m. cbd_real_wave c ps ((lambda i j. Cx r * m$i$j):complex^2^2)) =
         (\m. cbd_real_wave c (cbd_real_gl2c_conv hm ph ps)
                ((lambda i j. Cx r * m$i$j):complex^2^2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`hm:(complex^2^2)measure_space`; `c:real`; `r:real`; `Cx(&1)`;
    `ph:complex^2^2->complex`; `ps:complex^2^2->complex`]
   CBDANN3_WAVE_CONV_FACTOR) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]));;

let LSKW_FOLD_CLASS = prove
 (`!(hm:(complex^2^2)measure_space) (f1:A->complex^2^2->complex)
    (t:A list) (b:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm /\
     smooth_compact_gl2c b /\ cbd_real_u2_bi_invariant b /\
     (!u. MEM u t
          ==> smooth_compact_gl2c (f1 u) /\ cbd_real_u2_bi_invariant (f1 u))
     ==> smooth_compact_gl2c
           (ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc) t b) /\
         cbd_real_u2_bi_invariant
           (ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc) t b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\ph:complex^2^2->complex.
        smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph`;
    `\(u:A) (acc:complex^2^2->complex).
        cbd_real_gl2c_conv hm ((f1:A->complex^2^2->complex) u) acc`;
    `t:A list`; `b:complex^2^2->complex`] ITLIST_INVARIANT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `ps:complex^2^2->complex`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`hm:(complex^2^2)measure_space`; `(f1:A->complex^2^2->complex) u`;
    `ps:complex^2^2->complex`] CR_CONV_CLASS_C) THEN
  ASM_SIMP_TAC[]);;

(* The fold of convolutions of a family f2 that is the family f1 with the    *)
(* wave operator applied to the seed f1 w: the wave operator of the fold.    *)

let LSKW_FOLD_WAVE = prove
 (`!(hm:(complex^2^2)measure_space) (c:real) (r:real)
    (f1:A->complex^2^2->complex) (f2:A->complex^2^2->complex)
    (w:A) (t:A list).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm /\ &0 < r /\
     smooth_compact_gl2c (f1 w) /\ cbd_real_u2_bi_invariant (f1 w) /\
     (!u. MEM u t
          ==> smooth_compact_gl2c (f1 u) /\ cbd_real_u2_bi_invariant (f1 u)) /\
     f2 w = (\m. cbd_real_wave c (f1 w)
                   ((lambda i j. Cx r * m$i$j):complex^2^2)) /\
     (!u. MEM u t ==> f2 u = f1 u)
     ==> ITLIST (\u acc. cbd_real_gl2c_conv hm (f2 u) acc) t (f2 w) =
         (\m. cbd_real_wave c
                (ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc) t (f1 w))
                ((lambda i j. Cx r * m$i$j):complex^2^2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "haar") (CONJUNCTS_THEN2
   (LABEL_TAC "r") (CONJUNCTS_THEN2 (LABEL_TAC "sw") (CONJUNCTS_THEN2
     (LABEL_TAC "bw") (CONJUNCTS_THEN2 (LABEL_TAC "cl") (CONJUNCTS_THEN2
       (LABEL_TAC "f2w") (LABEL_TAC "f2t"))))))) THEN
  SUBGOAL_THEN
   `ITLIST (\(u:A) (acc:complex^2^2->complex).
               cbd_real_gl2c_conv hm ((f2:A->complex^2^2->complex) u) acc)
           t (f2 (w:A)) =
    ITLIST (\u acc. cbd_real_gl2c_conv hm
                      ((f1:A->complex^2^2->complex) u) acc)
           t (f2 w)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LSKW_ITLIST_EQ THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "f2w" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`\ph:complex^2^2->complex.
        smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph`;
    `\(u:A) (acc:complex^2^2->complex).
        cbd_real_gl2c_conv hm ((f1:A->complex^2^2->complex) u) acc`;
    `\(ph:complex^2^2->complex) (m:complex^2^2).
        cbd_real_wave c ph ((lambda i j. Cx r * m$i$j):complex^2^2)`;
    `t:A list`; `(f1:A->complex^2^2->complex) w`] ITLIST_COMMUTING_MAP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `ps:complex^2^2->complex`] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`hm:(complex^2^2)measure_space`; `(f1:A->complex^2^2->complex) u`;
      `ps:complex^2^2->complex`] CR_CONV_CLASS_C) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`hm:(complex^2^2)measure_space`; `c:real`; `r:real`;
      `(f1:A->complex^2^2->complex) u`; `ps:complex^2^2->complex`]
     LSKW_WAVE_CONV) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]);;

(* ========================================================================= *)
(* PART 4. The designated partner where the infinite places split is linear  *)
(* on the bi-invariant elements of the algebra (they are test factors, and   *)
(* the fibre integral is linear for every constant: LSKF_PARTNER_LINEAR),    *)
(* hence additive on finite sums.                                            *)
(* ========================================================================= *)

let LSKW_PARTNER_LINEAR = prove
 (`!(k:A ring) (l:B ring) h sg
    (phia:((B->complex)->complex)^2^2->complex)
    (psia:((B->complex)->complex)^2^2->complex) (c1:complex) (c2:complex).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     phia IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l phia /\
     psia IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l psia
     ==> cbd_split_arch_partner (k,l) h sg (\x. c1 * phia x + c2 * psia x) =
         (\x. c1 * cbd_split_arch_partner (k,l) h sg phia x +
              c2 * cbd_split_arch_partner (k,l) h sg psia x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC LSKF_PARTNER_LINEAR THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "cyc" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  CONJ_TAC THEN MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
  EXISTS_TAC `cbd_ktypes (l:B ring)` THEN ASM_REWRITE_TAC[]);;

let LSKW_PARTNER_VSUM = prove
 (`!(k:A ring) (l:B ring) h sg (n:num)
    (tj:num->((B->complex)->complex)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     (!q. q < n
          ==> tj q IN cbd_arch_algebra l (cbd_ktypes l) /\
              arch_bi_invariant l (tj q))
     ==> cbd_split_arch_partner (k,l) h sg
           (\x. vsum {q | q < n} (\q. tj q x)) =
         (\x. vsum {q | q < n}
                (\q. cbd_split_arch_partner (k,l) h sg (tj q) x))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_THEN(LABEL_TAC "cyc") THEN DISCH_THEN(LABEL_TAC "rk") THEN
  DISCH_THEN(LABEL_TAC "io") THEN
  SUBGOAL_THEN
   `!(phia:((B->complex)->complex)^2^2->complex)
     (psia:((B->complex)->complex)^2^2->complex) (c1:complex) (c2:complex).
        phia IN cbd_arch_algebra l (cbd_ktypes l) /\
        arch_bi_invariant l phia /\
        psia IN cbd_arch_algebra l (cbd_ktypes l) /\
        arch_bi_invariant l psia
        ==> cbd_split_arch_partner (k:A ring,l:B ring) h sg
              (\x. c1 * phia x + c2 * psia x) =
            (\x. c1 * cbd_split_arch_partner (k,l) h sg phia x +
                 c2 * cbd_split_arch_partner (k,l) h sg psia x)`
  (LABEL_TAC "lin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LSKW_PARTNER_LINEAR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `cbd_ktypes (l:B ring)`;
      `tj:num->((B->complex)->complex)^2^2->complex`; `0`]
     CBDANN3_ARCH_ALGEBRA_VSUM) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `tj:num->((B->complex)->complex)^2^2->complex`; `0`]
     CBDANN3_ARCH_BI_INVARIANT_VSUM) THEN
    REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
    REPEAT DISCH_TAC THEN
    USE_THEN "lin" (MP_TAC o SPECL
     [`\x:((B->complex)->complex)^2^2. Cx(&0)`;
      `\x:((B->complex)->complex)^2^2. Cx(&0)`; `Cx(&0)`; `Cx(&0)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "all") THEN
  SUBGOAL_THEN
   `(tj:num->((B->complex)->complex)^2^2->complex) n IN
    cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l (tj n)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "all" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q < n
        ==> (tj:num->((B->complex)->complex)^2^2->complex) q IN
            cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l (tj q)`
  (LABEL_TAC "lower") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN USE_THEN "all" MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [USE_THEN "lower" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "ih")] THEN
  SUBGOAL_THEN `{q:num | q < SUC n} = n INSERT {q | q < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  USE_THEN "lin" (MP_TAC o SPECL
   [`(tj:num->((B->complex)->complex)^2^2->complex) n`;
    `\x:((B->complex)->complex)^2^2.
        vsum {q | q < n}
             (\q. (tj:num->((B->complex)->complex)^2^2->complex) q x)`;
    `Cx(&1)`; `Cx(&1)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN3_ARCH_ALGEBRA_VSUM THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC CBDANN3_ARCH_BI_INVARIANT_VSUM THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ih" SUBST1_TAC THEN REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 5. The partner of a finite sum of pure tensors over l: the sum of    *)
(* one constant times the pure tensors over k of the iterated convolutions   *)
(* along the lists ws (LS_K3_TENSOR term by term; LS_ARCH_TENSOR puts the    *)
(* pure tensors into the domain of the linearity).                           *)
(* ========================================================================= *)

let LSKW_PARTNER_TENSORS = prove
 (`!(k:A ring) (l:B ring) h sg (hm:(complex^2^2)measure_space).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     real_infinite_places l = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm
     ==> ?c0. !(n:num) (fj:num->(B->real)->complex^2^2->complex)
               (ws:(A->real)->(B->real)list).
            (!q u. q < n /\ u IN infinite_places l
                   ==> smooth_compact_gl2c (fj q u) /\
                       cbd_real_u2_bi_invariant (fj q u)) /\
            (!v. v IN infinite_places k
                 ==> set_of_list (ws v) = places_above (k,l) h v /\
                     PAIRWISE (\u u'. ~(u = u')) (ws v))
            ==> cbd_split_arch_partner (k,l) h sg
                  (\y. vsum {q | q < n}
                         (\q. cbd_arch_pure_tensor l (fj q) y)) =
                (\x. vsum {q | q < n}
                       (\q. Cx c0 *
                            cbd_arch_pure_tensor k
                              (\v. ITLIST
                                     (\u acc. cbd_real_gl2c_conv hm
                                                (fj q u) acc)
                                     (TL (ws v)) (fj q (HD (ws v))))
                              x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "rk") (CONJUNCTS_THEN2 (LABEL_TAC "rl") (CONJUNCTS_THEN2
     (LABEL_TAC "io") (LABEL_TAC "haar"))))) THEN
  USE_THEN "cyc" (fun th -> LABEL_TAC "nl"
    (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `hm:(complex^2^2)measure_space`] LS_K3_TENSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` (LABEL_TAC "ten" o CONJUNCT2)) THEN
  EXISTS_TAC `c0:real` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cl") (LABEL_TAC "ws")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `n:num`;
    `\q:num. cbd_arch_pure_tensor (l:B ring)
               ((fj:num->(B->real)->complex^2^2->complex) q)`]
   LSKW_PARTNER_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `(fj:num->(B->real)->complex^2^2->complex) q`]
     LS_ARCH_TENSOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN
      USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN BETA_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  USE_THEN "ten" (MP_TAC o SPECL
   [`(fj:num->(B->real)->complex^2^2->complex) q`;
    `ws:(A->real)->(B->real)list`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN
      USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "ws" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART 6. The wave operator at v on a finite sum of multiples of pure       *)
(* tensors over k: it acts on the factors at v (CBDANN3_WAVE_REP with the    *)
(* constant put into the factor at v and taken out again).                   *)
(* ========================================================================= *)

let LSKW_WAVE_SCALED_TENSORS = prove
 (`!(k:A ring) (v:A->real) (c:real) (r:real) (a:complex) (n:num)
    (fk:num->(A->real)->complex^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\
     (!q u. q < n /\ u IN infinite_places k
            ==> smooth_compact_gl2c (fk q u) /\
                cbd_real_u2_bi_invariant (fk q u))
     ==> cbd_arch_wave k v c r
           (\x. vsum {q | q < n} (\q. a * cbd_arch_pure_tensor k (fk q) x)) =
         (\x. vsum {q | q < n}
                (\q. a *
                     cbd_arch_pure_tensor k
                       (\u. if u = v
                            then (\m. cbd_real_wave c (fk q v)
                                        ((lambda i j. Cx r * m$i$j)
                                         :complex^2^2))
                            else fk q u) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nk") (CONJUNCTS_THEN2
   (LABEL_TAC "rk") (CONJUNCTS_THEN2 (LABEL_TAC "v") (LABEL_TAC "cl")))) THEN
  SUBGOAL_THEN
   `!q. q < n
        ==> smooth_compact_gl2c
              ((fk:num->(A->real)->complex^2^2->complex) q v) /\
            cbd_real_u2_bi_invariant (fk q v)`
  (LABEL_TAC "clv") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN USE_THEN "cl" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`; `n:num`;
    `\(q:num) (u:A->real).
        if u = v
        then (\m:complex^2^2.
                (a:complex) *
                (fk:num->(A->real)->complex^2^2->complex) q v m)
        else fk q u`;
    `\x:((A->complex)->complex)^2^2.
        vsum {q | q < n}
             (\q. (a:complex) *
                  cbd_arch_pure_tensor (k:A ring)
                    ((fk:num->(A->real)->complex^2^2->complex) q) x)`]
   CBDANN3_WAVE_REP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`q:num`; `u:A->real`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(u:A->real) = v` THEN ASM_REWRITE_TAC[] THENL
       [MP_TAC(ISPECL
         [`(fk:num->(A->real)->complex^2^2->complex) q v`; `a:complex`]
         CBDANN3_CLASS_CMUL) THEN
        ANTS_TAC THENL
         [USE_THEN "clv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          DISCH_THEN ACCEPT_TAC];
        USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `v:A->real`; `a:complex`;
        `(fk:num->(A->real)->complex^2^2->complex) q`;
        `y:((A->complex)->complex)^2^2`] CBDANN3_TENSOR_CMUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN BETA_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `a:complex`;
    `\u:A->real.
        if u = v
        then (\m:complex^2^2.
                cbd_real_wave c
                  ((fk:num->(A->real)->complex^2^2->complex) q v)
                  ((lambda i j. Cx r * m$i$j):complex^2^2))
        else fk q u`;
    `y:((A->complex)->complex)^2^2`] CBDANN3_TENSOR_CMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN MATCH_MP_TAC CBDANN3_TENSOR_EQ THEN
  X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(u:A->real) = v` THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`c:real`; `(fk:num->(A->real)->complex^2^2->complex) q v`;
      `a:complex`] CBDANN3_WAVE_CMUL) THEN
    ANTS_TAC THENL
     [USE_THEN "clv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART 7. Lists of the places above the places of k, without repetition,    *)
(* with w at the head of the list at v.                                      *)
(* ========================================================================= *)

let LSKW_PLACE_LISTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->real) (w:B->real).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     real_infinite_places k = {} /\ 2 <= extension_degree (k,l) h /\
     v IN infinite_places k /\ w IN places_above (k,l) h v
     ==> ?ws. HD (ws v) = w /\ ~(MEM w (TL (ws v))) /\
              (!v'. v' IN infinite_places k
                    ==> set_of_list (ws v') = places_above (k,l) h v' /\
                        PAIRWISE (\u u'. ~(u = u')) (ws v') /\
                        HD (ws v') IN places_above (k,l) h v' /\
                        (!u. MEM u (TL (ws v'))
                             ==> u IN places_above (k,l) h v'))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nk") (CONJUNCTS_THEN2
   (LABEL_TAC "nl") (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2
     (LABEL_TAC "rk") (CONJUNCTS_THEN2 (LABEL_TAC "deg") (CONJUNCTS_THEN2
       (LABEL_TAC "v") (LABEL_TAC "w"))))))) THEN
  SUBGOAL_THEN
   `?hp:(A->real)->(B->real).
        hp v = w /\
        !v'. v' IN infinite_places k
             ==> hp v' IN places_above (k:A ring,l:B ring) (h:A->B) v'`
  (X_CHOOSE_THEN `hp:(A->real)->(B->real)`
    (CONJUNCTS_THEN2 (LABEL_TAC "hv") (LABEL_TAC "hp"))) THENL
   [EXISTS_TAC
     `\v':A->real.
         if v' = v then (w:B->real)
         else @u. u IN places_above (k:A ring,l:B ring) (h:A->B) v'` THEN
    REWRITE_TAC[] THEN X_GEN_TAC `v':A->real` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v':A->real`]
      LSKW_PLACES_ABOVE_TWO) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v':A->real. FINITE(places_above (k:A ring,l:B ring) (h:A->B) v')`
  (LABEL_TAC "fin") THENL
   [GEN_TAC THEN REWRITE_TAC[places_above] THEN
    MATCH_MP_TAC FINITE_RESTRICT THEN
    MATCH_MP_TAC FINITE_INFINITE_PLACES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(v':A->real) (u:B->real).
        MEM u (list_of_set (places_above (k:A ring,l:B ring) (h:A->B) v'
                            DELETE (hp:(A->real)->(B->real)) v')) <=>
        u IN places_above (k,l) h v' /\ ~(u = hp v')`
  (LABEL_TAC "mem") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPEC
     `places_above (k:A ring,l:B ring) (h:A->B) v' DELETE
      (hp:(A->real)->(B->real)) v'` MEM_LIST_OF_SET) THEN
    ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  EXISTS_TAC
   `\v':A->real.
       CONS ((hp:(A->real)->(B->real)) v')
            (list_of_set (places_above (k:A ring,l:B ring) (h:A->B) v'
                          DELETE hp v'))` THEN
  REWRITE_TAC[HD; TL] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "hv" ACCEPT_TAC;
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hv" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `v':A->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(hp:(A->real)->(B->real)) v' IN
    places_above (k:A ring,l:B ring) (h:A->B) v'`
  ASSUME_TAC THENL
   [USE_THEN "hp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[set_of_list] THEN
    ASM_SIMP_TAC[SET_OF_LIST_OF_SET; FINITE_DELETE; INSERT_DELETE];
    REWRITE_TAC[PAIRWISE; GSYM ALL_MEM] THEN CONJ_TAC THENL
     [USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
      MATCH_MP_TAC PAIRWISE_DISTINCT_LIST_OF_SET THEN
      ASM_REWRITE_TAC[FINITE_DELETE]];
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]]);;

(* ========================================================================= *)
(* PART 8. The factors over k of the partner of a pure tensor (the folds of  *)
(* convolutions along the lists) for a family f1 and for the family f2 that  *)
(* has the wave operator at w: the same at the places other than v, the wave *)
(* operator applied at v.                                                    *)
(* ========================================================================= *)

let LSKW_FACTORS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (hm:(complex^2^2)measure_space)
    (v:A->real) (w:B->real) (c:real) (r:real)
    (ws:(A->real)->(B->real)list)
    (f1:(B->real)->complex^2^2->complex)
    (f2:(B->real)->complex^2^2->complex) (v':A->real).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm /\ &0 < r /\
     v IN infinite_places k /\ v' IN infinite_places k /\
     w IN places_above (k,l) h v /\
     HD (ws v) = w /\ ~(MEM w (TL (ws v))) /\
     HD (ws v') IN places_above (k,l) h v' /\
     (!u. MEM u (TL (ws v')) ==> u IN places_above (k,l) h v') /\
     (!u. u IN infinite_places l
          ==> smooth_compact_gl2c (f1 u) /\ cbd_real_u2_bi_invariant (f1 u)) /\
     f2 w = (\m. cbd_real_wave c (f1 w)
                   ((lambda i j. Cx r * m$i$j):complex^2^2)) /\
     (!u. ~(u = w) ==> f2 u = f1 u)
     ==> (smooth_compact_gl2c
            (ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc)
                    (TL (ws v')) (f1 (HD (ws v')))) /\
          cbd_real_u2_bi_invariant
            (ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc)
                    (TL (ws v')) (f1 (HD (ws v'))))) /\
         ITLIST (\u acc. cbd_real_gl2c_conv hm (f2 u) acc)
                (TL (ws v')) (f2 (HD (ws v'))) =
         (if v' = v
          then (\m. cbd_real_wave c
                      (ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc)
                              (TL (ws v')) (f1 (HD (ws v'))))
                      ((lambda i j. Cx r * m$i$j):complex^2^2))
          else ITLIST (\u acc. cbd_real_gl2c_conv hm (f1 u) acc)
                      (TL (ws v')) (f1 (HD (ws v'))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "haar") (CONJUNCTS_THEN2
   (LABEL_TAC "r") (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2
    (LABEL_TAC "v'") (CONJUNCTS_THEN2 (LABEL_TAC "w") (CONJUNCTS_THEN2
     (LABEL_TAC "hd") (CONJUNCTS_THEN2 (LABEL_TAC "tl") (CONJUNCTS_THEN2
      (LABEL_TAC "hd'") (CONJUNCTS_THEN2 (LABEL_TAC "tl'") (CONJUNCTS_THEN2
       (LABEL_TAC "cl") (CONJUNCTS_THEN2 (LABEL_TAC "f2w")
         (LABEL_TAC "f2o")))))))))))) THEN
  SUBGOAL_THEN
   `!(u:B->real) (v0:A->real).
        u IN places_above (k:A ring,l:B ring) (h:A->B) v0
        ==> smooth_compact_gl2c ((f1:(B->real)->complex^2^2->complex) u) /\
            cbd_real_u2_bi_invariant (f1 u)`
  (LABEL_TAC "cla") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[places_above; IN_ELIM_THM] THEN
    STRIP_TAC THEN USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c ((f1:(B->real)->complex^2^2->complex) w) /\
    cbd_real_u2_bi_invariant (f1 w)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "cla" MATCH_MP_TAC THEN EXISTS_TAC `v:A->real` THEN
    USE_THEN "w" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c
      ((f1:(B->real)->complex^2^2->complex)
       (HD ((ws:(A->real)->(B->real)list) v'))) /\
    cbd_real_u2_bi_invariant (f1 (HD (ws v')))`
  (LABEL_TAC "chd") THENL
   [USE_THEN "cla" MATCH_MP_TAC THEN EXISTS_TAC `v':A->real` THEN
    USE_THEN "hd'" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. MEM u (TL ((ws:(A->real)->(B->real)list) v'))
        ==> smooth_compact_gl2c ((f1:(B->real)->complex^2^2->complex) u) /\
            cbd_real_u2_bi_invariant (f1 u)`
  (LABEL_TAC "ctl") THENL
   [X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN
    USE_THEN "cla" MATCH_MP_TAC THEN EXISTS_TAC `v':A->real` THEN
    USE_THEN "tl'" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`hm:(complex^2^2)measure_space`;
      `f1:(B->real)->complex^2^2->complex`;
      `TL ((ws:(A->real)->(B->real)list) v')`;
      `(f1:(B->real)->complex^2^2->complex) (HD (ws (v':A->real)))`]
     LSKW_FOLD_CLASS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "haar" ACCEPT_TAC;
        USE_THEN "chd" (ACCEPT_TAC o CONJUNCT1);
        USE_THEN "chd" (ACCEPT_TAC o CONJUNCT2);
        USE_THEN "ctl" ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `(v':A->real) = v` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
    REWRITE_TAC[] THEN USE_THEN "hd" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`hm:(complex^2^2)measure_space`; `c:real`; `r:real`;
      `f1:(B->real)->complex^2^2->complex`;
      `f2:(B->real)->complex^2^2->complex`; `w:B->real`;
      `TL ((ws:(A->real)->(B->real)list) v)`] LSKW_FOLD_WAVE) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "haar" ACCEPT_TAC;
      USE_THEN "r" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ctl" ACCEPT_TAC;
      USE_THEN "f2w" ACCEPT_TAC;
      X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN
      USE_THEN "f2o" MATCH_MP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      REMOVE_THEN "tl" MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!u. u IN places_above (k:A ring,l:B ring) (h:A->B) v' ==> ~(u = w)`
  (LABEL_TAC "nw") THENL
   [X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`; `v':A->real`;
      `w:B->real`] PLACES_ABOVE_UNIQUE_BELOW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f2:(B->real)->complex^2^2->complex)
      (HD ((ws:(A->real)->(B->real)list) v')) = f1 (HD (ws v'))`
  SUBST1_TAC THENL
   [USE_THEN "f2o" MATCH_MP_TAC THEN USE_THEN "nw" MATCH_MP_TAC THEN
    USE_THEN "hd'" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LSKW_ITLIST_EQ THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`u:B->real`; `ps:complex^2^2->complex`] THEN
  DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "f2o" MATCH_MP_TAC THEN USE_THEN "nw" MATCH_MP_TAC THEN
  USE_THEN "tl'" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* PART 9. The statement for a finite sum of pure tensors, and LS_K3_WAVE.   *)
(* ========================================================================= *)

let LSKW_TENSORS_CASE = prove
 (`!(k:A ring) (l:B ring) h sg (v:A->real) (w:B->real) (c:real) (r:real)
    (n:num) (fj:num->(B->real)->complex^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     real_infinite_places l = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     v IN infinite_places k /\ w IN places_above (k,l) h v /\ &0 < r /\
     (!q u. q < n /\ u IN infinite_places l
            ==> smooth_compact_gl2c (fj q u) /\
                cbd_real_u2_bi_invariant (fj q u))
     ==> cbd_split_arch_partner (k,l) h sg
           (cbd_arch_wave l w c r
              (\y. vsum {q | q < n} (\q. cbd_arch_pure_tensor l (fj q) y))) =
         cbd_arch_wave k v c r
           (cbd_split_arch_partner (k,l) h sg
              (\y. vsum {q | q < n} (\q. cbd_arch_pure_tensor l (fj q) y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "rk") (CONJUNCTS_THEN2 (LABEL_TAC "rl") (CONJUNCTS_THEN2
     (LABEL_TAC "io") (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2
       (LABEL_TAC "w") (CONJUNCTS_THEN2 (LABEL_TAC "r")
         (LABEL_TAC "cl")))))))) THEN
  USE_THEN "cyc" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs) THEN
    LABEL_TAC "deg" (MATCH_MP PRIME_GE_2 (el 4 cs))) THEN
  USE_THEN "w" (fun th -> LABEL_TAC "wl"
    (CONJUNCT1(REWRITE_RULE[places_above; IN_ELIM_THM] th))) THEN
  X_CHOOSE_THEN `hm:(complex^2^2)measure_space` (LABEL_TAC "haar")
    EXISTS_HAAR_MEASURE_GL2_COMPLEX THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`; `w:B->real`]
    LSKW_PLACE_LISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:(A->real)->(B->real)list`
    (CONJUNCTS_THEN2 (LABEL_TAC "hd") (CONJUNCTS_THEN2 (LABEL_TAC "tl")
      (LABEL_TAC "ws")))) THEN
  SUBGOAL_THEN
   `!v':A->real.
        v' IN infinite_places k
        ==> set_of_list ((ws:(A->real)->(B->real)list) v') =
            places_above (k:A ring,l:B ring) (h:A->B) v' /\
            PAIRWISE (\u u'. ~(u = u')) (ws v')`
  (LABEL_TAC "ws2") THENL
   [X_GEN_TAC `v':A->real` THEN DISCH_TAC THEN
    USE_THEN "ws" (MP_TAC o SPEC `v':A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `hm:(complex^2^2)measure_space`] LSKW_PARTNER_TENSORS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` (LABEL_TAC "pt")) THEN
  SUBGOAL_THEN
   `?gj:num->(B->real)->complex^2^2->complex.
        !q u. gj q u =
              if u = w
              then (\m. cbd_real_wave c (fj q w)
                          ((lambda i j. Cx r * m$i$j):complex^2^2))
              else fj q u`
  (X_CHOOSE_THEN `gj:num->(B->real)->complex^2^2->complex`
    (LABEL_TAC "gj")) THENL
   [EXISTS_TAC
     `\(q:num) (u:B->real).
         if u = w
         then (\m:complex^2^2.
                 cbd_real_wave c
                   ((fj:num->(B->real)->complex^2^2->complex) q w)
                   ((lambda i j. Cx r * m$i$j):complex^2^2))
         else fj q u` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->real`; `c:real`; `r:real`; `n:num`;
    `fj:num->(B->real)->complex^2^2->complex`;
    `gj:num->(B->real)->complex^2^2->complex`;
    `\y:((B->complex)->complex)^2^2.
        vsum {q | q < n}
             (\q. cbd_arch_pure_tensor (l:B ring)
                    ((fj:num->(B->real)->complex^2^2->complex) q) y)`]
   CBDANN3_WAVE_TENSORS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "nl" ACCEPT_TAC;
      USE_THEN "rl" ACCEPT_TAC;
      USE_THEN "wl" ACCEPT_TAC;
      USE_THEN "cl" ACCEPT_TAC;
      USE_THEN "gj" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!q u. q < n /\ u IN infinite_places (l:B ring)
          ==> smooth_compact_gl2c
                ((gj:num->(B->real)->complex^2^2->complex) q u) /\
              cbd_real_u2_bi_invariant (gj q u)`
  (LABEL_TAC "clg") THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `w:B->real`; `c:real`; `r:real`; `n:num`;
      `fj:num->(B->real)->complex^2^2->complex`]
     CBDANN3_WAVE_FAMILY_CLASS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "r" ACCEPT_TAC;
        USE_THEN "wl" ACCEPT_TAC;
        USE_THEN "cl" ACCEPT_TAC];
      USE_THEN "gj" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q v'. q < n /\ v' IN infinite_places (k:A ring)
           ==> (smooth_compact_gl2c
                  (ITLIST (\u acc. cbd_real_gl2c_conv hm
                             ((fj:num->(B->real)->complex^2^2->complex) q u)
                             acc)
                          (TL ((ws:(A->real)->(B->real)list) v'))
                          (fj q (HD (ws v')))) /\
                cbd_real_u2_bi_invariant
                  (ITLIST (\u acc. cbd_real_gl2c_conv hm (fj q u) acc)
                          (TL (ws v')) (fj q (HD (ws v'))))) /\
               ITLIST (\u acc. cbd_real_gl2c_conv hm
                         ((gj:num->(B->real)->complex^2^2->complex) q u) acc)
                      (TL (ws v')) (gj q (HD (ws v'))) =
               (if v' = v
                then (\m. cbd_real_wave c
                            (ITLIST (\u acc. cbd_real_gl2c_conv hm (fj q u)
                                               acc)
                                    (TL (ws v')) (fj q (HD (ws v'))))
                            ((lambda i j. Cx r * m$i$j):complex^2^2))
                else ITLIST (\u acc. cbd_real_gl2c_conv hm (fj q u) acc)
                            (TL (ws v')) (fj q (HD (ws v'))))`
  (LABEL_TAC "fac") THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `v':A->real`] THEN STRIP_TAC THEN
    USE_THEN "ws" (MP_TAC o SPEC `v':A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `hm:(complex^2^2)measure_space`;
      `v:A->real`; `w:B->real`; `c:real`; `r:real`;
      `ws:(A->real)->(B->real)list`;
      `(fj:num->(B->real)->complex^2^2->complex) q`;
      `(gj:num->(B->real)->complex^2^2->complex) q`; `v':A->real`]
     LSKW_FACTORS) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "haar" ACCEPT_TAC;
      USE_THEN "r" ACCEPT_TAC;
      USE_THEN "v" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "w" ACCEPT_TAC;
      USE_THEN "hd" ACCEPT_TAC;
      USE_THEN "tl" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN
      USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPECL
   [`n:num`; `gj:num->(B->real)->complex^2^2->complex`;
    `ws:(A->real)->(B->real)list`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "clg" ACCEPT_TAC; USE_THEN "ws2" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPECL
   [`n:num`; `fj:num->(B->real)->complex^2^2->complex`;
    `ws:(A->real)->(B->real)list`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "cl" ACCEPT_TAC; USE_THEN "ws2" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`; `Cx c0`; `n:num`;
    `\(q:num) (v':A->real).
        ITLIST (\(u:B->real) (acc:complex^2^2->complex).
                   cbd_real_gl2c_conv hm
                     ((fj:num->(B->real)->complex^2^2->complex) q u) acc)
               (TL ((ws:(A->real)->(B->real)list) v'))
               (fj q (HD (ws v')))`]
   LSKW_WAVE_SCALED_TENSORS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "nk" ACCEPT_TAC;
      USE_THEN "rk" ACCEPT_TAC;
      USE_THEN "v" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`q:num`; `v':A->real`] THEN DISCH_TAC THEN
      USE_THEN "fac" (MP_TAC o SPECL [`q:num`; `v':A->real`]) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN BETA_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN MATCH_MP_TAC CBDANN3_TENSOR_EQ THEN
  X_GEN_TAC `v':A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "fac" (MP_TAC o SPECL [`q:num`; `v':A->real`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_CASES_TAC `(v':A->real) = v` THEN ASM_REWRITE_TAC[]);;

(* The designated partner commutes with the wave operator: an accepted       *)
(* factor over l is a finite sum of pure tensors, since l has more than one  *)
(* infinite place.                                                           *)

let LS_K3_WAVE = prove
 (`!(k:A ring) (l:B ring) h sg (v:A->real) (w:B->real) (c:real) (r:real)
   (pb:((B->complex)->complex)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
     real_infinite_places l = {} /\
     (?iota. arch_algebra_embedding (k,l) h iota) /\
     v IN infinite_places k /\ w IN places_above (k,l) h v /\ &0 < r /\
     pb IN cbd_arch_accepted l
     ==> cbd_split_arch_partner (k,l) h sg (cbd_arch_wave l w c r pb) =
         cbd_arch_wave k v c r (cbd_split_arch_partner (k,l) h sg pb)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "rk") (CONJUNCTS_THEN2 (LABEL_TAC "rl") (CONJUNCTS_THEN2
     (LABEL_TAC "io") (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2
       (LABEL_TAC "w") (CONJUNCTS_THEN2 (LABEL_TAC "r")
         (LABEL_TAC "pb")))))))) THEN
  USE_THEN "cyc" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nk" (el 0 cs) THEN LABEL_TAC "nl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs) THEN
    LABEL_TAC "deg" (MATCH_MP PRIME_GE_2 (el 4 cs))) THEN
  SUBGOAL_THEN `~(?u:B->real. infinite_places (l:B ring) = {u})`
  (LABEL_TAC "two") THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:B->real` (LABEL_TAC "one")) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`]
      LSKW_PLACES_ABOVE_TWO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[places_above; IN_ELIM_THM] THEN
    USE_THEN "one" (fun th -> REWRITE_TAC[th; IN_SING]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "pb" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[cbd_arch_accepted; IN_ELIM_THM]) THEN
  USE_THEN "two" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
    `fj:num->(B->real)->complex^2^2->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "cl") SUBST1_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->real`; `w:B->real`;
    `c:real`; `r:real`; `n:num`;
    `fj:num->(B->real)->complex^2^2->complex`] LSKW_TENSORS_CASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

the_interface := cbd_split_arch_wave_saved_interface;;
type_invention_error := cbd_split_arch_wave_saved_tie;;
