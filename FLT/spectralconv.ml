(* ========================================================================= *)
(* Spectral leaf lemmas for the cusp spectrum of GL2 over the adeles of a    *)
(* number field: right convolution against conjugated right translates,      *)
(* factorizable test functions under left translation by an inverse and      *)
(* their finite sums of two-sided translates by archimedean elements, the    *)
(* extension of right-equivariant linear maps from an invariant submodule,   *)
(* invariant pairings into an irreducible representation, and the type       *)
(* submodules of non-isomorphic irreducible representations.                 *)
(*                                                                           *)
(* Definitions and theorems:                                                 *)
(*   RIGHT_CONV_RIGHT_TRANSLATE_CONJ                                         *)
(*   RIGHT_CONV_RIGHT_CONV_COMP_INV                                          *)
(*   IS_FACTORIZABLE_TEST_FN_COMP_INV_MUL                                    *)
(*   IS_FACTORIZABLE_TEST_FN_SUM_MUL_COMP_MUL_MUL                            *)
(*   is_right_equivariant                                                    *)
(*   RIGHT_EQUIVARIANT_EXTENSION                                             *)
(*   GROUP_MODULE_PAIRING_EQ_ZERO                                            *)
(*   type_submodule                                                          *)
(*   TYPE_SUBMODULE_INTER_EQ_ZERO                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 10 theorems of this file are kept.   *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/representations.ml";;
needs "ANT/ring_of_integers.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/adeles_topology.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/adele_gltopology.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/gl2_unimodular.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/cuspconstituent.ml";;
needs "FLT/cuspspectral.ml";;

(* ------------------------------------------------------------------------- *)
(* Iterated right convolution: convolving right_convolution psi f with h     *)
(* equals convolving psi with right_convolution h (f o inverse); stated      *)
(* pointwise on the carrier (off it the HOL group_mul is unspecified).       *)
(* ------------------------------------------------------------------------- *)

let RIGHT_CONV_RIGHT_CONV_COMP_INV =
  let RESTRICT_COMPACT_456 = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (k:A->bool).
       haar_measure G top m /\ compact_in top k
       ==> k IN measure_sets m /\
           measure_carrier(restrict_measure m k) = k /\
           measure_carrier(restrict_measure m k) IN
             measure_finite(restrict_measure m k) /\
           sigma_finite_measure (restrict_measure m k) /\
           topspace(subtopology top k) = k /\
           (!u. open_in (subtopology top k) u
                ==> u IN measure_sets(restrict_measure m k))`,
    REWRITE_TAC[haar_measure; radon_measure] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `borel_in (top:A topology) k` ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(k:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(k:A->bool) IN measure_finite m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(k:A->bool) SUBSET topspace top` ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL; sigma_finite_measure;
                    TOPSPACE_SUBTOPOLOGY; OPEN_IN_SUBTOPOLOGY] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `{k:A->bool}` THEN
      ASM_REWRITE_TAC[COUNTABLE_SING; UNIONS_1; SING_SUBSET; IN_ELIM_THM;
                      SUBSET_REFL];
      ASM SET_TAC[];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[INTER_SUBSET] THEN
      ASM_SIMP_TAC[BOREL_IN_INTER; OPEN_IMP_BOREL_IN]]) in
  let FUBINI_RESTRICT_456 = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (k1:A->bool)
      (k2:A->bool) (ff:A#A->complex).
       haar_measure G top m /\ second_countable top /\
       compact_in top k1 /\ compact_in top k2 /\
       continuous_map
        (prod_topology (subtopology top k1) (subtopology top k2),euclidean) ff
       ==> measure_integral (restrict_measure m k1)
             (\x. measure_integral (restrict_measure m k2) (\y. ff(x,y))) =
           measure_integral (restrict_measure m k2)
             (\y. measure_integral (restrict_measure m k1) (\x. ff(x,y)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `k1:A->bool`] RESTRICT_COMPACT_456) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `k2:A->bool`] RESTRICT_COMPACT_456) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_integrable
       (prod_measure (restrict_measure (m:A measure_space) k1)
                     (restrict_measure m k2)) (ff:A#A->complex)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
      MAP_EVERY EXISTS_TAC
       [`prod_topology (subtopology top (k1:A->bool)) (subtopology top k2)`;
        `(k1:A->bool) CROSS (k2:A->bool)`] THEN
      ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; SUBSET_REFL; COMPACT_IN_CROSS;
                      COMPACT_IN_SUBTOPOLOGY] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[PROD_MEASURE_RECTANGLE]; ALL_TAC] THEN
      X_GEN_TAC `u:A#A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `{x | x IN (k1:A->bool) CROSS (k2:A->bool) /\ x IN u} = u`
      SUBST1_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
        ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY] THEN SET_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
      MAP_EVERY EXISTS_TAC [`subtopology top (k1:A->bool)`;
                            `subtopology top (k2:A->bool)`] THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`restrict_measure (m:A measure_space) k1`;
                   `restrict_measure (m:A measure_space) k2`;
                   `ff:A#A->complex`] PROD_FUBINI_VECTOR) THEN
    MP_TAC(ISPECL [`restrict_measure (m:A measure_space) k1`;
                   `restrict_measure (m:A measure_space) k2`;
                   `ff:A#A->complex`] PROD_FUBINI_VECTOR_SWAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let INTEGRAL_RESTRICT_456 = prove
   (`!(m:A measure_space) e (h:A->complex).
          e IN measure_sets m /\
          (!x. x IN measure_carrier m /\ ~(x IN e) ==> h x = Cx(&0))
          ==> (measure_integrable (restrict_measure m e) h <=>
               measure_integrable m h) /\
              measure_integral (restrict_measure m e) h = measure_integral m h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable (restrict_measure (m:A measure_space) e)
             (\x. (h:A->complex) x$i) <=>
           measure_real_integrable m (\x. h x$i)) /\
          measure_real_integral (restrict_measure m e) (\x. h x$i) =
          measure_real_integral m (\x. h x$i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN
      MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`;
                     `\x. (h:A->complex) x$i`]
                         MEASURE_REAL_INTEGRAL_RESTRICT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT];
      ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in
  let LEFT_INVARIANT_INTEGRAL_456 = prove
   (`!(G:A group) (m:A measure_space) (a:A) (u:A->complex).
          left_invariant_measure G m /\ a IN group_carrier G
          ==> measure_integral m (\x. u(group_mul G a x)) =
              measure_integral m u`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable (m:A measure_space)
             (\x. (u:A->complex)(group_mul G a x)$i) <=>
           measure_real_integrable m (\x. u x$i)) /\
          measure_real_integral m (\x. (u:A->complex)(group_mul G a x)$i) =
          measure_real_integral m (\x. u x$i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                     `\y:A. (u:A->complex) y$i`]
                    LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[measure_integral; measure_integrable]]) in
  let CONTINUOUS_KERNEL_456 = prove
   (`!(G:A group) (top:A topology) (phi:A->complex) (f:A->complex)
      (h:A->complex) (g:A) (k1:A->bool) (k2:A->bool).
       topological_group G top /\ continuous_map (top,euclidean) phi /\
       continuous_map (top,euclidean) f /\ continuous_map (top,euclidean) h /\
       g IN group_carrier G
       ==> continuous_map
            (prod_topology (subtopology top k1) (subtopology top k2),euclidean)
            (\p:A#A. h(FST p) * phi(group_mul G g (SND p)) *
                     f(group_mul G (group_inv G (FST p)) (SND p)))`,
    let CMUL = prove
     (`!top1 (f:B->complex) (h:B->complex).
            continuous_map (top1,euclidean) f /\
            continuous_map (top1,euclidean) h
            ==> continuous_map (top1,euclidean) (\x. f x * h x)`,
      (* FLT/infinite_adele_mixed.ml *)
      ACCEPT_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN) in
    let COMP = prove
     (`!(top1:B topology) (top2:A topology) (q:B->A) (u:A->complex).
            continuous_map (top1,top2) q /\ continuous_map (top2,euclidean) u
            ==> continuous_map (top1,euclidean) (\x. u(q x))`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\x. (u:A->complex)((q:B->A) x)) = u o q` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM];
           ASM_MESON_TAC[CONTINUOUS_MAP_COMPOSE]]) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    REWRITE_TAC[GSYM SUBTOPOLOGY_CROSS] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    REPEAT(MATCH_MP_TAC CMUL THEN CONJ_TAC) THEN
    MATCH_MP_TAC COMP THEN EXISTS_TAC `top:A topology` THEN
        ASM_REWRITE_TAC[] THEN
    REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL ORELSE
            MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV) THEN
           ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; ETA_AX; CONTINUOUS_MAP_FST;
                    CONTINUOUS_MAP_SND]) in
  let RIGHT_CONV_ITERATE_456 = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (psi:A->complex)
      (f:A->complex) (h:A->complex) (kf:A->bool) (kh:A->bool) (g:A).
       haar_measure G top m /\ second_countable top /\
       continuous_map (top,euclidean) psi /\
       continuous_map (top,euclidean) f /\
       continuous_map (top,euclidean) h /\
       compact_in top kf /\
       (!x. x IN topspace top /\ ~(x IN kf) ==> f x = Cx(&0)) /\
       compact_in top kh /\
       (!x. x IN topspace top /\ ~(x IN kh) ==> h x = Cx(&0)) /\
       g IN group_carrier G
       ==> right_convolution G m (right_convolution G m psi f) h g =
           right_convolution G m psi
             (right_convolution G m h (\x. f(group_inv G x))) g`,
    let EQON = MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:A measure_space) (u:A->complex) v.
        (!x. x IN measure_carrier m ==> u x = v x)
        ==> measure_integral m u = measure_integral m v` in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topological_group (G:A group) top /\
                  left_invariant_measure G (m:A measure_space)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group) /\
                  measure_carrier (m:A measure_space) = group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[topological_group; left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `(kh:A->bool) SUBSET group_carrier G /\
                  (kf:A->bool) SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    SUBGOAL_THEN `compact_in top (group_setmul (G:A group) kh kf)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPACT_IN_GROUP_SETMUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z x. z IN group_carrier G /\ x IN group_carrier G /\
            ~(z IN kh /\ x IN group_setmul (G:A group) kh kf)
            ==> (h:A->complex) z * (psi:A->complex)(group_mul G g x) *
                (f:A->complex)(group_mul G (group_inv G z) x) = Cx(&0)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN ASM_CASES_TAC `(z:A) IN kh` THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(group_mul G (group_inv G z) (x:A) IN kf)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((x:A) IN group_setmul G kh kf)` THEN
        REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [`z:A`; `group_mul G (group_inv G z) (x:A)`] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_INV];
        ALL_TAC] THEN
      SUBGOAL_THEN `(f:A->complex)(group_mul G (group_inv G z) x) = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    REWRITE_TAC[right_convolution] THEN BETA_TAC THEN
    (* LHS to the iterated integral of the kernel *)
    SUBGOAL_THEN
     `measure_integral m
       (\z. measure_integral m
             (\x. (psi:A->complex)(group_mul G (group_mul G g z) x) *
                  (f:A->complex) x) * (h:A->complex) z) =
      measure_integral (m:A measure_space)
       (\z. measure_integral m
             (\x. h z * psi(group_mul G g x) *
                 f(group_mul G (group_inv G z) x)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A` THEN
      DISCH_TAC THEN REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
      GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `z:A`;
                     `\x. (psi:A->complex)(group_mul G g x) *
                          (f:A->complex)(group_mul G (group_inv G z) x)`]
                    LEFT_INVARIANT_INTEGRAL_456) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN BETA_TAC THEN
      MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV];
      ALL_TAC] THEN
    (* RHS to the other iterated integral *)
    SUBGOAL_THEN
     `measure_integral m
       (\x. (psi:A->complex)(group_mul G g x) *
            measure_integral m
             (\z. (h:A->complex)(group_mul G x z) *
                  (f:A->complex)(group_inv G z))) =
      measure_integral (m:A measure_space)
       (\x. measure_integral m
             (\z. h z * psi(group_mul G g x) *
                 f(group_mul G (group_inv G z) x)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
      DISCH_TAC THEN
      ONCE_REWRITE_TAC[COMPLEX_RING
       `(a:complex) * b * c = b * a * c`] THEN
      REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `x:A`;
                     `\z. (h:A->complex) z *
                          (f:A->complex)(group_mul G (group_inv G z) x)`]
                    LEFT_INVARIANT_INTEGRAL_456) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN BETA_TAC THEN
      MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A` THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                   GROUP_MUL_RID; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_setmul (G:A group) kh kf IN measure_sets m /\
      (kh:A->bool) IN measure_sets m /\
      measure_carrier(restrict_measure (m:A measure_space) kh) = kh /\
      measure_carrier(restrict_measure m (group_setmul G kh kf)) =
      group_setmul G kh kf`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RESTRICT_COMPACT_456]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; `kh:A->bool`;
      `group_setmul (G:A group) kh kf`;
      `\p:A#A. (h:A->complex)(FST p) * (psi:A->complex)(group_mul G g (SND p)) *
               (f:A->complex)(group_mul G (group_inv G (FST p)) (SND p))`]
     FUBINI_RESTRICT_456) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_KERNEL_456 THEN
         ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
    MATCH_MP_TAC(MESON[] `(a:complex) = c /\ b = d ==> c = d ==> a = b`) THEN
    CONJ_TAC THEN MATCH_MP_TAC EQ_TRANS THENL
     [EXISTS_TAC
       `measure_integral (m:A measure_space)
         (\z. measure_integral (restrict_measure m (group_setmul G kh kf))
               (\x. (h:A->complex) z * (psi:A->complex)(group_mul G g x) *
                    (f:A->complex)(group_mul G (group_inv G z) x)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A` THEN
        DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL
         [`m:A measure_space`; `group_setmul (G:A group) kh kf`;
          `\x. (h:A->complex) z * (psi:A->complex)(group_mul G g x) *
               (f:A->complex)(group_mul G (group_inv G z) x)`]
                   INTEGRAL_RESTRICT_456) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])];
        CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL
         [`m:A measure_space`; `kh:A->bool`;
          `\z. measure_integral (restrict_measure m (group_setmul G kh kf))
                (\x. (h:A->complex) z * (psi:A->complex)(group_mul G g x) *
                     (f:A->complex)(group_mul G (group_inv G z) x))`]
                         INTEGRAL_RESTRICT_456) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
          BETA_TAC THEN REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
          SUBGOAL_THEN `(h:A->complex) z = Cx(&0)` SUBST1_TAC THENL
           [ASM_MESON_TAC[]; REWRITE_TAC[COMPLEX_MUL_LZERO]];
          DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])]];
      EXISTS_TAC
       `measure_integral (m:A measure_space)
         (\x. measure_integral (restrict_measure m kh)
               (\z. (h:A->complex) z * (psi:A->complex)(group_mul G g x) *
                    (f:A->complex)(group_mul G (group_inv G z) x)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
        DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL
         [`m:A measure_space`; `kh:A->bool`;
          `\z. (h:A->complex) z * (psi:A->complex)(group_mul G g x) *
               (f:A->complex)(group_mul G (group_inv G z) x)`]
                   INTEGRAL_RESTRICT_456) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])];
        CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL
         [`m:A measure_space`; `group_setmul (G:A group) kh kf`;
          `\x. measure_integral (restrict_measure m kh)
                (\z. (h:A->complex) z * (psi:A->complex)(group_mul G g x) *
                     (f:A->complex)(group_mul G (group_inv G z) x))`]
                         INTEGRAL_RESTRICT_456) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
          BETA_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
          EXISTS_TAC
           `measure_integral (restrict_measure (m:A measure_space) kh)
             (\z. Cx(&0) * (h:A->complex) z *
                 (psi:A->complex)(group_mul G g x) *
                  (f:A->complex)(group_mul G (group_inv G z) x))` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
            X_GEN_TAC `z:A` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
            REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; COMPLEX_MUL_LZERO]];
          DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])]]]) in
  prove
   (`!(k:A ring)
      (m:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
         measure_space) psi f h g.
       number_field k /\
       haar_measure (general_linear_group (adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m /\
       continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        psi /\
       continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        f /\
       compact_in (general_linear_topology (adele_ring k) (adele_topology k))
        (general_linear_topology (adele_ring k) (adele_topology k) closure_of
         {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
              ~(f x = Cx(&0))}) /\
       continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        h /\
       compact_in (general_linear_topology (adele_ring k) (adele_topology k))
        (general_linear_topology (adele_ring k) (adele_topology k) closure_of
         {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
              ~(h x = Cx(&0))}) /\
       g IN group_carrier(general_linear_group(adele_ring k))
       ==> right_convolution (general_linear_group(adele_ring k)) m
             (right_convolution (general_linear_group(adele_ring k)) m psi f)
             h g =
           right_convolution (general_linear_group(adele_ring k)) m psi
             (right_convolution (general_linear_group(adele_ring k)) m h
                (\x. f(group_inv (general_linear_group(adele_ring k)) x)))
             g`,
    let VAN = prove
     (`!(top:B topology) (u:B->complex) (c:B->bool).
          topspace top = c
          ==> !x. x IN topspace top /\
                  ~(x IN top closure_of {x | x IN c /\ ~(u x = Cx(&0))})
                  ==> u x = Cx(&0)`,
      REPEAT STRIP_TAC THEN ASM_CASES_TAC `(u:B->complex) x = Cx(&0)` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `~((x:B) IN top closure_of {x | x IN c /\
           ~((u:B->complex) x = Cx(&0))})` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`top:B topology`;
                     `{x | x IN c /\ ~((u:B->complex) x = Cx(&0))}`]
                    CLOSURE_OF_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[]) in
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RIGHT_CONV_ITERATE_456 THEN
    EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology k)
                :((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                 topology` THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_topology (adele_ring k) (adele_topology k) closure_of
       {x | x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
            ~((f:((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                  ->complex) x = Cx(&0))}`;
      `general_linear_topology (adele_ring k) (adele_topology k) closure_of
       {x | x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
            ~((h:((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                  ->complex) x = Cx(&0))}`] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY] THEN
    CONJ_TAC THEN MATCH_MP_TAC VAN THEN
    ASM_SMT_TAC[haar_measure; topological_group]);;

(* ------------------------------------------------------------------------- *)
(* Helpers for translates of factorizable test functions: the explicit       *)
(* matrix product over the infinite adeles, archimedean test families under  *)
(* homeomorphic maps, and archimedean test factors under left                *)
(* multiplication.                                                           *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_RING_MATRIX_MUL_EXPLICIT = prove
 (`!(l:B ring) (M:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2
                  ->((B->complex)->complex)^2^2).
     (!a h. M a h =
            (lambda i j. RESTRICTION (complex_embeddings l)
               (\e. (a$i$1) e * (h$1$j) e + (a$i$2) e * (h$2$j) e)))
     ==> !a h. ring_matrix (infinite_adele_ring l) a /\
               ring_matrix (infinite_adele_ring l) h
               ==> ring_matrix_mul (infinite_adele_ring l) a h = M a h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; ring_matrix_mul] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; ARITH] THEN
  REWRITE_TAC[infinite_adele_ring; SUBRING_GENERATED; PRODUCT_RING] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; RESTRICTION; FUN_EQ_THM; BETA_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;
