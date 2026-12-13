(* ========================================================================= *)
(* The leaf lemmas of the separation of tables (Langlands-Tunnell): the six  *)
(* statements that the file FLT/cbd_cmp_tables.ml (CMP_SEP_TABLES)           *)
(* uses and does not prove.                                                  *)
(*                                                                           *)
(* CMP_CLASS_ARCH_MULTIPLICATIVE: the character ch of a nonzero class space  *)
(*   is multiplicative for the convolution of archimedean factors. With a    *)
(*   member v, a point g0 with v g0 not 0 and ps y = v(g0 * emb y), the      *)
(*   identity cbd_arch_conv k fa v = ch fa * v says that the right           *)
(*   convolution of ps with fa is ch fa * ps; the iterated right convolution *)
(*   is the right convolution with the convolution of the factors (Fubini on *)
(*   compact sets for the Haar measure of GL2 of the infinite adeles:        *)
(*   RIGHT_CONVOLUTION_ITERATE, the local lemmas of FLT/spectralconv.ml      *)
(*   made global).                                                           *)
(* CMP_CLASS_ARCH_FLAT: ch(flat fa) = cnj(ch fa). The level unit of fa acts  *)
(*   on v by c * ch fa (STF_LEVEL_UNIT); its flat has the unit factorization *)
(*   of the level unit of the flat of fa (the local groups of a level are    *)
(*   subgroups of integral elements), so it acts by c * ch(flat fa); the     *)
(*   adjoint identity STF_CLASS_ADJOINT and STF_CLASS_POSITIVE give the      *)
(*   claim.                                                                  *)
(* CMP_TABLE_TRIVIAL_KTYPE: over a field without real places the class space *)
(*   of a spherical table is the class space of the trivial K-type: a member *)
(*   is reproduced by a bi-invariant factor, so it is invariant under the    *)
(*   images at the places of the row isometries of determinant 1, and the    *)
(*   K-type of a nonzero class space is 1 on them.                           *)
(* CMPT_FLAT_ACCEPTED: the flat of an accepted factor of l is accepted (the  *)
(*   algebra: STFC_ARCH_FLAT_ALGEBRA; the bi-invariance; the tensors by      *)
(*   LS_K3_PARTNER_FLAT in the split kind; in the real kind l has one        *)
(*   infinite place).                                                        *)
(* CMPT_PART_FLAT: the designated partner of the flat is the flat of the     *)
(*   partner (split kind: LS_K3_PARTNER_FLAT, l has more than one infinite   *)
(*   place; real kind: CR_ARCH_PARTNER_FLAT).                                *)
(* CMPT_CENTRAL_LOWER: for a nonzero class space over k of a norm character  *)
(*   xc and a prime Q of l outside the primes above s, with p the prime of k *)
(*   below Q and f the residue degree: b(p) pow f = N(Q) * xil(det(hecke_    *)
(*   generator l Q)) and N(Q) = N(p) EXP f. Here b(p) = N(p) * xc(det(hecke_ *)
(*   generator k p)), xil = xc o idelic_norm, the idelic norm of a prime     *)
(*   idele at Q is an idele at p of valuation f (IDELIC_NORM_PRIME_IDELE_    *)
(*   RESIDUE_DEGREE), and xc is unramified at p because the scalar matrices  *)
(*   of the local units at p lie in the level.                               *)
(*                                                                           *)
(* The first section has general lemmas without prefix. No new constant, no  *)
(* axiom. The loads run with                                                 *)
(* type_invention_error off (restored at the end); the numeral priority is   *)
(* pinned after the needs lines and the interface is restored at the end.    *)
(*                                                                           *)
(* The file uses CR_ARCH_PARTNER_FLAT (FLT/cbd_real_partner.ml);             *)
(* LS_K3_PARTNER_FLAT (FLT/cbd_split_arch_accepted.ml); STF_CLASS_POSITIVE,  *)
(* STF_CLASS_ADJOINT (FLT/cbd_stf_operator.ml).                              *)
(* ========================================================================= *)

let cbd_cmp_tables_leaves_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
(* Test functions, unit factorizations, levels and their local groups.       *)
(* Convolutions of pure tensors and flats.                                   *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
(* The embedding of GL2 of the infinite adeles into GL2 of the adeles is     *)
(* continuous.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_gps_unit.ml";;
(* The place C over R in adelic form, and the designated partner at that     *)
(* place (CR_ARCH_PARTNER_FLAT, the fields of the real kind, the idele       *)
(* norm of an archimedean determinant).                                      *)
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
(* LS_K3_PARTNER_FLAT.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_split_arch_accepted.ml";;
(* STF_CLASS_POSITIVE, STF_CLASS_ADJOINT.                                    *)
type_invention_error := false;;
needs "FLT/cbd_stf_operator.ml";;
type_invention_error := true;;

let cbd_cmp_tables_leaves_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Type abbreviations for the quotations of this file (removed at its end):  *)
(* the adeles, the matrices of GL2 of the adeles and of the infinite adeles, *)
(* the tables, over k:A ring (..k) and over l:B ring (..l).                  *)

new_type_abbrev("cmpt2_adk",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("cmpt2_adl",
 `:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;
new_type_abbrev("cmpt2_fak",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("cmpt2_glk",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("cmpt2_gik",`:((A->complex)->complex)^2^2`);;
new_type_abbrev("cmpt2_gil",`:((B->complex)->complex)^2^2`);;
new_type_abbrev("cmpt2_tbk",
 `:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
   ((A->real)->complex^2^2->complex)#
   ((((A->complex)->complex)^2^2->complex)->complex)`);;

(* ========================================================================= *)
(* General lemmas (no prefix).                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Iterated right convolution for a Haar measure on a second countable       *)
(* group (Fubini on compact sets): the local lemmas of FLT/                  *)
(* spectralconv.ml (inside RIGHT_CONV_RIGHT_CONV_COMP_INV) made global, with *)
(* the variables phi, ff, g renamed.                                         *)
(* ------------------------------------------------------------------------- *)

let HAAR_RESTRICT_COMPACT_MEASURE = prove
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
    ASM_SIMP_TAC[BOREL_IN_INTER; OPEN_IMP_BOREL_IN]]);;

let HAAR_FUBINI_RESTRICT_COMPACT = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (k1:A->bool)
    (k2:A->bool) (fq:A#A->complex).
     haar_measure G top m /\ second_countable top /\
     compact_in top k1 /\ compact_in top k2 /\
     continuous_map
      (prod_topology (subtopology top k1) (subtopology top k2),euclidean) fq
     ==> measure_integral (restrict_measure m k1)
           (\x. measure_integral (restrict_measure m k2) (\y. fq(x,y))) =
         measure_integral (restrict_measure m k2)
           (\y. measure_integral (restrict_measure m k1) (\x. fq(x,y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `k1:A->bool`] HAAR_RESTRICT_COMPACT_MEASURE) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `k2:A->bool`] HAAR_RESTRICT_COMPACT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_integrable
     (prod_measure (restrict_measure (m:A measure_space) k1)
                   (restrict_measure m k2)) (fq:A#A->complex)`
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
                 `fq:A#A->complex`] PROD_FUBINI_VECTOR) THEN
  MP_TAC(ISPECL [`restrict_measure (m:A measure_space) k1`;
                 `restrict_measure (m:A measure_space) k2`;
                 `fq:A#A->complex`] PROD_FUBINI_VECTOR_SWAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MEASURE_INTEGRAL_RESTRICT_VANISHING_OUTSIDE = prove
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
    ASM_REWRITE_TAC[measure_integrable; measure_integral]]);;

let LEFT_INVARIANT_MEASURE_INTEGRAL_COMPLEX = prove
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
    ASM_REWRITE_TAC[measure_integral; measure_integrable]]);;

let CONTINUOUS_MAP_CONVOLUTION_KERNEL = prove
 (`!(G:A group) (top:A topology) (ps1:A->complex) (f:A->complex)
    (h:A->complex) (g1:A) (k1:A->bool) (k2:A->bool).
     topological_group G top /\ continuous_map (top,euclidean) ps1 /\
     continuous_map (top,euclidean) f /\ continuous_map (top,euclidean) h /\
     g1 IN group_carrier G
     ==> continuous_map
          (prod_topology (subtopology top k1) (subtopology top k2),euclidean)
          (\p:A#A. h(FST p) * ps1(group_mul G g1 (SND p)) *
                   f(group_mul G (group_inv G (FST p)) (SND p)))`,
  let CMUL = prove
   (`!top1 (f:B->complex) (h:B->complex).
          continuous_map (top1,euclidean) f /\
          continuous_map (top1,euclidean) h
          ==> continuous_map (top1,euclidean) (\x. f x * h x)`,
    (* FLT/infinite_adele_mixed.ml *)
    ACCEPT_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN) in
  let COMP = prove
   (`!(top1:B topology) (tp2:A topology) (q:B->A) (u:A->complex).
          continuous_map (top1,tp2) q /\ continuous_map (tp2,euclidean) u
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
                  CONTINUOUS_MAP_SND]);;

let RIGHT_CONVOLUTION_ITERATE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (psi:A->complex)
    (f:A->complex) (h:A->complex) (kf:A->bool) (kh:A->bool) (g1:A).
     haar_measure G top m /\ second_countable top /\
     continuous_map (top,euclidean) psi /\
     continuous_map (top,euclidean) f /\
     continuous_map (top,euclidean) h /\
     compact_in top kf /\
     (!x. x IN topspace top /\ ~(x IN kf) ==> f x = Cx(&0)) /\
     compact_in top kh /\
     (!x. x IN topspace top /\ ~(x IN kh) ==> h x = Cx(&0)) /\
     g1 IN group_carrier G
     ==> right_convolution G m (right_convolution G m psi f) h g1 =
         right_convolution G m psi
           (right_convolution G m h (\x. f(group_inv G x))) g1`,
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
          ==> (h:A->complex) z * (psi:A->complex)(group_mul G g1 x) *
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
           (\x. (psi:A->complex)(group_mul G (group_mul G g1 z) x) *
                (f:A->complex) x) * (h:A->complex) z) =
    measure_integral (m:A measure_space)
     (\z. measure_integral m
           (\x. h z * psi(group_mul G g1 x) *
               f(group_mul G (group_inv G z) x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A` THEN
    DISCH_TAC THEN REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `z:A`;
                   `\x. (psi:A->complex)(group_mul G g1 x) *
                        (f:A->complex)(group_mul G (group_inv G z) x)`]
                  LEFT_INVARIANT_MEASURE_INTEGRAL_COMPLEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN BETA_TAC THEN
    MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV];
    ALL_TAC] THEN
  (* RHS to the other iterated integral *)
  SUBGOAL_THEN
   `measure_integral m
     (\x. (psi:A->complex)(group_mul G g1 x) *
          measure_integral m
           (\z. (h:A->complex)(group_mul G x z) *
                (f:A->complex)(group_inv G z))) =
    measure_integral (m:A measure_space)
     (\x. measure_integral m
           (\z. h z * psi(group_mul G g1 x) *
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
                  LEFT_INVARIANT_MEASURE_INTEGRAL_COMPLEX) THEN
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
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HAAR_RESTRICT_COMPACT_MEASURE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `kh:A->bool`;
    `group_setmul (G:A group) kh kf`;
    `\p:A#A. (h:A->complex)(FST p) * (psi:A->complex)(group_mul G g1 (SND p)) *
             (f:A->complex)(group_mul G (group_inv G (FST p)) (SND p))`]
   HAAR_FUBINI_RESTRICT_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_CONVOLUTION_KERNEL THEN
       ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
  MATCH_MP_TAC(MESON[] `(a:complex) = c /\ b = d ==> c = d ==> a = b`) THEN
  CONJ_TAC THEN MATCH_MP_TAC EQ_TRANS THENL
   [EXISTS_TAC
     `measure_integral (m:A measure_space)
       (\z. measure_integral (restrict_measure m (group_setmul G kh kf))
             (\x. (h:A->complex) z * (psi:A->complex)(group_mul G g1 x) *
                  (f:A->complex)(group_mul G (group_inv G z) x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A` THEN
      DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`m:A measure_space`; `group_setmul (G:A group) kh kf`;
        `\x. (h:A->complex) z * (psi:A->complex)(group_mul G g1 x) *
             (f:A->complex)(group_mul G (group_inv G z) x)`]
                 MEASURE_INTEGRAL_RESTRICT_VANISHING_OUTSIDE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])];
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`m:A measure_space`; `kh:A->bool`;
        `\z. measure_integral (restrict_measure m (group_setmul G kh kf))
              (\x. (h:A->complex) z * (psi:A->complex)(group_mul G g1 x) *
                   (f:A->complex)(group_mul G (group_inv G z) x))`]
                       MEASURE_INTEGRAL_RESTRICT_VANISHING_OUTSIDE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
        BETA_TAC THEN REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
        SUBGOAL_THEN `(h:A->complex) z = Cx(&0)` SUBST1_TAC THENL
         [ASM_MESON_TAC[]; REWRITE_TAC[COMPLEX_MUL_LZERO]];
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])]];
    EXISTS_TAC
     `measure_integral (m:A measure_space)
       (\x. measure_integral (restrict_measure m kh)
             (\z. (h:A->complex) z * (psi:A->complex)(group_mul G g1 x) *
                  (f:A->complex)(group_mul G (group_inv G z) x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
      DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`m:A measure_space`; `kh:A->bool`;
        `\z. (h:A->complex) z * (psi:A->complex)(group_mul G g1 x) *
             (f:A->complex)(group_mul G (group_inv G z) x)`]
                 MEASURE_INTEGRAL_RESTRICT_VANISHING_OUTSIDE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])];
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`m:A measure_space`; `group_setmul (G:A group) kh kf`;
        `\x. measure_integral (restrict_measure m kh)
              (\z. (h:A->complex) z * (psi:A->complex)(group_mul G g1 x) *
                   (f:A->complex)(group_mul G (group_inv G z) x))`]
                       MEASURE_INTEGRAL_RESTRICT_VANISHING_OUTSIDE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
        BETA_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC
         `measure_integral (restrict_measure (m:A measure_space) kh)
           (\z. Cx(&0) * (h:A->complex) z *
               (psi:A->complex)(group_mul G g1 x) *
                (f:A->complex)(group_mul G (group_inv G z) x))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC EQON THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
          X_GEN_TAC `z:A` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
          REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; COMPLEX_MUL_LZERO]];
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])]]]);;

(* ------------------------------------------------------------------------- *)
(* The idelic norm of a prime idele at Q is an idele with infinite part 1,   *)
(* components 1 at the primes other than the prime P below Q, and valuation  *)
(* the residue degree of Q at P (FINITE_IDELIC_NORM_VALUATION).              *)
(* ------------------------------------------------------------------------- *)

let IDELIC_NORM_PRIME_IDELE_RESIDUE_DEGREE = prove
 (`!k:A ring l:B ring h P Q y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        y IN group_carrier(unit_group(adele_ring l)) /\
        FST y = ring_1(infinite_adele_ring l) /\
        (!Q'. prime_ideal (ring_of_integers l) Q' /\ ~(Q' = {ring_0 l}) /\
              ~(Q' = Q)
              ==> SND y Q' =
                  ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers l) Q'))) /\
        finite_adele_valuation (ring_of_integers l) Q (SND y) = &1
        ==> idelic_norm (k,l) h y IN group_carrier(unit_group(adele_ring k)) /\
            FST(idelic_norm (k,l) h y) = ring_1(infinite_adele_ring k) /\
            (!P'. prime_ideal (ring_of_integers k) P' /\ ~(P' = {ring_0 k}) /\
                  ~(P' = P)
                  ==> SND(idelic_norm (k,l) h y) P' =
                      ring_1(fraction_ring(adic_completion_ring
                                            (ring_of_integers k) P'))) /\
            finite_adele_valuation (ring_of_integers k) P
             (SND(idelic_norm (k,l) h y)) =
            &(residue_degree (ring_of_integers k,ring_of_integers l) h Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ dedekind_domain(ring_of_integers(l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers (l:B ring)))
      (SND(y:((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `y IN group_carrier(unit_group(adele_ring (l:B ring)))` THEN
    SPEC_TAC(`y:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`,
             `y:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; UNIT_GROUP; IN_ELIM_THM; adele_ring;
                RING_UNIT_PROD_RING] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q'. prime_ideal (ring_of_integers l) Q' /\ IMAGE (h:A->B) P SUBSET Q'
         ==> ~(Q' = {ring_0 l})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                   `Q':B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[idelic_norm; infinite_idelic_norm;
                    INFINITE_ADELE_RING] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `em:A->complex` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CPRODUCT_EQ_1 THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; complex_embeddings;
                                          IN_ELIM_THM];
    X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[idelic_norm; finite_idelic_norm; SND] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Q':B->bool = Q)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                     `Q:B->bool`]
        RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':A->bool`;
                     `Q:B->bool`]
        RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Q' = {ring_0(l:B ring)})` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P':A->bool`;
                     `Q':B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ALGEBRA_NORM_1 THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':A->bool`;
                   `Q':B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[idelic_norm; SND] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `SND(y:((B->complex)->complex)#
                          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`;
                   `P:A->bool`] FINITE_IDELIC_NORM_VALUATION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `isum {Q' | prime_ideal (ring_of_integers l) Q' /\
                 IMAGE (h:A->B) P SUBSET Q'}
           (\Q'. if Q' = Q
                 then &(residue_degree
                         (ring_of_integers k,ring_of_integers l) h Q)
                 else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `Q':B->bool = Q` THENL
       [ASM_REWRITE_TAC[INT_MUL_RID]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `finite_adele_valuation (ring_of_integers l) Q'
         (SND(y:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool))) = &0`
      (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q':B->bool`]
        FINITE_ADELE_VALUATION_1) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS] THEN
      REWRITE_TAC[finite_adele_valuation; FINITE_ADELE_RING] THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
      REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Bi-invariant factors at infinity, the character condition at a place,     *)
(* the matrices of GL2 of the infinite adeles whose components are row       *)
(* isometries.                                                               *)
(* ------------------------------------------------------------------------- *)

(* A bi-invariant factor is invariant under left multiplication by the image *)
(* at a place of a row isometry of determinant 1.                            *)

let ARCH_BI_INVARIANT_LEFT_INCL = prove
 (`!(k:A ring) fa w m (y:cmpt2_gik).
     arch_bi_invariant k fa /\ w IN infinite_places k /\
     m IN arch_row_isometry0 k w /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> fa(ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w m) y) = fa y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`y:cmpt2_gik`; `arch_inf_gl_incl_at (k:A ring) w m`;
    `group_id(general_linear_group(infinite_adele_ring (k:A ring)))
     :cmpt2_gik`]) THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL; SPM_K3_INCL_ISO; GROUP_ID;
               COMPLEX_ROW_ISOMETRY_INFINITE_ADELE_GL_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM STFC_GL_MUL] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_MUL_RID THEN MATCH_MP_TAC GROUP_MUL THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL]);;

(* The character condition at a place reads the character at the row         *)
(* isometries of determinant 1 only.                                         *)

let HAS_ARCH_CHARACTER_AT0_EQ = prove
 (`!(k:A ring) w c1 c2 (f:cmpt2_glk->complex).
     (!m. m IN arch_row_isometry0 k w ==> c1 m = c2 m)
     ==> (has_arch_character_at0 k w c1 f <=>
          has_arch_character_at0 k w c2 f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN
  DISCH_TAC THEN REWRITE_TAC[has_arch_character_at0] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> ((p ==> q) <=> (p ==> r))`) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:complex^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* The determinant of a 2 x 2 complex matrix (the local lemma det2 of        *)
(* FLT/archsplitorbit.ml).                                                   *)

let CMPT2_COMPLEX_DET_2 = prove
 (`!m:complex^2^2. ring_matrix_det complex_ring m =
                   m$1$1 * m$2$2 - m$1$2 * m$2$1`,
  GEN_TAC THEN REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
  SIMP_TAC[RING_DET_NUMSEG_2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; VECTOR_SUB]);;

(* The elements of GL2 of the infinite adeles whose components at the        *)
(* complex embeddings are row isometries: inverses, and the norm of the      *)
(* determinant.                                                              *)

let INFINITE_ADELE_GL_ROW_ISOMETRY_INV = prove
 (`!(k:A ring) (m:cmpt2_gik).
     m IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!e. e IN complex_embeddings k
          ==> complex_row_isometry ((lambda i j. (m$i$j) e):complex^2^2))
     ==> group_inv (general_linear_group(infinite_adele_ring k)) m IN
         group_carrier(general_linear_group(infinite_adele_ring k)) /\
         (!e. e IN complex_embeddings k
              ==> complex_row_isometry
                   ((lambda i j.
                      ((group_inv
                         (general_linear_group(infinite_adele_ring k)) m)
                       $i$j) e):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL;
              CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`; `complex_ring`;
    `\z:(A->complex)->complex. z (e:A->complex)`; `m:cmpt2_gik`]
   RING_MATRIX_MAP_INV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC COMPLEX_ROW_ISOMETRY_INV THEN
  REWRITE_TAC[GSYM INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN ASM_SIMP_TAC[]);;

let INFINITE_IDELE_NORM_DET_ROW_ISOMETRY = prove
 (`!(k:A ring) (m:cmpt2_gik).
     m IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!e. e IN complex_embeddings k
          ==> complex_row_isometry ((lambda i j. (m$i$j) e):complex^2^2))
     ==> infinite_idele_norm k
           (ring_matrix_det (infinite_adele_ring k) m) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP]) THEN
  ASM_SIMP_TAC[INFINITE_IDELE_NORM_DET_MAT2] THEN
  MATCH_MP_TAC PRODUCT_EQ_1 THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[complex_row_isometry; CMPT2_COMPLEX_DET_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]);;

(* The flat of a bi-invariant factor is bi-invariant.                        *)

let ARCH_BI_INVARIANT_FLAT = prove
 (`!(k:A ring) md (fa:cmpt2_gik->complex).
     number_field k /\ arch_bi_invariant k fa
     ==> arch_bi_invariant k
          (\y. if y IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
               then cnj(fa(group_inv
                      (general_linear_group(infinite_adele_ring k)) y)) *
                    Cx(infinite_idele_norm k
                         (ring_matrix_det (infinite_adele_ring k) y)
                       rpow (--md))
               else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:cmpt2_gik`; `m1:cmpt2_gik`; `m2:cmpt2_gik`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (k:A ring))
      (m1:cmpt2_gik) (y:cmpt2_gik):cmpt2_gik IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (k:A ring))
      (ring_matrix_mul (infinite_adele_ring k)
         (m1:cmpt2_gik) (y:cmpt2_gik):cmpt2_gik)
      (m2:cmpt2_gik):cmpt2_gik IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m1:cmpt2_gik`]
    INFINITE_ADELE_GL_ROW_ISOMETRY_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `m2:cmpt2_gik`]
    INFINITE_ADELE_GL_ROW_ISOMETRY_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `infinite_idele_norm (k:A ring)
      (ring_matrix_det (infinite_adele_ring k) (m1:cmpt2_gik)) = &1 /\
    infinite_idele_norm k
      (ring_matrix_det (infinite_adele_ring k) (m2:cmpt2_gik)) = &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INFINITE_IDELE_NORM_DET_ROW_ISOMETRY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`; t]
                               IN_GENERAL_LINEAR_GROUP))
   [`m1:cmpt2_gik`; `y:cmpt2_gik`; `m2:cmpt2_gik`;
    `ring_matrix_mul (infinite_adele_ring (k:A ring))
       (m1:cmpt2_gik) (y:cmpt2_gik):cmpt2_gik`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN
    SUBGOAL_THEN
     `group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
        (ring_matrix_mul (infinite_adele_ring k)
           (ring_matrix_mul (infinite_adele_ring k)
              (m1:cmpt2_gik) (y:cmpt2_gik):cmpt2_gik)
           (m2:cmpt2_gik):cmpt2_gik) =
      ring_matrix_mul (infinite_adele_ring k)
        (ring_matrix_mul (infinite_adele_ring k)
           (group_inv (general_linear_group(infinite_adele_ring k)) m2)
           (group_inv (general_linear_group(infinite_adele_ring k)) y)
         :cmpt2_gik)
        (group_inv (general_linear_group(infinite_adele_ring k)) m1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM STFC_GL_MUL] THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV];
      ALL_TAC] THEN
    UNDISCH_TAC `arch_bi_invariant (k:A ring) (fa:cmpt2_gik->complex)` THEN
    REWRITE_TAC[arch_bi_invariant] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; INFINITE_IDELE_NORM_MUL;
                 REAL_MUL_LID; REAL_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Prime ideles and local characters of a character of the ideles.           *)
(* ------------------------------------------------------------------------- *)

(* The determinant of the Hecke generator at P is the uniformizer idele at P *)
(* (HECKE_GENERATOR_DET_UNIFORMIZER of FLT/cuspdescent.ml, a file            *)
(* outside the closure of this one, with its proof): a unit idele with       *)
(* infinite part 1, components 1 at the other primes and valuation 1 at P.   *)

let CMPT2_HECKE_GENERATOR_DET = prove
 (`!(k:A ring) (P:A->bool).
       number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k})
       ==> ring_matrix_det (adele_ring k) (hecke_generator k P) =
           (ring_1(infinite_adele_ring k),
            RESTRICTION {Q:A->bool | prime_ideal (ring_of_integers k) Q /\
                            ~(Q = {ring_0 k})}
              (\Q:A->bool.
                 if Q = P
                 then finite_adele_map (ring_of_integers k,k) I
                       (@w. w IN ring_carrier(ring_of_integers k) /\
                            ~(w = ring_0 k) /\
                            dedekind_valuation (ring_of_integers k,k) I P w =
                            &1) P
                 else ring_1(fraction_ring(adic_completion_ring
                            (ring_of_integers k) Q))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
  REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(hecke_generator (k:A ring) P)$1$1 IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(hecke_generator (k:A ring) P)$1$2 = ring_0(adele_ring k) /\
    (hecke_generator k P)$2$1 = ring_0(adele_ring k) /\
    (hecke_generator k P)$2$2 = ring_1(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
             LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
                finite_adele_splice; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_SUB_RZERO] THEN
  SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
           LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
  REWRITE_TAC[PAIR_EQ; finite_adele_splice;
              FINITE_ADELE_RING; RESTRICTION_EXTENSION;
              CONJUNCT1 RING_OF_INTEGERS] THEN
  SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[]);;

let HECKE_GENERATOR_DET_PRIME_IDELE = prove
 (`!(k:A ring) (P:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0 k})
     ==> ring_matrix_det (adele_ring k) (hecke_generator k P) IN
         group_carrier(unit_group(adele_ring k)) /\
         FST(ring_matrix_det (adele_ring k) (hecke_generator k P)) =
         ring_1(infinite_adele_ring k) /\
         (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
              ~(Q = P)
              ==> SND(ring_matrix_det (adele_ring k) (hecke_generator k P))
                    Q =
                  ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) Q))) /\
         finite_adele_valuation (ring_of_integers k) P
           (SND(ring_matrix_det (adele_ring k) (hecke_generator k P))) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[CMPT2_HECKE_GENERATOR_DET] THEN REWRITE_TAC[FST; SND] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR_CHOICE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC
   `w = @w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
              dedekind_valuation (ring_of_integers k,k) I P w = &1` THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `finite_adele_valuation (ring_of_integers k) P
      (finite_adele_map (ring_of_integers k,k) I (w:A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_ADELE_VALUATION_EQ_COMPONENT THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    ASM_SIMP_TAC[FINITE_ADELE_VALUATION_MAP; RING_OF_INTEGERS]]);;

(* The scalar matrix of the local idele of an element t of the completion at *)
(* p is the embedded diagonal matrix of t (the lemma CBDREG3_EMBED_SCALAR of *)
(* the file FLT/cbd_reg_eigen.ml of the Iwahori operators, with its          *)
(* proof), and the local idele of a unit is a unit idele.                    *)

let FINITE_GL_EMBEDDING_LOCAL_SCALAR = prove
 (`!(k:A ring) (p:A->bool) (t:(num->A->bool)#(num->A->bool)->bool).
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) p
           (ring_mat2 t
             (ring_0 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p)))
             (ring_0 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p)))
             t)) =
        ring_matrix_scalar (adele_ring k)
         (ring_1(infinite_adele_ring k),
          RESTRICTION
           {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
           (\Q. if Q = p then t
                else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) Q))))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; finite_gl_embedding;
           local_gl_embedding; ring_matrix_scalar; ring_mat2; LAMBDA_BETA;
           ARITH] THEN
  REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
              finite_adele_splice; RESTRICTION_EXTENSION;
              CONJUNCT1 RING_OF_INTEGERS] THEN
  SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[]);;

let LOCAL_IDELE_UNIT = prove
 (`!(k:A ring) (p:A->bool) (t:(num->A->bool)#(num->A->bool)->bool).
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0 k}) /\
     ring_unit (fraction_ring
                 (adic_completion_ring (ring_of_integers k) p)) t
     ==> ring_unit (adele_ring k)
          (ring_1(infinite_adele_ring k),
           RESTRICTION
            {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
            (\Q. if Q = p then t
                 else ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers k) Q))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(INST_TYPE [`:2`,`:N`] IN_GENERAL_LINEAR_GROUP_SCALAR)] THEN
  REWRITE_TAC[GSYM FINITE_GL_EMBEDDING_LOCAL_SCALAR] THEN
  MATCH_MP_TAC(CONJUNCT2(SPEC `k:A ring` ADELE_GL2_EMBEDDINGS_IN)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_NORM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0]);;

(* A unit of the completion at p of valuation 0 is a unit of the completed   *)
(* ring of integers (HIGHER_UNITS_AT_FINITE_ADELE_VALUATION on its local     *)
(* idele).                                                                   *)

let HIGHER_UNITS_AT_VALUATION_ZERO = prove
 (`!(k:A ring) (p:A->bool) (t:(num->A->bool)#(num->A->bool)->bool).
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0 k}) /\
     ring_unit (fraction_ring
                 (adic_completion_ring (ring_of_integers k) p)) t /\
     dedekind_valuation
      (adic_completion_ring (ring_of_integers k) p,
       fraction_ring(adic_completion_ring (ring_of_integers k) p))
      (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
      (ideal_generated (adic_completion_ring (ring_of_integers k) p)
        (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))
      t = &0
     ==> t IN higher_units_at (ring_of_integers k) p 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`;
                 `t:(num->A->bool)#(num->A->bool)->bool`]
    LOCAL_IDELE_UNIT) THEN
  ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `p:A->bool`; `0`;
    `RESTRICTION
      {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\ ~(Q = {ring_0 k})}
      (\Q. if Q = p then (t:(num->A->bool)#(num->A->bool)->bool)
           else ring_1(fraction_ring
                  (adic_completion_ring (ring_of_integers k) Q)))`]
    HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; finite_adele_valuation]);;

(* The local character at p of a character that is unramified at p, on a     *)
(* unit t of the completion of valuation n: the n-th power of its value on   *)
(* a unit u0 of valuation 1.                                                 *)

let HECKE_LOCAL_CHARACTER_POW = prove
 (`!(k:A ring) xc (p:A->bool) (u0:(num->A->bool)#(num->A->bool)->bool).
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0 k}) /\ hecke_character k xc /\
     hecke_unramified_at k xc p /\
     ring_unit (fraction_ring
                 (adic_completion_ring (ring_of_integers k) p)) u0 /\
     dedekind_valuation
      (adic_completion_ring (ring_of_integers k) p,
       fraction_ring(adic_completion_ring (ring_of_integers k) p))
      (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
      (ideal_generated (adic_completion_ring (ring_of_integers k) p)
        (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))
      u0 = &1
     ==> !n t. ring_unit (fraction_ring
                 (adic_completion_ring (ring_of_integers k) p)) t /\
               dedekind_valuation
                (adic_completion_ring (ring_of_integers k) p,
                 fraction_ring(adic_completion_ring (ring_of_integers k) p))
                (ring_fractionate
                  (adic_completion_ring (ring_of_integers k) p)
                  {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) p) a})
                (ideal_generated
                  (adic_completion_ring (ring_of_integers k) p)
                  (IMAGE (adic_completion_ring_map (ring_of_integers k) p)
                         p))
                t = &n
               ==> hecke_local_character k xc p t =
                   hecke_local_character k xc p u0 pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:cmpt2_adk->complex`; `p:A->bool`]
    HECKE_LOCAL_CHARACTER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_homomorphism; UNIT_GROUP_COMPLEX_RING] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `kp = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`
  THEN
  ABBREV_TAC
   `lv = dedekind_valuation
          (adic_completion_ring (ring_of_integers (k:A ring)) p,
           (kp:((num->A->bool)#(num->A->bool)->bool)ring))
          (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
            {a | ring_regular
                  (adic_completion_ring (ring_of_integers k) p) a})
          (ideal_generated (adic_completion_ring (ring_of_integers k) p)
            (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))`
  THEN
  SUBGOAL_THEN `field (kp:((num->A->bool)#(num->A->bool)->bool)ring)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u0:(num->A->bool)#(num->A->bool)->bool) IN ring_carrier kp /\
    ~(u0 = ring_0 kp)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  INDUCT_TAC THEN X_GEN_TAC `t:(num->A->bool)#(num->A->bool)->bool` THEN
  STRIP_TAC THENL
   [REWRITE_TAC[complex_pow] THEN
    UNDISCH_TAC `hecke_unramified_at (k:A ring) xc p` THEN
    REWRITE_TAC[hecke_unramified_at] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HIGHER_UNITS_AT_VALUATION_ZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:(num->A->bool)#(num->A->bool)->bool) IN ring_carrier kp /\
    ~(t = ring_0 kp)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit kp
     (ring_div kp (t:(num->A->bool)#(num->A->bool)->bool) u0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(lv:((num->A->bool)#(num->A->bool)->bool)->int)
      (ring_div kp (t:(num->A->bool)#(num->A->bool)->bool) u0) = &n`
  ASSUME_TAC THENL
   [EXPAND_TAC "lv" THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers (k:A ring)) p`;
      `kp:((num->A->bool)#(num->A->bool)->bool)ring`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) p)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}`;
      `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) p)
        (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p)`;
      `t:(num->A->bool)#(num->A->bool)->bool`;
      `u0:(num->A->bool)#(num->A->bool)->bool`] DEDEKIND_VALUATION_DIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:(num->A->bool)#(num->A->bool)->bool) =
    ring_mul kp (ring_div kp t u0) u0`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[complex_pow] THEN REWRITE_TAC[COMPLEX_MUL_SYM]);;

(* A character of the ideles on a prime idele at p (infinite part 1,         *)
(* components 1 at the other primes) is the local character at its           *)
(* component at p, which is a unit of the completion (after the proof of     *)
(* HECKE_UNRAMIFIED_PRIME_IDELE of the file FLT/cbd_cmp_sep_n.ml).           *)

let HECKE_CHARACTER_PRIME_IDELE = prove
 (`!(k:A ring) (xc:cmpt2_adk->complex) p z.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     z IN group_carrier(unit_group(adele_ring k)) /\
     FST z = ring_1(infinite_adele_ring k) /\
     (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
          ~(q = p)
          ==> SND z q =
              ring_1(fraction_ring
                      (adic_completion_ring (ring_of_integers k) q)))
     ==> xc z = hecke_local_character k xc p (SND z p) /\
         ring_unit (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p))
                   (SND z p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "one" (last ths)) THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers (k:A ring)))
              (SND(z:cmpt2_adk))`
  MP_TAC THENL
   [UNDISCH_TAC
     `(z:cmpt2_adk) IN group_carrier(unit_group(adele_ring (k:A ring)))` THEN
    SPEC_TAC(`z:cmpt2_adk`,`z:cmpt2_adk`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; UNIT_GROUP; IN_ELIM_THM; adele_ring;
                RING_UNIT_PROD_RING] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM; RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unit")) (K ALL_TAC)) THEN
  CONJ_TAC THENL
   [ALL_TAC; USE_THEN "unit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[hecke_local_character] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(SMT[PAIR; PAIR_EQ]
   `FST (z:C#D) = a /\ SND z = b ==> z = (a,b)`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[RESTRICTION_UNIQUE] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN USE_THEN "one" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The flat of a factor at infinity in its two forms.                        *)
(* ========================================================================= *)

(* The flat written with the norm of the infinite ideles (the interface) is  *)
(* the flat written with the idele norm of the embedded determinant          *)
(* (FLT/cbd_stf_convolution.ml).                                             *)

let CMPT2_ARCH_FLAT_NORM_FORM = prove
 (`!(k:A ring) md (fa:cmpt2_gik->complex).
     number_field k
     ==> (\y. if y IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then cnj(fa(group_inv
                     (general_linear_group(infinite_adele_ring k)) y)) *
                   Cx(infinite_idele_norm k
                        (ring_matrix_det (infinite_adele_ring k) y)
                      rpow (--md))
              else Cx(&0)) =
         (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then cnj(fa(group_inv
                     (general_linear_group(infinite_adele_ring k)) x)) *
                   Cx(idele_norm k
                        (ring_matrix_det (adele_ring k)
                           (arch_gl_embedding k x)) rpow --md)
              else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `y:cmpt2_gik` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP]) THEN
  ASM_SIMP_TAC[IDELE_NORM_DET_ARCH_GL_EMBEDDING]);;

let CMPT2_ARCH_FLAT_ALGEBRA = prove
 (`!(k:A ring) md (fa:cmpt2_gik->complex).
     number_field k /\ fa IN cbd_arch_algebra k (cbd_ktypes k)
     ==> (\y. if y IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then cnj(fa(group_inv
                     (general_linear_group(infinite_adele_ring k)) y)) *
                   Cx(infinite_idele_norm k
                        (ring_matrix_det (infinite_adele_ring k) y)
                      rpow (--md))
              else Cx(&0)) IN cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CMPT2_ARCH_FLAT_NORM_FORM] THEN
  MATCH_MP_TAC STFC_ARCH_FLAT_ALGEBRA THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Leaf 1: the character of a nonzero class space is multiplicative for the  *)
(* convolution of archimedean factors (CMP_CLASS_ARCH_MULTIPLICATIVE).       *)
(* ========================================================================= *)

(* A nonzero class space has a member that does not vanish at some point of  *)
(* GL2 of the adeles.                                                        *)

let CMPT2_CLASS_NONZERO_POINT = prove
 (`!(k:A ring) s0 xc lev s chis ev chi chv.
     ~(cbd_class_space k s0 xc lev s chis (ev,chi,chv) SUBSET
       {(\z. Cx(&0))})
     ==> ?v g0. v IN cbd_class_space k s0 xc lev s chis (ev,chi,chv) /\
                g0 IN group_carrier(general_linear_group(adele_ring k)) /\
                ~(v g0 = Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:cmpt2_glk->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?g0:cmpt2_glk. ~((v:cmpt2_glk->complex) g0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((v:cmpt2_glk->complex) = (\z. Cx(&0)))` THEN
    ASM_REWRITE_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`v:cmpt2_glk->complex`; `g0:cmpt2_glk`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  ASM_MESON_TAC[]);;

(* The right convolution of a translate of a function on GL2 of the adeles   *)
(* along the embedding of GL2 of the infinite adeles is cbd_arch_conv.       *)

let CMPT2_ARCH_CONV_RIGHT_CONVOLUTION = prove
 (`!(k:A ring) (v:cmpt2_glk->complex) g0 fa y.
     number_field k /\
     g0 IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> right_convolution (general_linear_group(infinite_adele_ring k))
           (arch_haar_gl2 k)
           (\y. v(ring_matrix_mul (adele_ring k) g0 (arch_gl_embedding k y)))
           fa y =
         cbd_arch_conv k fa v
           (ring_matrix_mul (adele_ring k) g0 (arch_gl_embedding k y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFC_HAAR_ARCH) THEN
  MP_TAC(ISPEC `k:A ring` ADELE_GL2_GROUP_FRAME_EMBEDDINGS) THEN
  REWRITE_TAC[group_frame; group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              STFC_GL_MUL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) g0
      (arch_gl_embedding k (y:cmpt2_gik)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[right_convolution; cbd_arch_conv; STFC_GL_MUL] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:cmpt2_gik` THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `arch_gl_embedding (k:A ring)
      (ring_matrix_mul (infinite_adele_ring k) y (x:cmpt2_gik)) =
    ring_matrix_mul (adele_ring k) (arch_gl_embedding k y)
                                   (arch_gl_embedding k x)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[]);;

let CMP_CLASS_ARCH_MULTIPLICATIVE = prove
 (`!(k:A ring) alpha beta s0 xc lev s ev chi chv fa1 fa2.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s lev /\
     ~(cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,chv) SUBSET
       {(\z. Cx(&0))}) /\
     fa1 IN cbd_arch_algebra k (cbd_ktypes k) /\
     fa2 IN cbd_arch_algebra k (cbd_ktypes k) /\
     cbd_arch_convolution k fa1 fa2 IN cbd_arch_algebra k (cbd_ktypes k)
     ==> chv(cbd_arch_convolution k fa1 fa2) = chv fa1 * chv fa2`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CMPT2_CLASS_NONZERO_POINT) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:cmpt2_glk->complex`
   (X_CHOOSE_THEN `g0:cmpt2_glk` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  SUBGOAL_THEN
   `is_arch_test_factor (k:A ring) fa1 /\ is_arch_test_factor k fa2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[STF_ARCH_ALGEBRA_TEST_FACTOR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:cmpt2_glk->complex`; `g0:cmpt2_glk`]
    GPSU_TRANSLATE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fa1:cmpt2_gik->complex`]
    IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c1:cmpt2_gik->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `fa2:cmpt2_gik->complex`]
    IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c2:cmpt2_gik->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFC_HAAR_ARCH) THEN
  SUBGOAL_THEN
   `second_countable
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(cmpt2_gik)topology)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 REWRITE_RULE[topological_ring]
                   TOPOLOGICAL_RING_INFINITE_ADELE_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `arch_gl_embedding (k:A ring)
      (group_id(general_linear_group(infinite_adele_ring k)):cmpt2_gik) =
    group_id(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` ADELE_GL2_GROUP_FRAME_EMBEDDINGS) THEN
    REWRITE_TAC[group_frame; group_homomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `gi = general_linear_group(infinite_adele_ring (k:A ring))
         :(cmpt2_gik)group` THEN
  ABBREV_TAC
   `ps = \y:cmpt2_gik. (v:cmpt2_glk->complex)
           (ring_matrix_mul (adele_ring k) g0 (arch_gl_embedding k y))` THEN
  SUBGOAL_THEN `(ps:cmpt2_gik->complex) (group_id gi) = v (g0:cmpt2_glk)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM STFC_GL_MUL] THEN MATCH_MP_TAC GROUP_MUL_RID THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!fa y. fa IN cbd_arch_algebra (k:A ring) (cbd_ktypes k) /\
           y IN group_carrier gi
           ==> right_convolution gi (arch_haar_gl2 k) ps fa y =
               chv fa * (ps:cmpt2_gik->complex) y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:cmpt2_glk->complex`; `g0:cmpt2_glk`;
      `fa:cmpt2_gik->complex`; `y:cmpt2_gik`]
     CMPT2_ARCH_CONV_RIGHT_CONVOLUTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "ps" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!fa y. fa IN cbd_arch_algebra (k:A ring) (cbd_ktypes k) /\
           y IN group_carrier gi
           ==> measure_integral (arch_haar_gl2 k)
                 (\x. ps(group_mul gi y x) * fa x) =
               chv fa * (ps:cmpt2_gik->complex) y`
  (LABEL_TAC "k2") THENL
   [FIRST_ASSUM(fun th ->
      ACCEPT_TAC(REWRITE_RULE[right_convolution] th));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:cmpt2_gik.
        x IN group_carrier gi
        ==> right_convolution gi (arch_haar_gl2 (k:A ring)) fa1
              (\z. fa2(group_inv gi z)) x =
            cbd_arch_convolution k fa1 fa2 x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:cmpt2_gik` THEN DISCH_TAC THEN
    REWRITE_TAC[right_convolution; cbd_arch_convolution] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`gi:(cmpt2_gik)group`; `arch_haar_gl2 (k:A ring)`; `x:cmpt2_gik`;
      `\y:cmpt2_gik. (fa1:cmpt2_gik->complex) y *
                     (fa2:cmpt2_gik->complex)
                       (ring_matrix_mul (infinite_adele_ring (k:A ring))
                          (group_inv (gi:(cmpt2_gik)group) y)
                          (x:cmpt2_gik))`]
     LEFT_INVARIANT_MEASURE_INTEGRAL_COMPLEX) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:cmpt2_gik` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `(ring_matrix_mul (infinite_adele_ring (k:A ring))
       :cmpt2_gik->cmpt2_gik->cmpt2_gik) = group_mul gi`
    SUBST1_TAC THENL
     [EXPAND_TAC "gi" THEN REWRITE_TAC[STFC_GL_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RID; GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_convolution gi (arch_haar_gl2 (k:A ring))
      (right_convolution gi (arch_haar_gl2 k) ps fa2) fa1 (group_id gi) =
    chv fa2 * chv fa1 * (ps:cmpt2_gik->complex) (group_id gi)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [right_convolution] THEN
    TRANS_TAC EQ_TRANS
     `measure_integral (arch_haar_gl2 (k:A ring))
       (\x:cmpt2_gik. chv (fa2:cmpt2_gik->complex) *
                      (ps:cmpt2_gik->complex)
                        (group_mul gi (group_id gi) x) * fa1 x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:cmpt2_gik` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_ID] THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC];
      REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_convolution gi (arch_haar_gl2 (k:A ring)) ps
      (right_convolution gi (arch_haar_gl2 k) fa1
         (\z. fa2(group_inv gi z))) (group_id gi) =
    chv (cbd_arch_convolution k fa1 fa2) *
    (ps:cmpt2_gik->complex) (group_id gi)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [right_convolution] THEN
    TRANS_TAC EQ_TRANS
     `measure_integral (arch_haar_gl2 (k:A ring))
       (\x:cmpt2_gik. (ps:cmpt2_gik->complex)
                        (group_mul gi (group_id gi) x) *
                      cbd_arch_convolution k fa1 fa2 x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:cmpt2_gik` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      USE_THEN "k2" (MP_TAC o SPECL
       [`cbd_arch_convolution (k:A ring) fa1 fa2`;
        `group_id gi:cmpt2_gik`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gi:(cmpt2_gik)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(cmpt2_gik)topology`;
    `arch_haar_gl2 (k:A ring)`; `ps:cmpt2_gik->complex`;
    `fa2:cmpt2_gik->complex`; `fa1:cmpt2_gik->complex`;
    `c2:cmpt2_gik->bool`; `c1:cmpt2_gik->bool`; `group_id gi:cmpt2_gik`]
   RIGHT_CONVOLUTION_ITERATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ID; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~((v:cmpt2_glk->complex) g0 = Cx(&0))` THEN
  SPEC_TAC(`(v:cmpt2_glk->complex) g0`,`w:complex`) THEN
  SPEC_TAC(`(chv:(cmpt2_gik->complex)->complex)
              (cbd_arch_convolution (k:A ring) fa1 fa2)`,`c:complex`) THEN
  SPEC_TAC(`(chv:(cmpt2_gik->complex)->complex) fa1`,`a:complex`) THEN
  SPEC_TAC(`(chv:(cmpt2_gik->complex)->complex) fa2`,`b:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* Leaf 3: the class space of a spherical table over a field without real    *)
(* places is the class space of the trivial K-type                           *)
(* (CMP_TABLE_TRIVIAL_KTYPE).                                                *)
(* ========================================================================= *)

(* cbd_arch_conv k fa v for a bi-invariant fa is invariant under right       *)
(* multiplication by the image at a place of a row isometry of               *)
(* determinant 1 (left invariance of the Haar measure at infinity).          *)

let CMPT2_ARCH_CONV_RIGHT_INCL = prove
 (`!(k:A ring) fa (v:cmpt2_glk->complex) w m z.
     number_field k /\ arch_bi_invariant k fa /\ w IN infinite_places k /\
     m IN arch_row_isometry0 k w /\
     z IN group_carrier(general_linear_group(adele_ring k))
     ==> cbd_arch_conv k fa v
           (ring_matrix_mul (adele_ring k) z (arch_gl_incl_at k w m)) =
         cbd_arch_conv k fa v z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFC_HAAR_ARCH) THEN
  MP_TAC(ISPEC `k:A ring` ADELE_GL2_GROUP_FRAME_EMBEDDINGS) THEN
  REWRITE_TAC[group_frame; group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              STFC_GL_MUL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `arch_inf_gl_incl_at (k:A ring) w m IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM GPSU_ARCH_GL_EMBEDDING_INCL] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) z
      (arch_gl_embedding k (arch_inf_gl_incl_at k w m)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_arch_conv] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):(cmpt2_gik)group`;
    `arch_haar_gl2 (k:A ring)`; `arch_inf_gl_incl_at (k:A ring) w m`;
    `\y:cmpt2_gik. (v:cmpt2_glk->complex)
                     (ring_matrix_mul (adele_ring k) z
                        (arch_gl_embedding k y)) * fa y`]
   LEFT_INVARIANT_MEASURE_INTEGRAL_COMPLEX) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  ASM_REWRITE_TAC[STFC_GL_MUL] THEN
  X_GEN_TAC `y:cmpt2_gik` THEN DISCH_TAC THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN
    SUBGOAL_THEN
     `arch_gl_embedding (k:A ring)
        (ring_matrix_mul (infinite_adele_ring k)
           (arch_inf_gl_incl_at k w m) (y:cmpt2_gik)) =
      ring_matrix_mul (adele_ring k)
        (arch_gl_embedding k (arch_inf_gl_incl_at k w m))
        (arch_gl_embedding k y)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_ASSOC THEN
    ASM_SIMP_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ARCH_BI_INVARIANT_LEFT_INCL THEN
    ASM_REWRITE_TAC[]]);;

(* A member of a class space is reproduced by an element of the algebra with *)
(* a nonzero character value.                                                *)

let CMPT2_REPRODUCE = prove
 (`!(k:A ring) (v:cmpt2_glk->complex) chv fa z.
     cbd_arch_conv k fa v = (\x. chv fa * v x) /\ ~(chv fa = Cx(&0))
     ==> v z = inv(chv fa) * cbd_arch_conv k fa v z`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  BETA_TAC THEN
  SPEC_TAC(`(v:cmpt2_glk->complex) z`,`b:complex`) THEN
  SPEC_TAC(`(chv:(cmpt2_gik->complex)->complex) fa`,`a:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let CMP_TABLE_TRIVIAL_KTYPE = prove
 (`!(k:A ring) alpha beta s0 xc lev s ev chi chv.
     number_field k /\ real_infinite_places k = {} /\
     is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s lev /\
     ~(cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,chv) SUBSET
       {(\z. Cx(&0))}) /\
     cbd_table_spherical k (cbd_ktypes k) (ev,chi,chv)
     ==> cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,chv) =
         cbd_class_space k s0 xc lev s (cbd_ktypes k)
           (ev,cbd_weight_type k (&0),chv)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_table_spherical; cbd_arch_accepted; IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `fa:cmpt2_gik->complex`
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CMPT2_CLASS_NONZERO_POINT) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:cmpt2_glk->complex`
   (X_CHOOSE_THEN `g0:cmpt2_glk` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  SUBGOAL_THEN
   `!w m. w IN infinite_places (k:A ring) /\ m IN arch_row_isometry0 k w
          ==> (chi:(A->real)->complex^2^2->complex) w m = Cx(&1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(m:complex^2^2) IN arch_row_isometry0 (k:A ring) w` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
    REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(v:cmpt2_glk->complex) IN
      cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) (ev,chi,chv)` THEN
    REWRITE_TAC[cbd_class_space; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `w:A->real` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[has_arch_character_at0; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:complex^2^2`; `g0:cmpt2_glk`]) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    SUBGOAL_THEN
     `(v:cmpt2_glk->complex)
        (ring_matrix_mul (adele_ring (k:A ring)) g0
           (arch_gl_incl_at k w m)) = v g0`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `inv((chv:(cmpt2_gik->complex)->complex) fa) *
        cbd_arch_conv (k:A ring) fa (v:cmpt2_glk->complex)
          (ring_matrix_mul (adele_ring k) g0 (arch_gl_incl_at k w m))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CMPT2_REPRODUCE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `inv((chv:(cmpt2_gik->complex)->complex) fa) *
        cbd_arch_conv (k:A ring) fa (v:cmpt2_glk->complex) g0` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN MATCH_MP_TAC CMPT2_ARCH_CONV_RIGHT_INCL THEN
        ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC CMPT2_REPRODUCE THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `~((v:cmpt2_glk->complex) g0 = Cx(&0))` THEN
    SPEC_TAC(`(v:cmpt2_glk->complex) g0`,`b:complex`) THEN
    SPEC_TAC(`(chi:(A->real)->complex^2^2->complex) w m`,`a:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w (f:cmpt2_glk->complex).
        w IN infinite_places (k:A ring)
        ==> (has_arch_character_at0 k w
               ((chi:(A->real)->complex^2^2->complex) w) f <=>
             has_arch_character_at0 k w (cbd_weight_type k (&0) w) f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_ARCH_CHARACTER_AT0_EQ THEN
    X_GEN_TAC `m:complex^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[cbd_weight_type; NOT_IN_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; cbd_class_space; IN_ELIM_THM] THEN
  X_GEN_TAC `f:cmpt2_glk->complex` THEN
  MATCH_MP_TAC(TAUT `(b <=> b') ==> (a /\ b /\ c <=> a /\ b' /\ c)`) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Leaf 2: on a nonzero class space the character of the flat of a factor    *)
(* is the conjugate of the character of the factor (CMP_CLASS_ARCH_FLAT).    *)
(* ========================================================================= *)

(* The members of a class space vanish off GL2 of the adeles, are right      *)
(* invariant under the level group and continuous.                           *)

let CBD_CLASS_SPACE_INVARIANT = prove
 (`!(k:A ring) d xc lev s chis tb f.
     f IN cbd_class_space k d xc lev s chis tb
     ==> (!z. ~(z IN group_carrier(general_linear_group(adele_ring k)))
              ==> f z = Cx(&0)) /\
         (!z x. z IN group_carrier(general_linear_group(adele_ring k)) /\
                x IN lev
                ==> f(ring_matrix_mul (adele_ring k) z x) = f z) /\
         continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) f`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_class_space; IN_ELIM_THM;
              production_pins_of; isotypic_cusp_form_at] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* Scalars out of the integrals of the pairing.                              *)

let CMPT2_INTEGRAL_SCALARS = prove
 (`!(m:A measure_space) (v:A->complex) (q:A->complex) a b.
     measure_integral m (\x. (a * v x) * cnj(v x) * q x) =
     a * measure_integral m (\x. v x * cnj(v x) * q x) /\
     measure_integral m (\x. v x * cnj(b * v x) * q x) =
     cnj b * measure_integral m (\x. v x * cnj(v x) * q x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  CONJ_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN REWRITE_TAC[CNJ_MUL] THEN
  CONV_TAC COMPLEX_RING);;

(* A unit factorization reads its components at the primes of its set only.  *)

let CMPT2_UNIT_FACT_COMPONENTS_EQ = prove
 (`!(k:A ring) s f fa fq fs fs'.
     is_unit_factorization k s f fa fq fs /\ (!p. p IN s ==> fs' p = fs p)
     ==> is_unit_factorization k s f fa fq fs'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!gb:(cmpt2_fak)^2^2.
        cproduct s (\p. (fs':(A->bool)->
                          ((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
                        p (lambda i j. (gb$i$j) p)) =
        cproduct s (\p. (fs:(A->bool)->
                          ((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
                        p (lambda i j. (gb$i$j) p))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

(* The flat of the indicator of the local group of a level at a prime of s   *)
(* is the indicator: the local group is a subgroup of integral elements,     *)
(* whose determinants have idele norm 1.                                     *)

let CMPT2_LEVEL_COMPONENT_FLAT = prove
 (`!(k:A ring) s (lev:cmpt2_glk->bool) md p x.
     number_field k /\ cbd_level k s lev /\ p IN s
     ==> (if x IN group_carrier
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p)))
          then cnj(if group_inv
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) p)))
                        x IN IMAGE (local_at k p) lev
                   then Cx(&1) else Cx(&0)) *
               Cx(idele_norm k
                    (ring_matrix_det (adele_ring k)
                       (finite_gl_embedding k
                          (local_gl_embedding (ring_of_integers k) p x)))
                  rpow --md)
          else Cx(&0)) =
         (if x IN IMAGE (local_at k p) lev then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers (k:A ring)) p /\
    ~(p = {ring_0(ring_of_integers k)}) /\ ~(p = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `lev:cmpt2_glk->bool`;
                   `p:A->bool`] STF_LEVEL_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `lev:cmpt2_glk->bool`;
                 `p:A->bool`] STF_LEVEL_LOCAL_IMAGE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `gp = general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
         :(((num->A->bool)#(num->A->bool)->bool)^2^2)group` THEN
  ABBREV_TAC `hp = IMAGE (local_at (k:A ring) p) (lev:cmpt2_glk->bool)` THEN
  SUBGOAL_THEN
   `!y:((num->A->bool)#(num->A->bool)->bool)^2^2.
        y IN hp
        ==> y IN group_carrier gp /\ group_inv gp y IN hp /\
            idele_norm (k:A ring)
              (ring_matrix_det (adele_ring k)
                 (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) p y))) = &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ASM_MESON_TAC[IN_SUBGROUP_INV];
      MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STFC_LOCAL_NORM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      UNDISCH_TAC `(y:((num->A->bool)#(num->A->bool)->bool)^2^2) IN hp` THEN
      EXPAND_TAC "hp" THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:cmpt2_glk` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_LEVEL_LOCAL_AT_INTEGRAL THEN
      MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `lev:cmpt2_glk->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:((num->A->bool)#(num->A->bool)->bool)^2^2) IN hp` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
      `x:((num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[CNJ_CX; RPOW_ONE; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(group_inv gp (x:((num->A->bool)#(num->A->bool)->bool)^2^2) IN hp)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `group_inv gp (x:((num->A->bool)#(num->A->bool)->bool)^2^2)`) THEN
    ASM_SIMP_TAC[GROUP_INV_INV];
    ASM_REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO]]);;

let CMP_CLASS_ARCH_FLAT = prove
 (`!(k:A ring) alpha beta s0 xc md lev s ev chi chv fa.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
     ~(cbd_class_space k s0 xc lev s (cbd_ktypes k) (ev,chi,chv) SUBSET
       {(\z. Cx(&0))}) /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\
     (\y. if y IN group_carrier(general_linear_group(infinite_adele_ring k))
          then cnj(fa(group_inv
                 (general_linear_group(infinite_adele_ring k)) y)) *
               Cx(infinite_idele_norm k
                    (ring_matrix_det (infinite_adele_ring k) y)
                  rpow (--md))
          else Cx(&0)) IN cbd_arch_algebra k (cbd_ktypes k)
     ==> chv (\y. if y IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                  then cnj(fa(group_inv
                         (general_linear_group(infinite_adele_ring k)) y)) *
                       Cx(infinite_idele_norm k
                            (ring_matrix_det (infinite_adele_ring k) y)
                          rpow (--md))
                  else Cx(&0)) = cnj(chv fa)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CMPT2_CLASS_NONZERO_POINT) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:cmpt2_glk->complex`
   (X_CHOOSE_THEN `g0:cmpt2_glk` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP CBD_CLASS_SPACE_INVARIANT) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE (s:(A->bool)->bool) /\
    (!p. p IN s ==> prime_ideal (ring_of_integers (k:A ring)) p /\
                    ~(p = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s lev` THEN
    REWRITE_TAC[cbd_level] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `md:real`; `fa:cmpt2_gik->complex`]
   CMPT2_ARCH_FLAT_NORM_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ABBREV_TAC
   `fl = \y:cmpt2_gik.
           if y IN group_carrier
                    (general_linear_group(infinite_adele_ring (k:A ring)))
           then cnj(fa(group_inv
                  (general_linear_group(infinite_adele_ring k)) y)) *
                Cx(infinite_idele_norm k
                     (ring_matrix_det (infinite_adele_ring k) y)
                   rpow (--md))
           else Cx(&0)` THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `lev:cmpt2_glk->bool`]
    STF_LEVEL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lu"))) THEN
  SUBGOAL_THEN
   `!fb. fb IN cbd_arch_algebra (k:A ring) (cbd_ktypes k)
         ==> conv_op k (cbd_level_unit k lev fb) (v:cmpt2_glk->complex) =
             (\x. (Cx c * chv fb) * v x)`
  (LABEL_TAC "ca") THENL
   [X_GEN_TAC `fb:cmpt2_gik->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cmpt2_glk` THEN
    ASM_CASES_TAC
     `(x:cmpt2_glk) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    THENL
     [USE_THEN "lu" (MP_TAC o SPECL
       [`fb:cmpt2_gik->complex`; `v:cmpt2_glk->complex`; `x:cmpt2_glk`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[COMPLEX_MUL_ASSOC];
      REWRITE_TAC[conv_op] THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:cmpt2_glk->bool`; `xc:cmpt2_adk->complex`;
    `lev:cmpt2_glk->bool`; `s:(A->bool)->bool`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `chv:(cmpt2_gik->complex)->complex`; `s:(A->bool)->bool`;
    `\(p:A->bool) (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
        if x IN IMAGE (local_at (k:A ring) p) (lev:cmpt2_glk->bool)
        then Cx(&1) else Cx(&0)`;
    `v:cmpt2_glk->complex`] STF_CLASS_ARCH_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:cmpt2_glk->complex` (LABEL_TAC "tf")) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `lev:cmpt2_glk->bool`;
                 `fl:cmpt2_gik->complex`] STF_LEVEL_UNIT_PURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ff1:(cmpt2_fak)^2^2->complex` (LABEL_TAC "f1") o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `lev:cmpt2_glk->bool`;
                 `fa:cmpt2_gik->complex`] STF_LEVEL_UNIT_PURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ff0:(cmpt2_fak)^2^2->complex` (LABEL_TAC "f0") o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `md:real`;
    `cbd_level_unit (k:A ring) lev (fa:cmpt2_gik->complex)`;
    `fa:cmpt2_gik->complex`; `ff0:(cmpt2_fak)^2^2->complex`;
    `\(p:A->bool) (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
        if x IN IMAGE (local_at (k:A ring) p) (lev:cmpt2_glk->bool)
        then Cx(&1) else Cx(&0)`] STFC_FLAT_UNIT_FACTORIZATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ff2:(cmpt2_fak)^2^2->complex` MP_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC
   `\(p:A->bool) (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
        if x IN IMAGE (local_at (k:A ring) p) (lev:cmpt2_glk->bool)
        then Cx(&1) else Cx(&0)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] CMPT2_UNIT_FACT_COMPONENTS_EQ)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CMPT2_LEVEL_COMPONENT_FLAT THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "f2")] THEN
  SUBGOAL_THEN
   `conv_op (k:A ring)
      (spectrum_flat k md (cbd_level_unit k lev (fa:cmpt2_gik->complex)))
      (v:cmpt2_glk->complex) =
    (\x. (Cx c * chv (fl:cmpt2_gik->complex)) * v x)`
  (LABEL_TAC "cc") THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cmpt2_glk` THEN
    ASM_CASES_TAC
     `(x:cmpt2_glk) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    THENL
     [TRANS_TAC EQ_TRANS
       `conv_op (k:A ring) (cbd_level_unit k lev (fl:cmpt2_gik->complex))
          (v:cmpt2_glk->complex) x` THEN
      CONJ_TAC THENL
       [USE_THEN "tf" (MP_TAC o SPECL
         [`cbd_level_unit (k:A ring) lev (fl:cmpt2_gik->complex)`;
          `fl:cmpt2_gik->complex`; `ff1:(cmpt2_fak)^2^2->complex`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `x:cmpt2_glk`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN
        USE_THEN "tf" (MP_TAC o SPECL
         [`spectrum_flat (k:A ring) md
             (cbd_level_unit k lev (fa:cmpt2_gik->complex))`;
          `fl:cmpt2_gik->complex`; `ff2:(cmpt2_fak)^2^2->complex`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `x:cmpt2_glk`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN ACCEPT_TAC;
        USE_THEN "ca" (MP_TAC o SPEC `fl:cmpt2_gik->complex`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      REWRITE_TAC[conv_op] THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:cmpt2_glk->bool`;
    `xc:cmpt2_adk->complex`; `md:real`; `lev:cmpt2_glk->bool`;
    `s:(A->bool)->bool`; `s:(A->bool)->bool`;
    `(ev,chi,chv):cmpt2_tbk`; `(ev,chi,chv):cmpt2_tbk`;
    `cbd_level_unit (k:A ring) lev (fa:cmpt2_gik->complex)`;
    `v:cmpt2_glk->complex`; `v:cmpt2_glk->complex`] STF_CLASS_ADJOINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_LEVEL_UNIT_TEST_FN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ca" (MP_TAC o SPEC `fa:cmpt2_gik->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN USE_THEN "cc" SUBST1_TAC THEN
  REWRITE_TAC[CMPT2_INTEGRAL_SCALARS] THEN
  MP_TAC(SPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:cmpt2_glk->bool`;
    `xc:cmpt2_adk->complex`; `md:real`; `lev:cmpt2_glk->bool`;
    `s:(A->bool)->bool`; `(ev,chi,chv):cmpt2_tbk`;
    `v:cmpt2_glk->complex`] STF_CLASS_POSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  W(fun (asl,w) ->
      let t = find_term (fun t ->
        is_comb t && is_comb(rator t) && is_const(rator(rator t)) &&
        fst(dest_const(rator(rator t))) = "measure_integral") w in
      SPEC_TAC(t,`nv:complex`)) THEN
  GEN_TAC THEN
  ASM_CASES_TAC `nv = Cx(&0)` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `g0:cmpt2_glk`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[CNJ_MUL; CNJ_CX] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(chv:(cmpt2_gik->complex)->complex) fa = cnj(chv (fl:cmpt2_gik->complex))`
   (fun th -> REWRITE_TAC[th; CNJ_CNJ]) THEN
  SUBGOAL_THEN `~(Cx c = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN UNDISCH_TAC `&0 < c` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  UNDISCH_TAC `~(nv = Cx(&0))` THEN
  SPEC_TAC(`cnj((chv:(cmpt2_gik->complex)->complex) fl)`,`d:complex`) THEN
  SPEC_TAC(`(chv:(cmpt2_gik->complex)->complex) fa`,`a:complex`) THEN
  SPEC_TAC(`Cx c`,`e:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* Leaf 4: the flat of an accepted factor is accepted (CMPT_FLAT_ACCEPTED).  *)
(* ========================================================================= *)

let CMPT_FLAT_ACCEPTED = prove
 (`!(k:A ring) (l:B ring) h sg md pa.
     cbd_cyclic_extension (k,l) h sg /\ number_field l /\
     real_infinite_places l = {} /\ cbd_arch_kind (k,l) h /\
     pa IN cbd_arch_accepted l
     ==> (\y. if y IN group_carrier
                       (general_linear_group(infinite_adele_ring l))
              then cnj(pa(group_inv
                     (general_linear_group(infinite_adele_ring l)) y)) *
                   Cx(infinite_idele_norm l
                        (ring_matrix_det (infinite_adele_ring l) y)
                      rpow (--md))
              else Cx(&0)) IN cbd_arch_accepted l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CMPT2_ARCH_FLAT_ALGEBRA THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ARCH_BI_INVARIANT_FLAT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  UNDISCH_TAC `cbd_arch_kind (k:A ring,l:B ring) h` THEN
  REWRITE_TAC[cbd_arch_kind] THEN STRIP_TAC THENL
   [DISJ2_TAC THEN
    MP_TAC(SPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `md:real`;
      `pa:cmpt2_gil->complex`] LS_K3_PARTNER_FLAT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `iota:B->(A->complex)->complex` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])];
    DISJ1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
      CRS_FIELD_FACTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `v:A->real` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    EXISTS_TAC `@w:B->real. w IN infinite_places (l:B ring)` THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* Leaf 5: the designated partner of the flat is the flat of the partner     *)
(* (CMPT_PART_FLAT).                                                         *)
(* ========================================================================= *)

(* Over a field k without real places a cyclic extension l of prime degree   *)
(* has more than one infinite place: the degree of k over the rationals is   *)
(* twice the number of its places, so the degree of l is at least 4.         *)

let CMPT2_SPLIT_KIND_PLACES = prove
 (`!(k:A ring) (l:B ring) h sg.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {}
     ==> ~(?w. infinite_places l = {w})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `w:B->real`) THEN
  MP_TAC(ISPEC `l:B ring` CARD_INFINITE_PLACES_EQ_1) THEN
  ASM_REWRITE_TAC[CARD_SING] THEN
  MP_TAC(ISPEC `k:A ring` CARD_INFINITE_PLACES) THEN
  MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_DEGREE_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; HAS_SIZE] THEN
  SUBGOAL_THEN `real_embeddings (k:A ring) = {}` SUBST1_TAC THENL
   [UNDISCH_TAC `real_infinite_places (k:A ring) = {}` THEN
    REWRITE_TAC[real_infinite_places; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[CARD_CLAUSES; ADD_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  SPEC_TAC(`extension_degree (subfield_generated (l:B ring) {},l) I`,
           `dl:num`) THEN
  SPEC_TAC(`extension_degree (subfield_generated (k:A ring) {},k) I`,
           `dk:num`) THEN
  SPEC_TAC(`extension_degree (k:A ring,l:B ring) h`,`n:num`) THEN
  SPEC_TAC(`CARD(complex_embeddings (k:A ring))`,`c:num`) THEN
  SPEC_TAC(`CARD(infinite_places (k:A ring))`,`p:num`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  (SUBGOAL_THEN `2 * 2 <= dk * n` MP_TAC THENL
    [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
     UNDISCH_TAC `1 <= dk` THEN UNDISCH_TAC `dk = 2 * p` THEN
     MP_TAC(ARITH_RULE `p = 0 \/ 1 <= p`) THEN ARITH_TAC;
     ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_binop `( * ):num->num->num` (lhs(concl th)))) THEN
  SPEC_TAC(`(dk:num) * n`,`q:num`) THEN ARITH_TAC);;

let CMPT_PART_FLAT = prove
 (`!(k:A ring) (l:B ring) h sg md pa.
     cbd_cyclic_extension (k,l) h sg /\ number_field l /\
     real_infinite_places l = {} /\ cbd_arch_kind (k,l) h /\
     pa IN cbd_arch_accepted l
     ==> (if real_infinite_places k = {}
          then cbd_split_arch_partner (k,l) h sg
                (\y. if y IN group_carrier
                              (general_linear_group(infinite_adele_ring l))
                     then cnj(pa(group_inv
                            (general_linear_group(infinite_adele_ring l))
                            y)) *
                          Cx(infinite_idele_norm l
                               (ring_matrix_det (infinite_adele_ring l) y)
                             rpow (--md))
                     else Cx(&0))
          else cbd_real_arch_partner (k,l) h sg
                (\y. if y IN group_carrier
                              (general_linear_group(infinite_adele_ring l))
                     then cnj(pa(group_inv
                            (general_linear_group(infinite_adele_ring l))
                            y)) *
                          Cx(infinite_idele_norm l
                               (ring_matrix_det (infinite_adele_ring l) y)
                             rpow (--md))
                     else Cx(&0))) =
         (\y. if y IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then cnj((if real_infinite_places k = {}
                        then cbd_split_arch_partner (k,l) h sg pa
                        else cbd_real_arch_partner (k,l) h sg pa)
                       (group_inv
                         (general_linear_group(infinite_adele_ring k)) y)) *
                   Cx(infinite_idele_norm k
                        (ring_matrix_det (infinite_adele_ring k) y)
                      rpow (--md))
              else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `cbd_arch_kind (k:A ring,l:B ring) h` THEN
  REWRITE_TAC[cbd_arch_kind] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
      CMPT2_SPLIT_KIND_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `md:real`;
      `pa:cmpt2_gil->complex`] LS_K3_PARTNER_FLAT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `iota:B->(A->complex)->complex` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_infinite_places (k:A ring) = {})` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `v:A->real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:cmpt2_gik` THEN
  ASM_CASES_TAC
   `(x:cmpt2_gik) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `md:real`;
      `pa:cmpt2_gil->complex`] CR_ARCH_PARTNER_FLAT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `v:A->real` THEN ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[cbd_real_arch_partner; cbd_real_arch_bc] THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID]]);;

(* ========================================================================= *)
(* Leaf 6: the central values of a class over k for a norm character at the  *)
(* prime below a prime Q of l, and the norms (CMPT_CENTRAL_LOWER).           *)
(* ========================================================================= *)

(* Two clauses of the definition of a class space: the members transform     *)
(* under the scalar matrices of the unit ideles by the character, and under  *)
(* the scalar matrix of the determinant of a Hecke generator by the second   *)
(* eigenvalue.                                                               *)

let CMPT2_MEMBER_CENTRAL = prove
 (`!(k:A ring) d xc lev s chis tb (f:cmpt2_glk->complex).
     f IN cbd_class_space k d xc lev s chis tb
     ==> !a z. ring_unit (adele_ring k) a /\
               z IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) a) z) =
                   xc a * f z`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_class_space; IN_ELIM_THM;
              production_pins_of; isotypic_cusp_form_at; adelic_cusp_form;
              automorphic_function] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CMPT2_MEMBER_SCALAR = prove
 (`!(k:A ring) d xc lev s chis en a b chi chv (f:cmpt2_glk->complex).
     f IN cbd_class_space k d xc lev s chis ((en,a,b),chi,chv)
     ==> !P z. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN s) /\
               z IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k)
                          (ring_matrix_det (adele_ring k)
                             (hecke_generator k P))) z) =
                   inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P * f z`,
  REWRITE_TAC[cbd_class_space; IN_ELIM_THM; production_pins_of;
              isotypic_cusp_form_at] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The second eigenvalue of a nonzero class space at a prime outside the     *)
(* bad set (the lemma CMPT_CENTRAL_SCALAR of the file of the separation of   *)
(* tables, FLT/cbd_cmp_tables.ml, which needs this file).                    *)

let CMPT2_CENTRAL_SCALAR = prove
 (`!(k:A ring) s0 xc lev s en a b chi chv P.
     number_field k /\
     ~(cbd_class_space k s0 xc lev s (cbd_ktypes k) ((en,a,b),chi,chv) SUBSET
       {(\z. Cx(&0))}) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s)
     ==> b P =
         Cx(&(ideal_norm (ring_of_integers k) P)) *
         xc(ring_matrix_det (adele_ring k) (hecke_generator k P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CMPT2_CLASS_NONZERO_POINT) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:cmpt2_glk->complex`
   (X_CHOOSE_THEN `g0:cmpt2_glk` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P)) = Cx(&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC(ARITH_RULE `1 <= n ==> ~(n = 0)`) THEN
    MATCH_MP_TAC IDEAL_NORM_POS THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`P:A->bool`; `g0:cmpt2_glk`] o
    MATCH_MP CMPT2_MEMBER_SCALAR) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)`;
    `g0:cmpt2_glk`] o MATCH_MP CMPT2_MEMBER_CENTRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `~((v:cmpt2_glk->complex) g0 = Cx(&0))` THEN
  UNDISCH_TAC
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P)) = Cx(&0))` THEN
  SPEC_TAC(`(v:cmpt2_glk->complex) g0`,`y:complex`) THEN
  SPEC_TAC(`Cx(&(ideal_norm (ring_of_integers (k:A ring)) P))`,
           `n:complex`) THEN
  SPEC_TAC(`(xc:cmpt2_adk->complex)
             (ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P))`,
           `x:complex`) THEN
  SPEC_TAC(`(b:(A->bool)->complex) P`,`bp:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* The character of a nonzero member of a class space is unramified at the   *)
(* primes outside the bad set (after REG_IWAHORI_CHARACTER_UNRAMIFIED of the *)
(* file of the Iwahori operators, which is the case of the Iwahori prime):   *)
(* the scalar matrix of a unit of the completed ring of integers is an       *)
(* embedded element of the local integral group, so it lies in the level.    *)

let CMPT2_CHARACTER_UNRAMIFIED = prove
 (`!(k:A ring) s0 xc lev s chis tb p (v:cmpt2_glk->complex) g0.
     number_field k /\ cbd_level k s lev /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     ~(p IN s) /\
     v IN cbd_class_space k s0 xc lev s chis tb /\
     g0 IN group_carrier(general_linear_group(adele_ring k)) /\
     ~(v g0 = Cx(&0))
     ==> hecke_unramified_at k xc p`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_unramified_at; hecke_local_character] THEN
  X_GEN_TAC `t:(num->A->bool)#(num->A->bool)->bool` THEN
  REWRITE_TAC[higher_units_at; PRINCIPAL_UNITS_0; UNIT_GROUP; IN_IMAGE;
              IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_mat2
     (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) p)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}
        (a:num->A->bool))
     (ring_0 (fraction_ring (adic_completion_ring (ring_of_integers k) p)))
     (ring_0 (fraction_ring (adic_completion_ring (ring_of_integers k) p)))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}
        a) IN local_integral_set k p`
  ASSUME_TAC THENL
   [REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC
     `ring_mat2 (a:num->A->bool)
        (ring_0 (adic_completion_ring (ring_of_integers (k:A ring)) p))
        (ring_0 (adic_completion_ring (ring_of_integers k) p)) a` THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                RING_0] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `adic_completion_ring (ring_of_integers (k:A ring)) p`
      RING_MONOMORPHISM_FRACTIONATE) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `lev:cmpt2_glk->bool`]
    STF_LEVEL_PRODUCT_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `upf:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:cmpt2_glk->bool`;
    `upf:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`;
    `p:A->bool`;
    `ring_mat2
     (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) p)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}
        (a:num->A->bool))
     (ring_0 (fraction_ring (adic_completion_ring (ring_of_integers k) p)))
     (ring_0 (fraction_ring (adic_completion_ring (ring_of_integers k) p)))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}
        a)`] STF_LEVEL_LOCAL_EMBED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[FINITE_GL_EMBEDDING_LOCAL_SCALAR] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let x = rand(lhand(concl th)) in
    ABBREV_TAC(mk_eq(mk_var("az",type_of x),x))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP]) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `lev:cmpt2_glk->bool`]
    STF_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_matrix_scalar (adele_ring (k:A ring)) (az:cmpt2_adk):cmpt2_glk`) THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`az:cmpt2_adk`; `g0:cmpt2_glk`] o
    MATCH_MP CMPT2_MEMBER_CENTRAL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `az:cmpt2_adk`; `g0:cmpt2_glk`]
    RING_MATRIX_SCALAR_CENTRAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`g0:cmpt2_glk`;
    `ring_matrix_scalar (adele_ring (k:A ring)) (az:cmpt2_adk):cmpt2_glk`] o
    CONJUNCT1 o CONJUNCT2 o MATCH_MP CBD_CLASS_SPACE_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `~((v:cmpt2_glk->complex) g0 = Cx(&0))` THEN
  SPEC_TAC(`(v:cmpt2_glk->complex) g0`,`y:complex`) THEN
  SPEC_TAC(`(xc:cmpt2_adk->complex) az`,`x:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* The central values of a class over k for a norm character at the prime    *)
(* below a prime Q of l outside the primes above s, and the norms.           *)

let CMPT_CENTRAL_LOWER = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul
    alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md
    xc (tbw:cmpt2_tbk) Q.
     (cbd_cyclic_extension (k,l) h sg /\
      cbd_measure_data k alphak betak s0k nuzk omegak /\
      cbd_measure_data l alphal betal s0l nuzl omegal /\
      hecke_character l xil /\ has_modulus l xil md /\
      (!z. ring_unit (adele_ring l) z
           ==> xil(adele_transport (l,l) sg z) = xil z) /\
      real_infinite_places l = {} /\
      cbd_comparison_levels (k,l) h sg u s Uk Ul /\
      cbd_arch_kind (k,l) h) /\
     xc IN cbd_norm_characters (k,l) h xil /\
     ~(cbd_class_space k s0k xc Uk s (cbd_ktypes k) tbw SUBSET
       {(\z. Cx(&0))}) /\
     prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
     ~(Q IN cbd_primes_above (k,l) h s)
     ==> SND(SND(FST tbw))
           {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q} pow
         residue_degree (ring_of_integers k,ring_of_integers l) h Q =
         Cx(&(ideal_norm (ring_of_integers l) Q)) *
         xil(ring_matrix_det (adele_ring l) (hecke_generator l Q)) /\
         ideal_norm (ring_of_integers l) Q =
         ideal_norm (ring_of_integers k)
           {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q} EXP
         residue_degree (ring_of_integers k,ring_of_integers l) h Q`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `?en ea eb chi chv. (tbw:cmpt2_tbk) = ((en,ea,eb),chi,chv)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[FST; SND; cbd_cyclic_extension; cbd_comparison_levels;
              cbd_norm_characters; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `p = {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
             (h:A->B) x IN Q}` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((p:A->bool) IN s)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~((Q:B->bool) IN cbd_primes_above (k:A ring,l:B ring) h s)` THEN
    REWRITE_TAC[cbd_primes_above; IN_UNIONS; IN_ELIM_THM] THEN
    EXISTS_TAC `prime_fibre (k:A ring,l:B ring) h p` THEN CONJ_TAC THENL
     [EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `ring_of_integers (l:B ring)`; `h:A->B`;
    `Q:B->bool`] IDEAL_NORM_RESIDUE_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS] THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0k:cmpt2_glk->bool`; `xc:cmpt2_adk->complex`;
    `Uk:cmpt2_glk->bool`; `s:(A->bool)->bool`; `en:A->bool`;
    `ea:(A->bool)->complex`; `eb:(A->bool)->complex`;
    `chi:(A->real)->complex^2^2->complex`;
    `chv:(cmpt2_gik->complex)->complex`; `p:A->bool`]
    CMPT2_CENTRAL_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; GSYM REAL_OF_NUM_POW; CX_POW] THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CMPT2_CLASS_NONZERO_POINT) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:cmpt2_glk->complex`
   (X_CHOOSE_THEN `g0:cmpt2_glk` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0k:cmpt2_glk->bool`; `xc:cmpt2_adk->complex`;
    `Uk:cmpt2_glk->bool`; `s:(A->bool)->bool`;
    `cbd_ktypes (k:A ring)`; `((en,ea,eb),chi,chv):cmpt2_tbk`; `p:A->bool`;
    `v:cmpt2_glk->complex`; `g0:cmpt2_glk`] CMPT2_CHARACTER_UNRAMIFIED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`]
    HECKE_GENERATOR_DET_PRIME_IDELE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `zq = ring_matrix_det (adele_ring (l:B ring)) (hecke_generator l Q)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    HECKE_GENERATOR_DET_PRIME_IDELE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `zp = ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k p)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`;
    `zq:cmpt2_adl`] IDELIC_NORM_PRIME_IDELE_RESIDUE_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `wn = idelic_norm (k:A ring,l:B ring) h (zq:cmpt2_adl)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:cmpt2_adk->complex`; `p:A->bool`;
                 `wn:cmpt2_adk`] HECKE_CHARACTER_PRIME_IDELE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xw") ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:cmpt2_adk->complex`; `p:A->bool`;
                 `zp:cmpt2_adk`] HECKE_CHARACTER_PRIME_IDELE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xz") ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `zq:cmpt2_adl` o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "idelic_norm")) (concl th) &&
    is_forall(concl th))) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `(zq:cmpt2_adl) IN group_carrier(unit_group(adele_ring (l:B ring)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "xw" SUBST1_TAC THEN USE_THEN "xz" SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`k:A ring`; `xc:cmpt2_adk->complex`; `p:A->bool`;
    `SND(zp:cmpt2_adk) (p:A->bool)`] HECKE_LOCAL_CHARACTER_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `finite_adele_valuation (ring_of_integers (k:A ring)) p
        (SND(zp:cmpt2_adk)) = &1` THEN
    REWRITE_TAC[finite_adele_valuation];
    DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `finite_adele_valuation (ring_of_integers (k:A ring)) p
      (SND(wn:cmpt2_adk)) =
    &(residue_degree (ring_of_integers k,ring_of_integers (l:B ring)) h Q)`
  THEN REWRITE_TAC[finite_adele_valuation]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations of this file are removed; the interface and the    *)
(* flag are restored.                                                        *)
(* ------------------------------------------------------------------------- *)

List.iter remove_type_abbrev
 ["cmpt2_adk"; "cmpt2_adl"; "cmpt2_fak"; "cmpt2_glk"; "cmpt2_gik";
  "cmpt2_gil"; "cmpt2_tbk"];;

the_interface := cbd_cmp_tables_leaves_saved_interface;;
type_invention_error := cbd_cmp_tables_leaves_saved_tie;;
