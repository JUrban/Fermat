(* ========================================================================= *)
(* The zero step of the wave rule at the place C over R: if the real partner *)
(* of an element of the archimedean algebra vanishes, so does the real       *)
(* partner of its wave pieces (Langlands-Tunnell; supplement of the family   *)
(* FLT/cbd_real_*.ml).                                                       *)
(*                                                                           *)
(* Setting: k a number field with one infinite place, real; l a cyclic       *)
(* extension of prime degree without real place (so of degree 2, with one    *)
(* infinite place w, complex); pb a bi-invariant element of the archimedean  *)
(* algebra of l. The real partner of pb (cbd_real_arch_partner, FLT/         *)
(* cbd_defs.ml) is the sum of the two summands of weight 0 and -1 of the     *)
(* base change of pb; the wave piece cbd_arch_wave l w c r pb is the wave    *)
(* operator W_c of cbd_real_wave.ml applied to pb at the complex place and   *)
(* read at r times the argument.                                             *)
(*                                                                           *)
(* CR_ARCH_PARTNER_WAVE_ZERO: if cbd_real_arch_partner (k,l) h sg pb is 0 on *)
(*   GL2 of the infinite adeles of k, then so is cbd_real_arch_partner       *)
(*   (k,l) h sg (cbd_arch_wave l w c r pb), for every c and every r > 0.     *)
(*                                                                           *)
(* Method. The base change ph |-> b0 ph + b1 ph (b_m = cbd_real_bc m) is     *)
(* INJECTIVE on the smooth compactly supported bi-U(2)-invariant functions   *)
(* on GL2(C): the split transform of b0 ph + b1 ph is the twisted split      *)
(* transform of ph (CR_BC_SPLIT_SUM, the constant terms), and the twisted    *)
(* split transform is injective (CR_TWISTED_SPLIT_INJECTIVE). So a function  *)
(* ph whose base change vanishes on det > 0 is 0 (CRZ_BC_WAVE_ZERO), and     *)
(* then its wave function W_c ph is 0 as well, because its twisted split     *)
(* transform is the sum of two translates of that of ph (CR_WAVE_CLASS).     *)
(* Adelically (CRW_PARTNER_FORMS of cbd_real_wavekernel.ml): both partners   *)
(* are Cx kap * (b0 + b1) of functions on GL2(C), read in the real           *)
(* coordinates of GL2 of the infinite adeles of k; these coordinates reach   *)
(* every invertible real matrix (CRZ_COORDS_ONTO), so the hypothesis says    *)
(* that the base change of the function ph of pb vanishes (or kap = 0, and   *)
(* then both partners are 0), and the function of the wave piece, y |->      *)
(* W_c ph (r y), is then equal to ph. The hypothesis r > 0 is not used.      *)
(*                                                                           *)
(* Needs FLT/cbd_defs.ml (the definitions of cyclic base change for          *)
(* GL2) and FLT/cbd_real_wavekernel.ml (CRW_PARTNER_FORMS; it loads          *)
(* cbd_real_adelic.ml, cbd_real_wave.ml and cbd_real_partner.ml, whose       *)
(* CRS_FIELD_FACTS is used).                                                 *)
(* The loads run with type_invention_error off and the text of this file     *)
(* with type_invention_error on; the interface is saved before the pins of   *)
(* the numeral priorities; both are put back at the end.                     *)
(* ========================================================================= *)

let cbd_real_wavezero_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_wavekernel.ml";;
type_invention_error := true;;

let cbd_real_wavezero_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* A general lemma.                                                          *)
(* ========================================================================= *)

(* The split transform of the zero function.                                 *)
let SPLIT_TRANSFORM_ZERO = prove
 (`!(a1:real) (a2:real).
     split_transform (\x:real^2^2. Cx(&0)) a1 a2 = Cx(&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[split_transform; GSYM COMPLEX_VEC_0; INTEGRAL_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COND_ID]);;

(* ========================================================================= *)
(* Part 1. The real coordinates of GL2 of the infinite adeles of a field     *)
(* with one infinite place, real, reach every invertible real matrix.        *)
(* ========================================================================= *)

let CRZ_COORDS_ONTO = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k
     ==> !y:real^2^2.
           invertible y
           ==> ?x:((A->complex)->complex)^2^2.
                 x IN group_carrier
                        (general_linear_group(infinite_adele_ring k)) /\
                 ring_matrix_map
                   (\z. Re(z(infinite_place_embedding k v))) x = y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP CR_ARCH_COORD_REAL) THEN
  REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP_REAL_RING;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN X_GEN_TAC `y:real^2^2` THEN DISCH_TAC THEN
  EXISTS_TAC
   `(ring_matrix_map
       (\t. RESTRICTION (complex_embeddings (k:A ring))
                        (\em:A->complex. Cx t))
       (y:real^2^2):((A->complex)->complex)^2^2)` THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Part 2. On GL2(C) and GL2(R): the base change b0 + b1 is injective, and   *)
(* the wave function of a function with vanishing base change is 0.          *)
(* ========================================================================= *)

(* The constant terms: if b0 ph + b1 ph vanishes on det > 0, the twisted     *)
(* split transform of ph is 0 (CR_BC_SPLIT_SUM; the two summands vanish on   *)
(* det <= 0 by CR_BC_CLASS).                                                 *)
let CRZ_TWISTED_SPLIT_ZERO = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ su2_bi_invariant ph /\
     (!y:real^2^2. &0 < det y
                   ==> cbd_real_bc 0 ph y + cbd_real_bc 1 ph y = Cx(&0))
     ==> !a1 a2:real. twisted_split_transform ph a1 a2 = Cx(&0)`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pos"))) THEN
  MP_TAC(SPECL [`0`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  MP_TAC(SPECL [`1`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(LABEL_TAC "d1" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "d0" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!y:real^2^2. cbd_real_bc 0 ph y + cbd_real_bc 1 ph y = Cx(&0)`
  (LABEL_TAC "zero") THENL
   [X_GEN_TAC `y:real^2^2` THEN
    ASM_CASES_TAC `det(y:real^2^2) <= &0` THENL
     [ASM_SIMP_TAC[COMPLEX_ADD_LID];
      USE_THEN "pos" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GSYM REAL_NOT_LE]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN
  ASM_CASES_TAC `&0 < (a1:real) /\ &0 < (a2:real)` THENL
   [ALL_TAC; ASM_REWRITE_TAC[twisted_split_transform]] THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CR_BC_SPLIT_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`a1:real`; `a2:real`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_LT_MUL]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "zero" (fun th -> REWRITE_TAC[th; SPLIT_TRANSFORM_ZERO]));;

(* The wave function of a function whose twisted split transform vanishes on *)
(* the positive quadrant is 0: its transform is the sum of two translates of *)
(* that of ph (CR_WAVE_CLASS), and the transform is injective.               *)
let CRZ_WAVE_TWISTED_ZERO = prove
 (`!(c:real) (ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     (!a1 a2:real. &0 < a1 /\ &0 < a2
                   ==> twisted_split_transform ph a1 a2 = Cx(&0))
     ==> !x:complex^2^2. cbd_real_wave c ph x = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tz"))) THEN
  MP_TAC(SPECL [`c:real`; `ph:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wave"))) THEN
  MP_TAC(SPEC `cbd_real_wave c (ph:complex^2^2->complex)`
    CR_TWISTED_SPLIT_INJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN STRIP_TAC THEN
  USE_THEN "wave" (MP_TAC o SPECL [`a1:real`; `a2:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `&0 < a1 * exp c /\ &0 < a2 * exp(--c) /\
    &0 < a1 * exp(--c) /\ &0 < a2 * exp c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]; ALL_TAC] THEN
  USE_THEN "tz" (fun th -> ASM_SIMP_TAC[th; COMPLEX_ADD_LID]));;

(* The local theorem: a bi-U(2)-invariant test function on GL2(C) whose base *)
(* change b0 ph + b1 ph vanishes on det > 0 is 0 (the base change is         *)
(* injective), and its wave functions are 0.                                 *)
let CRZ_BC_WAVE_ZERO = prove
 (`!(c:real) (ph:complex^2^2->complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     (!y:real^2^2. &0 < det y
                   ==> cbd_real_bc 0 ph y + cbd_real_bc 1 ph y = Cx(&0))
     ==> (!x:complex^2^2. ph x = Cx(&0)) /\
         (!x:complex^2^2. cbd_real_wave c ph x = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_U2_IMP_SU2_BI_INVARIANT) THEN
  MP_TAC(SPEC `ph:complex^2^2->complex` CRZ_TWISTED_SPLIT_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `ph:complex^2^2->complex` CR_TWISTED_SPLIT_INJECTIVE);
    MP_TAC(SPECL [`c:real`; `ph:complex^2^2->complex`]
      CRZ_WAVE_TWISTED_ZERO)] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 3. The theorem: the adelic form of the local theorem, through the    *)
(* forms of the two partners in the real coordinates (CRW_PARTNER_FORMS).    *)
(* ========================================================================= *)

let CR_ARCH_PARTNER_WAVE_ZERO = prove
 (`!(k:A ring) (l:B ring) h sg (w:B->real) (c:real) (r:real)
   (pb:((B->complex)->complex)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\
     (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
     real_infinite_places l = {} /\
     w IN infinite_places l /\ &0 < r /\
     pb IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pb /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> cbd_real_arch_partner (k,l) h sg pb x = Cx(&0))
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> cbd_real_arch_partner (k,l) h sg
                   (cbd_arch_wave l w c r pb) x = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "hyp" o check (is_forall o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `w:B->real`;
                 `pb:((B->complex)->complex)^2^2->complex`]
    CRW_PARTNER_FORMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CRS_FIELD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `v0 = @v:A->real. v IN infinite_places (k:A ring)` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(X_CHOOSE_THEN `kap:real`
   (X_CHOOSE_THEN `ph:complex^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "f2")))))) THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  USE_THEN "f2" (MP_TAC o SPECL
   [`c:real`; `r:real`; `x:((A->complex)->complex)^2^2`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `(kap:real) = &0` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:real`; `ph:complex^2^2->complex`] CRZ_BC_WAVE_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v0:A->real`] CRZ_COORDS_ONTO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:real^2^2`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INVERTIBLE_DET_NZ] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:((A->complex)->complex)^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    USE_THEN "hyp" (MP_TAC o SPEC `x1:((A->complex)->complex)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "f1" (MP_TAC o SPEC `x1:((A->complex)->complex)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\y:complex^2^2.
        cbd_real_wave c ph (ring_matrix_map (\z. Cx r * z) y)) = ph`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "f1" (MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "hyp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

the_interface := cbd_real_wavezero_saved_interface;;
type_invention_error := cbd_real_wavezero_saved_tie;;
