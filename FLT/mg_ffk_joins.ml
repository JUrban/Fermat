(* ========================================================================= *)
(* The q-expansion function field of a subgroup of SL2(Z): the groups        *)
(* between Gamma_1(M) and Gamma_0(M), the index of Gamma_0(N), and the       *)
(* elements of the field over the rationals.                                 *)
(*                                                                           *)
(*   EXISTS_EQ_GAMMAH_OF_GAMMA1_LE_OF_LE_GAMMA0   a group between Gamma_1(M) *)
(*       and Gamma_0(M) is a Gamma_H(M): H is the set of the lower right     *)
(*       entries of its elements, read modulo M.                             *)
(*   CARD_QUOTIENT_GAMMA0_LE_DEDEKIND_PSI   the index of Gamma_0(N) is at    *)
(*       most psi(N): a join of GAMMA0_SL2Z_ARITHMETIC (FLT/mf_arith.ml)     *)
(*       and DEDEKIND_PSI_GAMMA0_INDEX (FLT/mf_dedpsi.ml).                   *)
(*   MEM_QEXP_FIELD_RAT_IFF_MEM_INT_FORM_RATIOS   over Q the q-expansion     *)
(*       field of G (T in G) is the set of the ratios of forms with integral *)
(*       q-expansions: the ratios are closed under the field operations      *)
(*       (INT_FORM_RATIOS_C_CLOSED, over every field) and contain the        *)
(*       rational constants. The proofs of this part are those of the local  *)
(*       lemmas QH490_*, QH491_* of FLT/jonefinite.ml, here with names.      *)
(*                                                                           *)
(* GAMMAH_UNIV: Gamma_H(N) for H = all residues is Gamma_0(N).               *)
(* The file needs FLT/mf_gammah.ml, FLT/mf_dedpsi.ml and                     *)
(* FLT/jonefinite.ml (for its needs lines).                                  *)
(* ========================================================================= *)

needs "FLT/jonefinite.ml";;

let mg_ffk_joins_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Every integer is congruent to a natural number modulo a nonzero           *)
(* natural number.                                                           *)
(* ------------------------------------------------------------------------- *)

let INT_CONG_RNUM_EXISTS = prove
 (`!M (e:int). ~(M = 0) ==> ?h:num. (e == &h) (mod &M)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `num_of_int(e rem &M)` THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INT_CONG_RREM] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* A group between Gamma_1(M) and Gamma_0(M) is a Gamma_H(M).                *)
(* ------------------------------------------------------------------------- *)

let EXISTS_EQ_GAMMAH_OF_GAMMA1_LE_OF_LE_GAMMA0 = prove
 (`!M G. ~(M = 0) /\ G subgroup_of modular_group /\
         congruence_subgroup_1 M SUBSET G /\ G SUBSET congruence_subgroup_0 M
         ==> ?H:int->bool.
                zmod_unit_subgroup M {n | &n IN H} /\
                G = gammaH M {n | &n IN H}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_GAMMA1;
              INTEGER_MATRIX_1_MAT2; mat2_adj;
              INTEGER_MATRIX_MUL_MAT2; IN_MODULAR_GROUP_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "id")
     (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul"))))
   (CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "g0")))) THEN
  EXISTS_TAC `{e:int | ?(A:mat2). A IN G /\ (A$2$2 == e) (mod &M)}` THEN
  REWRITE_TAC[IN_ELIM_THM; EXISTS_MAT2; RING_MAT2_COMPONENT] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[zmod_unit_subgroup; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`; `&0:int`; `&1:int`] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
      MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `a1:int` (X_CHOOSE_THEN `b1:int` (X_CHOOSE_THEN `c1:int`
         (X_CHOOSE_THEN `d1:int` STRIP_ASSUME_TAC))))
       (X_CHOOSE_THEN `a2:int` (X_CHOOSE_THEN `b2:int` (X_CHOOSE_THEN `c2:int`
         (X_CHOOSE_THEN `d2:int` STRIP_ASSUME_TAC))))) THEN
      MP_TAC(SPECL [`M:num`; `c1 * b2 + d1 * d2:int`]
        INT_CONG_RNUM_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `h:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC
         [`a1 * a2 + b1 * c2:int`; `a1 * b2 + b1 * d2:int`;
          `c1 * a2 + d1 * c2:int`; `c1 * b2 + d1 * d2:int`] THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "mul" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "g0" (fun th -> MP_TAC(MATCH_MP th
         (ASSUME `ring_mat2 a1 b1 c1 d1 IN (G:mat2->bool)`))) THEN
        MAP_EVERY UNDISCH_TAC
         [`(d1:int == &m) (mod &M)`; `(d2:int == &n) (mod &M)`;
          `(c1 * b2 + d1 * d2:int == &h) (mod &M)`] THEN
        CONV_TAC INTEGER_RULE];
      X_GEN_TAC `m:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `a1:int` (X_CHOOSE_THEN `b1:int`
       (X_CHOOSE_THEN `c1:int` (X_CHOOSE_THEN `d1:int`
         STRIP_ASSUME_TAC)))) THEN
      MP_TAC(SPECL [`M:num`; `a1:int`] INT_CONG_RNUM_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `h:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC
         [`d1:int`; `--b1:int`; `--c1:int`; `a1:int`] THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "inv" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "g0" (fun th -> MP_TAC(MATCH_MP th
         (ASSUME `ring_mat2 a1 b1 c1 d1 IN (G:mat2->bool)`))) THEN
        UNDISCH_TAC `(d1:int == &m) (mod &M)` THEN
        UNDISCH_TAC `(a1:int == &h) (mod &M)` THEN
        CONV_TAC INTEGER_RULE]];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; FORALL_MAT2; IN_GAMMAH; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN EQ_TAC THENL
   [DISCH_TAC THEN USE_THEN "g0" (fun th -> MP_TAC(MATCH_MP th
         (ASSUME `ring_mat2 a b c d IN (G:mat2->bool)`))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`M:num`; `d:int`] INT_CONG_RNUM_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `h:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `h:num` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a2:int` (X_CHOOSE_THEN `b2:int` (X_CHOOSE_THEN `c2:int`
       (X_CHOOSE_THEN `d2:int` STRIP_ASSUME_TAC))))
     ASSUME_TAC)))) THEN
  USE_THEN "g0" (fun th -> MP_TAC(MATCH_MP th
         (ASSUME `ring_mat2 a2 b2 c2 d2 IN (G:mat2->bool)`))) THEN
         STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (a * d2 + b * --c2) (a * --b2 + b * a2)
         (c * d2 + d * --c2) (c * --b2 + d * a2) IN (G:mat2->bool)`
  ASSUME_TAC THENL
   [USE_THEN "g1" MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(d:int == &h) (mod &M)`; `(d2:int == &h) (mod &M)`;
      `(&M:int) divides c2`; `(&M:int) divides c`;
      `a2 * d2 - b2 * c2:int = &1`; `a * d - b * c:int = &1`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mat2 a b c d:mat2) =
    (ring_mat2 ((a * d2 + b * --c2) * a2 + (a * --b2 + b * a2) * c2)
     ((a * d2 + b * --c2) * b2 + (a * --b2 + b * a2) * d2)
         ((c * d2 + d * --c2) * a2 + (c * --b2 + d * a2) * c2)
             ((c * d2 + d * --c2) * b2 + (c * --b2 + d * a2) * d2):mat2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[MAT2_EQ] THEN
    UNDISCH_TAC `a2 * d2 - b2 * c2:int = &1` THEN CONV_TAC INT_RING;
    USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The index of Gamma_0(N) is at most psi(N).                                *)
(* ------------------------------------------------------------------------- *)

let CARD_QUOTIENT_GAMMA0_LE_DEDEKIND_PSI = prove
 (`!N. ~(N = 0)
  ==> CARD (group_cosets modular_group (congruence_subgroup_0 N)) <=
      dedekind_psi N`,
  SIMP_TAC[GAMMA0_SL2Z_ARITHMETIC; DEDEKIND_PSI_GAMMA0_INDEX; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Gamma_H(N) for H = all residues is Gamma_0(N).                            *)
(* ------------------------------------------------------------------------- *)

let GAMMAH_UNIV = prove
 (`!N. ~(N = 0) ==> gammaH N (:num) = congruence_subgroup_0 N`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_MAT2; IN_GAMMAH; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_UNIV] THEN
  ASM_SIMP_TAC[INT_CONG_RNUM_EXISTS]);;

(* ------------------------------------------------------------------------- *)
(* The ratios of forms with integral q-expansions are closed under the field *)
(* operations (over every field, when T is in G) and contain the rational    *)
(* constants; so over Q they are the whole q-expansion function field. The   *)
(* twelve lemmas are the local lemmas QH490_*, QH491_* of                    *)
(* FLT/jonefinite.ml (proofs unchanged), here under names of their own.      *)
(* They are read under the numeral priorities of that file in a fresh load   *)
(* (real, num, int, complex).                                                *)
(* ------------------------------------------------------------------------- *)

prioritize_complex();; prioritize_int();; prioritize_num();;
prioritize_real();;

let FIELD_DIV_ARITH_CLAUSES = prove
 (`!r a b c d:A.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ~(b = ring_0 r) /\ ~(d = ring_0 r)
        ==> ring_mul r (ring_div r a b) (ring_div r c d) =
            ring_div r (ring_mul r a c) (ring_mul r b d) /\
            ring_add r (ring_div r a b) (ring_div r c d) =
            ring_div r (ring_add r (ring_mul r a d) (ring_mul r c b))
                       (ring_mul r b d) /\
            ring_neg r (ring_div r a b) = ring_div r (ring_neg r a) b /\
            (~(a = ring_0 r) ==> ring_inv r (ring_div r a b) = ring_div r b a)
              /\
            ~(ring_mul r b d = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_mul r b d = ring_0 (r:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0];
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN FIELD_TAC);;

let INT_SERIES_C_RING_HOMOMORPHISM = prove
 (`!k:A ring.
        field k
        ==> ring_homomorphism(powser_ring integer_ring (:1),laurent_field k)
                             (int_series_c k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `int_series_c (k:A ring) =
                laurent_embed k o (\p:(1->num)->int. ring_of_int k o p)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_DEF; INT_SERIES_C]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_RINGS THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ASM_SIMP_TAC[LRE_EMBED_HOM]]);;

let IS_INTEGRAL_QEXP_ADD_NEG_QEXP1 = prove
 (`!f g (p:(1->num)->int) (q:(1->num)->int).
        qexp1 f /\ qexp1 g /\ is_integral_qexp f p /\ is_integral_qexp g q
        ==> qexp1 (\z. f z + g z) /\
            is_integral_qexp (\z. f z + g z)
              (ring_add (powser_ring integer_ring (:1)) p q) /\
            qexp1 (\z. --(f z)) /\
            is_integral_qexp (\z. --(f z))
              (ring_neg (powser_ring integer_ring (:1)) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\z. --((f:complex->complex) z)) = (\z. --Cx(&1) * f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`] QEXP1_ADD) THEN
  MP_TAC(ISPECL [`--Cx(&1)`; `f:complex->complex`] QEXP1_CMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN GEN_TAC THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES; poly_add; poly_neg; INTEGER_RING;
                  int_add_th; int_neg_th; CX_ADD; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let IS_INTEGRAL_QEXP_MUL_QEXP1 = prove
 (`!f g (p:(1->num)->int) (q:(1->num)->int).
        qexp1 f /\ qexp1 g /\ is_integral_qexp f p /\ is_integral_qexp g q
        ==> qexp1 (\z. f z * g z) /\
            is_integral_qexp (\z. f z * g z)
              (ring_mul (powser_ring integer_ring (:1)) p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`] QEXP1_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
  SUBGOAL_THEN
   `!n. real_of_int (coeff n (ring_mul (powser_ring integer_ring (:1))
                      (p:(1->num)->int) q)) =
        sum(0..n) (\i. real_of_int (coeff i p) *
                       real_of_int (coeff (n - i) q))`
  MP_TAC THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_MUL; INTEGER_RING_SUM;
                INTEGER_RING; int_isum; int_mul_th];
    REWRITE_TAC[COEFF] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN
  ASM_REWRITE_TAC[GSYM CX_MUL; VSUM_CX]);;

let INT_FORM_RATIOS_C_DIV = prove
 (`!(k:A ring) G (p:(1->num)->int) (q:(1->num)->int).
      (?w f g. modular_form w G f /\ modular_form w G g /\
               is_integral_qexp f p /\ is_integral_qexp g q /\
               ~(int_series_c k q = ring_0 (laurent_field k)))
      ==> ring_div (laurent_field k) (int_series_c k p) (int_series_c k q)
          IN int_form_ratios_c k G`,
  REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN MESON_TAC[]);;

let INT_FORM_RATIOS_C_CLOSED = prove
 (`!(k:A ring) G x y.
        field k /\ ring_mat2 (&1) (&1) (&0) (&1) IN G /\
        x IN int_form_ratios_c k G /\ y IN int_form_ratios_c k G
        ==> ring_mul (laurent_field k) x y IN int_form_ratios_c k G /\
            ring_add (laurent_field k) x y IN int_form_ratios_c k G /\
            ring_neg (laurent_field k) x IN int_form_ratios_c k G /\
            (~(x = ring_0 (laurent_field k))
             ==> ring_inv (laurent_field k) x IN int_form_ratios_c k G)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
    THEN
  DISCH_THEN(CONJUNCTS_THEN
    (MP_TAC o REWRITE_RULE[INT_FORM_RATIOS_C; IN_ELIM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:num` (X_CHOOSE_THEN `f2:complex->complex`
    (X_CHOOSE_THEN `g2:complex->complex` (X_CHOOSE_THEN `p2:(1->num)->int`
      (X_CHOOSE_THEN `q2:(1->num)->int` STRIP_ASSUME_TAC))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:num` (X_CHOOSE_THEN `f1:complex->complex`
    (X_CHOOSE_THEN `g1:complex->complex` (X_CHOOSE_THEN `p1:(1->num)->int`
      (X_CHOOSE_THEN `q1:(1->num)->int` STRIP_ASSUME_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!p:(1->num)->int. p IN ring_carrier(powser_ring integer_ring
    (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; INTEGER_RING;
                IN_UNIV; SUBSET_UNIV; INFINITE] THEN
    MESON_TAC[HAS_SIZE_1; HAS_SIZE; FINITE_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LRE_EMBED_HOM]; ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 (f1:complex->complex) /\ qexp1 (g1:complex->complex) /\
                qexp1 (f2:complex->complex) /\ qexp1 (g2:complex->complex)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[QEXP1_MODULAR_FORM_TPOW]; ALL_TAC]
    THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`; `int_series_c (k:A ring) p1`;
                 `int_series_c (k:A ring) q1`; `int_series_c (k:A ring) p2`;
                 `int_series_c (k:A ring) q2`] FIELD_DIV_ARITH_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [  SUBGOAL_THEN
     `ring_mul (laurent_field k)
       (ring_div (laurent_field k) (int_series_c k p1) (int_series_c k q1))
       (ring_div (laurent_field k) (int_series_c k p2) (int_series_c k q2)) =
      ring_div (laurent_field (k:A ring))
       (int_series_c k (ring_mul (powser_ring integer_ring (:1)) p1 p2))
       (int_series_c k (ring_mul (powser_ring integer_ring (:1)) q1 q2))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
    MAP_EVERY EXISTS_TAC [`w1 + w2:num`; `\z:complex. (f1:complex->complex) z
      * (f2:complex->complex) z`;
                          `\z:complex. (g1:complex->complex) z *
                            (g2:complex->complex) z`] THEN
    ASM_SIMP_TAC[MODULAR_FORM_PRODUCT] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`f1:complex->complex`; `f2:complex->complex`;
                     `p1:(1->num)->int`; `p2:(1->num)->int`]
             IS_INTEGRAL_QEXP_MUL_QEXP1);
      MP_TAC(ISPECL [`g1:complex->complex`; `g2:complex->complex`;
                     `q1:(1->num)->int`; `q2:(1->num)->int`]
             IS_INTEGRAL_QEXP_MUL_QEXP1)] THEN
    ANTS_TAC THEN SIMP_TAC[] THEN ASM_SMT_TAC[QEXP1_MODULAR_FORM_TPOW];
      SUBGOAL_THEN
     `ring_add (laurent_field k)
       (ring_div (laurent_field k) (int_series_c k p1) (int_series_c k q1))
       (ring_div (laurent_field k) (int_series_c k p2) (int_series_c k q2)) =
      ring_div (laurent_field (k:A ring))
       (int_series_c k (ring_add (powser_ring integer_ring (:1))
          (ring_mul (powser_ring integer_ring (:1)) p1 q2)
          (ring_mul (powser_ring integer_ring (:1)) p2 q1)))
       (int_series_c k (ring_mul (powser_ring integer_ring (:1)) q1 q2))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
    MAP_EVERY EXISTS_TAC [`w1 + w2:num`;
      `\z:complex. (f1:complex->complex) z * (g2:complex->complex) z +
                   (f2:complex->complex) z * (g1:complex->complex) z`;
      `\z:complex. (g1:complex->complex) z * (g2:complex->complex) z`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f1:complex->complex`; `g2:complex->complex`;
                   `p1:(1->num)->int`; `q2:(1->num)->int`]
           IS_INTEGRAL_QEXP_MUL_QEXP1) THEN
    MP_TAC(ISPECL [`f2:complex->complex`; `g1:complex->complex`;
                   `p2:(1->num)->int`; `q1:(1->num)->int`]
           IS_INTEGRAL_QEXP_MUL_QEXP1) THEN
    MP_TAC(ISPECL [`g1:complex->complex`; `g2:complex->complex`;
                   `q1:(1->num)->int`; `q2:(1->num)->int`]
           IS_INTEGRAL_QEXP_MUL_QEXP1) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC MODULAR_FORM_ADD THEN CONJ_TAC THENL
       [ALL_TAC; ONCE_REWRITE_TAC[ADD_SYM]] THEN
      MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
      MP_TAC(BETA_RULE(ISPECL
       [`\z:complex. (f1:complex->complex) z * (g2:complex->complex) z`;
        `\z:complex. (f2:complex->complex) z * (g1:complex->complex) z`;
        `ring_mul (powser_ring integer_ring (:1)) p1 (q2:(1->num)->int)`;
        `ring_mul (powser_ring integer_ring (:1)) p2 (q1:(1->num)->int)`]
       IS_INTEGRAL_QEXP_ADD_NEG_QEXP1)) THEN
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_neg (laurent_field k) (int_series_c k p1) =
      int_series_c (k:A ring) (ring_neg (powser_ring integer_ring (:1)) p1)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
    MAP_EVERY EXISTS_TAC [`w1:num`; `\z:complex. --((f1:complex->complex) z)`;
                          `g1:complex->complex`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\z. --((f1:complex->complex) z)) = (\z. --Cx(&1) * f1 z)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC MODULAR_FORM_CMUL THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`f1:complex->complex`; `g1:complex->complex`;
                     `p1:(1->num)->int`; `q1:(1->num)->int`]
             IS_INTEGRAL_QEXP_ADD_NEG_QEXP1) THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC THEN
    SUBGOAL_THEN `~(int_series_c (k:A ring) p1 = ring_0 (laurent_field k))`
    ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_DIV_EQ_0]; ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
    MAP_EVERY EXISTS_TAC [`w1:num`; `g1:complex->complex`;
                          `f1:complex->complex`] THEN
    ASM_REWRITE_TAC[]]);;

let INT_SERIES_C_POLY_CONST = prove
 (`!(k:A ring) a.
        int_series_c k (poly_const integer_ring a) =
        laurent_const k (ring_of_int k a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_SERIES_C; laurent_const; poly_const]
    THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[INTEGER_RING; RING_OF_INT_OF_NUM; RING_OF_NUM_0]);;

let IS_INTEGRAL_QEXP_CONST = prove
 (`!a. qexp1 (\z:complex. Cx(real_of_int a)) /\
       is_integral_qexp (\z:complex. Cx(real_of_int a))
                        (poly_const integer_ring a)`,
  GEN_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`0`; `group_carrier modular_group`] THEN
    REWRITE_TAC[MODULAR_FORM_CONST] THEN
    REWRITE_TAC[MAT2_TPOW_1] THEN MESON_TAC[MAT2_T_IN_SL2Z];
    ALL_TAC] THEN
  SIMP_TAC[IS_INTEGRAL_QEXP; QCOEFF_CONST; REAL_LT_01; poly_const;
           monomial_1] THEN
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGER_RING; int_of_num_th]);;

let RATIONAL_FIELD_RING_OF_INT = prove
 (`!a. ring_of_int rational_field a = real_of_int a`,
  SUBGOAL_THEN `!n. ring_of_num rational_field n = &n` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num; RATIONAL_FIELD_CLAUSES; GSYM
      REAL_OF_NUM_SUC];
    ALL_TAC] THEN
  GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC) (SPEC `a:int` INT_IMAGE)
    THEN
  ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG; RATIONAL_FIELD_CLAUSES;
                  int_neg_th; int_of_num_th]);;

let LAURENT_CONST_IN_INT_FORM_RATIOS_C_RAT = prove
 (`!G c. c IN ring_carrier rational_field
         ==> laurent_const rational_field c IN
             int_form_ratios_c rational_field G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?a b:int. ~(b = &0) /\ c = real_of_int a / real_of_int b`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IN_RATIONAL_FIELD; RATIONAL_ALT]) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN STRIP_TAC THEN
    EXISTS_TAC `if &0 <= (c:real) then &(p:num):int else --(&p)` THEN
    EXISTS_TAC `&(q:num):int` THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN COND_CASES_TAC THEN
    REWRITE_TAC[int_neg_th; int_of_num_th; real_div; REAL_MUL_LNEG] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[real_div]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [SIMP_TAC[LRE_EMBED_HOM; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(MATCH_MP LAURENT_CONST FIELD_RATIONAL_FIELD) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                 `laurent_const rational_field`] FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier rational_field /\ ~(x = &0)
        ==> ~(laurent_const rational_field x =
              ring_0 (laurent_field rational_field))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `laurent_field rational_field`;
                   `laurent_const rational_field`]
           FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING;
                 ring_monomorphism] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:real`; `ring_0 rational_field`]) THEN
    ASM_SIMP_TAC[RING_0; RING_HOMOMORPHISM_0; RATIONAL_FIELD_CLAUSES] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const rational_field (real_of_int a / real_of_int b) =
    ring_div (laurent_field rational_field)
      (int_series_c rational_field (poly_const integer_ring a))
      (int_series_c rational_field (poly_const integer_ring b))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_SERIES_C_POLY_CONST;
                RATIONAL_FIELD_RING_OF_INT] THEN
    SUBGOAL_THEN `real_of_int a / real_of_int b =
                  ring_div rational_field (real_of_int a) (real_of_int b)`
    SUBST1_TAC THENL
     [SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_INTEGER; INTEGER_REAL_OF_INT];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_RATIONAL_FIELD] THEN
    MESON_TAC[RATIONAL_INTEGER; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  MATCH_MP_TAC INT_FORM_RATIOS_C_DIV THEN
  MAP_EVERY EXISTS_TAC [`0`; `\z:complex. Cx(real_of_int a)`;
                        `\z:complex. Cx(real_of_int b)`] THEN
  REWRITE_TAC[MODULAR_FORM_CONST; IS_INTEGRAL_QEXP_CONST] THEN
  REWRITE_TAC[INT_SERIES_C_POLY_CONST;
              RATIONAL_FIELD_RING_OF_INT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IN_RATIONAL_FIELD] THEN
  CONJ_TAC THENL [MESON_TAC[RATIONAL_INTEGER; INTEGER_REAL_OF_INT]; ALL_TAC]
    THEN
  ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]);;

let INT_FORM_RATIOS_C_SUBSET_LAURENT_FIELD = prove
 (`!(k:A ring) G.
        field k
        ==> int_form_ratios_c k G SUBSET ring_carrier(laurent_field k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p:(1->num)->int. p IN ring_carrier(powser_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; INTEGER_RING;
                IN_UNIV; SUBSET_UNIV; INFINITE] THEN
    MESON_TAC[HAS_SIZE_1; HAS_SIZE; FINITE_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_DIV]);;

let QEXP_FUNCTION_FIELD_C_RAT_CARRIER = prove
 (`!G. ring_mat2 (&1) (&1) (&0) (&1) IN G
       ==> ring_carrier(qexp_function_field_c rational_field G) =
           int_form_ratios_c rational_field G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [SIMP_TAC[LRE_EMBED_HOM; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_RATIONAL_FIELD)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier rational_field
        ==> laurent_const rational_field c IN
            int_form_ratios_c rational_field G`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_CONST_IN_INT_FORM_RATIOS_C_RAT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 (laurent_field rational_field) IN
    int_form_ratios_c rational_field G /\
    ring_1 (laurent_field rational_field) IN
    int_form_ratios_c rational_field G`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th);
                                      GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)])
                                        THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `G:mat2->bool`]
    INT_FORM_RATIOS_C_SUBSET_LAURENT_FIELD) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `G:mat2->bool`]
    INT_FORM_RATIOS_C_CLOSED) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `int_form_ratios_c rational_field G subfield_of
    laurent_field rational_field`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN
    ASM_SIMP_TAC[subring_of] THEN
    TRY(CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
    GEN_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC `x = ring_0 (laurent_field rational_field)` THEN
    ASM_SIMP_TAC[RING_INV_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
    int_form_ratios_c rational_field G = int_form_ratios_c rational_field G`
  SUBST1_TAC THENL
   [REWRITE_TAC[SET_RULE `(s:A->bool) UNION t = t <=> s SUBSET t`] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]]);;

prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

let MEM_QEXP_FIELD_RAT_IFF_MEM_INT_FORM_RATIOS = prove
 (`!G x. G subgroup_of modular_group /\ sl2_t IN G
         ==> (x IN ring_carrier(qexp_function_field_c rational_field G) <=>
              x IN int_form_ratios_c rational_field G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `G:mat2->bool` QEXP_FUNCTION_FIELD_C_RAT_CARRIER) THEN
  ASM_REWRITE_TAC[MAT2_TPOW_1] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

the_interface := mg_ffk_joins_saved_interface;;
