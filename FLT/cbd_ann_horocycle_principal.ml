(* ========================================================================= *)
(* Langlands-Tunnell, the annihilator: the statement ANN_HOROCYCLE_PRINCIPAL *)
(* (consumer: ANN_COMP_ANNIHILATED of FLT/cbd_ann_companion_kernel.ml).      *)
(*                                                                           *)
(* The statement. k a number field, a a nonzero integer of k with a - 1 in   *)
(* the ideal mi of an annihilator element (the principal level of mi in the  *)
(* finite adelic group lies in the level ul), f a pure test function of the  *)
(* level ul with a unit factorization whose archimedean factor is accepted.  *)
(* Then the horocycle kernel cbd_horocycle k f x (FLT/cbd_ann_defs.ml)       *)
(* does not change when its second argument is multiplied on the left by     *)
(*   E0 = (prod_p E_p(diag(pu_p,1)^-h_p) * prod_v I_v(diag(1/v(a),1)))       *)
(*        * diag(a,1),                                                       *)
(* the first product over the primes p of a (E_p the embedding at p, pu_p    *)
(* the chosen irreducible element of the completed ring, h_p the valuation   *)
(* of a at p), the second over the infinite places v (I_v =                  *)
(* arch_gl_incl_at k v), diag(a,1) the principal element.                    *)
(*                                                                           *)
(* The proof. E0 = diag(e,1) for the idele e = (zp zq) a (PART 4: the two    *)
(* group_sums are diag(zp,1) and diag(zq,1); their components come from the  *)
(* homomorphisms local_at k q and evaluation at an embedding, with the two   *)
(* general lemmas on group_sum of PART 1). The component of e at a prime q   *)
(* is a unit of the completed ring O_q that is congruent to 1 modulo mi: at  *)
(* the primes of a it is a / pu^h, a unit by the valuations (3a), and mi is  *)
(* not inside q, so the congruence is empty; at the other primes it is a.    *)
(* The component of e at an embedding s is s(a) / |s(a)|, of absolute value  *)
(* 1 (PART 5). The criterion (3c): psi = cbd_horocycle k f x is left         *)
(* invariant under the unipotent matrices (CBDANN2_HOROCYCLE_UNIPOTENT of    *)
(* FLT/cbd_ann_finite.ml), right invariant under ul (f is) and right         *)
(* invariant under the elements of the maximal compact group with finite     *)
(* part 1 (f = fa * fq and fa is arch_bi_invariant: 2a); diag(e,1) =         *)
(* diag((1,xf),1) diag((ea,1),1); the first factor is in the principal       *)
(* level of mi (CBDANN2_PRINCIPAL_LEVEL_DIAG,                                *)
(* CBDANN2_DIAGONAL_PRINCIPAL_INVARIANT of FLT/cbd_ann_finite.ml), the       *)
(* second in the maximal compact group, whose conjugates by the maximal      *)
(* compact group stay there, and the Iwasawa argument (2b) applies.          *)
(*                                                                           *)
(* Not used: the hypotheses real_infinite_places k = {} (the entries         *)
(* 1/v(a) are real, so the inclusions are defined at real places too) and    *)
(* (!p. p IN s ==> ~(a IN p)).                                               *)
(*                                                                           *)
(* The file needs FLT/cbd_ann_finite.ml, switches type_invention_error       *)
(* off before the needs line and on for its own text (the entry value is     *)
(* put back at the end), pins the numeral priorities after the needs line    *)
(* and restores the interface at the end.                                    *)
(* Four type abbreviations are made for the text of the file and removed at  *)
(* its end.                                                                  *)
(* ========================================================================= *)

let cbd_ann_horocycle_principal_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_finite.ml";;
type_invention_error := true;;

let cbd_ann_horocycle_principal_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Type abbreviations for the text of this file only (removed at its end):   *)
(* adeles, GL2 of the adeles, finite adeles, the completed field at a prime. *)

new_type_abbrev("ann2c_adl",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("ann2c_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("ann2c_fin",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("ann2c_loc",
 `:(num->A->bool)#(num->A->bool)->bool`);;

(* ------------------------------------------------------------------------- *)
(* PART 1. General lemmas.                                                   *)
(*                                                                           *)
(* 1a. The image of a group_sum under a homomorphism when all terms, or all  *)
(* terms but one, have trivial image.                                        *)
(* No commutativity of the groups is assumed: the one term with nontrivial   *)
(* image commutes with the others.                                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUM_HOMOMORPHISM_TRIVIAL = prove
 (`!(G:A group) (H:B group) (f:A->B) (k:K->bool) (z:K->A).
        group_homomorphism (G,H) f /\
        (!i. i IN k /\ z i IN group_carrier G ==> f(z i) = group_id H)
        ==> f(group_sum G k z) = group_id H`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:A. (f:A->B) x = group_id H`; `G:A group`; `k:K->bool`; `z:K->A`]
   GROUP_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
              GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
    X_GEN_TAC `j:K` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

let GROUP_SUM_HOMOMORPHISM_SINGLE = prove
 (`!(G:A group) (H:B group) (f:A->B) (k:K->bool) (z:K->A) i.
        group_homomorphism (G,H) f /\ FINITE k /\ i IN k /\
        z i IN group_carrier G /\
        (!j. j IN k /\ ~(j = i) /\ z j IN group_carrier G
             ==> group_mul G (z i) (z j) = group_mul G (z j) (z i) /\
                 f(z j) = group_id H)
        ==> f(group_sum G k z) = f(z i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k = (i:K) INSERT (k DELETE i)` SUBST1_TAC THENL
   [UNDISCH_TAC `(i:K) IN k` THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `i:K`; `k DELETE (i:K)`; `z:K->A`]
    GROUP_SUM_CLAUSES_COMMUTING) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `k:K->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `j:K` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:K`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_DELETE] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(f:A->B)(group_sum G (k DELETE (i:K)) z) = group_id H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_HOMOMORPHISM_TRIVIAL THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:K` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
              GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_SIMP_TAC[GROUP_SUM; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* 1b. The matrices diag(x,1) in GL2 of a commutative ring.                  *)
(* (FLT/cbd_ann_companion_kernel.ml has the general diagonal forms           *)
(* RING_MAT2_DIAGONAL_MUL, GROUP_INV_MAT2_DIAGONAL,                          *)
(* GENERAL_LINEAR_GROUP_2_DIAGONAL_COMMUTE; that file is not under the       *)
(* needs lines of this one. CBDANN2C_DIAG1_POW is the local lemma xpow_mat   *)
(* of GL2_SATAKE_DIAG_POW_NAT, FLT/localgl2.ml.)                             *)
(* ------------------------------------------------------------------------- *)

let CBDANN2C_DIAG1_FORM = prove
 (`!(r:A ring) (m:A^2^2).
        m IN group_carrier(general_linear_group r) /\
        m$1$2 = ring_0 r /\ m$2$1 = ring_0 r /\ m$2$2 = ring_1 r
        ==> m = ring_mat2 (m$1$1) (ring_0 r) (ring_0 r) (ring_1 r) /\
            ring_unit r (m$1$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(m:A^2^2) = ring_mat2 (m$1$1) (ring_0 r) (ring_0 r) (ring_1 r)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(m:A^2^2) IN group_carrier(general_linear_group r)` THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN SIMP_TAC[]);;

let CBDANN2C_DIAG1_MUL = prove
 (`!(r:A ring) (m:A^2^2) (n:A^2^2).
        m IN group_carrier(general_linear_group r) /\
        m$1$2 = ring_0 r /\ m$2$1 = ring_0 r /\ m$2$2 = ring_1 r /\
        n IN group_carrier(general_linear_group r) /\
        n$1$2 = ring_0 r /\ n$2$1 = ring_0 r /\ n$2$2 = ring_1 r
        ==> group_mul (general_linear_group r) m n =
            ring_mat2 (ring_mul r (m$1$1) (n$1$1))
                      (ring_0 r) (ring_0 r) (ring_1 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`] CBDANN2C_DIAG1_FORM) THEN
  MP_TAC(ISPECL [`r:A ring`; `n:A^2^2`] CBDANN2C_DIAG1_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REWRITE_TAC[GSYM CBDANN2_GL_MUL; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_UNIT_IN_CARRIER; RING_0;
               RING_1; RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_LID;
               RING_MUL_RID]);;

let CBDANN2C_DIAG1_COMMUTE = prove
 (`!(r:A ring) (m:A^2^2) (n:A^2^2).
        m IN group_carrier(general_linear_group r) /\
        m$1$2 = ring_0 r /\ m$2$1 = ring_0 r /\ m$2$2 = ring_1 r /\
        n IN group_carrier(general_linear_group r) /\
        n$1$2 = ring_0 r /\ n$2$1 = ring_0 r /\ n$2$2 = ring_1 r
        ==> group_mul (general_linear_group r) m n =
            group_mul (general_linear_group r) n m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`; `n:A^2^2`] CBDANN2C_DIAG1_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `n:A^2^2`; `m:A^2^2`] CBDANN2C_DIAG1_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN MATCH_MP_TAC RING_MUL_SYM THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`] CBDANN2C_DIAG1_FORM) THEN
  MP_TAC(ISPECL [`r:A ring`; `n:A^2^2`] CBDANN2C_DIAG1_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

let CBDANN2C_DIAG1_INV = prove
 (`!(r:A ring) x.
        ring_unit r x
        ==> group_inv (general_linear_group r)
              (ring_mat2 x (ring_0 r) (ring_0 r) (ring_1 r)) =
            ring_mat2 (ring_inv r x) (ring_0 r) (ring_0 r) (ring_1 r)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_RINV_EQ o snd) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_UNIT_INV;
               RING_UNIT_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM CBDANN2_GL_MUL; CBDANN2_GL_ID; RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_INV; RING_0; RING_1;
               RING_UNIT_IN_CARRIER; RING_MUL_LINV; RING_MUL_RZERO;
               RING_MUL_LZERO; RING_MUL_LID; RING_MUL_RID]);;

let CBDANN2C_DIAG1_POW = prove
 (`!(r:A ring) x n.
        x IN ring_carrier r
        ==> group_pow (general_linear_group r)
              (ring_mat2 x (ring_0 r) (ring_0 r) (ring_1 r)) n =
            ring_mat2 (ring_pow r x n) (ring_0 r) (ring_0 r) (ring_1 r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; ring_pow; CBDANN2_GL_ID; RING_MATRIX_1_MAT2;
                  GSYM CBDANN2_GL_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_POW; RING_0; RING_1;
               RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_LID; RING_MUL_RID]);;

(* diag(x,1)^(-n) diag(1,x)^0 = diag(x^-n,1): the translations of            *)
(* ANN_HOROCYCLE_PRINCIPAL at the primes of a.                               *)

let CBDANN2C_DIAG1_ZPOW_NEG = prove
 (`!(r:A ring) x n.
        ring_unit r x
        ==> group_mul (general_linear_group r)
              (group_zpow (general_linear_group r)
                 (ring_mat2 x (ring_0 r) (ring_0 r) (ring_1 r)) (-- &n))
              (group_zpow (general_linear_group r)
                 (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) x) (&0)) =
            ring_mat2 (ring_inv r (ring_pow r x n))
                      (ring_0 r) (ring_0 r) (ring_1 r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_unit r (ring_pow r (x:A) n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_POW]; ALL_TAC] THEN
  REWRITE_TAC[GROUP_ZPOW_POW; GROUP_POW_0] THEN
  ASM_SIMP_TAC[CBDANN2C_DIAG1_POW; CBDANN2C_DIAG1_INV] THEN
  MATCH_MP_TAC GROUP_MUL_RID THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_UNIT_1;
               RING_UNIT_INV]);;

(* ------------------------------------------------------------------------- *)
(* 1c. Finite adeles: the splice of 0 at 0 and of 1 at 1. (The first is      *)
(* FINITE_ADELE_SPLICE_ZERO of FLT/cbd_ann_companion_kernel.ml, with         *)
(* its proof.)                                                               *)
(* ------------------------------------------------------------------------- *)

let CBDANN2C_SPLICE_ZERO_ONE = prove
 (`!(r:A ring) (p:A->bool).
        finite_adele_splice r p (ring_0(finite_adele_ring r))
          (ring_0(fraction_ring(adic_completion_ring r p))) =
        ring_0(finite_adele_ring r) /\
        finite_adele_splice r p (ring_1(finite_adele_ring r))
          (ring_1(fraction_ring(adic_completion_ring r p))) =
        ring_1(finite_adele_ring r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_adele_splice; FINITE_ADELE_RING; RESTRICTION_EXTENSION;
              IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART 2. The horocycle kernel and the Iwasawa argument.                    *)
(*                                                                           *)
(* 2a. The kernel is right invariant in its second variable under every w    *)
(* with f(g w) = f(g) for all g. A function with a unit factorization whose  *)
(* archimedean factor is arch_bi_invariant is right invariant under the      *)
(* elements of the maximal compact group with finite part 1.                 *)
(* ------------------------------------------------------------------------- *)

let CBDANN2C_HOROCYCLE_RIGHT_INVARIANT = prove
 (`!(k:A ring) (f:ann2c_gl->complex) x y w.
        number_field k /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        w IN group_carrier(general_linear_group(adele_ring k)) /\
        (!m. m IN group_carrier(general_linear_group(adele_ring k))
             ==> f(ring_matrix_mul (adele_ring k) m w) = f m)
        ==> cbd_horocycle k f x (ring_matrix_mul (adele_ring k) y w) =
            cbd_horocycle k f x y`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  REWRITE_TAC[cbd_horocycle; CBDANN2_GL_MUL] THEN
  MP_TAC(ISPEC `k:A ring` ADELE_RING_HAAR_EXISTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC
   `hm = @m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
                          (adele_topology k) m` THEN
  DISCH_THEN(LABEL_TAC "hm") THEN
  SUBGOAL_THEN
   `measure_carrier (hm:(ann2c_adl)measure_space) =
    ring_carrier(adele_ring (k:A ring))`
  (LABEL_TAC "mc") THENL
   [USE_THEN "hm" MP_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDANN2_MEASURE_INTEGRAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:ann2c_adl` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring (k:A ring)))
      (group_inv (general_linear_group(adele_ring k)) (x:ann2c_gl))
      (ring_mat2 (ring_1(adele_ring k)) (t:ann2c_adl)
                 (ring_0(adele_ring k)) (ring_1(adele_ring k))) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN
    ASM_SIMP_TAC[GROUP_INV; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                 RING_UNIT_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
  REWRITE_TAC[GSYM CBDANN2_GL_MUL] THEN USE_THEN "h5" MATCH_MP_TAC THEN
  REWRITE_TAC[CBDANN2_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL]);;

let CBDANN2C_GL_SND_HOM = prove
 (`!(k:A ring).
        group_homomorphism
         (general_linear_group(adele_ring k),
          general_linear_group(finite_adele_ring(ring_of_integers k)))
         (ring_matrix_map SND:ann2c_gl->ann2c_fin^2^2)`,
  GEN_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND]);;

let CBDANN2C_TEST_FN_ARCH_INVARIANT = prove
 (`!(k:A ring) s1 (f:ann2c_gl->complex) fa fq fs y w.
        is_unit_factorization k s1 f fa fq fs /\
        arch_bi_invariant k fa /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        w IN adelic_maximal_compact k /\
        ring_matrix_map SND w =
        ring_matrix_1 (finite_adele_ring(ring_of_integers k))
        ==> f(ring_matrix_mul (adele_ring k) y w) = f y`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  SUBGOAL_THEN
   `(w:ann2c_gl) IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
  (LABEL_TAC "wg") THENL
   [MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) y (w:ann2c_gl) IN
    group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "gw") THENL
   [REWRITE_TAC[CBDANN2_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  USE_THEN "h1" (MP_TAC o last o CONJUNCTS o
    REWRITE_RULE[is_unit_factorization]) THEN
  DISCH_THEN(fun th -> USE_THEN "gw" (fun gw -> USE_THEN "h3" (fun h3 ->
    REWRITE_TAC[MATCH_MP th gw; MATCH_MP th h3]))) THEN
  SUBGOAL_THEN
   `!m:ann2c_gl. (lambda i j. FST(m$i$j)) = ring_matrix_map FST m /\
                 (lambda i j. SND(m$i$j)) = ring_matrix_map SND m`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ring_matrix_map]; ALL_TAC] THEN
  MP_TAC(MATCH_MP CBDANN2_HOM
   (ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "a4")))) THEN
  MP_TAC(MATCH_MP CBDANN2_HOM (ISPEC `k:A ring` CBDANN2C_GL_SND_HOM)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "s4")))) THEN
  REWRITE_TAC[CBDANN2_GL_MUL] THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `group_mul
     (general_linear_group(finite_adele_ring(ring_of_integers (k:A ring))))
     (ring_matrix_map SND (y:ann2c_gl))
     (ring_matrix_1 (finite_adele_ring(ring_of_integers k))) =
    ring_matrix_map SND y`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CBDANN2_GL_ID] THEN MATCH_MP_TAC GROUP_MUL_RID THEN
    USE_THEN "s1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (y:ann2c_gl) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring))) /\
    ring_matrix_map FST (w:ann2c_gl) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "a1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "h2" (MP_TAC o SPECL
   [`ring_matrix_map FST (y:ann2c_gl)`;
    `ring_matrix_1 (infinite_adele_ring (k:A ring)):
     ((A->complex)->complex)^2^2`;
    `ring_matrix_map FST (w:ann2c_gl)`] o
   CONV_RULE(TOP_DEPTH_CONV let_CONV) o REWRITE_RULE[arch_bi_invariant]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM CBDANN2_GL_ID; GROUP_ID] THEN
    CONJ_TAC THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THENL
     [REWRITE_TAC[CBDANN2_GL_ID; INFINITE_ADELE_MATRIX_LAMBDA_EVAL;
                  RING_MATRIX_1_MAT2; RING_MATRIX_MAP_MAT2] THEN
      REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
      ASM_REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
      REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO;
                  COMPLEX_SUB_RZERO; COMPLEX_ADD_RID; COMPLEX_ADD_LID;
                  COMPLEX_NORM_CX; REAL_ABS_NUM];
      SUBGOAL_THEN
       `((lambda i j. ((ring_matrix_map FST (w:ann2c_gl))$i$j)
                      (e:A->complex)):complex^2^2) =
        (lambda i j. FST(w$i$j) e)`
      SUBST1_TAC THENL
       [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map]; ALL_TAC] THEN
      USE_THEN "h4" MP_TAC THEN
      REWRITE_TAC[adelic_maximal_compact; IN_ELIM_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[CBDANN2_GL_MUL; GSYM CBDANN2_GL_ID] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* 2b. The Iwasawa argument in general form: a function psi on GL2 of the    *)
(* adeles that is left invariant under the unipotent matrices is left        *)
(* invariant under a diagonal element d as soon as it is right invariant     *)
(* under the conjugates c^-1 d c, c in the maximal compact group: y = b c    *)
(* (ADELE_GL2_IWASAWA), d b = n(t) b d, and b d c = (b c) (c^-1 d c). (The   *)
(* proof is that of CBDANN2_DIAGONAL_PRINCIPAL_INVARIANT of                  *)
(* FLT/cbd_ann_finite.ml, with the hypothesis on the conjugates in           *)
(* the place of the normality of the principal level.)                       *)
(* ------------------------------------------------------------------------- *)

let CBDANN2C_DIAGONAL_CONJ_INVARIANT = prove
 (`!(k:A ring) (psi:ann2c_gl->complex) (d:ann2c_gl) y.
        number_field k /\
        (!t m. t IN ring_carrier(adele_ring k) /\
               m IN group_carrier(general_linear_group(adele_ring k))
               ==> psi(ring_matrix_mul (adele_ring k)
                         (ring_mat2 (ring_1(adele_ring k)) t
                                    (ring_0(adele_ring k))
                                    (ring_1(adele_ring k))) m) = psi m) /\
        (!c m. c IN adelic_maximal_compact k /\
               m IN group_carrier(general_linear_group(adele_ring k))
               ==> psi(ring_matrix_mul (adele_ring k) m
                        (ring_matrix_mul (adele_ring k)
                          (ring_matrix_mul (adele_ring k)
                            (group_inv (general_linear_group(adele_ring k)) c)
                            d) c)) = psi m) /\
        d IN group_carrier(general_linear_group(adele_ring k)) /\
        d$1$2 = ring_0(adele_ring k) /\ d$2$1 = ring_0(adele_ring k) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> psi(ring_matrix_mul (adele_ring k) d y) = psi y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDANN2_GL_MUL] THEN
  CBDANN2_LABEL_HYPS_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:ann2c_gl`] ADELE_GL2_IWASAWA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CBDANN2_GL_MUL; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:ann2c_gl`; `c:ann2c_gl`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bg") (CONJUNCTS_THEN2
   (LABEL_TAC "b21") (CONJUNCTS_THEN2 (LABEL_TAC "cm") SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN
   `(c:ann2c_gl) IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
  (LABEL_TAC "cg") THENL
   [MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "h4" (LABEL_TAC "dg") THEN
  ABBREV_TAC `b11 = (b:ann2c_gl)$1$1` THEN
  ABBREV_TAC `b12 = (b:ann2c_gl)$1$2` THEN
  ABBREV_TAC `b22 = (b:ann2c_gl)$2$2` THEN
  ABBREV_TAC `d11 = (d:ann2c_gl)$1$1` THEN
  ABBREV_TAC `d22 = (d:ann2c_gl)$2$2` THEN
  SUBGOAL_THEN
   `(b:ann2c_gl) = ring_mat2 b11 b12 (ring_0(adele_ring k)) b22 /\
    (d:ann2c_gl) =
    ring_mat2 d11 (ring_0(adele_ring k)) (ring_0(adele_ring k)) d22`
  (CONJUNCTS_THEN2 (LABEL_TAC "be" o MATCH_MP (TAUT `p ==> ~ ~p`))
                   (LABEL_TAC "de" o MATCH_MP (TAUT `p ==> ~ ~p`))) THENL
   [CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) b11 /\
    b12 IN ring_carrier(adele_ring k) /\
    ring_unit (adele_ring k) b22 /\
    ring_unit (adele_ring k) d11 /\ ring_unit (adele_ring k) d22`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "bg" MP_TAC THEN USE_THEN "dg" MP_TAC THEN
    USE_THEN "be" (fun th -> USE_THEN "de" (fun th' ->
      REWRITE_TAC[REWRITE_RULE[] th; REWRITE_RULE[] th'])) THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `b11 IN ring_carrier(adele_ring (k:A ring)) /\
    b22 IN ring_carrier(adele_ring k) /\
    d11 IN ring_carrier(adele_ring k) /\
    d22 IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?t. t IN ring_carrier(adele_ring (k:A ring)) /\
        ring_mul (adele_ring k) t (ring_mul (adele_ring k) b22 d22) =
        ring_sub (adele_ring k) (ring_mul (adele_ring k) d11 b12)
                                (ring_mul (adele_ring k) b12 d22)`
  (X_CHOOSE_THEN `t:ann2c_adl`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tq"))) THENL
   [EXISTS_TAC
     `ring_mul (adele_ring (k:A ring))
        (ring_sub (adele_ring k) (ring_mul (adele_ring k) d11 b12)
                                 (ring_mul (adele_ring k) b12 d22))
        (ring_inv (adele_ring k) (ring_mul (adele_ring k) b22 d22))` THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_INV; GSYM RING_MUL_ASSOC;
                 RING_MUL_LINV; RING_UNIT_MUL; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring k)) d b =
    group_mul (general_linear_group(adele_ring k))
      (ring_mat2 (ring_1(adele_ring (k:A ring))) t (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (group_mul (general_linear_group(adele_ring k)) b d)`
  (LABEL_TAC "db") THENL
   [USE_THEN "be" (fun th -> USE_THEN "de" (fun th' ->
      REWRITE_TAC[REWRITE_RULE[] th; REWRITE_RULE[] th'])) THEN
    REWRITE_TAC[GSYM CBDANN2_GL_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_0; RING_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_UNIPOTENT; RING_0; RING_1; RING_MUL;
                 RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_RZERO] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDANN2_RING_ADD_SUB THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mat2 (ring_1(adele_ring (k:A ring))) t (ring_0(adele_ring k))
                 (ring_1(adele_ring k))) IN
    group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "ng") THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring k)) d
      (group_mul (general_linear_group(adele_ring k)) b c) =
    group_mul (general_linear_group(adele_ring k))
      (ring_mat2 (ring_1(adele_ring (k:A ring))) t (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (group_mul (general_linear_group(adele_ring k))
        (group_mul (general_linear_group(adele_ring k)) b d) c)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_mul (general_linear_group(adele_ring (k:A ring)))
        (group_mul (general_linear_group(adele_ring k)) d b)
        (c:ann2c_gl)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[];
      USE_THEN "db" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(psi:ann2c_gl->complex)
      (group_mul (general_linear_group(adele_ring (k:A ring)))
        (group_mul (general_linear_group(adele_ring k)) b d) c)` THEN
  CONJ_TAC THENL
   [USE_THEN "h2" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(ann2c_gl)group`;
    `b:ann2c_gl`; `c:ann2c_gl`; `d:ann2c_gl`]
   CBDANN2_CONJ_SWAP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "h3" MATCH_MP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* PART 3. Units of the completions and the criterion.                       *)
(*                                                                           *)
(* 3a. For a nonzero integer a of k, a nonzero prime q and an irreducible    *)
(* element pv of the completed ring O_q, the element a / pv^h, h the         *)
(* valuation of a at q, is a unit of O_q: the valuation of the completed     *)
(* field at the ideal generated by pv is 1 at pv (DVR_UNIFORMIZER_VALUATION, *)
(* ANT/dedekind_valuation.ml) and h at a                                     *)
(* (DEDEKIND_ADIC_COMPLETION_VALUATION_FRACTIONATE, FLT/adeles.ml, for       *)
(* the ideal generated by the image of q, which is the same maximal ideal).  *)
(* ------------------------------------------------------------------------- *)

let CBDANN2C_COMPLETION_QUOTIENT_UNIT = prove
 (`!(k:A ring) q a pv.
        number_field k /\
        prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
        a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) q) pv
        ==> ?w. ring_unit (adic_completion_ring (ring_of_integers k) q) w /\
                ring_mul
                  (fraction_ring(adic_completion_ring (ring_of_integers k) q))
                  (ring_inv
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) q))
                    (ring_pow
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) q))
                      (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) q)
                         {b | ring_regular
                                (adic_completion_ring (ring_of_integers k) q)
                                b} pv)
                      (num_of_int
                        (dedekind_valuation (ring_of_integers k,k) I q a))))
                  (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) q)
                     {b | ring_regular
                            (adic_completion_ring (ring_of_integers k) q) b}
                     (adic_completion_ring_map (ring_of_integers k) q a)) =
                ring_fractionate
                  (adic_completion_ring (ring_of_integers k) q)
                  {b | ring_regular
                         (adic_completion_ring (ring_of_integers k) q) b} w`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  USE_THEN "h1" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mono") (CONJUNCTS_THEN2
   (LABEL_TAC "ded") (LABEL_TAC "fof"))) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dvr") (CONJUNCTS_THEN2
   (LABEL_TAC "dedq") (CONJUNCTS_THEN2 (LABEL_TAC "maxm") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ffq")))))) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "cmono" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`; `a:A`]
    DEDEKIND_ADIC_COMPLETION_VALUATION_FRACTIONATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "va") THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                 `q:A->bool`; `a:A`] DEDEKIND_VALUATION_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN(LABEL_TAC "vg") THEN
  USE_THEN "h6" (fun th ->
    let th' = GEN_REWRITE_RULE I [ring_irreducible] th in
    LABEL_TAC "pc" (CONJUNCT1 th') THEN
    LABEL_TAC "pz" (CONJUNCT1(CONJUNCT2 th'))) THEN
  ABBREV_TAC `oq = adic_completion_ring (ring_of_integers (k:A ring)) q` THEN
  ABBREV_TAC `kq = fraction_ring (oq:(num->A->bool)ring)` THEN
  ABBREV_TAC
   `frq = ring_fractionate (oq:(num->A->bool)ring)
                           {b | ring_regular oq b}` THEN
  ABBREV_TAC
   `cm = adic_completion_ring_map (ring_of_integers (k:A ring)) q` THEN
  ABBREV_TAC
   `n = ideal_valuation (ring_of_integers (k:A ring)) q
          (ideal_generated (ring_of_integers k) {a})` THEN
  USE_THEN "vg" (fun th -> REWRITE_TAC[th; NUM_OF_INT_OF_NUM]) THEN
  MP_TAC(ISPECL [`oq:(num->A->bool)ring`; `kq:(ann2c_loc)ring`;
                 `frq:(num->A->bool)->ann2c_loc`; `pv:num->A->bool`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "maxp")
   (CONJUNCTS_THEN2 (LABEL_TAC "prp") (CONJUNCTS_THEN2 (LABEL_TAC "nzp")
    (CONJUNCTS_THEN2 (LABEL_TAC "vp") (CONJUNCTS_THEN2 (K ALL_TAC)
      (LABEL_TAC "uc"))))))) THEN
  SUBGOAL_THEN
   `ideal_generated (oq:(num->A->bool)ring) (IMAGE (cm:A->num->A->bool) q) =
    ideal_generated oq {pv}`
  (LABEL_TAC "mm") THENL
   [SUBGOAL_THEN `local_ring (oq:(num->A->bool)ring)` ASSUME_TAC THENL
     [USE_THEN "dvr" MP_TAC THEN SIMP_TAC[DVR]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      let th' = MATCH_MP LOCAL_RING_MAXIMAL_IDEAL_NONUNITS th in
      USE_THEN "maxm" (MP_TAC o REWRITE_RULE[th']) THEN
      USE_THEN "maxp" (MP_TAC o REWRITE_RULE[th'])) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "mm" (fun th ->
    REMOVE_THEN "va" (LABEL_TAC "va" o REWRITE_RULE[th])) THEN
  USE_THEN "ffq" (STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `(cm:A->num->A->bool) a IN ring_carrier oq /\ ~(cm a = ring_0 oq)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ring_of_integers (k:A ring)` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `oq:(num->A->bool)ring`;
                     `cm:A->num->A->bool`; `a:A`] RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(frq:(num->A->bool)->ann2c_loc) pv IN ring_carrier kq /\
    ~(frq pv = ring_0 kq) /\
    frq((cm:A->num->A->bool) a) IN ring_carrier kq /\
    ~(frq(cm a) = ring_0 kq)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `oq:(num->A->bool)ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`oq:(num->A->bool)ring`; `kq:(ann2c_loc)ring`;
                     `frq:(num->A->bool)->ann2c_loc`; `pv:num->A->bool`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `oq:(num->A->bool)ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`oq:(num->A->bool)ring`; `kq:(ann2c_loc)ring`;
                     `frq:(num->A->bool)->ann2c_loc`;
                     `(cm:A->num->A->bool) a`] RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow kq ((frq:(num->A->bool)->ann2c_loc) pv) n IN ring_carrier kq /\
    ~(ring_pow kq (frq pv) n = ring_0 kq)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv kq (ring_pow kq ((frq:(num->A->bool)->ann2c_loc) pv) n) IN
    ring_carrier kq /\
    ~(ring_inv kq (ring_pow kq (frq pv) n) = ring_0 kq)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`oq:(num->A->bool)ring`; `kq:(ann2c_loc)ring`;
                 `frq:(num->A->bool)->ann2c_loc`;
                 `ideal_generated (oq:(num->A->bool)ring) {pv}`;
                 `(frq:(num->A->bool)->ann2c_loc) pv`; `n:num`]
    DEDEKIND_VALUATION_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "vp" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "v3") THEN
  MP_TAC(ISPECL [`oq:(num->A->bool)ring`; `kq:(ann2c_loc)ring`;
                 `frq:(num->A->bool)->ann2c_loc`;
                 `ideal_generated (oq:(num->A->bool)ring) {pv}`;
                 `ring_pow kq ((frq:(num->A->bool)->ann2c_loc) pv) n`]
    DEDEKIND_VALUATION_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "v3" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "v2") THEN
  MP_TAC(ISPECL [`oq:(num->A->bool)ring`; `kq:(ann2c_loc)ring`;
                 `frq:(num->A->bool)->ann2c_loc`;
                 `ideal_generated (oq:(num->A->bool)ring) {pv}`;
                 `ring_inv kq
                    (ring_pow kq ((frq:(num->A->bool)->ann2c_loc) pv) n)`;
                 `(frq:(num->A->bool)->ann2c_loc) ((cm:A->num->A->bool) a)`]
    DEDEKIND_VALUATION_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "v2" (fun th -> USE_THEN "va" (fun th' ->
    REWRITE_TAC[th; th'])) THEN
  REWRITE_TAC[INT_ARITH `--(&n * &1) + &n:int = &0`] THEN
  DISCH_THEN(LABEL_TAC "v1") THEN
  USE_THEN "uc" (MP_TAC o SPEC
   `ring_mul kq
      (ring_inv kq (ring_pow kq ((frq:(num->A->bool)->ann2c_loc) pv) n))
      (frq((cm:A->num->A->bool) a))`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  USE_THEN "v1" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:num->A->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 3b. A unit x of the finite adeles whose component at every prime q is a   *)
(* unit w of the completed ring O_q with w - 1 in the ideal of mi: x and     *)
(* x^-1 are integral and congruent to 1 modulo mi. (The general form of      *)
(* CBDANN2_LOCAL_UNIT_INTEGRAL and CBDANN2_LOCAL_UNIT_BALL of                *)
(* FLT/cbd_ann_finite.ml, whose x has the components 1 or those of a.)       *)
(* ------------------------------------------------------------------------- *)

let CBDANN2C_UNIT_COMPONENTS_LEVEL = prove
 (`!(k:A ring) mi x.
        number_field k /\
        ring_unit (finite_adele_ring(ring_of_integers k)) x /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
             ==> ?w. ring_unit
                       (adic_completion_ring (ring_of_integers k) q) w /\
                     x q =
                     ring_fractionate
                       (adic_completion_ring (ring_of_integers k) q)
                       {b | ring_regular
                              (adic_completion_ring (ring_of_integers k) q)
                              b} w /\
                     ring_sub (adic_completion_ring (ring_of_integers k) q) w
                       (ring_1 (adic_completion_ring (ring_of_integers k) q))
                     IN ideal_generated
                         (adic_completion_ring (ring_of_integers k) q)
                         (IMAGE (adic_completion_ring_map
                                   (ring_of_integers k) q) mi))
        ==> x IN integral_finite_adeles (ring_of_integers k) /\
            ring_inv (finite_adele_ring(ring_of_integers k)) x IN
            integral_finite_adeles (ring_of_integers k) /\
            ring_sub (finite_adele_ring(ring_of_integers k)) x
                     (ring_1 (finite_adele_ring(ring_of_integers k))) IN
            finite_adele_ideal_ball (ring_of_integers k) mi /\
            ring_sub (finite_adele_ring(ring_of_integers k))
                     (ring_inv (finite_adele_ring(ring_of_integers k)) x)
                     (ring_1 (finite_adele_ring(ring_of_integers k))) IN
            finite_adele_ideal_ball (ring_of_integers k) mi`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  SUBGOAL_THEN
   `x IN ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  (LABEL_TAC "xc") THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k})
        ==> (x:ann2c_fin) q IN
            IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) q)
                    {b | ring_regular
                           (adic_completion_ring (ring_of_integers k) q) b})
                  (ring_carrier
                    (adic_completion_ring (ring_of_integers k) q)) /\
            ring_inv (finite_adele_ring(ring_of_integers k)) x q IN
            IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) q)
                    {b | ring_regular
                           (adic_completion_ring (ring_of_integers k) q) b})
                  (ring_carrier
                    (adic_completion_ring (ring_of_integers k) q)) /\
            ring_sub (finite_adele_ring(ring_of_integers k)) x
              (ring_1 (finite_adele_ring(ring_of_integers k))) q IN
            IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) q)
                    {b | ring_regular
                           (adic_completion_ring (ring_of_integers k) q) b})
                  (ideal_generated
                    (adic_completion_ring (ring_of_integers k) q)
                    (IMAGE (adic_completion_ring_map (ring_of_integers k) q)
                           mi))`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `ring_0 (k:A ring)`]
      CBDANN2_LOCAL_COMPONENT_FACTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `ring_of_integers (k:A ring)` RING_0) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ev") (CONJUNCTS_THEN2
     (LABEL_TAC "fh") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "o1") (K ALL_TAC)))))) THEN
    USE_THEN "h3" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->A->bool` (CONJUNCTS_THEN2
     (LABEL_TAC "wu") (CONJUNCTS_THEN2 (LABEL_TAC "xq")
       (LABEL_TAC "wj")))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "xq" SUBST1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      USE_THEN "wu" (ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER);
      USE_THEN "ev" (fun th -> MP_TAC(ISPEC `x:ann2c_fin`
       (MATCH_MP RING_HOMOMORPHISM_INV th))) THEN
      USE_THEN "h2" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "xq" SUBST1_TAC THEN
      USE_THEN "fh" (fun fh -> USE_THEN "wu" (fun wu -> REWRITE_TAC
       [GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_INV fh) wu)])) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC RING_INV THEN
      USE_THEN "wu" (ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER);
      USE_THEN "ev" (fun th -> MP_TAC(ISPECL
       [`x:ann2c_fin`;
        `ring_1 (finite_adele_ring(ring_of_integers (k:A ring)))`]
       (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC]) THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "o1" SUBST1_TAC THEN USE_THEN "xq" SUBST1_TAC THEN
      USE_THEN "fh" (fun fh -> MP_TAC(ISPECL
       [`w:num->A->bool`;
        `ring_1 (adic_completion_ring (ring_of_integers (k:A ring)) q)`]
       (MATCH_MP RING_HOMOMORPHISM_SUB fh)) THEN
       REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 fh]) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[RING_1] THEN
        USE_THEN "wu" (ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER);
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      USE_THEN "wj" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN integral_finite_adeles (ring_of_integers (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDANN2_IN_INTEGRAL_FINITE_ADELES THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN X_GEN_TAC `q:A->bool` THEN
    DISCH_TAC THEN USE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (finite_adele_ring(ring_of_integers (k:A ring))) x IN
    integral_finite_adeles (ring_of_integers k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDANN2_IN_INTEGRAL_FINITE_ADELES THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN X_GEN_TAC `q:A->bool` THEN
    DISCH_TAC THEN USE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (finite_adele_ring(ring_of_integers (k:A ring))) x
             (ring_1 (finite_adele_ring(ring_of_integers k))) IN
    finite_adele_ideal_ball (ring_of_integers k) mi`
  ASSUME_TAC THENL
   [REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN X_GEN_TAC `q:A->bool` THEN
    DISCH_TAC THEN USE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`; `x:ann2c_fin`;
    `ring_inv (finite_adele_ring(ring_of_integers (k:A ring))) x`]
   CBDANN2_RING_INV_SUB_1) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_LINV]; ALL_TAC]) THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(ISPECL
   [`ring_of_integers (k:A ring)`; `mi:A->bool`]
   ADELICGL2_BALL_IDEAL)))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(ISPECL
   [`ring_of_integers (k:A ring)`; `mi:A->bool`]
   ADELICGL2_BALL_IDEAL)))) THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_NEG THEN
  SIMP_TAC[IN_SUBRING_1; INTEGRAL_FINITE_ADELES_SUBRING]);;

(* ------------------------------------------------------------------------- *)
(* 3c. The criterion. A function psi on GL2 of the adeles that is left       *)
(* invariant under the unipotent matrices, right invariant under a set ul    *)
(* that contains the principal level of mi in the finite adelic group, and   *)
(* right invariant under the elements of the maximal compact group with      *)
(* finite part 1, is left invariant under diag(e,1) for every idele e whose  *)
(* component at every prime is a unit congruent to 1 modulo mi and whose     *)
(* components at the embeddings have absolute value 1: diag(e,1) is          *)
(* diag((1,xf),1) diag((ea,1),1); the first factor lies in the principal     *)
(* level (CBDANN2_PRINCIPAL_LEVEL_DIAG, then                                 *)
(* CBDANN2_DIAGONAL_PRINCIPAL_INVARIANT), the second in the maximal compact  *)
(* group, which is a group (ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL), so that  *)
(* its conjugates are again there (then CBDANN2C_DIAGONAL_CONJ_INVARIANT).   *)
(* ------------------------------------------------------------------------- *)

let CBDANN2C_DIAGONAL_UNIT_INVARIANT = prove
 (`!(k:A ring) ul mi (psi:ann2c_gl->complex) (e:ann2c_adl) y.
        number_field k /\
        (!t m. t IN ring_carrier(adele_ring k) /\
               m IN group_carrier(general_linear_group(adele_ring k))
               ==> psi(ring_matrix_mul (adele_ring k)
                         (ring_mat2 (ring_1(adele_ring k)) t
                                    (ring_0(adele_ring k))
                                    (ring_1(adele_ring k))) m) = psi m) /\
        (!m u. m IN group_carrier(general_linear_group(adele_ring k)) /\
               u IN ul
               ==> psi(ring_matrix_mul (adele_ring k) m u) = psi m) /\
        (!m w. m IN group_carrier(general_linear_group(adele_ring k)) /\
               w IN adelic_maximal_compact k /\
               ring_matrix_map SND w =
               ring_matrix_1 (finite_adele_ring(ring_of_integers k))
               ==> psi(ring_matrix_mul (adele_ring k) m w) = psi m) /\
        adelic_principal_level k mi INTER finite_adelic_gl_subgroup k
        SUBSET ul /\
        ring_unit (adele_ring k) e /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
             ==> ?w. ring_unit
                       (adic_completion_ring (ring_of_integers k) q) w /\
                     SND e q =
                     ring_fractionate
                       (adic_completion_ring (ring_of_integers k) q)
                       {b | ring_regular
                              (adic_completion_ring (ring_of_integers k) q)
                              b} w /\
                     ring_sub (adic_completion_ring (ring_of_integers k) q) w
                       (ring_1 (adic_completion_ring (ring_of_integers k) q))
                     IN ideal_generated
                         (adic_completion_ring (ring_of_integers k) q)
                         (IMAGE (adic_completion_ring_map
                                   (ring_of_integers k) q) mi)) /\
        (!s. s IN complex_embeddings k ==> norm(FST e s) = &1) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> psi(ring_matrix_mul (adele_ring k)
                  (ring_mat2 e (ring_0(adele_ring k)) (ring_0(adele_ring k))
                             (ring_1(adele_ring k))) y) = psi y`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  ABBREV_TAC `ea = FST (e:ann2c_adl)` THEN
  ABBREV_TAC `xf = SND (e:ann2c_adl)` THEN
  SUBGOAL_THEN `(e:ann2c_adl) = (ea,xf)` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ea"; "xf"] THEN REWRITE_TAC[PAIR]; ALL_TAC] THEN
  USE_THEN "h6" (MP_TAC o REWRITE_RULE[adele_ring; RING_UNIT_PROD_RING]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eu") (LABEL_TAC "xu")) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:A->bool`; `xf:ann2c_fin`]
    CBDANN2C_UNIT_COMPONENTS_LEVEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    USE_THEN "h1" (fun h1 -> USE_THEN "xu" (fun xu ->
      LABEL_TAC "pl" (MATCH_MP CBDANN2_PRINCIPAL_LEVEL_DIAG
                        (CONJ h1 (CONJ xu th)))))) THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1(infinite_adele_ring (k:A ring)),(xf:ann2c_fin))
              (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) IN
    adelic_principal_level k mi INTER finite_adelic_gl_subgroup k`
  (LABEL_TAC "efin") THENL
   [REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM; DIMINDEX_2] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0] THEN
      ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
       `1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2
        ==> (i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT; ARITH_EQ] THEN
      REWRITE_TAC[adele_ring; PROD_RING; FST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 ((ea:(A->complex)->complex),
               ring_1(finite_adele_ring(ring_of_integers (k:A ring))))
              (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "eig") THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0] THEN
    ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map SND
      (ring_mat2 ((ea:(A->complex)->complex),
                  ring_1(finite_adele_ring(ring_of_integers (k:A ring))))
                 (ring_0(adele_ring k)) (ring_0(adele_ring k))
                 (ring_1(adele_ring k))) =
    ring_matrix_1 (finite_adele_ring(ring_of_integers k))`
  (LABEL_TAC "eis") THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MATRIX_1_MAT2; adele_ring;
                PROD_RING; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 ((ea:(A->complex)->complex),
               ring_1(finite_adele_ring(ring_of_integers (k:A ring))))
              (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) IN
    adelic_maximal_compact k`
  (LABEL_TAC "eik") THENL
   [MP_TAC(MATCH_MP IN_SUBGROUP_ID
     (ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL)) THEN
    REWRITE_TAC[adelic_maximal_compact; adelic_level_zero; IN_ELIM_THM;
                CBDANN2_GL_ID; RING_MATRIX_1_MAT2; CBDANN2_SND_MAT2] THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[adele_ring; PROD_RING; SND] o
               CONJUNCT2 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[adele_ring; PROD_RING; SND] THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2; RING_MAT2_COMPONENT] THEN
      REWRITE_TAC[adele_ring; PROD_RING; FST; INFINITE_ADELE_RING;
                  RESTRICTION] THEN
      ASM_REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
      REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO;
                  COMPLEX_SUB_RZERO; COMPLEX_ADD_RID; COMPLEX_ADD_LID;
                  COMPLEX_NORM_MUL] THEN
      USE_THEN "h8" (fun th -> ASM_SIMP_TAC[th; REAL_MUL_RID])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 ((ea:(A->complex)->complex),(xf:ann2c_fin))
              (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) =
    ring_matrix_mul (adele_ring k)
      (ring_mat2 (ring_1(infinite_adele_ring k),xf)
                 (ring_0(adele_ring k)) (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (ring_mat2 (ea,ring_1(finite_adele_ring(ring_of_integers k)))
                 (ring_0(adele_ring k)) (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(ring_1(infinite_adele_ring (k:A ring)),(xf:ann2c_fin)) IN
      ring_carrier(adele_ring k) /\
      ((ea:(A->complex)->complex),
       ring_1(finite_adele_ring(ring_of_integers k))) IN
      ring_carrier(adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_1] THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_0; RING_1;
                 RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_LID;
                 RING_MUL_RID] THEN
    REWRITE_TAC[RING_MAT2_EQ; adele_ring; PROD_RING; PAIR_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `ef:ann2c_gl =
    ring_mat2 (ring_1(infinite_adele_ring (k:A ring)),(xf:ann2c_fin))
              (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k))` THEN
  ABBREV_TAC
   `ei:ann2c_gl =
    ring_mat2 ((ea:(A->complex)->complex),
               ring_1(finite_adele_ring(ring_of_integers (k:A ring))))
              (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k))` THEN
  SUBGOAL_THEN
   `(ef:ann2c_gl) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  (LABEL_TAC "efg") THENL
   [USE_THEN "efin" MP_TAC THEN
    REWRITE_TAC[IN_INTER; finite_adelic_gl_subgroup; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k) (ef:ann2c_gl) (ei:ann2c_gl))
      (y:ann2c_gl) =
    ring_matrix_mul (adele_ring k) ef (ring_matrix_mul (adele_ring k) ei y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CBDANN2_GL_MUL] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (ei:ann2c_gl) (y:ann2c_gl) IN
    group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "eiy") THENL
   [REWRITE_TAC[CBDANN2_GL_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(psi:ann2c_gl->complex)
      (ring_matrix_mul (adele_ring (k:A ring)) (ei:ann2c_gl)
                       (y:ann2c_gl))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN2_DIAGONAL_PRINCIPAL_INVARIANT THEN
    MAP_EVERY EXISTS_TAC [`ul:ann2c_gl->bool`; `mi:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "ef" THEN REWRITE_TAC[RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDANN2C_DIAGONAL_CONJ_INVARIANT THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC; EXPAND_TAC "ei" THEN REWRITE_TAC[RING_MAT2_COMPONENT]] THEN
  MAP_EVERY X_GEN_TAC [`c:ann2c_gl`; `x:ann2c_gl`] THEN STRIP_TAC THEN
  USE_THEN "h4" MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `(c:ann2c_gl) IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[CBDANN2_GL_MUL] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL];
    SUBGOAL_THEN
     `group_inv (general_linear_group(adele_ring (k:A ring))) (c:ann2c_gl) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      group_mul (general_linear_group(adele_ring k))
        (group_inv (general_linear_group(adele_ring k)) c) ei IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_matrix_map SND (c:ann2c_gl) IN
      group_carrier
       (general_linear_group(finite_adele_ring(ring_of_integers k)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; ADELICGL2_SND_GL]; ALL_TAC] THEN
    MP_TAC(MATCH_MP CBDANN2_HOM (ISPEC `k:A ring` CBDANN2C_GL_SND_HOM)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "s3") (LABEL_TAC "s4")))) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM CBDANN2_GL_ID] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_LINV; GROUP_INV]]);;

(* ------------------------------------------------------------------------- *)
(* PART 4. The components of the two products.                               *)
(*                                                                           *)
(* 4a. A group_sum, over a finite set s of nonzero primes, of the embeddings *)
(* at p of matrices diag(x_p,1) of GL2 of the completed field at p is        *)
(* diag(z,1) for an idele z with archimedean part 1 and with the component   *)
(* x_q at the primes q of s, 1 at the other primes. (The components come     *)
(* from the homomorphisms local_at k q by the two lemmas of 1a; no induction *)
(* over s.)                                                                  *)
(* ------------------------------------------------------------------------- *)

let CBDANN2C_PRIME_SUM = prove
 (`!(k:A ring) s (m:(A->bool)->ann2c_loc^2^2).
        number_field k /\ FINITE s /\
        (!p. p IN s
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                 m p IN
                 group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p))) /\
                 (m p)$1$2 =
                 ring_0 (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p)) /\
                 (m p)$2$1 =
                 ring_0 (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p)) /\
                 (m p)$2$2 =
                 ring_1 (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p)))
        ==> ?z. group_sum (general_linear_group(adele_ring k)) s
                  (\p. finite_gl_embedding k
                         (local_gl_embedding (ring_of_integers k) p (m p))) =
                ring_mat2 z (ring_0(adele_ring k)) (ring_0(adele_ring k))
                            (ring_1(adele_ring k)) /\
                ring_unit (adele_ring k) z /\
                FST z = ring_1(infinite_adele_ring k) /\
                (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
                     ==> SND z q =
                         if q IN s then (m q)$1$1
                         else ring_1 (fraction_ring
                                (adic_completion_ring
                                   (ring_of_integers k) q)))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  ABBREV_TAC
   `fam:(A->bool)->ann2c_gl =
    \p. finite_gl_embedding k
          (local_gl_embedding (ring_of_integers (k:A ring)) p
             ((m:(A->bool)->ann2c_loc^2^2) p))` THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> (fam:(A->bool)->ann2c_gl) p IN
            group_carrier(general_linear_group(adele_ring (k:A ring))) /\
            (fam p)$1$2 = ring_0(adele_ring k) /\
            (fam p)$2$1 = ring_0(adele_ring k) /\
            (fam p)$2$2 = ring_1(adele_ring k) /\
            FST((fam p)$1$1) = ring_1(infinite_adele_ring k)`
  (LABEL_TAC "fp") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "h3" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    EXPAND_TAC "fam" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDANN2_EMB_FACTS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `(m:(A->bool)->ann2c_loc^2^2) p` o
                 CONJUNCT1) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      SIMP_TAC[finite_gl_embedding; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      ASM_REWRITE_TAC[ADELICGL2_LGE_MAT2_ENTRIES; CBDANN2C_SPLICE_ZERO_ONE;
                      adele_ring; PROD_RING; FST]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:ann2c_gl.
        x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        x$1$2 = ring_0(adele_ring k) /\ x$2$1 = ring_0(adele_ring k) /\
        x$2$2 = ring_1(adele_ring k) /\
        FST(x$1$1) = ring_1(infinite_adele_ring k)`;
    `general_linear_group(adele_ring (k:A ring)):(ann2c_gl)group`;
    `s:(A->bool)->bool`; `fam:(A->bool)->ann2c_gl`] GROUP_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GROUP_ID; CBDANN2_GL_ID; RING_MATRIX_1_MAT2;
                  RING_MAT2_COMPONENT] THEN
      REWRITE_TAC[adele_ring; PROD_RING; FST];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:ann2c_gl`; `y:ann2c_gl`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group(adele_ring (k:A ring)))
          (x:ann2c_gl) y IN
        group_carrier(general_linear_group(adele_ring k))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:ann2c_gl`; `y:ann2c_gl`]
        CBDANN2C_DIAG1_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:ann2c_gl`]
        CBDANN2C_DIAG1_FORM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT2) THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `y:ann2c_gl`]
        CBDANN2C_DIAG1_FORM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT2) THEN
      MP_TAC(ISPECL [`(x:ann2c_gl)$1$1`; `(y:ann2c_gl)$1$1`]
       (MATCH_MP RING_HOMOMORPHISM_MUL
         (ISPECL [`infinite_adele_ring (k:A ring)`;
                  `finite_adele_ring(ring_of_integers (k:A ring))`]
            RING_HOMOMORPHISM_FST))) THEN
      REWRITE_TAC[GSYM adele_ring] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_1];
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      USE_THEN "fp" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC
   `sm:ann2c_gl =
    group_sum (general_linear_group(adele_ring (k:A ring))) s
              (fam:(A->bool)->ann2c_gl)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sg") (CONJUNCTS_THEN2
   (LABEL_TAC "s12") (CONJUNCTS_THEN2 (LABEL_TAC "s21") (CONJUNCTS_THEN2
    (LABEL_TAC "s22") (LABEL_TAC "sf"))))) THEN
  EXISTS_TAC `(sm:ann2c_gl)$1$1` THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `sm:ann2c_gl`]
    CBDANN2C_DIAG1_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `SND((sm:ann2c_gl)$1$1) (q:A->bool) = (local_at (k:A ring) q sm)$1$1`
  SUBST1_TAC THENL
   [SIMP_TAC[local_at; LAMBDA_BETA; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`] CBDANN2_LOCAL_AT_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lh") THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> local_at k q ((fam:(A->bool)->ann2c_gl) p) =
            if q = p then (m:(A->bool)->ann2c_loc^2^2) p
            else group_id
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers (k:A ring)) q)))`
  (LABEL_TAC "lf") THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN EXPAND_TAC "fam" THEN
    USE_THEN "h3" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDANN2_EMB_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o
      SPECL [`q:A->bool`; `(m:(A->bool)->ann2c_loc^2^2) p`] o
      CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `(q:A->bool) IN s` THEN ASM_REWRITE_TAC[] THENL
   [USE_THEN "fp" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(ann2c_gl)group`;
      `general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) q)):
       (ann2c_loc^2^2)group`;
      `local_at (k:A ring) q`; `s:(A->bool)->bool`;
      `fam:(A->bool)->ann2c_gl`; `q:A->bool`]
     GROUP_SUM_HOMOMORPHISM_SINGLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN
      USE_THEN "fp" (MP_TAC o SPEC `j:A->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CBDANN2C_DIAG1_COMMUTE THEN ASM_REWRITE_TAC[];
        USE_THEN "lf" (MP_TAC o SPEC `j:A->bool`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THENL
         [UNDISCH_TAC `~(j:A->bool = q)` THEN ASM_REWRITE_TAC[];
          REFL_TAC]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "lf" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(ann2c_gl)group`;
      `general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) q)):
       (ann2c_loc^2^2)group`;
      `local_at (k:A ring) q`; `s:(A->bool)->bool`;
      `fam:(A->bool)->ann2c_gl`]
     GROUP_SUM_HOMOMORPHISM_TRIVIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN
      USE_THEN "lf" (MP_TAC o SPEC `j:A->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THENL
       [UNDISCH_TAC `~((q:A->bool) IN s)` THEN ASM_REWRITE_TAC[];
        REFL_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CBDANN2_GL_ID; RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT]]);;

(* ------------------------------------------------------------------------- *)
(* 4b. The inclusion at an infinite place v of diag(r,1), r a nonzero real   *)
(* number, is diag((zv,1),1), where zv is r at the embeddings of v (two      *)
(* conjugate ones, or one real one) and 1 at the others: an embedding s      *)
(* belongs to v exactly when its absolute value is v                         *)
(* (COMPLEX_EMBEDDINGS_NORM_FUN_EQ, ANT/infinite_places.ml). So a group_sum  *)
(* over the infinite places of such elements is diag(z,1) for an idele z     *)
(* with finite part 1 and the component r(v) at the embeddings of v.         *)
(* ------------------------------------------------------------------------- *)

let CBDANN2C_ARCH_INCL_DIAG = prove
 (`!(k:A ring) v r.
        v IN infinite_places k /\ ~(r = &0)
        ==> arch_gl_incl_at k v
              (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx(&1))) =
            ring_mat2
              (RESTRICTION (complex_embeddings k)
                 (\s. if (\x. norm(s x)) = v then Cx r else Cx(&1)),
               ring_1(finite_adele_ring(ring_of_integers k)))
              (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) /\
            ring_unit (infinite_adele_ring k)
              (RESTRICTION (complex_embeddings k)
                 (\s. if (\x. norm(s x)) = v then Cx r else Cx(&1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
  SUBGOAL_THEN
   `!s. s IN complex_embeddings (k:A ring)
        ==> ((\x. norm(s x)) = (v:A->real) <=>
             s = infinite_place_embedding k v \/
             s = RESTRICTION (ring_carrier k)
                   (cnj o infinite_place_embedding k v))`
  (LABEL_TAC "pl") THENL
   [X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) v`;
                   `s:A->complex`] COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN complex_embeddings (k:A ring)
        ==> RESTRICTION (complex_embeddings k)
              (\s. if (\x. norm(s x)) = (v:A->real) then Cx r else Cx(&1)) t =
            (if (\x. norm(t x)) = v then Cx r else Cx(&1))`
  (LABEL_TAC "zval") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION]; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    SIMP_TAC[arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; ARITH_EQ; CNJ_CX; COND_ID] THEN
    REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING; PAIR_EQ;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    USE_THEN "pl" (fun th -> FIRST_ASSUM(fun se ->
      REWRITE_TAC[MATCH_MP th se])) THEN
    ASM_CASES_TAC `s = infinite_place_embedding (k:A ring) v` THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "pl" (K ALL_TAC) THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE] THEN CONJ_TAC THENL
     [REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_EMBEDDINGS_CNJ) THEN
      SUBGOAL_THEN
       `(\x. norm(RESTRICTION (ring_carrier (k:A ring))
                    (cnj o (s:A->complex)) x)) =
        (\x. norm(s x))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`k:A ring`; `s:A->complex`;
          `RESTRICTION (ring_carrier (k:A ring)) (cnj o (s:A->complex))`]
         COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]]]);;

(* Evaluation of the archimedean part at an embedding, as a homomorphism of  *)
(* GL2 of the adeles to GL2 of the complex numbers.                          *)

let CBDANN2C_ARCH_EVAL_HOM = prove
 (`!(k:A ring) (s:A->complex).
        s IN complex_embeddings k
        ==> group_homomorphism
             (general_linear_group(adele_ring k),
              general_linear_group complex_ring)
             (\x:ann2c_gl.
                (ring_matrix_map (\z:(A->complex)->complex. z s)
                   (ring_matrix_map FST x)):complex^2^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:ann2c_gl.
        (ring_matrix_map (\z:(A->complex)->complex. z (s:A->complex))
           (ring_matrix_map FST x)):complex^2^2) =
    ring_matrix_map (\z. z s) o ring_matrix_map FST`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `general_linear_group(infinite_adele_ring (k:A ring)):
    (((A->complex)->complex)^2^2)group` THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_GL2_ADELE_ARCH] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_EVAL THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* The product over the infinite places: the shape by GROUP_SUM_CLOSED, the  *)
(* component at an embedding s from the one factor at the place of s        *)
(* (GROUP_SUM_HOMOMORPHISM_SINGLE with the homomorphism of                  *)
(* CBDANN2C_ARCH_EVAL_HOM).                                                 *)

let CBDANN2C_PLACE_SUM = prove
 (`!(k:A ring) (r:(A->real)->real).
        number_field k /\ (!v. v IN infinite_places k ==> ~(r v = &0))
        ==> ?z. group_sum (general_linear_group(adele_ring k))
                  (infinite_places k)
                  (\v. arch_gl_incl_at k v
                         (ring_mat2 (Cx(r v)) (Cx(&0)) (Cx(&0)) (Cx(&1)))) =
                ring_mat2 z (ring_0(adele_ring k)) (ring_0(adele_ring k))
                            (ring_1(adele_ring k)) /\
                ring_unit (adele_ring k) z /\
                SND z = ring_1(finite_adele_ring(ring_of_integers k)) /\
                (!s. s IN complex_embeddings k
                     ==> FST z s = Cx(r(\x. norm(s x))))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  ABBREV_TAC
   `fam:(A->real)->ann2c_gl =
    \v. arch_gl_incl_at (k:A ring) v
          (ring_mat2 (Cx((r:(A->real)->real) v)) (Cx(&0)) (Cx(&0))
                     (Cx(&1)))` THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> (fam:(A->real)->ann2c_gl) v =
            ring_mat2
              (RESTRICTION (complex_embeddings k)
                 (\s. if (\x. norm(s x)) = v then Cx(r v) else Cx(&1)),
               ring_1(finite_adele_ring(ring_of_integers k)))
              (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) /\
            ring_unit (infinite_adele_ring k)
              (RESTRICTION (complex_embeddings k)
                 (\s. if (\x. norm(s x)) = v then Cx(r v) else Cx(&1)))`
  (LABEL_TAC "fex") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN EXPAND_TAC "fam" THEN
    MATCH_MP_TAC CBDANN2C_ARCH_INCL_DIAG THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "h2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> (fam:(A->real)->ann2c_gl) v IN
            group_carrier(general_linear_group(adele_ring k)) /\
            (fam v)$1$2 = ring_0(adele_ring k) /\
            (fam v)$2$1 = ring_0(adele_ring k) /\
            (fam v)$2$2 = ring_1(adele_ring k) /\
            SND((fam v)$1$1) = ring_1(finite_adele_ring(ring_of_integers k))`
  (LABEL_TAC "fp") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "fex" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                RING_UNIT_1; RING_0] THEN
    ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:ann2c_gl.
        x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        x$1$2 = ring_0(adele_ring k) /\ x$2$1 = ring_0(adele_ring k) /\
        x$2$2 = ring_1(adele_ring k) /\
        SND(x$1$1) = ring_1(finite_adele_ring(ring_of_integers k))`;
    `general_linear_group(adele_ring (k:A ring)):(ann2c_gl)group`;
    `infinite_places (k:A ring)`; `fam:(A->real)->ann2c_gl`]
   GROUP_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GROUP_ID; CBDANN2_GL_ID; RING_MATRIX_1_MAT2;
                  RING_MAT2_COMPONENT] THEN
      REWRITE_TAC[adele_ring; PROD_RING; SND];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:ann2c_gl`; `y:ann2c_gl`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group(adele_ring (k:A ring)))
          (x:ann2c_gl) y IN
        group_carrier(general_linear_group(adele_ring k))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:ann2c_gl`; `y:ann2c_gl`]
        CBDANN2C_DIAG1_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:ann2c_gl`]
        CBDANN2C_DIAG1_FORM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT2) THEN
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `y:ann2c_gl`]
        CBDANN2C_DIAG1_FORM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT2) THEN
      MP_TAC(ISPECL [`(x:ann2c_gl)$1$1`; `(y:ann2c_gl)$1$1`]
       (MATCH_MP RING_HOMOMORPHISM_MUL
         (ISPECL [`infinite_adele_ring (k:A ring)`;
                  `finite_adele_ring(ring_of_integers (k:A ring))`]
            RING_HOMOMORPHISM_SND))) THEN
      REWRITE_TAC[GSYM adele_ring] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_1];
      X_GEN_TAC `v:A->real` THEN STRIP_TAC THEN
      USE_THEN "fp" (MP_TAC o SPEC `v:A->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC
   `sm:ann2c_gl =
    group_sum (general_linear_group(adele_ring (k:A ring)))
              (infinite_places k) (fam:(A->real)->ann2c_gl)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sg") (CONJUNCTS_THEN2
   (LABEL_TAC "s12") (CONJUNCTS_THEN2 (LABEL_TAC "s21") (CONJUNCTS_THEN2
    (LABEL_TAC "s22") (LABEL_TAC "sf"))))) THEN
  EXISTS_TAC `(sm:ann2c_gl)$1$1` THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `sm:ann2c_gl`]
    CBDANN2C_DIAG1_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "sfm" o MATCH_MP (TAUT `p ==> ~ ~p`)) ASSUME_TAC) THEN
  USE_THEN "sfm" (fun th ->
    CONJ_TAC THENL [ACCEPT_TAC(REWRITE_RULE[] th); ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ABBREV_TAC `w:A->real = \x. norm((s:A->complex) x)` THEN
  SUBGOAL_THEN `(w:A->real) IN infinite_places (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `s:A->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> ring_matrix_map (\z:(A->complex)->complex. z (s:A->complex))
              (ring_matrix_map FST ((fam:(A->real)->ann2c_gl) v)) =
            ring_mat2 (if w = v then Cx(r v) else Cx(&1))
                      (Cx(&0)) (Cx(&0)) (Cx(&1))`
  (LABEL_TAC "evf") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "fex" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; adele_ring; PROD_RING; FST] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(ann2c_gl)group`;
    `general_linear_group complex_ring:(complex^2^2)group`;
    `\x:ann2c_gl.
        (ring_matrix_map (\z:(A->complex)->complex. z (s:A->complex))
           (ring_matrix_map FST x)):complex^2^2`;
    `infinite_places (k:A ring)`; `fam:(A->real)->ann2c_gl`; `w:A->real`]
   GROUP_SUM_HOMOMORPHISM_SINGLE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN2C_ARCH_EVAL_HOM THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_INFINITE_PLACES THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fp" (MP_TAC o SPEC `w:A->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      X_GEN_TAC `j:A->real` THEN STRIP_TAC THEN
      USE_THEN "fp" (MP_TAC o SPEC `w:A->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
      USE_THEN "fp" (MP_TAC o SPEC `j:A->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CBDANN2C_DIAG1_COMMUTE THEN ASM_REWRITE_TAC[];
        USE_THEN "evf" (MP_TAC o SPEC `j:A->real`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[CBDANN2_GL_ID; RING_MATRIX_1_MAT2; COMPLEX_RING_CLAUSES;
                    RING_MAT2_EQ] THEN
        COND_CASES_TAC THENL
         [UNDISCH_TAC `~(j:A->real = w)` THEN ASM_REWRITE_TAC[];
          REFL_TAC]]];
    ALL_TAC] THEN
  USE_THEN "evf" (MP_TAC o SPEC `w:A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_map (\z:(A->complex)->complex. z (s:A->complex))
      (ring_matrix_map FST (sm:ann2c_gl)) =
    ring_mat2 (FST(sm$1$1) s) (Cx(&0)) (Cx(&0)) (Cx(&1))`
  SUBST1_TAC THENL
   [USE_THEN "sfm" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
       [REWRITE_RULE[] th]) THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; adele_ring; PROD_RING; FST] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MAT2_EQ]);;

(* ------------------------------------------------------------------------- *)
(* PART 5. The element of ANN_HOROCYCLE_PRINCIPAL.                           *)
(*                                                                           *)
(* 5a. The primes of a nonzero integer a are finitely many nonzero primes;   *)
(* the chosen irreducible element of a completion; if a lies in the prime q  *)
(* and a - 1 in the ideal mi then mi is not inside q.                        *)
(* ------------------------------------------------------------------------- *)

let CBDANN2C_ANN_PRIMES = prove
 (`!(k:A ring) a.
        number_field k /\ a IN ring_carrier(ring_of_integers k) /\
        ~(a = ring_0 k)
        ==> FINITE(cbd_ann_primes k a) /\
            (!p. p IN cbd_ann_primes k a
                 ==> prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k})) /\
            (!q. prime_ideal (ring_of_integers k) q
                 ==> (q IN cbd_ann_primes k a <=> a IN q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `b /\ c /\ (b ==> a) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(a:A) IN {ring_0 (k:A ring)}` THEN
    ASM_REWRITE_TAC[IN_SING];
    SIMP_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
           ~(P = {ring_0 (ring_of_integers k)}) /\
           ~(dedekind_valuation (ring_of_integers k,k) I P (a:A) = &0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DEDEKIND_VALUATION_FINITE THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_OF_INTEGERS] THEN
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                     `p:A->bool`; `a:A`] DEDEKIND_VALUATION_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; I_THM] THEN INT_ARITH_TAC]]);;

let CBDANN2C_UNIFORMIZER = prove
 (`!(k:A ring) q.
        number_field k /\ prime_ideal (ring_of_integers k) q /\
        ~(q = {ring_0 k})
        ==> ring_irreducible (adic_completion_ring (ring_of_integers k) q)
              (@wq. ring_irreducible
                      (adic_completion_ring (ring_of_integers k) q) wq) /\
            ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers k) q))
              (ring_fractionate (adic_completion_ring (ring_of_integers k) q)
                 {b | ring_regular
                        (adic_completion_ring (ring_of_integers k) q) b}
                 (@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) q) wq))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_irreducible (adic_completion_ring (ring_of_integers (k:A ring)) q)
      (@wq. ring_irreducible
              (adic_completion_ring (ring_of_integers k) q) wq)`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN MATCH_MP_TAC DVR_EXISTS_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [field_of_fractions]) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_EQ_0]);;

let CBDANN2C_RING_SUB_SUB_1 = prove
 (`!r (a:A). a IN ring_carrier r
             ==> ring_sub r a (ring_sub r a (ring_1 r)) = ring_1 r`,
  RING_TAC);;

let CBDANN2C_NOT_SUBSET_PRIME = prove
 (`!(k:A ring) mi q a.
        prime_ideal (ring_of_integers k) q /\
        a IN ring_carrier(ring_of_integers k) /\ a IN q /\
        ring_sub k a (ring_1 k) IN mi
        ==> ~(mi SUBSET q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_sub k (a:A) (ring_1 k)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`; `a:A`;
                 `ring_sub k (a:A) (ring_1 k)`] IN_RING_IDEAL_SUB) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `a:A`]
    CBDANN2C_RING_SUB_SUB_1) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN
  UNDISCH_TAC `prime_ideal (ring_of_integers (k:A ring)) q` THEN
  REWRITE_TAC[prime_ideal; PROPER_IDEAL_UNIT] THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)` RING_UNIT_1) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  POP_ASSUM MP_TAC THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 5b. The idele of ANN_HOROCYCLE_PRINCIPAL: the product of zp (archimedean  *)
(* part 1, component pu^-h at the primes q of a, h the valuation of a at q,  *)
(* 1 at the other primes), of zq (finite part 1, component 1/|s(a)| at the   *)
(* embedding s) and of the principal idele of a is a unit congruent to 1     *)
(* modulo mi at every prime, of absolute value 1 at every embedding.         *)
(* ------------------------------------------------------------------------- *)

let CBDANN2C_ELEMENT = prove
 (`!(k:A ring) mi a (zp:ann2c_adl) (zq:ann2c_adl).
        number_field k /\ ring_ideal (ring_of_integers k) mi /\
        a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
        ring_sub k a (ring_1 k) IN mi /\
        ring_unit (adele_ring k) zp /\
        FST zp = ring_1(infinite_adele_ring k) /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
             ==> SND zp q =
                 if a IN q
                 then ring_inv
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) q))
                       (ring_pow
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) q))
                         (ring_fractionate
                            (adic_completion_ring (ring_of_integers k) q)
                            {b | ring_regular
                                   (adic_completion_ring
                                      (ring_of_integers k) q) b}
                            (@wq. ring_irreducible
                                    (adic_completion_ring
                                       (ring_of_integers k) q) wq))
                         (num_of_int
                           (dedekind_valuation (ring_of_integers k,k) I q a)))
                 else ring_1 (fraction_ring
                               (adic_completion_ring
                                  (ring_of_integers k) q))) /\
        ring_unit (adele_ring k) zq /\
        SND zq = ring_1(finite_adele_ring(ring_of_integers k)) /\
        (!s. s IN complex_embeddings k ==> FST zq s = Cx(inv(norm(s a))))
        ==> ring_unit (adele_ring k)
              (ring_mul (adele_ring k) (ring_mul (adele_ring k) zp zq)
                        (adele_map k a)) /\
            (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
                 ==> ?w. ring_unit
                           (adic_completion_ring (ring_of_integers k) q) w /\
                         SND (ring_mul (adele_ring k)
                                (ring_mul (adele_ring k) zp zq)
                                (adele_map k a)) q =
                         ring_fractionate
                           (adic_completion_ring (ring_of_integers k) q)
                           {b | ring_regular
                                  (adic_completion_ring
                                     (ring_of_integers k) q) b} w /\
                         ring_sub
                           (adic_completion_ring (ring_of_integers k) q) w
                           (ring_1
                             (adic_completion_ring (ring_of_integers k) q))
                         IN ideal_generated
                             (adic_completion_ring (ring_of_integers k) q)
                             (IMAGE (adic_completion_ring_map
                                       (ring_of_integers k) q) mi)) /\
            (!s. s IN complex_embeddings k
                 ==> norm(FST (ring_mul (adele_ring k)
                                 (ring_mul (adele_ring k) zp zq)
                                 (adele_map k a)) s) = &1)`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` (LABEL_TAC "ak") THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `field (k:A ring)` (LABEL_TAC "fk") THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map (k:A ring) a)`
  (LABEL_TAC "du") THENL
   [MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `xp = SND (zp:ann2c_adl)` THEN
  ABBREV_TAC `uq = FST (zq:ann2c_adl)` THEN
  SUBGOAL_THEN
   `(zp:ann2c_adl) = (ring_1(infinite_adele_ring (k:A ring)),xp)`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "xp" THEN USE_THEN "h7" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(zq:ann2c_adl) =
    (uq,ring_1(finite_adele_ring(ring_of_integers (k:A ring))))`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "uq" THEN USE_THEN "h10" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  USE_THEN "h6" (LABEL_TAC "xpu" o CONJUNCT2 o
    REWRITE_RULE[adele_ring; RING_UNIT_PROD_RING]) THEN
  USE_THEN "h9" (LABEL_TAC "uqu" o CONJUNCT1 o
    REWRITE_RULE[adele_ring; RING_UNIT_PROD_RING]) THEN
  SUBGOAL_THEN
   `xp IN ring_carrier(finite_adele_ring(ring_of_integers (k:A ring))) /\
    uq IN ring_carrier(infinite_adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[adele_map; adele_ring; PROD_RING] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LID] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `a:A`]
      CBDANN2_LOCAL_COMPONENT_FACTS) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ev") (CONJUNCTS_THEN2
     (LABEL_TAC "fh") (CONJUNCTS_THEN2 (LABEL_TAC "ca") (CONJUNCTS_THEN2
      (LABEL_TAC "pa") (CONJUNCTS_THEN2 (LABEL_TAC "o1") (CONJUNCTS_THEN2
       (LABEL_TAC "o0") (LABEL_TAC "un"))))))) THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    USE_THEN "h1" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(LABEL_TAC "ph") THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers k,k) I (a:A) IN
      ring_carrier(finite_adele_ring(ring_of_integers k))`
    ASSUME_TAC THENL
     [USE_THEN "ph" (MP_TAC o CONJUNCT1 o
        REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "ev" (fun th -> MP_TAC(ISPECL
     [`xp:ann2c_fin`; `finite_adele_map (ring_of_integers k,k) I (a:A)`]
     (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "pa" SUBST1_TAC THEN
    USE_THEN "h8" (MP_TAC o SPEC `q:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `(a:A) IN q` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`k:A ring`; `q:A->bool`] CBDANN2C_UNIFORMIZER) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `q:A->bool`; `a:A`;
        `@wq. ring_irreducible
                (adic_completion_ring (ring_of_integers (k:A ring)) q) wq`]
       CBDANN2C_COMPLETION_QUOTIENT_UNIT) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num->A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
      EXISTS_TAC `w:num->A->bool` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`; `mi:A->bool`]
        DEDEKIND_ADIC_COMPLETION_COPRIME_IDEAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
        MATCH_MP_TAC CBDANN2C_NOT_SUBSET_PRIME THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `a:A`] THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUB THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_1]];
      EXISTS_TAC
       `adic_completion_ring_map (ring_of_integers (k:A ring)) q a` THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "un" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC RING_MUL_LID THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `adic_completion_ring (ring_of_integers (k:A ring)) q` THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
          RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
        DISCH_THEN(LABEL_TAC "ch") THEN
        USE_THEN "ch" (fun ch -> MP_TAC(ISPECL
         [`a:A`; `ring_1 (ring_of_integers (k:A ring))`]
         (MATCH_MP RING_HOMOMORPHISM_SUB ch)) THEN
         REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 ch]) THEN
        (ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC]) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
        MATCH_MP_TAC IDEAL_GENERATED_INC THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
          DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `ring_of_integers (k:A ring)` THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          USE_THEN "h2" (MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC]]];
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
      INFINITE_ADELE_EVAL_CLAUSES) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`uq:(A->complex)->complex`; `infinite_adele_map (k:A ring) a`] o
     CONJUNCT1) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    USE_THEN "h11" (fun th -> FIRST_ASSUM(fun se ->
      REWRITE_TAC[MATCH_MP th se])) THEN
    ASM_REWRITE_TAC[infinite_adele_map; RESTRICTION] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV;
                REAL_ABS_NORM] THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`; `a:A`]
      COMPLEX_EMBEDDINGS_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* 5c. ANN_HOROCYCLE_PRINCIPAL.                                              *)
(* ------------------------------------------------------------------------- *)

let ANN_HOROCYCLE_PRINCIPAL = prove
 (`!(k:A ring) a ul s mi s1 f fa fq fs x y.
   number_field k /\ real_infinite_places k = {} /\
   a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
   cbd_level k s ul /\ cbd_annihilator_element k ul mi a /\
   (!p. p IN s ==> ~(a IN p)) /\
   cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
   is_unit_factorization k s1 f fa fq fs /\
   fa IN cbd_arch_accepted k /\
   x IN group_carrier(general_linear_group(adele_ring k)) /\
   y IN group_carrier(general_linear_group(adele_ring k))
   ==> cbd_horocycle k f x
         (ring_matrix_mul (adele_ring k)
            (group_mul (general_linear_group(adele_ring k))
               (group_sum (general_linear_group(adele_ring k))
                  (cbd_ann_primes k a)
                  (\p. finite_gl_embedding k
                         (local_gl_embedding (ring_of_integers k) p
                            (group_mul
                               (general_linear_group
                                 (fraction_ring
                                   (adic_completion_ring
                                      (ring_of_integers k) p)))
                               (group_zpow
                                  (general_linear_group
                                    (fraction_ring
                                      (adic_completion_ring
                                         (ring_of_integers k) p)))
                                  (ring_mat2
                                     (ring_fractionate
                                        (adic_completion_ring
                                           (ring_of_integers k) p)
                                        {b | ring_regular
                                               (adic_completion_ring
                                                  (ring_of_integers k) p) b}
                                        (@wq. ring_irreducible
                                                (adic_completion_ring
                                                   (ring_of_integers k) p)
                                                wq))
                                     (ring_0
                                       (fraction_ring
                                         (adic_completion_ring
                                            (ring_of_integers k) p)))
                                     (ring_0
                                       (fraction_ring
                                         (adic_completion_ring
                                            (ring_of_integers k) p)))
                                     (ring_1
                                       (fraction_ring
                                         (adic_completion_ring
                                            (ring_of_integers k) p))))
                                  (-- &(num_of_int
                                         (dedekind_valuation
                                            (ring_of_integers k,k) I p a))))
                               (group_zpow
                                  (general_linear_group
                                    (fraction_ring
                                      (adic_completion_ring
                                         (ring_of_integers k) p)))
                                  (ring_mat2
                                     (ring_1
                                       (fraction_ring
                                         (adic_completion_ring
                                            (ring_of_integers k) p)))
                                     (ring_0
                                       (fraction_ring
                                         (adic_completion_ring
                                            (ring_of_integers k) p)))
                                     (ring_0
                                       (fraction_ring
                                         (adic_completion_ring
                                            (ring_of_integers k) p)))
                                     (ring_fractionate
                                        (adic_completion_ring
                                           (ring_of_integers k) p)
                                        {b | ring_regular
                                               (adic_completion_ring
                                                  (ring_of_integers k) p) b}
                                        (@wq. ring_irreducible
                                                (adic_completion_ring
                                                   (ring_of_integers k) p)
                                                wq)))
                                  (&0))))))
               (group_sum (general_linear_group(adele_ring k))
                  (infinite_places k)
                  (\v. arch_gl_incl_at k v
                         (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0))
                                    (Cx(&1))))))
            (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k)
                  (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
               y)) =
       cbd_horocycle k f x y`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  USE_THEN "h6" (MP_TAC o REWRITE_RULE[cbd_annihilator_element]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "a3") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "a6") (K ALL_TAC))))))) THEN
  USE_THEN "h5" (LABEL_TAC "usub" o CONJUNCT1 o REWRITE_RULE[cbd_level]) THEN
  USE_THEN "h8" (LABEL_TAC "bi" o REWRITE_RULE[is_bi_invariant_under] o
                 el 4 o CONJUNCTS o REWRITE_RULE[cbd_pure_test_fn]) THEN
  USE_THEN "h10" (LABEL_TAC "abi" o CONJUNCT1 o CONJUNCT2 o
                  REWRITE_RULE[cbd_arch_accepted; IN_ELIM_THM]) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` (LABEL_TAC "ak") THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map (k:A ring) a)`
  (LABEL_TAC "du") THENL
   [MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
    ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  (* The three invariances of psi = cbd_horocycle k f x.                     *)
  SUBGOAL_THEN
   `!t m. t IN ring_carrier(adele_ring (k:A ring)) /\
          m IN group_carrier(general_linear_group(adele_ring k))
          ==> cbd_horocycle k (f:ann2c_gl->complex) x
                (ring_matrix_mul (adele_ring k)
                   (ring_mat2 (ring_1(adele_ring k)) t
                              (ring_0(adele_ring k))
                              (ring_1(adele_ring k))) m) =
              cbd_horocycle k f x m`
  (LABEL_TAC "pL") THENL
   [MAP_EVERY X_GEN_TAC [`t:ann2c_adl`; `z0:ann2c_gl`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CBDANN2_HOROCYCLE_UNIPOTENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m u. m IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
          u IN ul
          ==> cbd_horocycle k (f:ann2c_gl->complex) x
                (ring_matrix_mul (adele_ring k) m u) =
              cbd_horocycle k f x m`
  (LABEL_TAC "pR1") THENL
   [MAP_EVERY X_GEN_TAC [`z0:ann2c_gl`; `u:ann2c_gl`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(u:ann2c_gl) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [USE_THEN "usub" (MP_TAC o CONJUNCT1 o
        REWRITE_RULE[subgroup_of; SUBSET]) THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CBDANN2C_HOROCYCLE_RIGHT_INVARIANT THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:ann2c_gl` THEN DISCH_TAC THEN
    USE_THEN "bi" (MP_TAC o SPECL [`u:ann2c_gl`; `z:ann2c_gl`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[CBDANN2_GL_MUL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m w. m IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
          w IN adelic_maximal_compact k /\
          ring_matrix_map SND w =
          ring_matrix_1 (finite_adele_ring(ring_of_integers k))
          ==> cbd_horocycle k (f:ann2c_gl->complex) x
                (ring_matrix_mul (adele_ring k) m w) =
              cbd_horocycle k f x m`
  (LABEL_TAC "pR2") THENL
   [MAP_EVERY X_GEN_TAC [`z0:ann2c_gl`; `w:ann2c_gl`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CBDANN2C_HOROCYCLE_RIGHT_INVARIANT THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
      REWRITE_TAC[subgroup_of; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `z:ann2c_gl` THEN DISCH_TAC THEN
      MATCH_MP_TAC CBDANN2C_TEST_FN_ARCH_INVARIANT THEN
      MAP_EVERY EXISTS_TAC
       [`s1:(A->bool)->bool`;
        `fa:((A->complex)->complex)^2^2->complex`;
        `fq:ann2c_fin^2^2->complex`;
        `fs:(A->bool)->ann2c_loc^2^2->complex`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The product over the primes of a.                                       *)
  MP_TAC(ISPECL [`k:A ring`; `a:A`] CBDANN2C_ANN_PRIMES) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pfin") (CONJUNCTS_THEN2
   (LABEL_TAC "ppr") (LABEL_TAC "pmem"))) THEN
  W(fun (asl,gl) ->
     let pq = lhand(rand(lhand gl)) in
     let fam = rand(lhand pq) in
     let p,body = dest_abs fam in
     let m = mk_abs(p,rand(rand body)) in
     MP_TAC(BETA_RULE(ISPECL
      [`k:A ring`; `cbd_ann_primes (k:A ring) a`; m] CBDANN2C_PRIME_SUM))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "ppr" (MP_TAC o SPEC `p:A->bool`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDANN2C_UNIFORMIZER) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[CBDANN2C_DIAG1_ZPOW_NEG] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                RING_0; RING_UNIT_1] THEN
    MATCH_MP_TAC RING_UNIT_INV THEN MATCH_MP_TAC RING_UNIT_POW THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zp:ann2c_adl` (CONJUNCTS_THEN2
   (LABEL_TAC "pe") (CONJUNCTS_THEN2 (LABEL_TAC "zpu") (CONJUNCTS_THEN2
    (LABEL_TAC "zpf") (LABEL_TAC "zpq"))))) THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k})
        ==> SND (zp:ann2c_adl) q =
            if a IN q
            then ring_inv
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) q))
                  (ring_pow
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) q))
                    (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) q)
                       {b | ring_regular
                              (adic_completion_ring
                                 (ring_of_integers k) q) b}
                       (@wq. ring_irreducible
                               (adic_completion_ring
                                  (ring_of_integers k) q) wq))
                    (num_of_int
                      (dedekind_valuation (ring_of_integers k,k) I q a)))
            else ring_1 (fraction_ring
                          (adic_completion_ring
                             (ring_of_integers k) q))`
  (LABEL_TAC "zpq2") THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    USE_THEN "zpq" (MP_TAC o SPEC `q:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "pmem" (MP_TAC o SPEC `q:A->bool`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A->bool`] CBDANN2C_UNIFORMIZER) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[CBDANN2C_DIAG1_ZPOW_NEG; RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  (* The product over the infinite places.                                   *)
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\v:A->real. inv(v (a:A))`]
    CBDANN2C_PLACE_SUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `a:A`] INFINITE_PLACES_POS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[REAL_INV_EQ_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zq:ann2c_adl` (CONJUNCTS_THEN2
   (LABEL_TAC "qe") (CONJUNCTS_THEN2 (LABEL_TAC "zqu") (CONJUNCTS_THEN2
    (LABEL_TAC "zqs") (LABEL_TAC "zqf"))))) THEN
  (* The principal element.                                                  *)
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring))
      (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)) =
    ring_mat2 (adele_map k a) (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k))`
  (LABEL_TAC "dge") THENL
   [MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC
     [RING_MATRIX_MAP_MAT2; MATCH_MP RING_HOMOMORPHISM_0 th;
      MATCH_MP RING_HOMOMORPHISM_1 th]);
    ALL_TAC] THEN
  USE_THEN "pe" SUBST1_TAC THEN USE_THEN "qe" SUBST1_TAC THEN
  USE_THEN "dge" SUBST1_TAC THEN
  (* The element is diag(e,1), e = (zp zq) a.                                *)
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (group_mul (general_linear_group(adele_ring k))
         (ring_mat2 (zp:ann2c_adl) (ring_0(adele_ring k))
                    (ring_0(adele_ring k)) (ring_1(adele_ring k)))
         (ring_mat2 (zq:ann2c_adl) (ring_0(adele_ring k))
                    (ring_0(adele_ring k)) (ring_1(adele_ring k))))
      (ring_matrix_mul (adele_ring k)
         (ring_mat2 (adele_map k a) (ring_0(adele_ring k))
                    (ring_0(adele_ring k)) (ring_1(adele_ring k)))
         (y:ann2c_gl)) =
    ring_matrix_mul (adele_ring k)
      (ring_mat2
         (ring_mul (adele_ring k) (ring_mul (adele_ring k) zp zq)
                   (adele_map k a))
         (ring_0(adele_ring k)) (ring_0(adele_ring k))
         (ring_1(adele_ring k))) y`
  SUBST1_TAC THENL
   [REWRITE_TAC[CBDANN2_GL_MUL] THEN
    SUBGOAL_THEN
     `ring_mat2 (zp:ann2c_adl) (ring_0(adele_ring (k:A ring)))
                (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_mat2 (zq:ann2c_adl) (ring_0(adele_ring k))
                (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_mat2 (adele_map k a) (ring_0(adele_ring k))
                (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
      group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0;
                      RING_UNIT_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM CBDANN2_GL_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_UNIT_IN_CARRIER;
                 RING_0; RING_1; RING_MUL; RING_MUL_RZERO; RING_MUL_LZERO;
                 RING_MUL_LID; RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:A->bool`; `a:A`; `zp:ann2c_adl`;
                 `zq:ann2c_adl`] CBDANN2C_ELEMENT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC CBDANN2C_DIAGONAL_UNIT_INVARIANT THEN
  MAP_EVERY EXISTS_TAC [`ul:ann2c_gl->bool`; `mi:A->bool`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations; restore the interface and the type         *)
(* invention flag.                                                           *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "ann2c_adl";;
remove_type_abbrev "ann2c_gl";;
remove_type_abbrev "ann2c_fin";;
remove_type_abbrev "ann2c_loc";;

the_interface := cbd_ann_horocycle_principal_saved_interface;;
type_invention_error := cbd_ann_horocycle_principal_saved_tie;;
