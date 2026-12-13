(* ========================================================================= *)
(* Split matching at the archimedean places, part 6: the CCS forms of the    *)
(* orbital identity and the realness-free curve lemmas.                      *)
(*                                                                           *)
(* Top-level theorems: SPM_K3_LDL_EQ, SPM_K3_ORBITAL_CCS, SPM_K3_NONORM,     *)
(* SPM_K3_INCL_RGL_C, SPM_K3_LD_NEG, SPM_K3_CNJ_DIRS, SPM_K3_LD_DEL,         *)
(* SPM_K3_CASIMIR_L_CPX.                                                     *)
(*                                                                           *)
(* These are inputs of the split matching at the archimedean places, which   *)
(* is not done here; its statement and the assembly follow in a later file.  *)
(*                                                                           *)
(* The loads run with type_invention_error off (archtypes.ml needs order;    *)
(* glinfadeleopen.ml sets it back on); it is set back on before the theorems *)
(* of this file.                                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/cuspspectral.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/casimirshift.ml";;
needs "FLT/archsplitmatch.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/adele_haarinf.ml";;
needs "FLT/glinfadeleopen.ml";;
type_invention_error := false;;
needs "FLT/archsplittheta.ml";;
needs "FLT/archsplitcouple.ml";;
needs "FLT/archsplitfam.ml";;
needs "FLT/archsplitorbit.ml";;
type_invention_error := true;;

let SPM_K3_NONORM =
  (* the map of infinite adeles A_inf k -> A_inf l given by *)
(* restricting embeddings along h is a ring homomorphism.                  *)
  let SPM_ADELE_EXTEND_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
     ring_homomorphism(k,l) h
     ==> ring_homomorphism(infinite_adele_ring k,infinite_adele_ring l)
           (\a. RESTRICTION (complex_embeddings l)
                  (\e. a (RESTRICTION (ring_carrier k) (e o h))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`;
                 `\e:B->complex. RESTRICTION (ring_carrier k) (e o (h:A->B))`]
         SPM_ADELE_PULLBACK_HOM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `f:B->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL]
     THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:B->complex) o (h:A->B)` THEN
    SIMP_TAC[RESTRICTION; o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_REWRITE_TAC[]]]) in
  let SPM_K3_THETA_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (d:((B->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     d IN group_carrier(general_linear_group(infinite_adele_ring l))
     ==> (\m:((B->complex)->complex)^2^2.
            RESTRICTION (0..SUC n)
             (\j. ring_matrix_map
                   (\z. RESTRICTION (complex_embeddings k)
                     (\f. z (RESTRICTION (ring_carrier l)
                       (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                                 f)))) m))
           (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
              (ring_matrix_map (\z. RESTRICTION (complex_embeddings l)
                 (\e. z(RESTRICTION (ring_carrier l) (e o sg)))))
              (n + 2) d) =
         sigma_norm_pow
           (product_group (0..SUC n)
              (\j. general_linear_group(infinite_adele_ring k)))
           (\x. RESTRICTION (0..SUC n) (\i. x((i + 1) MOD (n + 2)))) (n + 2)
           ((\m:((B->complex)->complex)^2^2.
            RESTRICTION (0..SUC n)
             (\j. ring_matrix_map
                   (\z. RESTRICTION (complex_embeddings k)
                     (\f. z (RESTRICTION (ring_carrier l)
                       (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                                 f)))) m)) d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_HOM THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC SPM_THETA_GL_ISO THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
      SPM_SIGMA_ADELE_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SPM_THETA_GL_SHIFT] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
    SIMP_TAC[MOD_LT_EQ; ARITH_RULE `~(n + 2 = 0)`;
             ARITH_RULE `x < n + 2 ==> x <= SUC n`]]) in
  let SPM_K3_ITLIST_SLOT = prove
 (`!(G:A group) (c:A) (f:num->A) p N.
     c IN group_carrier G /\ p < N /\ f p = c /\
     (!i. i < N /\ ~(i = p) ==> f i = group_id G)
     ==> ITLIST (group_mul G) (list_of_seq f N) (group_id G) = c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m x. m <= N /\ x IN group_carrier G
          ==> ITLIST (group_mul G) (list_of_seq (f:num->A) m) x =
              group_mul G (if p < m then c else group_id G) x`
   (MP_TAC o SPECL [`N:num`; `group_id G:A`]) THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[list_of_seq; ITLIST; ITLIST_APPEND; LT] THEN
    SIMP_TAC[GROUP_MUL_LID] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:num->A) m = if m = p then c else group_id G`
    SUBST1_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `group_mul G (if (m:num) = p then c else group_id G) (x:A)`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `m:num = p` THENL
     [ASM_REWRITE_TAC[LT_REFL] THEN ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL];
      SUBGOAL_THEN `((p:num) = m \/ p < m) <=> p < m` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[GROUP_MUL_LID]]];
    ASM_SIMP_TAC[LE_REFL; GROUP_ID; GROUP_MUL_RID]]) in
  let SPM_K3_NORM_SLOT = prove
 (`!(G:A group) (n:num) (c:A).
     c IN group_carrier G
     ==> sigma_norm_pow (product_group (0..SUC n) (\i. G))
           (\x. RESTRICTION (0..SUC n) (\i. x((i + 1) MOD (n + 2)))) (n + 2)
           (RESTRICTION (0..SUC n) (\i. if i = 0 then c else group_id G)) =
         RESTRICTION (0..SUC n) (\j. c)`,
  let MOD2 = prove
   (`!a n. a < 2 * (n + 2)
           ==> a MOD (n + 2) = if a < n + 2 then a else a - (n + 2)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_UNIQ THEN
    COND_CASES_TAC THENL
     [EXISTS_TAC `0` THEN ASM_ARITH_TAC; EXISTS_TAC `1` THEN ASM_ARITH_TAC]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `j IN 0..SUC n` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[ARITH_RULE `n + 2 = SUC(n + 1)`; sigma_norm_pow;
                    PRODUCT_GROUP; RESTRICTION]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG; LE_0]) THEN
  ASM_SIMP_TAC[SPM_SHIFT_NORM_COMPONENT; RESTRICTION; IN_NUMSEG; LE_0] THEN
  MATCH_MP_TAC SPM_K3_ITLIST_SLOT THEN
  EXISTS_TAC `if j = 0 then 0 else (n + 2) - j` THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[MOD2; ARITH_RULE `j <= SUC n /\ i < n + 2 ==> j + i < 2 * (n + 2)`;
           ASSUME `j <= SUC n`;
           ARITH_RULE `j <= SUC n ==> (j + (if j = 0 then 0 else (n + 2) - j))
                                       < 2 * (n + 2)`] THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ASM_ARITH_TAC ORELSE
    (REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);
    REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC]) in
 prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (c:((A->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     c IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ?d:((B->complex)->complex)^2^2.
           d IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
           ring_matrix_map (\a. RESTRICTION (complex_embeddings l)
                  (\e. a(RESTRICTION (ring_carrier k) (e o h)))) c =
           sigma_norm_pow (general_linear_group(infinite_adele_ring l))
             (ring_matrix_map (\z. RESTRICTION (complex_embeddings l)
                (\e. z(RESTRICTION (ring_carrier l) (e o sg)))))
             (n + 2) d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (0..SUC n)
      (\i. if i = 0 then (c:((A->complex)->complex)^2^2)
           else group_id(general_linear_group(infinite_adele_ring k))) IN
    group_carrier(product_group (0..SUC n)
      (\j. general_linear_group(infinite_adele_ring (k:A ring))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT;
                RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
    REPEAT STRIP_TAC THENL
     [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring k) (c:((A->complex)->complex)^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:((A->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring k))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`; `0`]
    SPM_SLOT_GL_HOM) THEN
  ASM_REWRITE_TAC[LE_0] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC
    (mk_comb(rand(concl th), `c:((A->complex)->complex)^2^2`))) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  BETA_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (SPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    SPM_THETA_GL_ISO)) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
      (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) o
      MATCH_MP SPM_ADELE_EXTEND_HOM) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
      SPM_SIGMA_ADELE_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ASM_SIMP_TAC[SPM_THETA_GL_DIAG; BETA_RULE SPM_K3_THETA_NORM;
                 BETA_RULE SPM_THETA_PSI_TUPLE; SPM_K3_NORM_SLOT]]);;

let SPM_K3_INCL_RGL_C = prove
 (`!(k:A ring) (w:A->real) (x:complex^2^2).
     w IN infinite_places k /\ (w IN real_infinite_places k ==> !i j.
       real(x$i$j)) /\
     x$1$1 * x$2$2 - x$1$2 * x$2$1 = Cx(&1)
     ==> arch_inf_gl_incl_at k w x IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  let agl = prove
   (`!(k:A ring) (w:A->real) (c:complex^2^2).
          w IN infinite_places k /\ (w IN real_infinite_places k ==> !i j.
            real(c$i$j)) /\
          c$1$1 * c$2$2 - c$1$2 * c$2$1 = Cx(&1)
          ==> arch_gl_incl_at k w c IN
              group_carrier(general_linear_group(adele_ring k))`,
    let h0 = prove
     (`!(k:A ring) (w:A->real).
            w IN complex_infinite_places k
            ==> infinite_place_embedding k w IN complex_embeddings k /\
                ~(RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k
                    w) =
                  infinite_place_embedding k w)`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `infinite_place_embedding (k:A ring) (w:A->real) IN
                    complex_embeddings k` ASSUME_TAC THENL
       [ASM_MESON_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS];
        ASM_REWRITE_TAC[]] THEN
      DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP
          COMPLEX_INFINITE_PLACE_EMBEDDING) THEN
      ASM_REWRITE_TAC[real_embeddings; IN_ELIM_THM; REAL_CNJ] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM])
    and hc = prove
     (`!(k:A ring) (e:A->complex) (g:A->complex) (a:complex) (d:complex).
            e IN complex_embeddings k /\
            ~(RESTRICTION (ring_carrier k) (cnj o e) = e) /\
            g IN complex_embeddings k /\ cnj d = d
            ==> (if RESTRICTION (ring_carrier k) (cnj o g) = e then a
                 else if RESTRICTION (ring_carrier k) (cnj o g) =
                         RESTRICTION (ring_carrier k) (cnj o e)
                 then cnj a else d) =
                cnj(if g = e then a
                    else if g = RESTRICTION (ring_carrier k) (cnj o e)
                    then cnj a else d)`,
      REPEAT STRIP_TAC THEN
      ASM_CASES_TAC `g:A->complex = e` THEN ASM_REWRITE_TAC[CNJ_CNJ] THEN
      ASM_CASES_TAC `g = RESTRICTION (ring_carrier k) (cnj o (e:A->complex))`
          THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ; CNJ_CNJ] THEN
      SUBGOAL_THEN
       `~(RESTRICTION (ring_carrier k) (cnj o g) = (e:A->complex)) /\
        ~(RESTRICTION (ring_carrier k) (cnj o g) =
          RESTRICTION (ring_carrier k) (cnj o (e:A->complex)))`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ])
    and hr = prove
     (`!(k:A ring) (w:A->real).
            w IN real_infinite_places k
            ==> infinite_place_embedding k w IN complex_embeddings k /\
                RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k
                    w)
                    =
                infinite_place_embedding k w`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
      REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
      X_GEN_TAC `x:A` THEN COND_CASES_TAC THENL [ASM_MESON_TAC[REAL_CNJ];
          ALL_TAC] THEN
      UNDISCH_TAC `infinite_place_embedding (k:A ring) (w:A->real) IN
                    complex_embeddings k` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
      ASM_SIMP_TAC[]) in
    let h1 = prove
     (`!(k:A ring) (w:A->real) (c:complex^2^2).
            w IN complex_infinite_places k
            ==> ring_matrix (adele_ring k) (arch_gl_incl_at k w c)`,
      REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP h0) THEN
      SIMP_TAC[ring_matrix; arch_gl_incl_at; LAMBDA_BETA; adele_ring; PROD_RING;
               IN_CROSS; INFINITE_ADELE_RING; IN_ELIM_THM;
               RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN MATCH_MP_TAC hc
           THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
        COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]])
    and rmr = prove
     (`!(k:A ring) (w:A->real) (c:complex^2^2).
            w IN real_infinite_places k /\ (!i j. real(c$i$j))
            ==> ring_matrix (adele_ring k) (arch_gl_incl_at k w c)`,
      REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP hr) THEN
      SIMP_TAC[ring_matrix; arch_gl_incl_at; LAMBDA_BETA; adele_ring; PROD_RING;
               IN_CROSS; INFINITE_ADELE_RING; IN_ELIM_THM;
               RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
        SUBGOAL_THEN
         `RESTRICTION (ring_carrier k) (cnj o (g:A->complex)) =
          infinite_place_embedding (k:A ring) (w:A->real) <=>
          g = infinite_place_embedding k w`
        SUBST1_TAC THENL
         [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
        REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
        ASM_SMT_TAC[REAL_CNJ; CNJ_CX];
        COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]]) in
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (adele_ring k) (arch_gl_incl_at (k:A ring) w c)`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `(w:A->real) IN real_infinite_places k` THENL
       [MATCH_MP_TAC rmr THEN ASM_MESON_TAC[];
        MATCH_MP_TAC h1 THEN ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF]];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RING_MATRIX_MAT2] o
                ONCE_REWRITE_RULE[RING_MAT2_EXPAND]) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SUBGOAL_THEN `ring_matrix_det (adele_ring k) (arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2)) = ring_1 (adele_ring k)`
    (fun th -> REWRITE_TAC[th; RING_UNIT_1]) THEN
    MP_TAC(ISPECL [`adele_ring(k:A ring)`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$1$1`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$1$2`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$2$1`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$2$2`]
                  RING_MATRIX_DET_MAT2) THEN
    ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[arch_gl_incl_at] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]
        THEN
    REWRITE_TAC[ring_sub; adele_ring; PROD_RING; INFINITE_ADELE_RING; PAIR_EQ;
                RESTRICTION_EXTENSION] THEN
    SUBGOAL_THEN
     `cnj((c:complex^2^2)$1$1) * cnj(c$2$2) - cnj(c$1$2) * cnj(c$2$1) = Cx(&1)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; CNJ_CX]; ALL_TAC] THEN
    UNDISCH_TAC `(c:complex^2^2)$1$1 * c$2$2 - c$1$2 * c$2$1 = Cx(&1)` THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]
         THEN
      UNDISCH_TAC `(c:complex^2^2)$1$1 * c$2$2 - c$1$2 * c$2$1 = Cx(&1)` THEN
      UNDISCH_TAC
       `cnj((c:complex^2^2)$1$1) * cnj(c$2$2) - cnj(c$1$2) * cnj(c$2$1) =
           Cx(&1)`
           THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN CONV_TAC COMPLEX_RING;
      SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1; RING_NEG_0;
               RING_ADD_RZERO]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `x:complex^2^2`] agl) THEN
  ASM_REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN
  SIMP_TAC[arch_inf_gl_incl_at; ring_matrix_map]);;
