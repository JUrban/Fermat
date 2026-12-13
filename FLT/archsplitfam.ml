(* ========================================================================= *)
(* Split matching at the archimedean places, part 3: lemmas for the factor   *)
(* family through the Theta model.                                           *)
(*                                                                           *)
(* Test factors are closed under complex multiples                           *)
(* (SPM_ARCH_TEST_FACTOR_CMUL, by the openness of lines in GL_2 of the       *)
(* infinite adeles) and PSI is a group homomorphism on GL_2                  *)
(* (SPM_PSI_GL_HOM).                                                         *)
(*                                                                           *)
(* These are inputs of the split matching at the archimedean places, which   *)
(* is not done here; its statement and the assembly follow in a later file.  *)
(*                                                                           *)
(* The loads run with type_invention_error off (archtypes.ml needs order);   *)
(* it is set back on before the theorems of this file.                       *)
(* ========================================================================= *)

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
needs "FLT/archsplittheta.ml";;
needs "FLT/archsplitcouple.ml";;
type_invention_error := true;;

let SPM_ARCH_TEST_FACTOR_CMUL =
  let dl = prove
   (`!(f:real^1->complex) f' a x.
       (f has_vector_derivative f') (at x)
       ==> ((\t. a * f t) has_vector_derivative (a * f')) (at x)`,
    (* Multivariate/canal.ml *)
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL]) in
  prove
 (`!(l:B ring) (phia:((B->complex)->complex)^2^2->complex) (a:complex).
     number_field l /\ is_arch_test_factor l phia
     ==> is_arch_test_factor l (\g. a * phia g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `d:(((B->complex)->complex)^2^2->complex)->bool`
      STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `c:(((B->complex)->complex)^2^2)->bool`
      STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `c:(((B->complex)->complex)^2^2)->bool` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO]] THEN
  EXISTS_TAC
   `{qq:((B->complex)->complex)^2^2->complex |
       ?q. q IN d /\
           !x. x IN group_carrier(general_linear_group(infinite_adele_ring l))
               ==> qq x = a * q x}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `phia:((B->complex)->complex)^2^2->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `qq:((B->complex)->complex)^2^2->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((B->complex)->complex)^2^2->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qe"))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "du")) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\x:((B->complex)->complex)^2^2.
                  a * (q:((B->complex)->complex)^2^2->complex) x` THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
     [USE_THEN "qe" (fun th -> SIMP_TAC[th]);
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV]];
    ALL_TAC] THEN
  X_GEN_TAC `u:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "du" (MP_TAC o SPEC `u:((B->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(infinite_adele_ring l))
        ==> ((\t:real^1. (qq:((B->complex)->complex)^2^2->complex) ((lambda i
            j. RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2))
             has_vector_derivative
             (a * vector_derivative
                   (\t:real^1. (q:((B->complex)->complex)^2^2->complex)
                       ((lambda i j. RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2))
                   (at (lift(&0)))))
            (at (lift(&0)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
      `u:((B->complex)->complex)^2^2`] GL_INFINITE_ADELE_LINE_OPEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC
     `\t:real^1. a * (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
         RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2)` THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN BETA_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "qe" MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `dist(t:real^1,lift(&0)) < e` THEN
      REWRITE_TAC[DIST_REAL; GSYM drop; LIFT_DROP; REAL_SUB_RZERO];
      MATCH_MP_TAC dl THEN REWRITE_TAC[GSYM VECTOR_DERIVATIVE_WORKS] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[has_vector_derivative; differentiable];
    EXISTS_TAC `\x:((B->complex)->complex)^2^2.
       vector_derivative
        (\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
            RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2))
        (at (lift(&0)))` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_SIMP_TAC[]]);;

let SPM_PSI_GL_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h))
     ==> group_homomorphism
          (product_group (0..SUC n) (\j.
              (general_linear_group(infinite_adele_ring
                  k))),(general_linear_group(infinite_adele_ring l)))
                      (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                                 h)))):((B->complex)->complex)^2^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`] SPM_THETA_GL_ISO)) THEN
  ASM_REWRITE_TAC[group_isomorphism; group_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `q:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "gf") (LABEL_TAC "fg"))))) THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
  EXISTS_TAC
   `q:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:num->((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring l)
     ((q:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2) t)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism
      (product_group (0..SUC n) (\j. (general_linear_group(infinite_adele_ring
          k))),(general_linear_group(infinite_adele_ring l)))
      (q:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `t:num->((A->complex)->complex)^2^2` o
      CONJUNCT1) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `iota:B->(A->complex)->complex`;
    `sg:B->B`; `n:num`;
    `(q:(num->((A->complex)->complex)^2^2)->((B->complex)->complex)^2^2) t`]
   SPM_PSI_THETA_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "fg" (MP_TAC o SPEC `t:num->((A->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC);;

let SPM_PSI_RESTRICT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (t:num->((A->complex)->complex)^2^2) t'.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\ (!j. j <= SUC n ==> t j = t' j)
         ==> (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) t =
                    (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                                 h)))):((B->complex)->complex)^2^2) t'`,
  REPEAT STRIP_TAC THEN BETA_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
    SPM_PSI_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `g:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let SPM_SLOT_GL_HOM =
  let SPM_PSI_SLOT_INCL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (v:A->real) j (c:complex^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\ v IN infinite_places k /\ j <=
         SUC n
     ==> let e = RESTRICTION (ring_carrier l)
                  (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                            (infinite_place_embedding k v)) in
         let w = (\x. norm(e x)) in
         (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) (\i. if i = j then
                    arch_inf_gl_incl_at k v c
                  else ring_matrix_1 (infinite_adele_ring k)) =
         arch_inf_gl_incl_at l w
          (if infinite_place_embedding l w = e then c
           else (lambda i i'. cnj(c$i$i')):complex^2^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ev = infinite_place_embedding (k:A ring) v` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow (galois_group(k:A ring,l:B ring) h) sg j IN
    group_carrier(galois_group(k,l) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`;
                 `group_pow (galois_group(k:A ring,l:B ring) h) sg j`;
                 `ev:A->complex`] SPM_EMB_OVER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`;
                 `group_pow (galois_group(k:A ring,l:B ring) h) sg j`;
                 `ev:A->complex`] SPM_EMB_CNJ) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `e = RESTRICTION (ring_carrier (l:B ring))
         (\x. (iota:B->(A->complex)->complex)
                (group_pow (galois_group(k:A ring,l) h) sg j x) ev)` THEN
  DISCH_THEN(LABEL_TAC "cnj") THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `e:B->complex`]
    INFINITE_PLACE_EMBEDDING_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `el = infinite_place_embedding (l:B ring) (\x. norm((e:B->complex)
      x))` THEN
  DISCH_THEN(LABEL_TAC "elc") THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier (k:A ring)) (cnj o ev) = ev
    ==> RESTRICTION (ring_carrier (l:B ring)) (cnj o e) = e`
  (LABEL_TAC "nr") THENL
   [DISCH_THEN(fun th -> USE_THEN "cnj" (MP_TAC o REWRITE_RULE[th])) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[arch_inf_gl_incl_at; arch_gl_incl_at] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN
  X_GEN_TAC `i':num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:B->complex` THEN
  REWRITE_TAC[RESTRICTION] THEN
  ASM_CASES_TAC `(g:B->complex) IN complex_embeddings l` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                 `g:B->complex`] SPM_EMB_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o SELECT_RULE)) THEN
  ABBREV_TAC
   `f' = RESTRICTION (ring_carrier (k:A ring)) ((g:B->complex) o (h:A->B))` THEN
  ABBREV_TAC
   `j' = @j. j <= SUC n /\
             (g:B->complex) = RESTRICTION (ring_carrier l)
               (\x. (iota:B->(A->complex)->complex)
                      (group_pow (galois_group(k:A ring,l) h) sg j x) f')` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gj" o SYM)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(g:B->complex) = e <=> j':num = j /\ f':A->complex = ev`
  ASSUME_TAC THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `f':A->complex = ev` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC SPM_EMB_INJ THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`;
                            `iota:B->(A->complex)->complex`; `sg:B->B`;
                            `ev:A->complex`; `n:num`] THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      STRIP_TAC THEN REMOVE_THEN "gj" MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:B->complex) = RESTRICTION (ring_carrier l) (cnj o e) <=>
    j':num = j /\ f' = RESTRICTION (ring_carrier (k:A ring)) (cnj o ev)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `iota:B->(A->complex)->complex`;
                   `group_pow (galois_group(k:A ring,l:B ring) h) sg j`;
                   `RESTRICTION (ring_carrier (k:A ring)) (cnj o ev)`]
      SPM_EMB_OVER) THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `f' = RESTRICTION (ring_carrier (k:A ring)) (cnj o ev)`
      SUBST_ALL_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC SPM_EMB_INJ THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`;
                            `iota:B->(A->complex)->complex`; `sg:B->B`;
                            `RESTRICTION (ring_carrier (k:A ring)) (cnj o ev)`;
                            `n:num`] THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; COMPLEX_EMBEDDINGS_CNJ];
      STRIP_TAC THEN REMOVE_THEN "gj" MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `el:B->complex = e \/
    el = RESTRICTION (ring_carrier l) (cnj o e) /\
    ~(RESTRICTION (ring_carrier l) (cnj o e) = e) /\
    ~(RESTRICTION (ring_carrier (k:A ring)) (cnj o ev) = ev)`
  MP_TAC THENL
   [USE_THEN "elc" MP_TAC THEN USE_THEN "nr" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `j':num = j` THEN
  ASM_CASES_TAC `f':A->complex = ev` THEN
  ASM_CASES_TAC
   `f':A->complex = RESTRICTION (ring_carrier (k:A ring)) (cnj o ev)` THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th =
   `f':A->complex = RESTRICTION (ring_carrier (k:A ring)) (cnj o ev)`))) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; RING_MATRIX_1_COMPONENT] THEN
  ASM_SIMP_TAC[RESTRICTION; CNJ_CNJ; COMPLEX_EMBEDDINGS_CNJ;
               COMPLEX_EMBEDDINGS_CNJ_CNJ; INFINITE_ADELE_RING; COND_RATOR] THEN
  ASM_SMT_TAC[]) in
 prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    j.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\ j <= SUC n
     ==> group_homomorphism ((general_linear_group(infinite_adele_ring
         k)),(general_linear_group(infinite_adele_ring l)))
          (\g. (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) (RESTRICTION (0..SUC n)
                     (\i. if i = j then g else group_id
                         (general_linear_group(infinite_adele_ring k))))) /\
         (!v m. v IN infinite_places k
                ==> let e = RESTRICTION (ring_carrier l)
                     (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                               (infinite_place_embedding k v)) in
                    let w = (\x. norm(e x)) in
              (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) (RESTRICTION (0..SUC n)
                    (\i. if i = j then arch_inf_gl_incl_at k v m
                         else group_id
                             (general_linear_group(infinite_adele_ring k)))) =
              arch_inf_gl_incl_at l w
               (if infinite_place_embedding l w = e then m
                else (lambda i i'. cnj(m$i$i')):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`0..SUC n`; `(\j:num.
       (general_linear_group(infinite_adele_ring (k:A ring))
                :(((A->complex)->complex)^2^2)group))`; `j:num`]
      GROUP_HOMOMORPHISM_PRODUCT_INJECTION) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`]
      SPM_PSI_GL_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[TAUT `a ==> b ==> c <=> b /\ a ==> c`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`v:A->real`; `m:complex^2^2`] THEN DISCH_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                   `v:A->real`; `j:num`; `m:complex^2^2`]
      SPM_PSI_SLOT_INCL) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                   `RESTRICTION (0..SUC n)
                     (\i. if i = j then arch_inf_gl_incl_at (k:A ring) v m
                          else group_id
                              (general_linear_group(infinite_adele_ring k)))`;
                   `(\i:num. if i = j then arch_inf_gl_incl_at (k:A ring) v m
                         else ring_matrix_1 (infinite_adele_ring k))`]
      SPM_PSI_RESTRICT) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0; GENERAL_LINEAR_GROUP]]);;
