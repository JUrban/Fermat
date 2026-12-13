(* ========================================================================= *)
(* Hecke-word shifts of semi-local factorizations and twisted cut traces.    *)
(*                                                                           *)
(* For number fields k and l, a ring homomorphism h from k to l and an       *)
(* element sg of the Galois group of l over k: (1) the sigma action on GL_2  *)
(* of the adeles of l carries the local GL_2 embedding at a nonzero prime W  *)
(* to the one at sg(W) (range, Hecke generator up to a local level-one       *)
(* unit, local level one); (2) for a nonzero prime v of k outside the        *)
(* finite set s' and a prime w of l above v, summing the left translates of  *)
(* a test function f with a semi-local factorization at s' by the Hecke      *)
(* words of length m at w times diag(wq,wq)^j gives a test function f2 with  *)
(* a semi-local factorization at v INSERT s' whose twisted cut trace at      *)
(* every Hecke eigensystem (N0,a,b) is a(w')^m * b0(w')^j times that of f,   *)
(* where w' = sg(w) and b0 is the raw central normalization of b.            *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

needs "Multivariate/measure.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/isum.ml";;
needs "FLT/adele_haargl2.ml";;
needs "FLT/heckeseams.ml";;
needs "FLT/unitfactor.ml";;
needs "FLT/cuttrace.ml";;
needs "FLT/productionpins.ml";;

(* ------------------------------------------------------------------------- *)
(* Helpers of both statements: the sigma action on local GL_2 embeddings,    *)
(* GL_2 under ring isomorphisms and the Galois transport of adic             *)
(* completions.                                                              *)
(* ------------------------------------------------------------------------- *)

let SIGMA_ADELIC_ACT_LOCAL_EMBED =
  let ADELE_TRANSPORT_SPLICE = prove
   (`!k l (h:A->B) sg W y b.
          number_field l /\ sg IN group_carrier(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l})
          ==> adele_transport (l,l) sg
               ((if b then ring_1(infinite_adele_ring l)
                 else ring_0(infinite_adele_ring l)),
                finite_adele_splice (ring_of_integers l) W
                 (if b then ring_1(finite_adele_ring(ring_of_integers l))
                  else ring_0(finite_adele_ring(ring_of_integers l))) y) =
              ((if b then ring_1(infinite_adele_ring l)
                else ring_0(infinite_adele_ring l)),
               finite_adele_splice (ring_of_integers l) (IMAGE sg W)
                (if b then ring_1(finite_adele_ring(ring_of_integers l))
                 else ring_0(finite_adele_ring(ring_of_integers l)))
                (adic_completion_field_hom
                  (ring_of_integers l,ring_of_integers l) sg W
                  (IMAGE sg W) y))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(l,l) (sg:B->B) /\
      ring_isomorphism(ring_of_integers l,ring_of_integers l) sg`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
        REWRITE_TAC[GSYM ring_automorphism] THEN
        ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM]];
      ALL_TAC] THEN
    REWRITE_TAC[adele_transport; PAIR_EQ] THEN CONJ_TAC THENL
     [BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
      (MATCH_MP_TAC RING_HOMOMORPHISM_1 ORELSE
       MATCH_MP_TAC RING_HOMOMORPHISM_0) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
    REWRITE_TAC[finite_adele_transport; finite_adele_splice; FINITE_ADELE_RING;
                RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier(ring_of_integers l) /\ (sg:B->B) x IN Q} = W <=>
      Q = IMAGE sg W`
    SUBST1_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
      SUBGOAL_THEN `(W:B->bool) SUBSET ring_carrier(ring_of_integers l) /\
                    (Q:B->bool) SUBSET ring_carrier(ring_of_integers l)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[PROPER_IDEAL_IMP_SUBSET; PRIME_IMP_PROPER_IDEAL];
        ALL_TAC] THEN
      EQ_TAC THENL
       [DISCH_THEN(SUBST1_TAC o SYM) THEN ASM SET_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        lhs(concl th) = `Q:B->bool`)) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
      SUBGOAL_THEN `(W:B->bool) SUBSET ring_carrier(ring_of_integers l)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[PROPER_IDEAL_IMP_SUBSET; PRIME_IMP_PROPER_IDEAL];
        ASM SET_TAC[]];
      MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`;
                     `{x | x IN ring_carrier(ring_of_integers l) /\
                           (sg:B->B) x IN Q}`; `Q:B->bool`]
        NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
      BOOL_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]
        THEN
      (MATCH_MP_TAC RING_HOMOMORPHISM_1 ORELSE
       MATCH_MP_TAC RING_HOMOMORPHISM_0) THEN
      ASM_SMT_TAC[ring_monomorphism]]) in
  prove
   (`!k l (h:A->B) sg W (g:((num->B->bool)#(num->B->bool)->bool)^2^2).
          number_field l /\ sg IN group_carrier(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l})
          ==> sigma_adelic_act l sg
               (finite_gl_embedding l
                 (local_gl_embedding (ring_of_integers l) W g)) =
              finite_gl_embedding l
               (local_gl_embedding (ring_of_integers l) (IMAGE sg W)
                 (ring_matrix_map
                   (adic_completion_field_hom
                     (ring_of_integers l,ring_of_integers l) sg W
                     (IMAGE sg W)) g))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[sigma_adelic_act; finite_gl_embedding; local_gl_embedding;
                ring_matrix_map; CART_EQ] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA] THEN
    MATCH_MP_TAC ADELE_TRANSPORT_SPLICE THEN
    ASM_MESON_TAC[]);;

let IMAGE_RING_MATRIX_MAP_GL =
  prove
   (`!(r:A ring) (s:B ring) f.
          ring_isomorphism(r,s) f
          ==> IMAGE (ring_matrix_map f)
               (group_carrier(general_linear_group r):(A^N^N)->bool) =
              group_carrier(general_linear_group s)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_TAC `g:B->A` o REWRITE_RULE[ring_isomorphism]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_isomorphisms]) THEN
    REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    X_GEN_TAC `m:B^N^N` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_matrix_map (g:B->A) (m:B^N^N)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `ring_matrix (s:B ring) (m:B^N^N)` MP_TAC THENL
       [ASM_MESON_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
      REWRITE_TAC[ring_matrix; ring_matrix_map] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP]]);;

let GALOIS_ADIC_COMPLETION_HOM_ISO =
  prove
   (`!k l (h:A->B) sg W.
          number_field l /\ sg IN group_carrier(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l})
          ==> ring_isomorphism(ring_of_integers l,ring_of_integers l) sg /\
              prime_ideal (ring_of_integers l) (IMAGE sg W) /\
              ~(IMAGE sg W = {ring_0 l}) /\
              ring_isomorphism
               (fraction_ring (adic_completion_ring (ring_of_integers l) W),
                fraction_ring (adic_completion_ring (ring_of_integers l)
                  (IMAGE sg W)))
               (adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers l) sg W (IMAGE sg W)) /\
              ring_isomorphism
               (adic_completion_ring (ring_of_integers l) W,
                adic_completion_ring (ring_of_integers l) (IMAGE sg W))
               (adic_completion_ring_hom (ring_of_integers l) (IMAGE sg W) sg)
                 /\
              (!y. y IN ring_carrier (adic_completion_ring (ring_of_integers l)
                W)
                   ==> adic_completion_field_hom
                        (ring_of_integers l,ring_of_integers l) sg W
                        (IMAGE sg W)
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers l) W)
                          {a | ring_regular
                                (adic_completion_ring (ring_of_integers l) W)
                                a} y) =
                       ring_fractionate
                        (adic_completion_ring (ring_of_integers l) (IMAGE sg W))
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers l)
                                (IMAGE sg W)) a}
                        (adic_completion_ring_hom (ring_of_integers l)
                          (IMAGE sg W) sg y))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_isomorphism(ring_of_integers l,ring_of_integers l) (sg:B->B)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM ring_automorphism] THEN
      ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `ring_of_integers(l:B ring)`;
                   `sg:B->B`; `W:B->bool`; `IMAGE (sg:B->B) W`]
      ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `ring_of_integers(l:B ring)`;
                   `sg:B->B`; `W:B->bool`; `IMAGE (sg:B->B) W`]
      ADIC_COMPLETION_RING_ISOMORPHISM) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP
      RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
    DISCH_THEN(MP_TAC o SPEC `W:B->bool`) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                 PRIME_IMP_RING_IDEAL] THEN
    MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sigma transport of the local GL_2 range, of the Hecke generator       *)
(* (up to a local level-one unit) and of the local level one.                *)
(* ------------------------------------------------------------------------- *)

let SIGMA_ADELIC_ACT_LOCAL_EMBED_RANGE_AND_HECKE_GEN_OF_AS_IDEAL_EQ_SMUL =
  let SIGMA_LOCAL_RANGE = prove
   (`!k l (h:A->B) sg W.
          number_field l /\ sg IN group_carrier(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l})
          ==> IMAGE (sigma_adelic_act l sg)
               (IMAGE (\g. finite_gl_embedding l
                            (local_gl_embedding (ring_of_integers l) W g))
                (group_carrier (general_linear_group
                  (fraction_ring (adic_completion_ring (ring_of_integers l)
                    W))))) =
              IMAGE (\g. finite_gl_embedding l
                          (local_gl_embedding (ring_of_integers l)
                            (IMAGE sg W) g))
               (group_carrier (general_linear_group
                 (fraction_ring (adic_completion_ring (ring_of_integers l)
                   (IMAGE sg W)))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `W:B->bool`]
      GALOIS_ADIC_COMPLETION_HOM_ISO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(group_carrier (general_linear_group
        (fraction_ring (adic_completion_ring (ring_of_integers (l:B ring))
          (IMAGE (sg:B->B) W))))
       :(((num->B->bool)#(num->B->bool)->bool)^2^2)->bool) =
      IMAGE (ring_matrix_map
              (adic_completion_field_hom
                (ring_of_integers l,ring_of_integers l) sg W (IMAGE sg W)))
       (group_carrier (general_linear_group
         (fraction_ring (adic_completion_ring (ring_of_integers l) W))))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC IMAGE_RING_MATRIX_MAP_GL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `W:B->bool`]
      SIGMA_ADELIC_ACT_LOCAL_EMBED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])) in
  let SIGMA_LOCAL_LEVEL_ONE = prove
   (`!k l (h:A->B) sg W.
          number_field l /\ sg IN group_carrier(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l})
          ==> IMAGE (sigma_adelic_act l sg)
               (IMAGE (\g. finite_gl_embedding l
                            (local_gl_embedding (ring_of_integers l) W g))
                (local_level_one (ring_of_integers l) W
                  (ring_carrier (ring_of_integers l)))) =
              IMAGE (\g. finite_gl_embedding l
                          (local_gl_embedding (ring_of_integers l)
                            (IMAGE sg W) g))
               (local_level_one (ring_of_integers l) (IMAGE sg W)
                 (ring_carrier (ring_of_integers l)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `W:B->bool`]
      GALOIS_ADIC_COMPLETION_HOM_ISO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})
          ==> local_level_one (ring_of_integers l) P
                (ring_carrier (ring_of_integers (l:B ring))) =
              IMAGE (ring_matrix_map
                      (ring_fractionate
                        (adic_completion_ring (ring_of_integers l) P)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers l) P) a}))
                    (group_carrier(general_linear_group
                                    (adic_completion_ring
                                      (ring_of_integers l) P)))`
    (fun th -> ASM_SIMP_TAC[th]) THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC LOCAL_LEVEL_ONE_COPRIME THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                   RING_IDEAL_CARRIER] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
      REWRITE_TAC[PROPER_IDEAL] THEN MESON_TAC[SUBSET; RING_1];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `W:B->bool`]
      SIGMA_ADELIC_ACT_LOCAL_EMBED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `(group_carrier (general_linear_group
        (adic_completion_ring (ring_of_integers (l:B ring))
          (IMAGE (sg:B->B) W)))
       :((num->B->bool)^2^2)->bool) =
      IMAGE (ring_matrix_map
              (adic_completion_ring_hom (ring_of_integers l) (IMAGE sg W) sg))
       (group_carrier (general_linear_group
         (adic_completion_ring (ring_of_integers l) W)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC IMAGE_RING_MATRIX_MAP_GL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `x:(num->B->bool)^2^2` THEN
    DISCH_TAC THEN BETA_TAC THEN REPEAT AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (adic_completion_ring (ring_of_integers (l:B ring)) W)
                  (x:(num->B->bool)^2^2)`
    MP_TAC THENL
     [ASM_MESON_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[ring_matrix; ring_matrix_map] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_SMT_TAC[]) in
  let SIGMA_HECKE_GENERATOR = prove
   (`!k l (h:A->B) sg W.
          number_field l /\ sg IN group_carrier(galois_group(k,l) h) /\
          prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l})
          ==> ?u. u IN local_level_one (ring_of_integers l) (IMAGE sg W)
                         (ring_carrier (ring_of_integers l)) /\
                  sigma_adelic_act l sg (hecke_generator l W) =
                  group_mul (general_linear_group (adele_ring l))
                   (hecke_generator l (IMAGE sg W))
                   (finite_gl_embedding l
                     (local_gl_embedding (ring_of_integers l) (IMAGE sg W) u))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `W:B->bool`]
      GALOIS_ADIC_COMPLETION_HOM_ISO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `W:B->bool`] HECKE_GENERATOR_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`; `IMAGE (sg:B->B) W`]
      HECKE_GENERATOR_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `W:B->bool`; `a:B`]
      DEDEKIND_ADIC_COMPLETION_UNIFORMIZER_IRREDUCIBLE) THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `IMAGE (sg:B->B) W`; `b:B`]
      DEDEKIND_ADIC_COMPLETION_UNIFORMIZER_IRREDUCIBLE) THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `IMAGE (sg:B->B) W`]
      DEDEKIND_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?e. ring_unit (adic_completion_ring (ring_of_integers l) (IMAGE sg W)) e
       /\
          adic_completion_ring_hom (ring_of_integers l) (IMAGE sg W) sg
           (adic_completion_ring_map (ring_of_integers l) W (a:B)) =
          ring_mul (adic_completion_ring (ring_of_integers l) (IMAGE sg W))
           (adic_completion_ring_map (ring_of_integers l) (IMAGE sg W) b) e`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC DVR_IRREDUCIBLE_ASSOCIATES THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_IRREDUCIBLE_ISOMORPHIC_IMAGE_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_domain
       (adic_completion_ring (ring_of_integers (l:B ring)) (IMAGE (sg:B->B) W))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[DVR; PID]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (adic_completion_ring (ring_of_integers (l:B ring)) (IMAGE (sg:B->B) W),
        fraction_ring (adic_completion_ring (ring_of_integers l) (IMAGE sg W)))
       (ring_fractionate
         (adic_completion_ring (ring_of_integers l) (IMAGE sg W))
         {a | ring_regular
               (adic_completion_ring (ring_of_integers l) (IMAGE sg W)) a})`
    (fun th -> ASSUME_TAC th THEN
               ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
               ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
               ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THENL
     [MP_TAC(ISPEC
       `adic_completion_ring (ring_of_integers (l:B ring)) (IMAGE (sg:B->B) W)`
       RING_MONOMORPHISM_FRACTIONATE) THEN
      SIMP_TAC[ring_monomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier
            (adic_completion_ring (ring_of_integers (l:B ring))
              (IMAGE (sg:B->B) W)) /\
          ~(x = ring_0 (adic_completion_ring (ring_of_integers l) (IMAGE sg W)))
          ==> ring_unit
               (fraction_ring
                 (adic_completion_ring (ring_of_integers l) (IMAGE sg W)))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers l) (IMAGE sg W))
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers l) (IMAGE sg W))
                       a} x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[fraction_ring] THEN
      MATCH_MP_TAC RING_UNIT_FRACTIONATE THEN
      REWRITE_TAC[RING_MULTSYS_REGULAR; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:num->B->bool) IN ring_carrier
        (adic_completion_ring (ring_of_integers l) (IMAGE (sg:B->B) W)) /\
      ~(e = ring_0 (adic_completion_ring (ring_of_integers l) (IMAGE sg W))) /\
      ~(adic_completion_ring_map (ring_of_integers l) (IMAGE sg W) (b:B) =
        ring_0 (adic_completion_ring (ring_of_integers l) (IMAGE sg W)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[ring_unit];
        ASM_SMT_TAC[ring_unit; RING_MUL_LZERO; integral_domain];
        ASM_SMT_TAC[ring_irreducible]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})
          ==> local_level_one (ring_of_integers l) P
                (ring_carrier (ring_of_integers (l:B ring))) =
              IMAGE (ring_matrix_map
                      (ring_fractionate
                        (adic_completion_ring (ring_of_integers l) P)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers l) P) a}))
                    (group_carrier(general_linear_group
                                    (adic_completion_ring
                                      (ring_of_integers l) P)))`
    (fun th -> MP_TAC(SPEC `IMAGE (sg:B->B) W` th) THEN
               ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC LOCAL_LEVEL_ONE_COPRIME THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                   RING_IDEAL_CARRIER] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
      REWRITE_TAC[PROPER_IDEAL] THEN MESON_TAC[SUBSET; RING_1];
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_mat2
       (ring_fractionate
         (adic_completion_ring (ring_of_integers (l:B ring)) (IMAGE (sg:B->B)
           W))
         {a | ring_regular
               (adic_completion_ring (ring_of_integers l) (IMAGE sg W)) a}
         (e:num->B->bool))
       (ring_0 (fraction_ring
         (adic_completion_ring (ring_of_integers l) (IMAGE sg W))))
       (ring_0 (fraction_ring
         (adic_completion_ring (ring_of_integers l) (IMAGE sg W))))
       (ring_1 (fraction_ring
         (adic_completion_ring (ring_of_integers l) (IMAGE sg W))))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `ring_mat2 (e:num->B->bool)
         (ring_0 (adic_completion_ring (ring_of_integers l) (IMAGE (sg:B->B)
           W)))
         (ring_0 (adic_completion_ring (ring_of_integers l) (IMAGE sg W)))
         (ring_1 (adic_completion_ring (ring_of_integers l) (IMAGE sg W)))` THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RID; RING_MUL_LZERO;
                   RING_SUB_RZERO];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST1_TAC o SYM o
                          check ((=) t o rand o concl)))
     [`hecke_generator l (W:B->bool)`;
      `hecke_generator l (IMAGE (sg:B->B) W)`] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `W:B->bool`]
      SIGMA_ADELIC_ACT_LOCAL_EMBED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `!x y:((num->B->bool)#(num->B->bool)->bool)^2^2.
            x IN group_carrier(general_linear_group(fraction_ring
               (adic_completion_ring (ring_of_integers (l:B ring))
                 (IMAGE (sg:B->B) W)))) /\
            y IN group_carrier(general_linear_group(fraction_ring
               (adic_completion_ring (ring_of_integers l) (IMAGE sg W))))
            ==> group_mul (general_linear_group (adele_ring l))
                 (finite_gl_embedding l
                   (local_gl_embedding (ring_of_integers l) (IMAGE sg W) x))
                 (finite_gl_embedding l
                   (local_gl_embedding (ring_of_integers l) (IMAGE sg W) y)) =
                finite_gl_embedding l
                 (local_gl_embedding (ring_of_integers l) (IMAGE sg W)
                   (group_mul (general_linear_group(fraction_ring
                     (adic_completion_ring (ring_of_integers l) (IMAGE sg W))))
                     x y))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(CONJUNCT1(REWRITE_RULE[group_monomorphism]
        (ISPEC `l:B ring` (INST_TYPE [`:2`,`:N`]
          GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)))) THEN
      MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `IMAGE (sg:B->B) W`]
        (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (fraction_ring
        (adic_completion_ring (ring_of_integers (l:B ring)) (IMAGE (sg:B->B)
          W)))
       (ring_fractionate
         (adic_completion_ring (ring_of_integers l) (IMAGE sg W))
         {a | ring_regular
               (adic_completion_ring (ring_of_integers l) (IMAGE sg W)) a}
         (adic_completion_ring_map (ring_of_integers l) (IMAGE sg W) b)) /\
      ring_unit (fraction_ring
        (adic_completion_ring (ring_of_integers l) (IMAGE sg W)))
       (ring_fractionate
         (adic_completion_ring (ring_of_integers l) (IMAGE sg W))
         {a | ring_regular
               (adic_completion_ring (ring_of_integers l) (IMAGE sg W)) a}
         e)`
    (fun th -> STRIP_ASSUME_TAC th THEN
               STRIP_ASSUME_TAC(REWRITE_RULE[ring_unit] th)) THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_MAP_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
    ASSUM_LIST(fun thl ->
      let homs = mapfilter (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
                            MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) thl in
      REWRITE_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_0) homs @
                  mapfilter (MATCH_MP RING_HOMOMORPHISM_1) homs)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
                 RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1; RING_MUL]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (w:B->bool) (w':B->bool).
        number_field l /\ sg IN group_carrier (galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) w /\ ~(w = {ring_0 l}) /\
        w' = IMAGE sg w
        ==> IMAGE (sigma_adelic_act l sg)
             (IMAGE (\g. finite_gl_embedding l
                          (local_gl_embedding (ring_of_integers l) w g))
              (group_carrier (general_linear_group
                (fraction_ring (adic_completion_ring (ring_of_integers l) w)))))
                  =
            IMAGE (\g. finite_gl_embedding l
                        (local_gl_embedding (ring_of_integers l) w' g))
             (group_carrier (general_linear_group
               (fraction_ring (adic_completion_ring (ring_of_integers l) w'))))
                 /\
            (?u. u IN local_level_one (ring_of_integers l) w'
                        (ring_carrier (ring_of_integers l)) /\
                 sigma_adelic_act l sg (hecke_generator l w) =
                 group_mul (general_linear_group (adele_ring l))
                  (hecke_generator l w')
                  (finite_gl_embedding l
                    (local_gl_embedding (ring_of_integers l) w' u))) /\
            IMAGE (sigma_adelic_act l sg)
             (IMAGE (\g. finite_gl_embedding l
                          (local_gl_embedding (ring_of_integers l) w g))
              (local_level_one (ring_of_integers l) w
                (ring_carrier (ring_of_integers l)))) =
            IMAGE (\g. finite_gl_embedding l
                        (local_gl_embedding (ring_of_integers l) w' g))
             (local_level_one (ring_of_integers l) w'
               (ring_carrier (ring_of_integers l)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    MAP_EVERY (fun th ->
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `w:B->bool`]
        th))
     [SIGMA_LOCAL_RANGE; SIGMA_HECKE_GENERATOR;
      SIGMA_LOCAL_LEVEL_ONE] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;
