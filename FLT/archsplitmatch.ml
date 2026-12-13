(* ========================================================================= *)
(* Split matching inputs at the archimedean places: five definitions of the  *)
(* archimedean factor spaces, a continuous section function on GL_2 of the   *)
(* infinite adeles, and the archimedean test-factor criterion from the snoc  *)
(* integrals.                                                                *)
(*                                                                           *)
(* For d regular semisimple in GL_2(A_inf) (unit discriminant), a Haar       *)
(* measure nu on the centralizer of d and psi with compact support, there    *)
(* is a continuous section function w for d, nu and psi; the proof           *)
(* is the adelic one (twistedorbital.ml) on the infinite adeles, with the    *)
(* continuous section-function lemma for locally compact groups.             *)
(*                                                                           *)
(* A function f on GL_2(A_inf) that agrees on GL_2 with the integral over    *)
(* the snoc products of a compactly supported smooth phi is an archimedean   *)
(* test factor; continuity, the directional derivatives and the support of   *)
(* the integral are proved by the parameter-integral lemmas (helpers         *)
(* SPM_..., all local lets of the theorem).                                  *)
(*                                                                           *)
(* The loads run with type_invention_error off (archtypes.ml needs order);   *)
(* it is set back on before the definitions of this file.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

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
type_invention_error := true;;

let arch_inf_gl_incl_at = new_definition
 `arch_inf_gl_incl_at (k:A ring) (w:A->real) (c:complex^2^2) =
    (lambda i j. FST((arch_gl_incl_at k w c)$i$j))
    :((A->complex)->complex)^2^2`;;

let arch_factor_type_submodule_at = new_definition
 `arch_factor_type_submodule_at (k:A ring) (w:A->real)
                    (n:num,rho:complex^2^2->num->num->complex) =
    let gl = group_carrier(general_linear_group(infinite_adele_ring k))
             :(((A->complex)->complex)^2^2)->bool in
    complex_function_span
     {f | ?t c.
            (!j g. j IN 1..n /\ ~(g IN gl) ==> t j g = Cx(&0)) /\
            (!j m x. j IN 1..n /\ m IN arch_row_isometry0 k w /\ x IN gl
                     ==> t j (ring_matrix_mul (infinite_adele_ring k) x
                                (arch_inf_gl_incl_at k w m)) =
                         vsum (1..n) (\i. rho m i j * t i x)) /\
            f = (\x. vsum (1..n) (\j. c j * t j x))}`;;

let arch_factor_cut_submodule = new_definition
 `arch_factor_cut_submodule (k:A ring)
     (card:(A->real)->num,
      rep:(A->real)->num->num#(complex^2^2->num->num->complex)) =
    let gl = group_carrier(general_linear_group(infinite_adele_ring k))
             :(((A->complex)->complex)^2^2)->bool in
    {f | (!g. ~(g IN gl) ==> f g = Cx(&0)) /\
         !w. w IN infinite_places k
             ==> f IN complex_function_span
                       (UNIONS (IMAGE (\i. arch_factor_type_submodule_at
                                             k w (rep w i))
                                      {i | i < card w}))}`;;

let arch_factor_dual_cut_submodule = new_definition
 `arch_factor_dual_cut_submodule (k:A ring)
     (card:(A->real)->num,
      rep:(A->real)->num->num#(complex^2^2->num->num->complex)) =
    arch_factor_cut_submodule k (card,(\w i. arch_rep_dual (rep w i)))`;;

let is_arch_factor_bi_finite = new_definition
 `is_arch_factor_bi_finite (k:A ring) tys
    (fa:((A->complex)->complex)^2^2->complex) <=>
    (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring k))
         then fa(group_inv (general_linear_group(infinite_adele_ring k)) x)
         else Cx(&0)) IN arch_factor_cut_submodule k tys /\
    fa IN arch_factor_dual_cut_submodule k tys`;;

(* For d regular semisimple in GL_2 of the infinite adeles, a Haar           *)
(* measure nu on the centralizer of d and psi with compact support, there    *)
(* is a continuous section function for d, nu and psi.                       *)
let EXISTS_ISSECTIONFNON_INFINITEADELERING_AND_CONTINUOUS_OF_ISREGULARSEMISIMPLE_OF_HASCOMPACTSUPPORT =
  let red1 = prove
   (`!(k:A ring)
     (d:((A->complex)->complex)^2^2)
     (C:((A->complex)->complex)^2^2->bool).
      number_field k /\
      d IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
      closed_in (general_linear_topology (infinite_adele_ring k)
        (infinite_adele_topology k))
       (IMAGE (\x. group_mul (general_linear_group(infinite_adele_ring k))
                    (group_mul (general_linear_group(infinite_adele_ring k))
                      (group_inv (general_linear_group(infinite_adele_ring k))
                        x) d) x)
              (group_carrier(general_linear_group(infinite_adele_ring k)))) /\
      compact_in (general_linear_topology (infinite_adele_ring k)
        (infinite_adele_topology k)) C
      ==> ?D. compact_in
               (general_linear_topology (infinite_adele_ring k)
                 (infinite_adele_topology k)) D /\
              !x. x IN group_carrier(general_linear_group(infinite_adele_ring
                k)) /\
                  group_mul (general_linear_group(infinite_adele_ring k))
                   (group_inv (general_linear_group(infinite_adele_ring k)) x)
                   (group_mul (general_linear_group(infinite_adele_ring k)) d
                     x) IN C
                  ==> ?t y. t IN group_centralizer
                                  (general_linear_group(infinite_adele_ring k))
                                    {d} /\
                            y IN D /\
                            x = group_mul
                              (general_linear_group(infinite_adele_ring k))
                                  t y`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_CONJ_COMPACT_PREIMAGE_CLOSED_ORBIT THEN
    ASM_REWRITE_TAC[] THEN
    ASSUME_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY;
                 HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY;
                 LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY;
                 SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
                 LOCALLY_COMPACT_SPACE_INFINITE_ADELE_TOPOLOGY] THEN
    MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[]) in
  let cycinf =
    let rpow = prove
     (`!(k:A ring) z n. ring_pow (infinite_adele_ring k) z n =
                        RESTRICTION (complex_embeddings k) (\g. z g pow n)`,
      GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ring_pow; INFINITE_ADELE_RING; complex_pow; BETA_THM] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION])
    and rnum = prove
     (`!(k:A ring) n. ring_of_num (infinite_adele_ring k) n =
                      RESTRICTION (complex_embeddings k) (\g. Cx(&n))`,
      GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ring_of_num; INFINITE_ADELE_RING; BETA_THM] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; ADD1; GSYM REAL_OF_NUM_ADD; CX_ADD])
    and uni = prove
     (`!(k:A ring) z. ring_unit (infinite_adele_ring k) z <=>
         z IN ring_carrier(infinite_adele_ring k) /\
         !s. s IN complex_embeddings k ==> ~(z s = Cx(&0))`,
      (* FLT/infinite_adele_mixed.ml *)
      ACCEPT_TAC RING_UNIT_INFINITE_ADELE) in
    prove
    (`!k:A ring. !a b c e. a IN ring_carrier (infinite_adele_ring k) /\ b IN
      ring_carrier
     (infinite_adele_ring k) /\ c IN ring_carrier (infinite_adele_ring k) /\ e
       IN ring_carrier
     (infinite_adele_ring k) /\ ring_unit (infinite_adele_ring k) (ring_sub
       (infinite_adele_ring k)
     (ring_pow (infinite_adele_ring k) (ring_add (infinite_adele_ring k) a e) 2)
       (ring_mul
     (infinite_adele_ring k) (ring_of_num (infinite_adele_ring k) 4) (ring_sub
       (infinite_adele_ring k)
     (ring_mul (infinite_adele_ring k) a e) (ring_mul (infinite_adele_ring k) b
       c)))) ==> ?p q. p IN
     ring_carrier (infinite_adele_ring k) /\ q IN ring_carrier
       (infinite_adele_ring k) /\ ring_unit
     (infinite_adele_ring k) (ring_sub (infinite_adele_ring k) (ring_mul
       (infinite_adele_ring k) p
     (ring_add (infinite_adele_ring k) (ring_mul (infinite_adele_ring k) c p)
       (ring_mul
     (infinite_adele_ring k) e q))) (ring_mul (infinite_adele_ring k) (ring_add
       (infinite_adele_ring k)
     (ring_mul (infinite_adele_ring k) a p) (ring_mul (infinite_adele_ring k) b
       q)) q))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[uni] THEN STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION (complex_embeddings k) (\g. if
      (c:(A->complex)->complex) g = Cx(&0) then
       (if (b:(A->complex)->complex) g = Cx(&0) then Cx(&1) else Cx(&0)) else
         Cx(&1))` THEN
    EXISTS_TAC `RESTRICTION (complex_embeddings k) (\g. if
      (c:(A->complex)->complex) g = Cx(&0) then Cx(&1) else Cx(&0))` THEN
    MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
      CONJ_TAC THENL
     [SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
       RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      CONJ_TAC THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
      (SUBGOAL_THEN `(b:(A->complex)->complex) (RESTRICTION (ring_carrier k)
        (cnj o g)) = cnj((b:(A->complex)->complex) g) /\
                    (c:(A->complex)->complex) (RESTRICTION (ring_carrier k) (cnj
                      o g)) = cnj((c:(A->complex)->complex) g)`
       (fun th -> REWRITE_TAC[th; CNJ_EQ_0]) THENL
       [UNDISCH_TAC `(b:(A->complex)->complex) IN
         ring_carrier(infinite_adele_ring k)` THEN
        UNDISCH_TAC `(c:(A->complex)->complex) IN
          ring_carrier(infinite_adele_ring k)` THEN
        REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
          ASM_SIMP_TAC[];
        MAP_EVERY (fun t -> ASM_CASES_TAC t THEN ASM_REWRITE_TAC[CNJ_CX])
         [`(c:(A->complex)->complex) g = Cx(&0)`; `(b:(A->complex)->complex) g =
           Cx(&0)`]]);
      STRIP_TAC THEN CONJ_TAC THENL
       [REPEAT((MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_MUL ORELSE
                MATCH_MP_TAC RING_ADD) THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
                  ALL_TAC] THEN
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[INFINITE_ADELE_RING; INFINITE_ADELE_RING_SUB; rpow; rnum;
        BETA_THM] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MAP_EVERY (fun t -> ASM_CASES_TAC t THEN POP_ASSUM(fun th ->
        REWRITE_TAC[th] THEN MP_TAC th))
       [`(c:(A->complex)->complex) s = Cx(&0)`; `(b:(A->complex)->complex) s =
         Cx(&0)`] THEN
      CONV_TAC COMPLEX_RING]) in
  let SPM_CONJ_INF =
  prove
 (`!(k:A ring)
   (d:((A->complex)->complex)^2^2)
   (C:((A->complex)->complex)^2^2->bool).
    number_field k /\
    d IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
    ring_unit (infinite_adele_ring k)
     (ring_sub (infinite_adele_ring k)
       (ring_pow (infinite_adele_ring k) (ring_matrix_trace
         (infinite_adele_ring k) d) 2)
       (ring_mul (infinite_adele_ring k) (ring_of_num (infinite_adele_ring k) 4)
         (ring_matrix_det (infinite_adele_ring k) d))) /\
    compact_in (general_linear_topology (infinite_adele_ring k)
      (infinite_adele_topology k)) C
    ==> ?D. compact_in
             (general_linear_topology (infinite_adele_ring k)
               (infinite_adele_topology k)) D /\
            !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
              /\
                group_mul (general_linear_group(infinite_adele_ring k))
                 (group_inv (general_linear_group(infinite_adele_ring k)) x)
                 (group_mul (general_linear_group(infinite_adele_ring k)) d x)
                   IN C
                ==> ?t y. t IN group_centralizer
                                (general_linear_group(infinite_adele_ring k))
                                  {d} /\
                          y IN D /\
                          x = group_mul
                            (general_linear_group(infinite_adele_ring k))
                                t y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC red1 THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
    `d:((A->complex)->complex)^2^2`]
        GENERAL_LINEAR_GROUP_2_CONJ_ORBIT_TRACE_DET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC
     `g:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring k)
      (g:((A->complex)->complex)^2^2)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(g:((A->complex)->complex)^2^2) IN
           group_carrier(general_linear_group(infinite_adele_ring k))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
      `(g:((A->complex)->complex)^2^2)$1$1 IN ring_carrier(infinite_adele_ring
        k) /\
                  (g:((A->complex)->complex)^2^2)$1$2 IN
                    ring_carrier(infinite_adele_ring
                      k) /\
                  (g:((A->complex)->complex)^2^2)$2$1 IN
                    ring_carrier(infinite_adele_ring
                      k) /\
                  (g:((A->complex)->complex)^2^2)$2$2 IN
                    ring_carrier(infinite_adele_ring
                      k)`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
       `(g:((A->complex)->complex)^2^2)$1$1`;
           `(g:((A->complex)->complex)^2^2)$1$2`;
                     `(g:((A->complex)->complex)^2^2)$2$1`;
                         `(g:((A->complex)->complex)^2^2)$2$2`]
                           RING_MATRIX_MAT2)
                               THEN
      REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `k:A ring` cycinf) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
      [`(g:((A->complex)->complex)^2^2)$1$1`;
          `(g:((A->complex)->complex)^2^2)$1$2`;
                               `(g:((A->complex)->complex)^2^2)$2$1`;
                                     `(g:((A->complex)->complex)^2^2)$2$2`])
                                       THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
        `g:((A->complex)->complex)^2^2`] RING_MATRIX_TRACE_DET_2) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th); GSYM(CONJUNCT2 th)])
        THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN
        `p:((A->complex)->complex)` (X_CHOOSE_THEN
            `q:((A->complex)->complex)` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
        [`p:((A->complex)->complex)`;
            `q:((A->complex)->complex)`] THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_ADD; RING_MUL]];
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_TRACE_DET_FIBRE_CLOSED THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING;
      HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY]]) in
 prove
 (`!(k:A ring) (d:((A->complex)->complex)^2^2)
   (nu:(((A->complex)->complex)^2^2)measure_space)
   (psi:((A->complex)->complex)^2^2->complex).
    let G = general_linear_group(infinite_adele_ring k)
    and top = (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)
               :(((A->complex)->complex)^2^2)topology) in
    number_field k /\
    d IN group_carrier G /\
    ring_unit (infinite_adele_ring k)
     (ring_sub (infinite_adele_ring k)
       (ring_pow (infinite_adele_ring k)
         (ring_matrix_trace (infinite_adele_ring k) d) 2)
       (ring_mul (infinite_adele_ring k)
         (ring_of_num (infinite_adele_ring k) 4)
         (ring_matrix_det (infinite_adele_ring k) d))) /\
    haar_measure (subgroup_generated G (group_centralizer G {d}))
     (subtopology top (group_centralizer G {d})) nu /\
    compact_in top (top closure_of {x | ~(psi x = vec 0)})
    ==> ?w. section_fn_on G top d nu psi w /\
            continuous_map (top,euclideanreal) w`,
  let CEQ = prove
   (`!(G:A group) (d:A).
       d IN group_carrier G
       ==> {x | x IN group_carrier G /\
                group_mul G (group_mul G (group_inv G x) d) x = d} =
           group_centralizer G {d}`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[group_centralizer; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
    ASM_REWRITE_TAC[MESON[]
       `(!y:A. P y /\ y = d ==> Q y) <=> (P d ==> Q d)`] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`;
      `group_mul G (group_mul G (group_inv G x) d) (x:A)`; `d:A`]
      GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID] THEN
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [topological_ring]
    (ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING))) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `d:((A->complex)->complex)^2^2`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
      (infinite_adele_topology k)
     closure_of {x | ~((psi:((A->complex)->complex)^2^2->real^2) x = vec 0)}`]
   SPM_CONJ_INF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:((A->complex)->complex)^2^2->bool`
    STRIP_ASSUME_TAC)
   THEN
  SUBGOAL_THEN
   `closed_in (general_linear_topology (infinite_adele_ring (k:A ring))
     (infinite_adele_topology
     k))
      (group_centralizer (general_linear_group(infinite_adele_ring k))
        {d:((A->complex)->complex)^2^2})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group`;
      `d:((A->complex)->complex)^2^2`] CEQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `infinite_adele_topology (k:A ring)`;
      `\x:((A->complex)->complex). x`;
      `d:((A->complex)->complex)^2^2`]
   CLOSED_IN_GENERAL_LINEAR_TWISTED_CENTRALIZER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING;
       HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
                   RING_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID];
      REWRITE_TAC[RING_MATRIX_MAP_ID; GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group
     (general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group)
     (general_linear_topology (infinite_adele_ring k) (infinite_adele_topology
       k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    ASM_REWRITE_TAC[topological_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_centralizer (general_linear_group(infinite_adele_ring (k:A
     ring)))
                {d:((A->complex)->complex)^2^2} /\
          y IN group_centralizer (general_linear_group(infinite_adele_ring k))
            {d}
          ==> group_mul (general_linear_group(infinite_adele_ring k)) x y =
              group_mul (general_linear_group(infinite_adele_ring k)) y x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `d:((A->complex)->complex)^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SECTION_FN_ON_EXISTS_CONTINUOUS_LOCALLY_COMPACT THEN
  MAP_EVERY EXISTS_TAC
   [`group_centralizer (general_linear_group(infinite_adele_ring (k:A ring)))
      {d:((A->complex)->complex)^2^2}`;
    `D:((A->complex)->complex)^2^2->bool`] THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
  TRY(ASM_SIMP_TAC[SUBGROUP_GROUP_CENTRALIZER; SING_SUBSET;
                   HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY;
                   HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
                   LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY;
                   LOCALLY_COMPACT_SPACE_INFINITE_ADELE_TOPOLOGY;
                   TOPOLOGICAL_RING_INFINITE_ADELE_RING;
                   SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY;
                   SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY] THEN
      NO_TAC) THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
  ASM_SIMP_TAC[IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
               GROUP_MUL; GROUP_INV]);;
