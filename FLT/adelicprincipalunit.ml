(* ========================================================================= *)
(* Local unit scalars in the principal level of GL_2 over the adeles.        *)
(*                                                                           *)
(* For a nonzero prime v of O_k not containing the level n, and a unit t of  *)
(* K_v with t and its inverse integral, the central scalar (1, 1 spliced     *)
(* with t at v) is in FLT/siegelsets.ml's principal level of level n and in  *)
(* the finite adelic subgroup. It is the embedding of the local scalar       *)
(* matrix t (FLT/adelicgl2.ml), which is integral with an integral inverse,  *)
(* hence of level one; the swap matrix J of the principal level commutes     *)
(* with scalars. The local lemmas are in proof order.                        *)
(*                                                                           *)
(* The last three sections add compactness of the principal level            *)
(* intersected with the finite adelic subgroup, a finite set of cosets of    *)
(* the principal level covering the finite part of the maximal compact, and  *)
(* a central scalar of the maximal compact that makes the archimedean        *)
(* determinants equal to 1.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 5 theorems of this file are kept.    *)

needs "FLT/siegelsets.ml";;
needs "FLT/adelic_height_compact.ml";;

(* ------------------------------------------------------------------------- *)
(* For g in adelic_maximal_compact k (FLT/adelic_height.ml) and u in the     *)
(* principal level of level n intersected with the finite adelic subgroup,   *)
(* the conjugate g u g^-1 is again in that intersection. The finite parts of *)
(* g and of its inverse are integral; u is congruent to 1 modulo the ideal   *)
(* ball of n entrywise (u is of level one, and so is its conjugate by the    *)
(* swap matrix), and the 2 x 2 matrix identities keep that congruence under  *)
(* conjugation; the finite adelic subgroup is normal in GL_2 of the adeles.  *)
(* The local lemmas are in proof order.                                      *)
(* ------------------------------------------------------------------------- *)

let ADELIC_PRINCIPAL_LEVEL_CONJ_MAXIMAL_COMPACT =
  let lemma_pcalg = prove
   (`!(R:A ring) o1 b1 a b c d a' b' c' d' u1 u2 u3 u4.
          o1 subring_of R /\ b1 SUBSET o1 /\
          (!x y. x IN b1 /\ y IN b1 ==> ring_add R x y IN b1) /\
          (!x y. x IN o1 /\ y IN b1 ==> ring_mul R x y IN b1) /\
          a IN o1 /\ b IN o1 /\ c IN o1 /\ d IN o1 /\
          a' IN o1 /\ b' IN o1 /\ c' IN o1 /\ d' IN o1 /\
          u1 IN o1 /\ u2 IN o1 /\ u3 IN o1 /\ u4 IN o1 /\
          ring_add R (ring_mul R a a') (ring_mul R b c') = ring_1 R /\
          ring_add R (ring_mul R a b') (ring_mul R b d') = ring_0 R /\
          ring_add R (ring_mul R c a') (ring_mul R d c') = ring_0 R /\
          ring_add R (ring_mul R c b') (ring_mul R d d') = ring_1 R /\
          ring_sub R u1 (ring_1 R) IN b1 /\ u2 IN b1 /\ u3 IN b1 /\
          ring_sub R u4 (ring_1 R) IN b1
          ==> (ring_add R (ring_mul R (ring_add R (ring_mul R a u1) (ring_mul R
            b u3)) a') (ring_mul R (ring_add R (ring_mul R a u2) (ring_mul R b
              u4)) c')) IN o1 /\
          (ring_add R (ring_mul R (ring_add R (ring_mul R a u1) (ring_mul R b
            u3)) b') (ring_mul R (ring_add R (ring_mul R a u2) (ring_mul R b
              u4)) d')) IN o1 /\
          (ring_add R (ring_mul R (ring_add R (ring_mul R c u1) (ring_mul R d
            u3)) a') (ring_mul R (ring_add R (ring_mul R c u2) (ring_mul R d
              u4)) c')) IN o1 /\
          (ring_add R (ring_mul R (ring_add R (ring_mul R c u1) (ring_mul R d
            u3)) b') (ring_mul R (ring_add R (ring_mul R c u2) (ring_mul R d
              u4)) d')) IN o1 /\
          (ring_sub R (ring_add R (ring_mul R (ring_add R (ring_mul R a u1)
            (ring_mul R b u3)) a') (ring_mul R (ring_add R (ring_mul R a u2)
              (ring_mul R b u4)) c')) (ring_1 R)) IN b1 /\
          (ring_add R (ring_mul R (ring_add R (ring_mul R a u1) (ring_mul R b
            u3)) b') (ring_mul R (ring_add R (ring_mul R a u2) (ring_mul R b
              u4)) d')) IN b1 /\
          (ring_add R (ring_mul R (ring_add R (ring_mul R c u1) (ring_mul R d
            u3)) a') (ring_mul R (ring_add R (ring_mul R c u2) (ring_mul R d
              u4)) c')) IN b1 /\
          (ring_sub R (ring_add R (ring_mul R (ring_add R (ring_mul R c u1)
            (ring_mul R d u3)) b') (ring_mul R (ring_add R (ring_mul R c u2)
              (ring_mul R d u4)) d')) (ring_1 R)) IN b1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:A) IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
      d IN ring_carrier R /\ a' IN ring_carrier R /\ b' IN ring_carrier R /\
      c' IN ring_carrier R /\ d' IN ring_carrier R /\ u1 IN ring_carrier R /\
      u2 IN ring_carrier R /\ u3 IN ring_carrier R /\ u4 IN ring_carrier R`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT((MATCH_MP_TAC IN_SUBRING_ADD ORELSE MATCH_MP_TAC IN_SUBRING_MUL)
       THEN
        ASM_REWRITE_TAC[] THEN TRY CONJ_TAC);
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT((MATCH_MP_TAC IN_SUBRING_ADD ORELSE MATCH_MP_TAC IN_SUBRING_MUL)
       THEN
        ASM_REWRITE_TAC[] THEN TRY CONJ_TAC);
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT((MATCH_MP_TAC IN_SUBRING_ADD ORELSE MATCH_MP_TAC IN_SUBRING_MUL)
       THEN
        ASM_REWRITE_TAC[] THEN TRY CONJ_TAC);
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT((MATCH_MP_TAC IN_SUBRING_ADD ORELSE MATCH_MP_TAC IN_SUBRING_MUL)
       THEN
        ASM_REWRITE_TAC[] THEN TRY CONJ_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_sub R (ring_add R (ring_mul R (ring_add R (ring_mul R a
      u1) (ring_mul R b u3)) a') (ring_mul R (ring_add R (ring_mul R a u2)
        (ring_mul R b u4)) c')) (ring_1 R)) = ((ring_add R (ring_mul R a'
          (ring_add R (ring_mul R a (ring_sub R u1 (ring_1 R))) (ring_mul R b
            u3))) (ring_mul R c' (ring_add R (ring_mul R a u2) (ring_mul R b
              (ring_sub R u4 (ring_1 R)))))):A)` SUBST1_TAC THENL
     [RING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(ring_add R (ring_mul R (ring_add R (ring_mul R a u1)
      (ring_mul R b u3)) b') (ring_mul R (ring_add R (ring_mul R a u2)
        (ring_mul R b u4)) d')) = ((ring_add R (ring_mul R b' (ring_add R
          (ring_mul R a (ring_sub R u1 (ring_1 R))) (ring_mul R b u3)))
            (ring_mul R d' (ring_add R (ring_mul R a u2) (ring_mul R b
              (ring_sub R u4 (ring_1 R)))))):A)` SUBST1_TAC THENL
     [RING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(ring_add R (ring_mul R (ring_add R (ring_mul R c u1)
      (ring_mul R d u3)) a') (ring_mul R (ring_add R (ring_mul R c u2)
        (ring_mul R d u4)) c')) = ((ring_add R (ring_mul R a' (ring_add R
          (ring_mul R c (ring_sub R u1 (ring_1 R))) (ring_mul R d u3)))
            (ring_mul R c' (ring_add R (ring_mul R c u2) (ring_mul R d
              (ring_sub R u4 (ring_1 R)))))):A)` SUBST1_TAC THENL
     [RING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(ring_sub R (ring_add R (ring_mul R (ring_add R (ring_mul R c
      u1) (ring_mul R d u3)) b') (ring_mul R (ring_add R (ring_mul R c u2)
        (ring_mul R d u4)) d')) (ring_1 R)) = ((ring_add R (ring_mul R b'
          (ring_add R (ring_mul R c (ring_sub R u1 (ring_1 R))) (ring_mul R d
            u3))) (ring_mul R d' (ring_add R (ring_mul R c u2) (ring_mul R d
              (ring_sub R u4 (ring_1 R)))))):A)` SUBST1_TAC THENL
     [RING_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    REPEAT(FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC))
      in
  let lemma_swap = prove
   (`!(r:A ring) a b c d.
          a IN ring_carrier r /\ b IN ring_carrier r /\
          c IN ring_carrier r /\ d IN ring_carrier r
          ==> ring_matrix_mul r
               (ring_matrix_mul r
                 ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2)
                 (ring_mat2 a b c d))
               (lambda i j. if i = j then ring_0 r else ring_1 r) =
              ring_mat2 d c b a`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) =
      ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_MUL; RING_ADD]) in
  let lemma_wsq = prove
   (`!(r:A ring).
          ring_matrix_mul r
           ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2)
           (lambda i j. if i = j then ring_0 r else ring_1 r) =
          ring_matrix_1 r /\
          ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) IN
          group_carrier(general_linear_group r)`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) =
      ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_1_MAT2;
             IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_LZERO;
             RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID; RING_ADD_LZERO;
             RING_ADD_RZERO; RING_SUB_LZERO; RING_UNIT_NEG; RING_UNIT_1]) in
  let lemma_ginv = prove
   (`!(G:B group) x y w.
          x IN group_carrier G /\ y IN group_carrier G /\
          w IN group_carrier G /\ group_mul G w w = group_id G
          ==> group_inv G (group_mul G (group_mul G x y) (group_inv G x)) =
              group_mul G (group_mul G x (group_inv G y)) (group_inv G x) /\
              group_inv G (group_mul G (group_mul G w y) w) =
              group_mul G (group_mul G w (group_inv G y)) w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_inv G (w:B) = w` ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_RINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_MUL;
                 GROUP_MUL_ASSOC]) in
  let lemma_pcmat = prove
   (`!(r:A ring) (n:A->bool)
      (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) h' v.
          ring_matrix (finite_adele_ring r) h /\
          ring_matrix (finite_adele_ring r) h' /\
          ring_matrix (finite_adele_ring r) v /\
          ring_matrix (finite_adele_ring r)
           (ring_matrix_mul (finite_adele_ring r)
             (ring_matrix_mul (finite_adele_ring r) h v) h') /\
          ring_matrix_mul (finite_adele_ring r) h h' =
          ring_matrix_1 (finite_adele_ring r) /\
          finite_level_zero_matrix r (ring_carrier r) h /\
          finite_level_zero_matrix r (ring_carrier r) h' /\
          finite_level_one_matrix r n v /\
          finite_level_one_matrix r n
           (ring_matrix_mul (finite_adele_ring r)
             (ring_matrix_mul (finite_adele_ring r)
               ((lambda i j. if i = j then ring_0 (finite_adele_ring r)
                             else ring_1 (finite_adele_ring r))
                :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) v)
             (lambda i j. if i = j then ring_0 (finite_adele_ring r)
                          else ring_1 (finite_adele_ring r)))
          ==> finite_level_one_matrix r n
               (ring_matrix_mul (finite_adele_ring r)
                 (ring_matrix_mul (finite_adele_ring r) h v) h') /\
              finite_level_one_matrix r n
               (ring_matrix_mul (finite_adele_ring r)
                 (ring_matrix_mul (finite_adele_ring r)
                   ((lambda i j. if i = j then ring_0 (finite_adele_ring r)
                                 else ring_1 (finite_adele_ring r))
                    :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                   (ring_matrix_mul (finite_adele_ring r)
                     (ring_matrix_mul (finite_adele_ring r) h v) h'))
                 (lambda i j. if i = j then ring_0 (finite_adele_ring r)
                              else ring_1 (finite_adele_ring r)))`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `a':(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `b':(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `c':(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `d':(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u4:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      not (try fst(dest_const(rator(snd(dest_binary "IN" (concl th))))) =
               "ring_carrier"
           with Failure _ -> false)))) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_MUL; lemma_swap;
      RING_MATRIX_MAT2;
                 RING_MATRIX_1_MAT2; RING_MAT2_EQ; ADELICGL2_LEVEL_MAT2] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `n:A->bool`] ADELICGL2_BALL_IDEAL) THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(r:A ring)`; `integral_finite_adeles(r:A ring)`;
      `finite_adele_ideal_ball (r:A ring) n`;
      `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `a':(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `b':(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `c':(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `d':(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u4:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] lemma_pcalg) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let lemma_pcfin = prove
   (`!(r:A ring) (n:A->bool) (h:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2) v.
          h IN finite_level_zero r (ring_carrier r) /\
          v IN finite_level_one r n /\
          ring_matrix_mul (finite_adele_ring r)
           (ring_matrix_mul (finite_adele_ring r)
             ((lambda i j. if i = j then ring_0 (finite_adele_ring r)
                             else ring_1 (finite_adele_ring r))
                :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) v)
           (lambda i j. if i = j then ring_0 (finite_adele_ring r)
                             else ring_1 (finite_adele_ring r)) IN
                               finite_level_one r n
          ==> (ring_matrix_mul (finite_adele_ring r) (ring_matrix_mul
            (finite_adele_ring r) h v)
              (ring_matrix_inv (finite_adele_ring r) h)) IN finite_level_one r
                n /\
              ring_matrix_mul (finite_adele_ring r)
               (ring_matrix_mul (finite_adele_ring r)
                 ((lambda i j. if i = j then ring_0 (finite_adele_ring r)
                             else ring_1 (finite_adele_ring r))
                :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                 (ring_matrix_mul (finite_adele_ring r) (ring_matrix_mul
                   (finite_adele_ring r) h v)
              (ring_matrix_inv (finite_adele_ring r) h)))
               (lambda i j. if i = j then ring_0 (finite_adele_ring r)
                             else ring_1 (finite_adele_ring r)) IN
                               finite_level_one r n`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[finite_level_zero; finite_level_one; IN_ELIM_THM] THEN
    MP_TAC(ISPEC `finite_adele_ring(r:A ring)` lemma_wsq) THEN
    ABBREV_TAC `W' = ((lambda i j. if i = j then ring_0 (finite_adele_ring r)
                             else ring_1 (finite_adele_ring r))
                :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)` THEN
    ABBREV_TAC `G = general_linear_group(finite_adele_ring(r:A ring))
                    :(((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)^2^2)group` THEN
    SUBGOAL_THEN
     `ring_matrix_mul (finite_adele_ring(r:A ring)) = group_mul
       (G:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group) /\
      ring_matrix_inv (finite_adele_ring(r:A ring)) = group_inv
        (G:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group) /\
      ring_matrix_1 (finite_adele_ring(r:A ring)) = group_id
        (G:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2. m IN
       group_carrier G ==> ring_matrix (finite_adele_ring(r:A ring)) m`
    ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC]
       THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:(((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2)group`; `h:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2`; `v:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2`; `W':((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)^2^2`]
      lemma_ginv) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      THEN
    SUBGOAL_THEN
     `group_inv (G:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group)
       h IN group_carrier G /\
      group_inv (G:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group)
        v IN group_carrier G /\
      group_mul (G:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group)
        (group_mul G h v) (group_inv G h) IN group_carrier G /\
      group_mul (G:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group)
        (group_mul G h (group_inv G v)) (group_inv G h) IN
      group_carrier G /\
      group_mul (G:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group)
       (group_mul G W' (group_mul G (group_mul G h v) (group_inv G h))) W' IN
      group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:(((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2)group`; `h:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2`;
      `group_mul (G:(((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)group) (group_mul G h v) (group_inv G h)`;
      `W':((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`] lemma_ginv)
        THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `n:A->bool`; `h:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2`;
      `group_inv (G:(((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)group) h`; `v:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2`] lemma_pcmat) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RINV] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `n:A->bool`; `h:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2`;
      `group_inv (G:(((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)group) h`; `group_inv
          (G:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group) v`]
      lemma_pcmat) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RINV] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]) in
  let lemma_pccore = prove
   (`!(k:A ring) (n:A->bool)
      (g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) u.
          g IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
          u IN adelic_principal_level k n
          ==> ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) g
            u)
               (ring_matrix_inv (adele_ring k) g) IN adelic_principal_level k
                 n`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[adelic_principal_level; adelic_level_one; adelic_level_zero;
                IN_ELIM_THM; GSYM ring_matrix_map] THEN
    MP_TAC(ISPEC `adele_ring(k:A ring)` lemma_wsq) THEN
    ABBREV_TAC `WA = (lambda i j. if i = j then ring_0 (adele_ring k)
                                  else ring_1 (adele_ring k))
                     :(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2` THEN
    ABBREV_TAC `GA = general_linear_group(adele_ring(k:A ring))
                     :((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2)group` THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring(k:A ring)) = group_mul
       (GA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2)group) /\
      ring_matrix_inv (adele_ring(k:A ring)) = group_inv
        (GA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2)group) /\
      ring_matrix_1 (adele_ring(k:A ring)) = group_id
        (GA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "GA" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism ((GA:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group),
        general_linear_group(finite_adele_ring(ring_of_integers(k:A ring))))
       (ring_matrix_map SND)`
    MP_TAC THENL
     [EXPAND_TAC "GA" THEN REWRITE_TAC[adele_ring] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SND];
      ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map SND (WA:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
      (lambda i j. if i = j then ring_0 (finite_adele_ring(ring_of_integers k))
                   else ring_1 (finite_adele_ring(ring_of_integers k)))`
    ASSUME_TAC THENL
     [EXPAND_TAC "WA" THEN SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[adele_ring;
        PROD_RING];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_inv (GA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2)group) g IN group_carrier GA /\
      group_mul (GA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2)group) g u IN group_carrier GA /\
      group_mul (GA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2)group) (group_mul GA g u) (group_inv GA g)
          IN group_carrier GA /\
      group_mul (GA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2)group) WA u IN group_carrier GA /\
      group_mul (GA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2)group) WA (group_mul GA (group_mul GA g u)
          (group_inv GA g)) IN
      group_carrier GA /\
      group_mul (GA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2)group)
       (group_mul GA WA (group_mul GA (group_mul GA g u) (group_inv GA g))) WA
      IN group_carrier GA`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(snd(dest_binary "IN" (concl th)))))) =
          "finite_level_one"
      with Failure _ -> false))) THEN
    ASM_SIMP_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`; `n:A->bool`;
      `ring_matrix_map SND (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2):((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)^2^2`;
      `ring_matrix_map SND (u:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2):((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)^2^2`] lemma_pcfin) THEN
    ASM_REWRITE_TAC[]) in
  let lemma_fconj = prove
   (`!(k:A ring)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) u.
          g IN group_carrier(general_linear_group(adele_ring k)) /\
          u IN finite_adelic_gl_subgroup k
          ==> ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k) g u)
               (ring_matrix_inv (adele_ring k) g) IN
              finite_adelic_gl_subgroup k`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `G = general_linear_group(adele_ring(k:A ring))
       :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `u IN group_carrier(G
       :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(u:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
       finite_adelic_gl_subgroup(k:A ring)` THEN
      EXPAND_TAC "G" THEN SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_mul (adele_ring k) g u) (ring_matrix_inv (adele_ring k) g) =
      group_mul (G:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       (group_mul G g u) (group_inv G g)` SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism (G,general_linear_group(infinite_adele_ring k))
       (ring_matrix_map FST
         :(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
          ->((A->complex)->complex)^2^2)`
    MP_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[adele_ring] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      REWRITE_TAC[RING_HOMOMORPHISM_FST];
      ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    UNDISCH_TAC `(u:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
       finite_adelic_gl_subgroup(k:A ring)` THEN
    REWRITE_TAC[GSYM IMAGE_FINITE_GL_EMBEDDING; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`
     STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_matrix_map SND (group_mul G (group_mul G g u)
       (group_inv G g):(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
      REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
      REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_RINV];
      MATCH_MP_TAC ADELICGL2_SND_GL THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[]]]) in
  prove
   (`!(k:A ring) (n:A->bool) (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) u.
          g IN adelic_maximal_compact k /\
          u IN adelic_principal_level k n INTER finite_adelic_gl_subgroup k
          ==> ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k) g u)
               (ring_matrix_inv (adele_ring k) g) IN
              adelic_principal_level k n INTER finite_adelic_gl_subgroup k`,
    REPEAT GEN_TAC THEN REWRITE_TAC[adelic_maximal_compact; IN_ELIM_THM;
      IN_INTER] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC lemma_pccore THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC lemma_fconj THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2) IN
        adelic_level_zero (k:A ring) (ring_carrier(ring_of_integers k))` THEN
      SIMP_TAC[adelic_level_zero; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The principal level of level n intersected with the finite adelic         *)
(* subgroup is compact in the topology of GL_2 of the adeles. It is the      *)
(* level-one part C of the finite adelic subgroup (compact by                *)
(* FLT/adelic_height_compact.ml) intersected with the set of g whose         *)
(* conjugate by the swap matrix w is again in C; that set is closed in C     *)
(* since conjugation by w is continuous and the topology is Hausdorff. The   *)
(* local lemmas are in proof order.                                          *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_ADELIC_PRINCIPAL_LEVEL_FINITE_GL =
  let lemma_wsq = prove
   (`!(r:A ring).
          ring_matrix_mul r
           ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2)
           (lambda i j. if i = j then ring_0 r else ring_1 r) =
          ring_matrix_1 r /\
          ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) IN
          group_carrier(general_linear_group r)`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) =
      ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_1_MAT2;
             IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_LZERO;
             RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID; RING_ADD_LZERO;
             RING_ADD_RZERO; RING_SUB_LZERO; RING_UNIT_NEG; RING_UNIT_1]) in
  let lemma_fconj = prove
   (`!(k:A ring)
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) u.
          g IN group_carrier(general_linear_group(adele_ring k)) /\
          u IN finite_adelic_gl_subgroup k
          ==> ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k) g u)
               (ring_matrix_inv (adele_ring k) g) IN
              finite_adelic_gl_subgroup k`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `G = general_linear_group(adele_ring(k:A ring))
       :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `u IN group_carrier(G
       :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(u:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
       finite_adelic_gl_subgroup(k:A ring)` THEN
      EXPAND_TAC "G" THEN SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_mul (adele_ring k) g u) (ring_matrix_inv (adele_ring k) g) =
      group_mul (G:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       (group_mul G g u) (group_inv G g)` SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism (G,general_linear_group(infinite_adele_ring k))
       (ring_matrix_map FST
         :(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
          ->((A->complex)->complex)^2^2)`
    MP_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[adele_ring] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      REWRITE_TAC[RING_HOMOMORPHISM_FST];
      ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    UNDISCH_TAC `(u:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
       finite_adelic_gl_subgroup(k:A ring)` THEN
    REWRITE_TAC[GSYM IMAGE_FINITE_GL_EMBEDDING; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`
     STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_matrix_map SND (group_mul G (group_mul G g u)
       (group_inv G g):(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
      REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
      REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_RINV];
      MATCH_MP_TAC ADELICGL2_SND_GL THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[]]]) in
  let lemma_cored = prove
   (`!G (top:A topology) c w.
       topological_group G top /\ hausdorff_space top /\ compact_in top c /\
       w IN group_carrier G
       ==> compact_in top
            (c INTER {g | g IN group_carrier G /\
                          group_mul G (group_mul G w g) w IN c})`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
    THEN MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\g:A. group_mul G (group_mul G w g) w`; `top:A topology`;
      `top:A topology`; `c:A->bool`] CLOSED_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID]) in
  prove
   (`!k:A ring n.
        number_field k /\ ring_ideal (ring_of_integers k) n
        ==> compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              (adelic_principal_level k n INTER finite_adelic_gl_subgroup k)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `adele_ring(k:A ring)` lemma_wsq) THEN
    ABBREV_TAC
     `w = (lambda i j. if i = j then ring_0 (adele_ring k)
                       else ring_1 (adele_ring k)):
          (((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_inv (adele_ring k) w =
                  (w:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`general_linear_group(adele_ring(k:A ring))
                      :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
                     `w:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                     `w:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
             GROUP_RINV_UNIQUE) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring(k:A ring)):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
      `general_linear_topology (adele_ring k) (adele_topology k)
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `adelic_level_one k n INTER finite_adelic_gl_subgroup k
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`;
      `w:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     lemma_cored) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
                   COMPACT_IN_ADELIC_LEVEL_ONE_FINITE_GL] THEN
      MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
      MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
      ASM_REWRITE_TAC[topological_ring];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; adelic_principal_level] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    ASM_CASES_TAC `(g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
                   finite_adelic_gl_subgroup k` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                   `g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
           lemma_fconj) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
                 finite_adelic_gl_subgroup k` THEN
    REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM;
                GENERAL_LINEAR_GROUP] THEN
    SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a nonzero ideal n, finitely many elements of the maximal compact      *)
(* intersected with the finite adelic subgroup give left cosets of the       *)
(* principal level of level n that cover that intersection. The intersection *)
(* is compact (the finite adelic subgroup is closed, as the preimage of the  *)
(* identity under the archimedean projection) and the principal level is     *)
(* open, so a finite subcover exists. The local lemmas are in proof order.   *)
(* ------------------------------------------------------------------------- *)

let ADELIC_MAXIMAL_COMPACT_FINITE_PRINCIPAL_COSETS =
  let lemma_wsq = prove
   (`!(r:A ring).
          ring_matrix_mul r
           ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2)
           (lambda i j. if i = j then ring_0 r else ring_1 r) =
          ring_matrix_1 r /\
          ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) IN
          group_carrier(general_linear_group r)`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) =
      ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_1_MAT2;
             IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_LZERO;
             RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID; RING_ADD_LZERO;
             RING_ADD_RZERO; RING_SUB_LZERO; RING_UNIT_NEG; RING_UNIT_1]) in
  let lemma_coreb = prove
   (`!G (top:A topology) c u.
      topological_group G top /\ compact_in top c /\ open_in top u /\
      group_id G IN u
      ==> ?r. FINITE r /\ r SUBSET c /\
              !x. x IN c ==> ?y. y IN r /\ group_mul G (group_inv G y) x IN u`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!a z. z IN left_coset G a u <=>
                        ?y. y IN u /\ z = group_mul G a (y:A)` ASSUME_TAC
    THENL [REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
           MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
    THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [compact_in]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (\x:A. left_coset G x u) c` o
      CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`; `u:A->bool`]
          OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
        ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
        REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `x:A` THEN
        ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `group_id G:A` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`\x:A. left_coset G x u`; `c:A->bool`;
                   `v:(A->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `r:A->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    UNDISCH_TAC `c SUBSET UNIONS (v:(A->bool)->bool)` THEN
    ASM_REWRITE_TAC[UNIONS_IMAGE; SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:A`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G /\ (w:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]) in
  let lemma_finclosed = prove
   (`!k:A ring.
        number_field k
        ==> closed_in
             (general_linear_topology (adele_ring k) (adele_topology k))
             (finite_adelic_gl_subgroup k:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `finite_adelic_gl_subgroup k:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool =
      {g | g IN topspace(general_linear_topology (adele_ring k)
                          (adele_topology k)) /\
           ring_matrix_map FST g IN
           {ring_matrix_1 (infinite_adele_ring k)}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; finite_adelic_gl_subgroup;
                  EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      AP_TERM_TAC THEN
      SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; ring_matrix_1;
               LAMBDA_BETA; DIMINDEX_2] THEN
      MESON_TAC[];
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC
       `general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k)
        :(((A->complex)->complex)^2^2)topology` THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[CONTINUOUS_MAP_GL2_ADELE_ARCH] THEN
      MATCH_MP_TAC CLOSED_IN_HAUSDORFF_SING THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
        ASM_SIMP_TAC[REWRITE_RULE[topological_ring]
          TOPOLOGICAL_RING_INFINITE_ADELE_RING;
          HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY];
        REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP]]]) in
  prove
   (`!k:A ring n.
        number_field k /\ ring_ideal (ring_of_integers k) n /\
        ~(n = {ring_0 (ring_of_integers k)})
        ==> ?r. FINITE r /\
                (!x. x IN r
                     ==> x IN adelic_maximal_compact k /\
                         x IN finite_adelic_gl_subgroup k) /\
                !g. g IN adelic_maximal_compact k /\
                    g IN finite_adelic_gl_subgroup k
                    ==> ?x. x IN r /\
                            ring_matrix_mul (adele_ring k)
                             (ring_matrix_inv (adele_ring k) x) g IN
                            adelic_principal_level k n INTER
                            finite_adelic_gl_subgroup k`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `topological_group
       (general_linear_group (adele_ring k):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       (general_linear_topology (adele_ring k) (adele_topology k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
      MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
      ASM_REWRITE_TAC[topological_ring];
      ALL_TAC] THEN
    MP_TAC(ISPEC `adele_ring(k:A ring)` lemma_wsq) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_1 (adele_ring k) IN
      (adelic_principal_level k n:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)`
    ASSUME_TAC THENL
     [REWRITE_TAC[adelic_principal_level; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`k:A ring`; `n:A->bool`] ADELIC_LEVEL_ONE_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`general_linear_group(adele_ring(k:A ring)):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
        `(lambda i j. if i = j then ring_0 (adele_ring k)
                      else ring_1 (adele_ring k)):(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
       GROUP_MUL_RID) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring(k:A ring)):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
      `general_linear_topology (adele_ring k) (adele_topology k)
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `adelic_maximal_compact k INTER finite_adelic_gl_subgroup k
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`;
      `adelic_principal_level k n:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`]
     lemma_coreb) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[OPEN_IN_ADELIC_PRINCIPAL_LEVEL; GENERAL_LINEAR_GROUP] THEN
      MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN
      ASM_SIMP_TAC[COMPACT_IN_ADELIC_MAXIMAL_COMPACT; lemma_finclosed];
      ALL_TAC] THEN
    MP_TAC(INST_TYPE [`:2`,`:N`]
            (ISPEC `k:A ring` FINITE_ADELIC_GL_SUBGROUP)) THEN
    REWRITE_TAC[subgroup_of; GENERAL_LINEAR_GROUP; SUBSET; IN_INTER] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN X_GEN_TAC `g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]);;
