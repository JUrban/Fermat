(* ========================================================================= *)
(* Haar measures on GL_2 of the complex numbers and of the infinite adele    *)
(* ring of a number field:                                                   *)
(*                                                                           *)
(*   - EXISTS_HAAR_MEASURE_GL2_COMPLEX: GL_2(C) with its general linear      *)
(*     topology has a Haar measure (the pushforward of a Haar measure of     *)
(*     the open subset of real^8 cut out by the determinant);                *)
(*   - EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD:                  *)
(*     for a number field k, GL_2 of the infinite adele ring of k has a      *)
(*     Haar measure: the infinite adele ring is the product, over one        *)
(*     complex embedding of each conjugate pair, of C or of the real line    *)
(*     in C, and the Haar measure is the pushforward of the product of the   *)
(*     Haar measures of the GL_2 factors.                                    *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "FLT/adele_haarexist.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "Library/ring_det.ml";;
needs "Multivariate/complex_ring.ml";;

(* ------------------------------------------------------------------------- *)
(* GL_2(C). Local lemmas (in order): the real^8 model of GL_2(C) as an open  *)
(* subset with a polynomial density, its group law, the coordinate maps      *)
(* and their continuity, and the pushforward to complex^2^2.                 *)
(* ------------------------------------------------------------------------- *)

let EXISTS_HAAR_MEASURE_GL2_COMPLEX =
  let ad430_dim8 = DIMINDEX_CONV `dimindex(:8)` in
  let ad430_forall8 = prove
   (`!P. (!i. 1 <= i /\ i <= 8 ==> P i) <=>
         P 1 /\ P 2 /\ P 3 /\ P 4 /\ P 5 /\ P 6 /\ P 7 /\ P 8`,
    GEN_TAC THEN REWRITE_TAC[GSYM IN_NUMSEG] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
    REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC TAUT) in
  let ad430_vec8 = prove
   (`!x1 x2 x3 x4 x5 x6 x7 x8:A.
       (vector[x1;x2;x3;x4;x5;x6;x7;x8]:A^8)$1 = x1 /\
       (vector[x1;x2;x3;x4;x5;x6;x7;x8]:A^8)$2 = x2 /\
       (vector[x1;x2;x3;x4;x5;x6;x7;x8]:A^8)$3 = x3 /\
       (vector[x1;x2;x3;x4;x5;x6;x7;x8]:A^8)$4 = x4 /\
       (vector[x1;x2;x3;x4;x5;x6;x7;x8]:A^8)$5 = x5 /\
       (vector[x1;x2;x3;x4;x5;x6;x7;x8]:A^8)$6 = x6 /\
       (vector[x1;x2;x3;x4;x5;x6;x7;x8]:A^8)$7 = x7 /\
       (vector[x1;x2;x3;x4;x5;x6;x7;x8]:A^8)$8 = x8`,
    SIMP_TAC[vector; LAMBDA_BETA; ad430_dim8; ARITH] THEN
    REWRITE_TAC[num_CONV `7`; num_CONV `6`; num_CONV `5`; num_CONV `4`;
                num_CONV `3`; num_CONV `2`; num_CONV `1`; EL; HD; TL]) in
  let ad430_sum8 = prove
   (`!f. sum(1..8) f = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8`,
    GEN_TAC THEN
    REWRITE_TAC[num_CONV `8`; num_CONV `7`; num_CONV `6`; num_CONV `5`;
                num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`;
                SUM_CLAUSES_NUMSEG] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC) in
  let ad430_rdet = prove
   (`!m:real^N^N. ring_matrix_det real_ring m = det m`,
    REWRITE_TAC[ring_matrix_det; ring_det; det; ring_sign; sign; REAL_RING_SUM;
                REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV]) in
  let ad430_det4set = prove
   (`!(f:num->num->real) a b c d.
       ~(a = b) /\ ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d) /\ ~(c = d)
       ==> ring_det real_ring {a,b,c,d} f =
           det(vector[vector[f a a; f a b; f a c; f a d];
                      vector[f b a; f b b; f b c; f b d];
                      vector[f c a; f c b; f c c; f c d];
                      vector[f d a; f d b; f d c; f d d]]:real^4^4)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `{a:num,b,c,d} = IMAGE (\i. if i = 1 then a else if i = 2 then
      b
                    else if i = 3 then c else d) (1..4)` SUBST1_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN REWRITE_TAC[IMAGE_CLAUSES] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_DET_REINDEX
                            (lhand w))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      REWRITE_TAC[ARITH_RULE `1 <= x /\ x <= 4 <=> x = 1 \/ x = 2 \/ x = 3 \/ x
        = 4`]
        THEN
      REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> a ==> b ==> ~d ==> ~c`] THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM ad430_rdet; ring_matrix_det; DIMINDEX_4] THEN
    MATCH_MP_TAC RING_DET_EQ THEN
    REWRITE_TAC[IN_NUMSEG;
       ARITH_RULE `1 <= x /\ x <= 4 <=> x = 1 \/ x = 2 \/ x = 3 \/ x = 4`] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[VECTOR_4] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
  let ad430_det8block = prove
   (`!(M:real^8^8) s t.
       s UNION t = 1..8 /\ DISJOINT s t /\
       (!i j. i IN s /\ j IN t ==> M$i$j = &0)
       ==> det M = ring_det real_ring s (\i j. M$i$j) *
                   ring_det real_ring t (\i j. M$i$j)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `FINITE(s:num->bool) /\ FINITE(t:num->bool)` STRIP_ASSUME_TAC
    THENL [REWRITE_TAC[GSYM FINITE_UNION] THEN
           FIRST_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[FINITE_NUMSEG];
           ALL_TAC] THEN
    REWRITE_TAC[GSYM ad430_rdet; ring_matrix_det; ad430_dim8] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`real_ring`; `s:num->bool`; `t:num->bool`;
                   `\i j. (M:real^8^8)$i$j`] RING_DET_BLOCK_TRIANGULAR) THEN
    ASM_REWRITE_TAC[REAL_RING_CLAUSES; IN_UNIV]) in
  let ad430_mul8 = `\(x:real^8) (y:real^8). vector
    [x$1 * y$1 - x$2 * y$2 + x$3 * y$5 - x$4 * y$6;
     x$1 * y$2 + x$2 * y$1 + x$3 * y$6 + x$4 * y$5;
     x$1 * y$3 - x$2 * y$4 + x$3 * y$7 - x$4 * y$8;
     x$1 * y$4 + x$2 * y$3 + x$3 * y$8 + x$4 * y$7;
     x$5 * y$1 - x$6 * y$2 + x$7 * y$5 - x$8 * y$6;
     x$5 * y$2 + x$6 * y$1 + x$7 * y$6 + x$8 * y$5;
     x$5 * y$3 - x$6 * y$4 + x$7 * y$7 - x$8 * y$8;
     x$5 * y$4 + x$6 * y$3 + x$7 * y$8 + x$8 * y$7]:real^8` in
  let ad430_e8 = `vector[&1; &0; &0; &0; &0; &0; &1; &0]:real^8` in
  let ad430_dre8 = `\z:real^8. (z$1 * z$7 - z$2 * z$8) - (z$3 * z$5 - z$4 *
    z$6)` in
  let ad430_dim8f = `\z:real^8. (z$1 * z$8 + z$2 * z$7) - (z$3 * z$6 + z$4 *
    z$5)` in
  let ad430_chi8 = `\x:real^8. (((x$1 * x$7 - x$2 * x$8) - (x$3 * x$5 - x$4 *
    x$6)) pow 2 +
                                ((x$1 * x$8 + x$2 * x$7) - (x$3 * x$6 + x$4 *
                                  x$5)) pow 2) pow 2` in
  let ad430_dmul =
    let bx = fun f t -> rhs(concl(BETA_CONV(mk_comb(f,t)))) in
    let mxy = rhs(concl(DEPTH_CONV BETA_CONV
      (list_mk_comb(ad430_mul8,[`x:real^8`;`y:real^8`])))) in
    let a = bx ad430_dre8 `x:real^8` and b = bx ad430_dim8f `x:real^8`
    and c = bx ad430_dre8 `y:real^8` and e = bx ad430_dim8f `y:real^8` in
    let tm = mk_conj(mk_eq(bx ad430_dre8 mxy, mk_binop `(-):real->real->real`
                       (mk_binop `( * ):real->real->real` a c) (mk_binop `( *
                         ):real->real->real` b e)),
                     mk_eq(bx ad430_dim8f mxy, mk_binop `(+):real->real->real`
                       (mk_binop `( * ):real->real->real` a e) (mk_binop `( *
                         ):real->real->real` b c))) in
    prove(list_mk_forall([`x:real^8`;`y:real^8`],tm),
          REPEAT GEN_TAC THEN REWRITE_TAC[ad430_vec8] THEN CONJ_TAC THEN
            CONV_TAC REAL_RING) in
  let ad430_chialg = prove
   (`!a b c e:real. ((a * c - b * e) pow 2 + (a * e + b * c) pow 2) pow 2 =
                    (a pow 2 + b pow 2) pow 2 * (c pow 2 + e pow 2) pow 2`,
    REPEAT GEN_TAC THEN CONV_TAC REAL_RING) in
  let ad430_i8 = BETA_RULE(ISPECL [ad430_mul8; ad430_e8; `\x:real^8. x`;
    ad430_chi8]
                      EXISTS_HAAR_MEASURE_UNIT_SUBGROUP_PUSHFORWARD_EQ_DENSITY)
                        in
  let ad430_comp8 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                       (ISPEC `euclidean:(real^8)topology` CONTINUOUS_MAP_ID))
                         in
  let ad430_pmat = `vector[vector[(g:real^8)$1; --(g$2); &0; &0; g$3; --(g$4);
    &0; &0];
                           vector[g$2; g$1; &0; &0; g$4; g$3; &0; &0];
                           vector[&0; &0; g$1; --(g$2); &0; &0; g$3; --(g$4)];
                           vector[&0; &0; g$2; g$1; &0; &0; g$4; g$3];
                           vector[g$5; --(g$6); &0; &0; g$7; --(g$8); &0; &0];
                           vector[g$6; g$5; &0; &0; g$8; g$7; &0; &0];
                           vector[&0; &0; g$5; --(g$6); &0; &0; g$7; --(g$8)];
                           vector[&0; &0; g$6; g$5; &0; &0; g$8; g$7]]:real^8^8`
                             in
  let ad430_qmat = `vector[vector[(g:real^8)$1; --(g$2); g$5; --(g$6); &0; &0;
    &0; &0];
                           vector[g$2; g$1; g$6; g$5; &0; &0; &0; &0];
                           vector[g$3; --(g$4); g$7; --(g$8); &0; &0; &0; &0];
                           vector[g$4; g$3; g$8; g$7; &0; &0; &0; &0];
                           vector[&0; &0; &0; &0; g$1; --(g$2); g$5; --(g$6)];
                           vector[&0; &0; &0; &0; g$2; g$1; g$6; g$5];
                           vector[&0; &0; &0; &0; g$3; --(g$4); g$7; --(g$8)];
                           vector[&0; &0; &0; &0; g$4; g$3; g$8; g$7]]:real^8^8`
                             in
  let ad430_pq_tac m s t =
    EXISTS_TAC m THEN CONJ_TAC THENL
     [SIMP_TAC[CART_EQ; ad430_dim8; ad430_forall8; matrix_vector_mul;
       LAMBDA_BETA;
               ARITH; ad430_sum8; ad430_vec8] THEN REAL_ARITH_TAC;
      MP_TAC(ISPECL [m; s; t] ad430_det8block) THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_UNION; IN_INSERT; NOT_IN_EMPTY; IN_NUMSEG]
           THEN
          ARITH_TAC;
          REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_INSERT; NOT_IN_EMPTY]
            THEN
          ARITH_TAC;
          REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
          ASM_REWRITE_TAC[ad430_vec8]];
        DISCH_THEN SUBST1_TAC] THEN
      SIMP_TAC[ad430_det4set; ARITH_EQ] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[ad430_vec8; DET_4; VECTOR_4] THEN AP_TERM_TAC THEN
      CONV_TAC REAL_RING] in
  let ad430_a8 = prove(lhand(concl ad430_i8),
    REWRITE_TAC[IMAGE_ID; IN_UNIV; LINEAR_ID] THEN REPEAT CONJ_TAC THEN
    FIRST
     [REPEAT GEN_TAC THEN REWRITE_TAC[ad430_dmul; ad430_chialg] THEN NO_TAC;
      REWRITE_TAC[bilinear; linear; CART_EQ; ad430_dim8; ad430_forall8;
        ad430_vec8;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC THEN NO_TAC;
      REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; ad430_dim8; ad430_forall8;
        ad430_vec8]
        THEN REPEAT CONJ_TAC THEN CONV_TAC REAL_RING THEN NO_TAC;
      MESON_TAC[] THEN NO_TAC;
      REWRITE_TAC[ad430_vec8] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN NO_TAC;
      REPEAT(FIRST[MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW;
                   MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC]) THEN
      REWRITE_TAC[ad430_comp8] THEN NO_TAC;
      REPEAT STRIP_TAC THEN ad430_pq_tac ad430_pmat `{1,2,5,6}` `{3,4,7,8}` THEN
        NO_TAC;
      REPEAT STRIP_TAC THEN ad430_pq_tac ad430_qmat `{1,2,3,4}` `{5,6,7,8}` THEN
        NO_TAC]) in
  let ad430_unit_mul = prove
       (`!(mul:A->A->A) e x y a b.
           (!x y z. mul x (mul y z) = mul (mul x y) z) /\
           (!x. mul e x = x /\ mul x e = x) /\
           mul x a = e /\ mul a x = e /\ mul y b = e /\ mul b y = e
           ==> mul (mul x y) (mul b a) = e /\ mul (mul b a) (mul x y) = e`,
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `(mul:A->A->A) y (mul b a) = a /\ mul a (mul x y) = y`
        STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `!x y z. (mul:A->A->A) x (mul y z) = mul (mul x y) z` THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[]) in
  let ad430_units_group = prove
       (`!(mul:A->A->A) e s.
           (!x y z. mul x (mul y z) = mul (mul x y) z) /\
           (!x. mul e x = x /\ mul x e = x) /\
           e IN s /\ (!x y. x IN s /\ y IN s ==> mul x y IN s) /\
           (!g h. g IN s /\ mul g h = e /\ mul h g = e ==> h IN s)
           ==> group_carrier(group({g | g IN s /\ ?h. mul g h = e /\ mul h g =
             e},
                                   e,(\g. @h. mul g h = e /\ mul h g = e),mul))
                                     =
               {g | g IN s /\ ?h. mul g h = e /\ mul h g = e} /\
               group_id(group({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                              e,(\g. @h. mul g h = e /\ mul h g = e),mul)) = e
                                /\
               group_inv(group({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                               e,(\g. @h. mul g h = e /\ mul h g = e),mul)) =
               (\g. @h. mul g h = e /\ mul h g = e) /\
               group_mul(group({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                               e,(\g. @h. mul g h = e /\ mul h g = e),mul)) =
                                 mul`,
        REPEAT GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "assoc") (CONJUNCTS_THEN2
         (LABEL_TAC "ident") (CONJUNCTS_THEN2 (LABEL_TAC "es") (CONJUNCTS_THEN2
         (LABEL_TAC "cl") (LABEL_TAC "invs"))))) THEN
        MP_TAC(fst(EQ_IMP_RULE
         (ISPEC `({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                  e,(\g. @h. mul g h = e /\ mul h g = e),mul):
                 (A->bool)#A#(A->A)#(A->A->A)`
         (CONJUNCT2 group_tybij)))) THEN
        ANTS_TAC THENL
         [ABBREV_TAC `i = \g:A. @h:A. (mul:A->A->A) g h = e /\ mul h g = e` THEN
          SUBGOAL_THEN
           `!g:A. (?h:A. (mul:A->A->A) g h = e /\ mul h g = e)
                  ==> mul g ((i:A->A) g) = e /\ mul (i g) g = e`
          (LABEL_TAC "sel") THENL
           [EXPAND_TAC "i" THEN REWRITE_TAC[] THEN GEN_TAC THEN
            DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
            ALL_TAC] THEN
          REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
           [ASM_REWRITE_TAC[]; EXISTS_TAC `e:A` THEN ASM_REWRITE_TAC[];
            X_GEN_TAC `x:A` THEN
            DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `y:A`)) THEN
            USE_THEN "sel" (MP_TAC o SPEC `x:A`) THEN ANTS_TAC THENL
             [EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
            CONJ_TAC THENL
             [USE_THEN "invs" MATCH_MP_TAC THEN EXISTS_TAC `x:A` THEN
              ASM_REWRITE_TAC[];
              EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]];
            MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
            DISCH_THEN(CONJUNCTS_THEN2
             (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `a:A`))
             (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:A`))) THEN
            CONJ_TAC THENL
             [USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              EXISTS_TAC `(mul:A->A->A) b a` THEN
              MATCH_MP_TAC ad430_unit_mul THEN ASM_REWRITE_TAC[]];
            REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
            USE_THEN "assoc" (fun th -> REWRITE_TAC[th]);
            REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
            USE_THEN "ident" (fun th -> REWRITE_TAC[th]);
            X_GEN_TAC `x:A` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
            USE_THEN "sel" (fun th -> DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP
              th))
              THEN
            ASM_REWRITE_TAC[]];
          SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]) in
  let ad430_G0 = rand(rand(concl ad430_i8)) in
  let ad430_nz = prove
   (`!a b c e:real. a * c - b * e = &1 ==> ~(a = &0 /\ b = &0)`,
    CONV_TAC REAL_RING) in
  let ad430_c8 = prove
   (vsubst [ad430_G0,`G0:(real^8)group`;
     ad430_mul8,`mul0:real^8->real^8->real^8`;
            ad430_e8,`e0:real^8`]
     `group_carrier G0 = {g:real^8 | ~(((g$1 * g$7 - g$2 * g$8) - (g$3 * g$5 -
       g$4 * g$6)) = &0 /\ ((g$1 * g$8 + g$2 * g$7) - (g$3 * g$6 + g$4 * g$5)) =
         &0)} /\
      group_id G0 = e0 /\ group_mul G0 = mul0`,
    MP_TAC(BETA_RULE(ISPECL [ad430_mul8; ad430_e8; `IMAGE (\x:real^8. x)
      (:real^8)`]
      ad430_units_group)) THEN
    REWRITE_TAC[IMAGE_ID; IN_UNIV] THEN
    ANTS_TAC THENL [MP_TAC ad430_a8 THEN SIMP_TAC[IMAGE_ID; IN_UNIV]; ALL_TAC]
      THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `g:real^8` THEN EQ_TAC
      THENL
     [DISCH_THEN(X_CHOOSE_THEN `h:real^8` (MP_TAC o AP_TERM ad430_dre8 o
       CONJUNCT1)) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ad430_dmul] THEN
      REWRITE_TAC[ad430_vec8] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      MATCH_ACCEPT_TAC ad430_nz;
      DISCH_TAC THEN
      SUBGOAL_THEN `~(((((g:real^8)$1 * g$7 - g$2 * g$8) - (g$3 * g$5 - g$4 *
        g$6)) pow 2 + ((g$1 * g$8 + g$2 * g$7) - (g$3 * g$6 + g$4 * g$5)) pow 2)
          = &0)` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_SOS_EQ_0]; DISCH_TAC] THEN
      EXISTS_TAC `vector[((g:real^8)$7 * ((g$1 * g$7 - g$2 * g$8) - (g$3 * g$5 -
        g$4 * g$6)) + g$8 * ((g$1 * g$8 + g$2 * g$7) - (g$3 * g$6 + g$4 * g$5)))
          / (((g$1 * g$7 - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) pow 2 + ((g$1 *
            g$8 + g$2 * g$7) - (g$3 * g$6 + g$4 * g$5)) pow 2);
           (g$8 * ((g$1 * g$7 - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) - g$7 *
             ((g$1 * g$8 + g$2 * g$7) - (g$3 * g$6 + g$4 * g$5))) / (((g$1 * g$7
               - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) pow 2 + ((g$1 * g$8 + g$2
                 * g$7) - (g$3 * g$6 + g$4 * g$5)) pow 2);
           --((g$3 * ((g$1 * g$7 - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) + g$4 *
             ((g$1 * g$8 + g$2 * g$7) - (g$3 * g$6 + g$4 * g$5))) / (((g$1 * g$7
               - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) pow 2 + ((g$1 * g$8 + g$2
                 * g$7) - (g$3 * g$6 + g$4 * g$5)) pow 2));
           --((g$4 * ((g$1 * g$7 - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) - g$3 *
             ((g$1 * g$8 + g$2 * g$7) - (g$3 * g$6 + g$4 * g$5))) / (((g$1 * g$7
               - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) pow 2 + ((g$1 * g$8 + g$2
                 * g$7) - (g$3 * g$6 + g$4 * g$5)) pow 2));
           --((g$5 * ((g$1 * g$7 - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) + g$6 *
             ((g$1 * g$8 + g$2 * g$7) - (g$3 * g$6 + g$4 * g$5))) / (((g$1 * g$7
               - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) pow 2 + ((g$1 * g$8 + g$2
                 * g$7) - (g$3 * g$6 + g$4 * g$5)) pow 2));
           --((g$6 * ((g$1 * g$7 - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) - g$5 *
             ((g$1 * g$8 + g$2 * g$7) - (g$3 * g$6 + g$4 * g$5))) / (((g$1 * g$7
               - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) pow 2 + ((g$1 * g$8 + g$2
                 * g$7) - (g$3 * g$6 + g$4 * g$5)) pow 2));
           (g$1 * ((g$1 * g$7 - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) + g$2 *
             ((g$1 * g$8 + g$2 * g$7) - (g$3 * g$6 + g$4 * g$5))) / (((g$1 * g$7
               - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) pow 2 + ((g$1 * g$8 + g$2
                 * g$7) - (g$3 * g$6 + g$4 * g$5)) pow 2);
           (g$2 * ((g$1 * g$7 - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) - g$1 *
             ((g$1 * g$8 + g$2 * g$7) - (g$3 * g$6 + g$4 * g$5))) / (((g$1 * g$7
               - g$2 * g$8) - (g$3 * g$5 - g$4 * g$6)) pow 2 + ((g$1 * g$8 + g$2
                 * g$7) - (g$3 * g$6 + g$4 * g$5)) pow 2)]:real^8` THEN
      REWRITE_TAC[CART_EQ; ad430_dim8; ad430_forall8; ad430_vec8] THEN
      REPEAT CONJ_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD]) in
  let ad430_dec8 = `\x:real^8. vector[vector[complex(x$1,x$2);
    complex(x$3,x$4)];
                                      vector[complex(x$5,x$6);
                                        complex(x$7,x$8)]]:complex^2^2` in
  let ad430_enc8 = `\m:complex^2^2. vector[Re(m$1$1); Im(m$1$1); Re(m$1$2);
    Im(m$1$2);
                                           Re(m$2$1); Im(m$2$1); Re(m$2$2);
                                             Im(m$2$2)]:real^8` in
  let ad430_cring = prove
   (`(!m:complex^N^M. ring_matrix complex_ring m) /\
     (!z. ring_unit complex_ring z <=> ~(z = Cx(&0))) /\
     (!m:complex^2^2. ring_matrix_det complex_ring m = m$1$1 * m$2$2 - m$1$2 *
       m$2$1)`,
    REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    GEN_TAC THEN REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
    SIMP_TAC[RING_DET_NUMSEG_2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; VECTOR_SUB]) in
  let ad430_dmulc = prove
   (vsubst [ad430_dec8,`dec:real^8->complex^2^2`;
     ad430_mul8,`mul0:real^8->real^8->real^8`]
     `!x y:real^8. (dec:real^8->complex^2^2)((mul0:real^8->real^8->real^8) x y)
       =
                  ring_matrix_mul complex_ring (dec x) (dec y)`,
    REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; ring_matrix_mul; LAMBDA_BETA; ARITH;
             COMPLEX_RING_SUM; FINITE_NUMSEG; VSUM_2; VECTOR_2; ad430_vec8;
             COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; complex_mul; RE; IM] THEN
    REWRITE_TAC[VECTOR_ADD_COMPONENT; complex; VECTOR_2] THEN
    REAL_ARITH_TAC) in
  let ad430_d8 =
    let ctac = REWRITE_TAC[COMPLEX_EQ; complex_mul; RE_SUB; IM_SUB; RE; IM;
      RE_CX;
                           IM_CX; ad430_vec8] THEN REAL_ARITH_TAC in
    prove
   (vsubst [ad430_G0,`G0:(real^8)group`; ad430_dec8,`dec:real^8->complex^2^2`]
     `group_isomorphism (G0:(real^8)group,
                         general_linear_group complex_ring:(complex^2^2)group)
                        (dec:real^8->complex^2^2)`,
    REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; ad430_c8;
                GENERAL_LINEAR_GROUP; ad430_cring] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[VECTOR_2] THEN
      GEN_TAC THEN ctac;
      REWRITE_TAC[BETA_RULE ad430_dmulc];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      X_GEN_TAC `m:complex^2^2` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `x:real^8` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))
         THEN
        REWRITE_TAC[VECTOR_2] THEN ctac;
        DISCH_TAC THEN EXISTS_TAC (rhs(concl(BETA_CONV
          (mk_comb(ad430_enc8,`m:complex^2^2`))))) THEN
        CONJ_TAC THENL
         [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; ad430_vec8; complex;
                   RE_DEF; IM_DEF];
          POP_ASSUM MP_TAC THEN ctac]];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; ad430_dim8; FORALL_2; ad430_forall8;
        VECTOR_2;
               ad430_vec8; complex] THEN MESON_TAC[]]) in
  let ad430_vecid = prove
   (`!x:real^8. vector[x$1;x$2;x$3;x$4;x$5;x$6;x$7;x$8]:real^8 = x`,
    SIMP_TAC[CART_EQ; ad430_dim8; ad430_forall8; ad430_vec8]) in
  let ad430_comp2 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                       (ISPEC `euclidean:(complex)topology` CONTINUOUS_MAP_ID))
                         in
  let ad430_glent = prove
   (`!i j k. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> continuous_map (general_linear_topology complex_ring euclidean,
                           euclideanreal) (\m:complex^2^2. m$i$j$k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\m:complex^2^2. m$i$j$k) = (\z:complex. z$k) o (\m. m$i$j)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:(complex)topology` THEN REWRITE_TAC[ad430_comp2] THEN
    MP_TAC(ISPECL [`complex_ring`; `euclidean:(complex)topology`; `i:num`;
      `j:num`]
      (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
    ASM_SIMP_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES; DIMINDEX_2]) in
  let ad430_f8gen = prove
   (`!(G:(real^8)group) (dec:real^8->complex^2^2).
       (!x. dec x = vector[vector[complex(x$1,x$2); complex(x$3,x$4)];
                           vector[complex(x$5,x$6); complex(x$7,x$8)]]) /\
       topological_group G (subtopology euclidean (group_carrier G)) /\
       group_isomorphism (G,general_linear_group complex_ring) dec
       ==> homeomorphic_map (subtopology euclidean (group_carrier G),
                             general_linear_topology complex_ring euclidean)
                               dec`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dec") (CONJUNCTS_THEN2
      (LABEL_TAC "tg") (LABEL_TAC "iso"))) THEN
    SUBGOAL_THEN `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
         ==> continuous_map (subtopology euclidean (group_carrier G),euclidean)
                            (\x:real^8. (dec x:complex^2^2)$i$j)` (LABEL_TAC
                              "ent")
    THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [ASM_ARITH_TAC; DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST1_TAC))]
         THEN
      REWRITE_TAC[VECTOR_2; complex; CONTINUOUS_MAP_COMPONENTWISE_REAL;
        DIMINDEX_2;
                  FORALL_2] THEN
      CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[ad430_comp8];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:real^8. x IN group_carrier G
         ==> ring_matrix_inv complex_ring ((dec:real^8->complex^2^2) x) =
             dec (group_inv G x)`
    (LABEL_TAC "inv") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "iso" (MP_TAC o SPEC `x:real^8` o
        MATCH_MP GROUP_HOMOMORPHISM_INV o MATCH_MP
          GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "tg" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group])
      THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
    EXISTS_TAC `\m:complex^2^2. vector[Re(m$1$1); Im(m$1$1); Re(m$1$2);
      Im(m$1$2);
                                       Re(m$2$1); Im(m$2$1); Re(m$2$2);
                                         Im(m$2$2)]:real^8` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`subtopology euclidean (group_carrier (G:(real^8)group))`;
                     `complex_ring`; `euclidean:(complex)topology`;
                     `dec:real^8->complex^2^2`]
        CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIMINDEX_2] THEN CONJ_TAC THENL
       [REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
        USE_THEN "iso" (MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM)
          THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          MESON_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
         [USE_THEN "ent" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
          EXISTS_TAC `\x:real^8. (dec(group_inv G x):complex^2^2)$i$j` THEN
          CONJ_TAC THENL
           [REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
            USE_THEN "inv" (fun th -> SIMP_TAC[th]);
            SUBGOAL_THEN `(\x:real^8. (dec(group_inv G x):complex^2^2)$i$j) =
                          (\y. (dec y)$i$j) o group_inv G` SUBST1_TAC THENL
             [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
            MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
            EXISTS_TAC `subtopology euclidean (group_carrier (G:(real^8)group))`
              THEN
            CONJ_TAC THENL
             [FIRST_ASSUM ACCEPT_TAC;
              USE_THEN "ent" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]];
      REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; ad430_dim8;
         ad430_forall8;
                    ad430_vec8; RE_DEF; IM_DEF] THEN
        REPEAT CONJ_TAC THEN MATCH_MP_TAC ad430_glent THEN ARITH_TAC;
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                    TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
        X_GEN_TAC `m:complex^2^2` THEN DISCH_TAC THEN
        USE_THEN "iso" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
          GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `m:complex^2^2`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `x:real^8` (CONJUNCTS_THEN2 SUBST1_TAC
          ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[VECTOR_2; RE; IM; ad430_vecid]];
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
      ASM_REWRITE_TAC[VECTOR_2; RE; IM; ad430_vecid];
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; ad430_vec8; complex;
               RE_DEF; IM_DEF]]) in
  prove
   (`?m. haar_measure (general_linear_group complex_ring)
                      (general_linear_topology complex_ring euclidean)
                      (m:(complex^2^2)measure_space)`,
    MP_TAC(MATCH_MP ad430_i8 ad430_a8) THEN REWRITE_TAC[LET_DEF; LET_END_DEF]
      THEN
    DISCH_THEN(X_CHOOSE_THEN `mu:(real^8)measure_space` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (vsubst [ad430_dec8,`dec:real^8->complex^2^2`]
     `pushforward_measure (dec:real^8->complex^2^2)
        (group_carrier(general_linear_group complex_ring))
          (mu:(real^8)measure_space)`) THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [ad430_G0; vsubst [ad430_G0,`G0:(real^8)group`]
        `subtopology euclidean (group_carrier (G0:(real^8)group))`] THEN
    ASM_REWRITE_TAC[ad430_d8] THEN MATCH_MP_TAC ad430_f8gen THEN
    ASM_REWRITE_TAC[ad430_d8] THEN ASM_SMT_TAC[haar_measure]);;

(* ------------------------------------------------------------------------- *)
(* GL_2 of the infinite adele ring. Local lemmas: representatives of the     *)
(* conjugation orbits on the complex embeddings, the factor rings            *)
(* (C, or the real line in C), GL_2 of a product ring as the product         *)
(* group and space, the adele ring as the product ring, the factor Haar      *)
(* measures (the real line by pushforward along Cx from GL_2(R)), and the    *)
(* pushforwards along the two isomorphisms.                                  *)
(* ------------------------------------------------------------------------- *)

let EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD =
  let ad431_invsel = prove
   (`!(E:B->bool) (s:B->B).
          (!x. x IN E ==> s x IN E /\ s(s x) = x)
          ==> ?I. I SUBSET E /\ (!x. x IN E ==> x IN I \/ s x IN I) /\
                  (!x. x IN I /\ s x IN I ==> s x = x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?c:B->B. !x. x IN E ==> (c x = x \/ c x = s x) /\ c(s x) = c x`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `\x:B. @y. y = x \/ y = (s:B->B) x` THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THENL
       [CONV_TAC SELECT_CONV THEN MESON_TAC[];
        AP_TERM_TAC THEN ABS_TAC THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN E ==> (c:B->B) x IN E /\ c(c x) = c x`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `IMAGE (c:B->B) E` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(c:B->B) b = c a` (fun th -> ASM_MESON_TAC[th]) THEN
    SUBGOAL_THEN `(c:B->B) a IN E /\ c(c a) = c a /\ b IN E /\
                  c(s(c a)) = c(c a) /\
                  s(s(c a)) = c a /\ s(s b) = b`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:B->B) b = b \/ c b = s b` DISJ_CASES_TAC THENL
     [ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      SUBGOAL_THEN `b:B = (c:B->B) a` (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[]]) in
  let ad431_gbar = prove
   (`!(k:A ring) g.
          g IN complex_embeddings k
          ==> RESTRICTION (ring_carrier k) (cnj o g) IN complex_embeddings k /\
              RESTRICTION (ring_carrier k)
                (cnj o RESTRICTION (ring_carrier k) (cnj o g)) = g`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[complex_embeddings;
      IN_ELIM_THM]) THEN
    REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION; o_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[CNJ_CNJ]) in
  let ad431_rr = prove
   (`!p. ring_carrier(subring_generated complex_ring {z | p ==> real z}) =
           {z | p ==> real z} /\
         ring_0(subring_generated complex_ring {z | p ==> real z}) = Cx(&0) /\
         ring_1(subring_generated complex_ring {z | p ==> real z}) = Cx(&1) /\
         ring_neg(subring_generated complex_ring {z | p ==> real z}) =
           (\z. --z) /\
         ring_add(subring_generated complex_ring {z | p ==> real z}) =
           (\z w. z + w) /\
         ring_mul(subring_generated complex_ring {z | p ==> real z}) =
           (\z w. z * w)`,
    GEN_TAC THEN
    SUBGOAL_THEN `{z | p ==> real z} subring_of complex_ring` ASSUME_TAC THENL
     [REWRITE_TAC[subring_of; COMPLEX_RING_CLAUSES; SUBSET; IN_ELIM_THM;
                  IN_UNIV] THEN
      MESON_TAC[REAL_CX; REAL_NEG; REAL_ADD; REAL_MUL];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES; FUN_EQ_THM]]) in
  let ad431_proj = prove
   (`!(k:K->bool) (r:K->B ring) i.
          i IN k ==> ring_homomorphism (product_ring k r,r i) (\x. x i)`,
    REWRITE_TAC[ring_homomorphism; PRODUCT_RING; SUBSET; FORALL_IN_IMAGE;
                cartesian_product; IN_ELIM_THM; RESTRICTION] THEN
    SIMP_TAC[]) in
  let ad431_glprod_grp = prove
   (`!(k:K->bool) (r:K->B ring).
     group_isomorphisms
      (general_linear_group (product_ring k r):((K->B)^N^N)group,
       product_group k (\i. general_linear_group (r i)))
      ((\m. RESTRICTION k (\i. ring_matrix_map (\x. x i) m)),
       (\w. lambda a b. RESTRICTION k (\i. (w i:B^N^N)$a$b)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISMS] THEN
    SUBGOAL_THEN `!i. i IN k ==> group_homomorphism
       (general_linear_group (product_ring k r):((K->B)^N^N)group,
        general_linear_group ((r:K->B ring) i)) (ring_matrix_map (\x. x i))`
    ASSUME_TAC THENL
     [SIMP_TAC[ad431_proj; GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]; ALL_TAC]
       THEN
    REPEAT CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE])
      THEN
      REWRITE_TAC[group_homomorphism; PRODUCT_GROUP; SUBSET; FORALL_IN_IMAGE]
      THEN
      SIMP_TAC[RESTRICTION_EXTENSION; cartesian_product; IN_ELIM_THM;
               RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `m:(K->B)^N^N` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; PRODUCT_RING]
      THEN STRIP_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; RESTRICTION] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `i':num`]) THEN
      ASM_REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN
      STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
      X_GEN_TAC `j:K` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA];
      ALL_TAC] THEN
    X_GEN_TAC `y:K->B^N^N` THEN
    REWRITE_TAC[PRODUCT_GROUP; cartesian_product; IN_ELIM_THM;
                GENERAL_LINEAR_GROUP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i IN k
          ==> ring_matrix_map (\x. x i)
               ((lambda a b. RESTRICTION k (\i. (y:K->B^N^N) i$a$b))
                :(K->B)^N^N) = y i`
    ASSUME_TAC THENL
     [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (product_ring k r)
        ((lambda a b. RESTRICTION k (\i. (y:K->B^N^N) i$a$b)):(K->B)^N^N)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; PRODUCT_RING] THEN SIMP_TAC[LAMBDA_BETA] THEN
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `t:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME `(t:K) IN k`)) THEN
      ASM_SIMP_TAC[ring_matrix];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [REWRITE_TAC[RING_UNIT_PRODUCT_RING] THEN
     MP_TAC(ISPECL [`product_ring k (r:K->B ring)`;
       `(lambda a b. RESTRICTION k (\i. (y:K->B^N^N) i$a$b)):(K->B)^N^N`]
       RING_MATRIX_DET) THEN
     REWRITE_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM] THEN
     STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:K` THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`product_ring k (r:K->B ring)`; `(r:K->B ring) t`;
       `\x:K->B. x t`;
       `(lambda a b. RESTRICTION k (\i. (y:K->B^N^N) i$a$b)):(K->B)^N^N`]
       RING_MATRIX_DET_MAP) THEN
     ASM_SIMP_TAC[ad431_proj] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
     ASM_SIMP_TAC[];
     UNDISCH_TAC `EXTENSIONAL k (y:K->B^N^N)` THEN
     DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [GSYM IN]) THEN
     REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION] THEN
     DISCH_TAC THEN X_GEN_TAC `t:K` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]) in
  let ad431_glprod_top = prove
   (`!(k:K->bool) (r:K->B ring) (top:K->B topology).
     (!i. topspace (top i) = ring_carrier (r i))
     ==> homeomorphic_maps
          (general_linear_topology (product_ring k r) (product_topology k top)
             :((K->B)^N^N)topology,
           product_topology k (\i. general_linear_topology (r i) (top i)))
          ((\m. RESTRICTION k (\i. ring_matrix_map (\x. x i) m)),
           (\w. lambda a b. RESTRICTION k (\i. (w i:B^N^N)$a$b)))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `topspace (product_topology k (top:K->B topology)) =
                  ring_carrier (product_ring k r)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING; o_DEF];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K->bool`; `r:K->B ring`] ad431_glprod_grp) THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
    REWRITE_TAC[GROUP_ISOMORPHISMS; PRODUCT_GROUP] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[homeomorphic_maps; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
      TOPSPACE_PRODUCT_TOPOLOGY; o_DEF] THEN
    CONJ_TAC THENL
     [
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; ETA_AX]
      THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
    ASM_SIMP_TAC[ad431_proj; CONTINUOUS_MAP_PRODUCT_PROJECTION];
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY] THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN
    SUBGOAL_THEN
     `!w. w IN cartesian_product k
                (\i. group_carrier(general_linear_group((r:K->B ring) i)))
          ==> ring_matrix_inv (product_ring k r)
                ((lambda a b. RESTRICTION k (\i. (w i:B^N^N)$a$b)):(K->B)^N^N) =
              (lambda a b. RESTRICTION k
                 (\i. (ring_matrix_inv (r i) (w i):B^N^N)$a$b))`
    ASSUME_TAC THENL
     [
  X_GEN_TAC `w:K->B^N^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K->bool`; `r:K->B ring`] ad431_glprod_grp) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[GROUP_ISOMORPHISMS] o
      ONCE_REWRITE_RULE[GROUP_ISOMORPHISMS_SYM]) THEN
    DISCH_THEN(MP_TAC o SPEC `w:K->B^N^N` o MATCH_MP GROUP_HOMOMORPHISM_INV)
      THEN
    REWRITE_TAC[PRODUCT_GROUP] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[];
  CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `t:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `(\x:K->B^N^N. x t$i$j) = (\g:B^N^N. g$i$j) o (\x. x t)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology ((r:K->B ring) t)
                    ((top:K->B topology) t):(B^N^N)topology` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION;
                   CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x:K->B^N^N. RESTRICTION k
                    (\t. (ring_matrix_inv ((r:K->B ring) t) (x t):B^N^N)$i$j)`
                      THEN
      CONJ_TAC THENL
       [REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        ASM_SIMP_TAC[LAMBDA_BETA];
        REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                    RESTRICTION_IN_EXTENSIONAL] THEN
        X_GEN_TAC `t:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
        SUBGOAL_THEN
         `(\x:K->B^N^N. ring_matrix_inv ((r:K->B ring) t) (x t)$i$j) =
          (\g:B^N^N. ring_matrix_inv (r t) g$i$j) o (\x. x t)`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `general_linear_topology ((r:K->B ring) t)
                      ((top:K->B topology) t):(B^N^N)topology` THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION;
                     CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY]]]]]) in
  let ad431_aiso = prove
   (`!(k:A ring) J s.
     (!g. RESTRICTION (ring_carrier k) (cnj o g) = s g) /\
     J SUBSET complex_embeddings k /\
     (!g. g IN complex_embeddings k ==> s g IN complex_embeddings k /\ s(s g) =
       g) /\
     (!g. g IN complex_embeddings k ==> g IN J \/ s g IN J) /\
     (!g. g IN J /\ s g IN J ==> s g = g)
     ==> ring_isomorphisms (infinite_adele_ring k,
            product_ring J
             (\g. subring_generated complex_ring {z | s g = g ==> real z}))
          ((\z. RESTRICTION J z),
           (\w. RESTRICTION (complex_embeddings k)
                  (\g. if g IN J then w g else cnj(w(s g)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[RING_ISOMORPHISMS; ring_homomorphism] THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING; PRODUCT_RING; ad431_rr] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; cartesian_product;
                IN_UNIV; RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN REPEAT CONJ_TAC THEN
    REPEAT STRIP_TAC THEN
    TRY(REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION] THEN
        NO_TAC) THENL
     [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ASM_REWRITE_TAC[REAL_CNJ] THEN ASM_MESON_TAC[];
      UNDISCH_TAC `EXTENSIONAL (complex_embeddings k) (x:(A->complex)->complex)`
      THEN DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [GSYM IN]) THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION] THEN
      DISCH_TAC THEN X_GEN_TAC `g:A->complex` THEN
      ASM_CASES_TAC `(g:A->complex) IN complex_embeddings k` THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(s:(A->complex)->(A->complex)) g IN J` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_SIMP_TAC[CNJ_CNJ]];
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `(g:A->complex) IN J` THEN
      ASM_CASES_TAC `(s:(A->complex)->(A->complex)) g IN J` THEN
      ASM_SIMP_TAC[CNJ_CNJ] THEN
      (SUBGOAL_THEN `(s:(A->complex)->(A->complex)) g = g` ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ASM_SMT_TAC[REAL_CNJ]]);
      UNDISCH_TAC `EXTENSIONAL J (y:(A->complex)->complex)` THEN
      DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [GSYM IN]) THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION] THEN
      DISCH_TAC THEN X_GEN_TAC `g:A->complex` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]]) in
  let ad431_ahom = prove
   (`!(k:A ring) J s.
     (!g. RESTRICTION (ring_carrier k) (cnj o g) = s g) /\
     J SUBSET complex_embeddings k /\
     (!g. g IN complex_embeddings k ==> s g IN complex_embeddings k /\ s(s g) =
       g) /\
     (!g. g IN complex_embeddings k ==> g IN J \/ s g IN J) /\
     (!g. g IN J /\ s g IN J ==> s g = g)
     ==> homeomorphic_maps (infinite_adele_topology k,
            product_topology J
             (\g. subtopology euclidean {z | s g = g ==> real z}))
          ((\z. RESTRICTION J z),
           (\w. RESTRICTION (complex_embeddings k)
                  (\g. if g IN J then w g else cnj(w(s g)))))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ad431_aiso) THEN
    POP_ASSUM STRIP_ASSUME_TAC THEN
    REWRITE_TAC[RING_ISOMORPHISMS; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
    THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace (infinite_adele_topology k) =
                  ring_carrier (infinite_adele_ring (k:A ring))` ASSUME_TAC
                    THENL
     [REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
        TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
      REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `topspace (product_topology J
         (\g. subtopology euclidean {z | (s:(A->complex)->(A->complex)) g = g
                                         ==> real z})) =
      ring_carrier (product_ring J
         (\g. subring_generated complex_ring {z | s g = g ==> real z}))`
    ASSUME_TAC THENL
     [REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING; ad431_rr; o_DEF;
                  TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN; INTER_UNIV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[homeomorphic_maps] THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]
      THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [REWRITE_TAC[infinite_adele_topology] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN ASM_SMT_TAC[SUBSET];
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION J (z:(A->complex)->complex) IN
        ring_carrier (product_ring J (\g. subring_generated complex_ring
          {z | (s:(A->complex)->(A->complex)) g = g ==> real z}))`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[PRODUCT_RING; ad431_rr; cartesian_product; IN_ELIM_THM;
                  RESTRICTION] THEN
      DISCH_THEN(MP_TAC o SPEC `g:A->complex` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
      REWRITE_TAC[infinite_adele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    CONJ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]] THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]
      THEN
    SUBGOAL_THEN
     `!h. h IN J
          ==> continuous_map
               (product_topology J
                 (\g. subtopology euclidean
                    {z | (s:(A->complex)->(A->complex)) g = g ==> real z}),
                euclidean) (\w:(A->complex)->complex. w h)`
    ASSUME_TAC THENL
     [X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\g. subtopology euclidean
               {z | (s:(A->complex)->(A->complex)) g = g ==> real z}`;
        `J:(A->complex)->bool`; `h:A->complex`]
       CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY];
      ALL_TAC] THEN
    ASM_CASES_TAC `(g:A->complex) IN J` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[];
      SUBGOAL_THEN `(s:(A->complex)->(A->complex)) g IN J` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_CNJ_EUCLIDEAN THEN ASM_SIMP_TAC[]]]) in
  let ad432_gliso = prove
   (`!(r:A ring) (r':B ring) f g.
          ring_isomorphisms (r,r') (f,g)
          ==> group_isomorphisms
               (general_linear_group r:(A^N^N)group,general_linear_group r')
               (ring_matrix_map f,ring_matrix_map g)`,
    (* Library/matrix_groups.ml *)
    ACCEPT_TAC GROUP_ISOMORPHISMS_GENERAL_LINEAR_GROUP) in
  let ad432_glhomeo = prove
   (`!(r:A ring) (r':B ring) top top' f g.
          topspace top = ring_carrier r /\ topspace top' = ring_carrier r' /\
          ring_isomorphisms (r,r') (f,g) /\ homeomorphic_maps (top,top') (f,g)
          ==> homeomorphic_maps
               (general_linear_topology r top:(A^N^N)topology,
                general_linear_topology r' top')
               (ring_matrix_map f,ring_matrix_map g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ad432_gliso) THEN
    REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN
    REWRITE_TAC[homeomorphic_maps; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_isomorphisms; homeomorphic_maps]) THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
    ASM_REWRITE_TAC[]) in
  let ad432_rx =
    let cxc = prove
     (`continuous_map (euclideanreal,euclidean) (\x:real. Cx x)`,
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL] THEN
      REWRITE_TAC[DIMINDEX_2] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:num) = 1 \/ i = 2` (DISJ_CASES_THEN SUBST1_TAC) THENL
       [ASM_ARITH_TAC;
        REWRITE_TAC[GSYM RE_DEF; RE_CX; CONTINUOUS_MAP_ID; ETA_AX];
        REWRITE_TAC[GSYM IM_DEF; IM_CX; CONTINUOUS_MAP_REAL_CONST]])
    and rec_re = prove
     (`continuous_map (euclidean,euclideanreal) Re`,
      MP_TAC(ISPEC `euclidean:complex topology` CONTINUOUS_MAP_ID) THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2] THEN
      DISCH_THEN(MP_TAC o SPEC `1`) THEN
      REWRITE_TAC[ARITH; I_DEF; GSYM RE_DEF; ETA_AX]) in
    prove
     (`ring_isomorphisms (real_ring,subring_generated complex_ring {z | real z})
         (Cx,Re) /\
       homeomorphic_maps (euclideanreal,subtopology euclidean {z | real z})
         (Cx,Re)`,
      MP_TAC(REWRITE_RULE[] (SPEC `T` ad431_rr)) THEN
      STRIP_TAC THEN
      MP_TAC cxc THEN REWRITE_TAC[ETA_AX] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ring_isomorphisms; ring_homomorphism; homeomorphic_maps;
        SUBSET; FORALL_IN_IMAGE; REAL_RING_CLAUSES; IN_UNIV; IN_ELIM_THM;
        TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN;
        IN_INTER; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
          CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
        rec_re; REAL_CX; RE_CX; CX_ADD; CX_MUL; CX_NEG; RE_ADD; RE_NEG;
        GSYM REAL] THEN
      SIMP_TAC[real; complex_mul; RE; REAL_MUL_LZERO; REAL_MUL_RZERO;
               REAL_SUB_RZERO]) in
  let ad432_fac = prove
   (`!p. ?m. haar_measure
              (general_linear_group
                (subring_generated complex_ring {z | p ==> real z}))
              (general_linear_topology
                (subring_generated complex_ring {z | p ==> real z})
                (subtopology euclidean {z | p ==> real z}))
              (m:(complex^2^2)measure_space) /\
            second_countable
              (general_linear_topology
                (subring_generated complex_ring {z | p ==> real z})
                (subtopology euclidean {z | p ==> real
                  z}):(complex^2^2)topology)`,
    GEN_TAC THEN REWRITE_TAC[LEFT_EXISTS_AND_THM] THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
      SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; SECOND_COUNTABLE_EUCLIDEAN;
               ad431_rr; TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN;
               INTER_UNIV]] THEN
    BOOL_CASES_TAC `p:bool` THEN REWRITE_TAC[] THENL
     [X_CHOOSE_THEN `m:(real^2^2)measure_space` (ASSUME_TAC o CONJUNCT1)
        EXISTS_HAAR_MEASURE_GL2_REAL_RIGHT_INVARIANT THEN
      EXISTS_TAC
       `pushforward_measure (ring_matrix_map Cx:real^2^2->complex^2^2)
          (group_carrier
            (general_linear_group
              (subring_generated complex_ring {z | real z})))
          (m:(real^2^2)measure_space)` THEN
      MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
      MAP_EVERY EXISTS_TAC
       [`general_linear_group real_ring:(real^2^2)group`;
        `general_linear_topology real_ring euclideanreal:(real^2^2)topology`]
          THEN
      ASM_REWRITE_TAC[group_isomorphism; HOMEOMORPHIC_MAP_MAPS] THEN
      CONJ_TAC THEN
      EXISTS_TAC `ring_matrix_map Re:complex^2^2->real^2^2` THENL
       [MATCH_MP_TAC ad432_gliso THEN REWRITE_TAC[ad432_rx];
        MATCH_MP_TAC ad432_glhomeo THEN
        REWRITE_TAC[ad432_rx; TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES;
                    TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN; INTER_UNIV] THEN
        MP_TAC(REWRITE_RULE[] (SPEC `T` ad431_rr)) THEN SIMP_TAC[]];
      REWRITE_TAC[UNIV_GSPEC; SUBTOPOLOGY_UNIV] THEN
      SUBGOAL_THEN `subring_generated complex_ring (:complex) = complex_ring`
      SUBST1_TAC THENL
       [MESON_TAC[SUBRING_GENERATED_RING_CARRIER; COMPLEX_RING_CLAUSES];
        REWRITE_TAC[EXISTS_HAAR_MEASURE_GL2_COMPLEX]]]) in
  let ad432_atop = prove
   (`!k:A ring. topspace(infinite_adele_topology k) =
                ring_carrier(infinite_adele_ring k)`,
    GEN_TAC THEN
    REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:((A->complex)->complex)->bool) SUBSET t ==> t INTER s = s`) THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
    REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]) in
  let ad432_pf = prove
   (`!G H top top' (f:A->B) g m.
          haar_measure G top m /\ group_isomorphisms (G,H) (f,g) /\
          homeomorphic_maps (top,top') (f,g)
          ==> haar_measure H top' (pushforward_measure f (group_carrier H) m)`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[group_isomorphism; HOMEOMORPHIC_MAP_MAPS] THEN
    ASM_MESON_TAC[]) in
  let ad432_ptop = prove
   (`!(J:K->bool) (p:K->bool).
          topspace (product_topology J
                     (\g. subtopology euclidean {z | p g ==> real z})) =
          ring_carrier (product_ring J
                     (\g. subring_generated complex_ring {z | p g ==> real
                       z}))`,
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING; o_DEF; ad431_rr;
                TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN; INTER_UNIV]) in
  let fin =
    let rR = `\g:A->complex. subring_generated complex_ring
                {z | (s:(A->complex)->(A->complex)) g = g ==> real z}`
    and tP = `\g:A->complex. subtopology euclidean
                {z | (s:(A->complex)->(A->complex)) g = g ==> real z}`
    and jJ = `J:(A->complex)->bool` in
    let thgrp = ONCE_REWRITE_RULE[GROUP_ISOMORPHISMS_SYM]
      (BETA_RULE(ISPECL [jJ; rR] (INST_TYPE [`:2`,`:N`] ad431_glprod_grp)))
    and thtop = ONCE_REWRITE_RULE[HOMEOMORPHIC_MAPS_SYM]
      (REWRITE_RULE[ad431_rr; TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN;
                    INTER_UNIV]
        (BETA_RULE(ISPECL [jJ; rR; tP]
          (INST_TYPE [`:2`,`:N`] ad431_glprod_top))))
    and tsp = BETA_RULE(ISPECL [jJ; `\g:A->complex.
                (s:(A->complex)->(A->complex)) g = g`] ad432_ptop) in
    ASSUM_LIST(fun ths ->
      let get c = find (fun th -> try fst(dest_const(fst(strip_comb
                    (concl th)))) = c with Failure _ -> false) ths in
      let iso = ONCE_REWRITE_RULE[RING_ISOMORPHISMS_SYM]
                  (get "ring_isomorphisms")
      and hom = ONCE_REWRITE_RULE[HOMEOMORPHIC_MAPS_SYM]
                  (get "homeomorphic_maps")
      and hm = get "haar_measure" in
      let ga = MATCH_MP (INST_TYPE [`:2`,`:N`] ad432_gliso) iso
      and hb = MATCH_MP (INST_TYPE [`:2`,`:N`] ad432_glhomeo)
        (CONJ tsp (CONJ (ISPEC `k:A ring` ad432_atop) (CONJ iso hom))) in
      let st1 = MATCH_MP ad432_pf (CONJ hm (CONJ thgrp thtop)) in
      let st2 = MATCH_MP ad432_pf (CONJ st1 (CONJ ga hb)) in
      EXISTS_TAC (rand(concl st2)) THEN ACCEPT_TAC st2) in
  prove
 (`!k:A ring. number_field k
     ==> ?ma:(((A->complex)->complex)^2^2)measure_space.
           haar_measure (general_linear_group(infinite_adele_ring k))
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)) ma`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `s = \g:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o g)` THEN
  SUBGOAL_THEN
   `!g:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o g) = s g`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN BETA_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A->complex. g IN complex_embeddings (k:A ring)
                   ==> s g IN complex_embeddings k /\ s(s g) = g`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`] ad431_gbar) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_embeddings (k:A ring)`;
                 `s:(A->complex)->(A->complex)`] ad431_invsel) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:(A->complex)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(J:(A->complex)->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  MP_TAC(GEN `g:A->complex`
   (SPEC `(s:(A->complex)->(A->complex)) g = g` ad432_fac)) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:(A->complex)->(complex^2^2)measure_space`) THEN
  MP_TAC(ISPECL
   [`J:(A->complex)->bool`;
    `\g:A->complex. general_linear_group
      (subring_generated complex_ring
        {z | (s:(A->complex)->(A->complex)) g = g ==> real z}):
      (complex^2^2)group`;
    `\g:A->complex. general_linear_topology
      (subring_generated complex_ring
        {z | (s:(A->complex)->(A->complex)) g = g ==> real z})
      (subtopology euclidean {z | s g = g ==> real z}):
      (complex^2^2)topology`;
    `M:(A->complex)->(complex^2^2)measure_space`]
   HAAR_MEASURE_PRODUCT_GROUP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:((A->complex)->complex^2^2)measure_space`
    (ASSUME_TAC o CONJUNCT1)) THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`k:A ring`; `J:(A->complex)->bool`;
                   `s:(A->complex)->(A->complex)`] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_TAC])
   [ad431_aiso; ad431_ahom] THEN
  fin);;
