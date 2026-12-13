(* ========================================================================= *)
(* Integral bases of parabolic homs and their casts. For a subgroup G of     *)
(* finite index in SL2(Z), the parabolic homs from G to Z                    *)
(* (period_parabolic_homs of FLT/cohparabolic.ml, as a submodule of the      *)
(* product module) have a finite Z-basis b 1, ..., b n, and every such       *)
(* Z-basis casts to a basis of the parabolic homs from G to k over every     *)
(* field k of characteristic 0. The proof takes generators g 1, ..., g m of  *)
(* G, evaluates homs at them (a hom is determined by its values there, and   *)
(* the possible value vectors are the solutions of an integer linear         *)
(* system), uses that submodules of free Z-modules of finite rank are free,  *)
(* and passes to k: the k-solutions of an integer linear system are          *)
(* k-combinations of integer solutions (spanning), and integer vectors with  *)
(* only the zero integer solution have only the zero k-solution              *)
(* (independence). The form: a Z-basis exists, and every Z-basis indexed     *)
(* injectively by 1..n casts to a k-basis for every such k.                  *)
(* The file needs FLT/cohparabolic.ml (no Multivariate stack in the          *)
(* closure).                                                                 *)
(* ========================================================================= *)

needs "FLT/cohparabolic.ml";;

(* ------------------------------------------------------------------------- *)
(* Integral bases of parabolic homs and their casts to char-0 fields.        *)
(* ------------------------------------------------------------------------- *)

(* For G of finite index in SL2(Z) (finitely many left cosets), a Z-basis b  *)
(* 1, ..., b n of the parabolic homs from G to Z exists, and for every       *)
(* Z-basis b indexed injectively by 1..n and every field k of characteristic *)
(* 0 the casts RESTRICTION G (ring_of_int k o b l) are distinct and form a   *)
(* k-basis of the parabolic homs from G to k.                                *)
let PERIOD_PARABOLIC_HOMS_INT_BASIS_CAST = prove
 (`!G. G subgroup_of special_linear_group integer_ring /\
       FINITE {left_coset (special_linear_group integer_ring) x G |
               x IN group_carrier (special_linear_group integer_ring)}
       ==> (?n (b:num->int^2^2->int).
              (!i j. i IN 1..n /\ j IN 1..n /\ b i = b j ==> i = j) /\
              module_basis integer_ring ((subgroup_generated
                (FST(product_module G (\g:int^2^2. ring_module integer_ring)))
                  (period_parabolic_homs G (ring_module integer_ring))),
                    SND(product_module G (\g:int^2^2. ring_module
                      integer_ring))) (IMAGE b (1..n))) /\
           (!n (b:num->int^2^2->int) (k:R ring).
              (!i j. i IN 1..n /\ j IN 1..n /\ b i = b j ==> i = j) /\
              module_basis integer_ring ((subgroup_generated
                (FST(product_module G (\g:int^2^2. ring_module integer_ring)))
                  (period_parabolic_homs G (ring_module integer_ring))),
                    SND(product_module G (\g:int^2^2. ring_module
                      integer_ring))) (IMAGE b (1..n)) /\
              field k /\ ring_char k = 0
              ==> (!i j. i IN 1..n /\ j IN 1..n /\
                         RESTRICTION G (\x. ring_of_int k (b i x)) =
                         RESTRICTION G (\x. ring_of_int k (b j x))
                         ==> i = j) /\
                  module_basis k ((subgroup_generated (FST(product_module G
                    (\g:int^2^2. ring_module (k:R ring))))
                      (period_parabolic_homs G (ring_module k))),
                        SND(product_module G (\g:int^2^2. ring_module (k:R
                          ring))))
                   (IMAGE (\l. RESTRICTION G (\x. ring_of_int k (b l x)))
                     (1..n)))`,
  let pb_dsplit = prove
   (`!k:R ring m (s:num->int) (v:num->R).
       v (SUC m) IN ring_carrier k
       ==> ring_sum k (1..SUC m) (\i. ring_mul k (ring_of_int k (s i)) (v i)) =
           ring_add k
            (ring_sum k (1..m) (\i. ring_mul k (ring_of_int k (s i)) (v i)))
            (ring_mul k (ring_of_int k (s (SUC m))) (v (SUC m)))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; RING_MUL; RING_OF_INT;
                 ARITH_RULE `1 <= SUC m`]) in
  let pb_liftz = prove
   (`!m (S:(num->int)->bool) (s0:num->int) (u:num->int) (w:num->int).
       (!s. s IN S ==>
            isum (1..m) (\i. (s0 (SUC m) * s i - s (SUC m) * s0 i) * u i) = &0)
              /\
       (!i. i IN 1..m ==> w i = s0 (SUC m) * u i) /\
       w (SUC m) = --(isum (1..m) (\i. s0 i * u i))
       ==> !s. s IN S ==> isum (1..SUC m) (\i. s i * w i) = &0`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:num->int`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_SUB_RDISTRIB; GSYM INT_MUL_ASSOC] THEN
    SIMP_TAC[ISUM_SUB; ISUM_LMUL; FINITE_NUMSEG] THEN
    SIMP_TAC[ISUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`] THEN
    SUBGOAL_THEN
     `isum (1..m) (\i. (s:num->int) i * w i) =
      s0 (SUC m) * isum (1..m) (\i. s i * u i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC) in
  let pb_dlin = prove
   (`!k:R ring a b (s:num->int) (t:num->int) (v:num->R) m.
       (!i. i IN 1..m ==> v i IN ring_carrier k)
       ==> ring_sum k (1..m)
             (\i. ring_mul k (ring_of_int k (a * s i - b * t i)) (v i)) =
           ring_sub k
            (ring_mul k (ring_of_int k a)
              (ring_sum k (1..m) (\i. ring_mul k (ring_of_int k (s i)) (v i))))
            (ring_mul k (ring_of_int k b)
              (ring_sum k (1..m) (\i. ring_mul k (ring_of_int k (t i)) (v
                i))))`,
    REPLICATE_TAC 6 GEN_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; ARITH_EQ] THEN DISCH_TAC THEN
      RING_TAC THEN
      SIMP_TAC[RING_OF_INT; RING_0];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
       [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
        ASM_ARITH_TAC;
        DISCH_TAC] THEN
      SUBGOAL_THEN `(v:num->R) (SUC m) IN ring_carrier k` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; RING_MUL; RING_OF_INT;
                   ARITH_RULE `1 <= SUC m`] THEN
      REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL] THEN
      RING_TAC THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_SUM]]) in
  let pb_sta = prove
   (`!k:R ring m (S:(num->int)->bool) (v:num->R) N (c:num->R) (w:num->num->int).
       (!i. i IN 1..SUC m ==> v i IN ring_carrier k) /\
       (!s. s IN S ==> s (SUC m) = &0) /\
       (!j. j IN 1..N ==> c j IN ring_carrier k) /\
       (!j s. j IN 1..N /\ s IN S ==> isum (1..m) (\i. s i * w j i) = &0) /\
       (!i. i IN 1..m ==>
            v i = ring_sum k (1..N) (\j. ring_mul k (c j) (ring_of_int k (w j
              i))))
       ==> ?N (c:num->R) (w:num->num->int).
            (!j. j IN 1..N ==> c j IN ring_carrier k) /\
            (!j s. j IN 1..N /\ s IN S ==> isum (1..SUC m) (\i. s i * w j i) =
              &0) /\
            (!i. i IN 1..SUC m ==>
                 v i = ring_sum k (1..N)
                        (\j. ring_mul k (c j) (ring_of_int k (w j i))))`,
    REPEAT GEN_TAC THEN INTRO_TAC "hv hs hc hw hr" THEN
    SUBGOAL_THEN `(v:num->R) (SUC m) IN ring_carrier k` ASSUME_TAC THENL
     [USE_THEN "hv" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `SUC N` THEN
    EXISTS_TAC `\j:num. if j = SUC N then (v:num->R) (SUC m) else c j` THEN
    EXISTS_TAC `\j:num i:num. if j = SUC N then (if i = SUC m then &1:int else
      &0)
                              else if i = SUC m then &0 else (w:num->num->int)
                                j i` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "hc" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`j:num`; `s:num->int`] THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      SIMP_TAC[ISUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`] THEN
      REMOVE_THEN "hs" (fun th -> ASM_SIMP_TAC[th] THEN LABEL_TAC "hs" th) THEN
      REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID] THEN
      ASM_CASES_TAC `j = SUC N` THEN ASM_REWRITE_TAC[] THENL
       [MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
        REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[INT_MUL_RZERO] THEN ASM_ARITH_TAC;
        USE_THEN "hw" (MP_TAC o SPECL [`j:num`; `s:num->int`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC; ALL_TAC]
          THEN
        DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        MATCH_MP_TAC ISUM_EQ THEN
        REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC];
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; RING_MUL; RING_OF_INT;
                   ARITH_RULE `1 <= SUC N`] THEN
      SUBGOAL_THEN
       `ring_sum k (1..N)
         (\j. ring_mul k (if j = SUC N then (v:num->R) (SUC m) else c j)
               (ring_of_int k
                 (if j = SUC N then if i = SUC m then &1 else &0
                  else if i = SUC m then &0 else (w:num->num->int) j i))) =
        ring_sum k (1..N)
         (\j. ring_mul k (c j)
               (ring_of_int k (if i = SUC m then &0 else w j i)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[ARITH_RULE `a <= N ==> ~(a = SUC N)`];
        ALL_TAC] THEN
      ASM_CASES_TAC `i = SUC m` THEN ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN
         `ring_sum k (1..N) (\j. ring_mul k ((c:num->R) j) (ring_of_int k
           (&0))) =
          ring_0 k`
        SUBST1_TAC THENL
         [REWRITE_TAC[RING_OF_INT_0] THEN
          TRANS_TAC EQ_TRANS `ring_sum (k:R ring) (1..N) (\j:num. ring_0 k)`
            THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RING_SUM_EQ THEN USE_THEN "hc" MP_TAC THEN
            SIMP_TAC[RING_MUL_RZERO];
            REWRITE_TAC[RING_SUM_0]];
          ALL_TAC] THEN
        REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
        ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL_RID; RING_MUL];
        SUBGOAL_THEN
         `ring_sum k (1..N)
           (\j. ring_mul k ((c:num->R) j) (ring_of_int k ((w:num->num->int) j
             i))) =
          v i`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN USE_THEN "hr" MATCH_MP_TAC THEN
          REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        REWRITE_TAC[RING_OF_INT_0] THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; IN_NUMSEG]]]) in
  let pb_swap = prove
   (`!k:R ring m N (s0:num->int) (c:num->R) (u:num->num->int) (v:num->R).
       (!j. j IN 1..N ==> c j IN ring_carrier k) /\
       (!i. i IN 1..m ==>
            v i = ring_sum k (1..N) (\j. ring_mul k (c j) (ring_of_int k (u j
              i))))
       ==> ring_sum k (1..m) (\i. ring_mul k (ring_of_int k (s0 i)) (v i)) =
           ring_sum k (1..N)
            (\j. ring_mul k (c j)
                  (ring_of_int k (isum (1..m) (\i. s0 i * u j i))))`,
    REPEAT GEN_TAC THEN INTRO_TAC "hc hr" THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (1..m)
        (\i. ring_sum k (1..N)
               (\j. ring_mul k (ring_of_int k ((s0:num->int) i))
                     (ring_mul k ((c:num->R) j)
                       (ring_of_int k ((u:num->num->int) j i)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "hr" (fun th -> ASM_SIMP_TAC[th]) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      USE_THEN "hc" MP_TAC THEN SIMP_TAC[RING_OF_INT; RING_MUL; FINITE_NUMSEG];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (1..N)
        (\j. ring_sum k (1..m)
               (\i. ring_mul k (ring_of_int k ((s0:num->int) i))
                     (ring_mul k ((c:num->R) j)
                       (ring_of_int k ((u:num->num->int) j i)))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:R ring`;
       `\i j. ring_mul k (ring_of_int k ((s0:num->int) i))
               (ring_mul k ((c:num->R) j) (ring_of_int k ((u:num->num->int) j
                 i)))`;
       `1..m`; `1..N`] RING_SUM_SWAP) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "hc" MP_TAC THEN SIMP_TAC[RING_OF_INT; RING_MUL; FINITE_NUMSEG];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SIMP_TAC[RING_OF_INT_ISUM; FINITE_NUMSEG; RING_OF_INT_MUL] THEN
    SUBGOAL_THEN `(c:num->R) j IN ring_carrier k` ASSUME_TAC THENL
     [USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG; RING_OF_INT; RING_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN RING_TAC THEN ASM_SIMP_TAC[RING_OF_INT]) in
  let pb_addneg = prove
   (`!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r /\
               ring_add r x y = ring_0 r ==> x = ring_neg r y`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `ring_sub r (ring_add r x y) (y:A)` THEN
    CONJ_TAC THENL
     [RING_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN RING_TAC THEN ASM_REWRITE_TAC[]]) in
  let pb_s0eq = prove
   (`!k:R ring m N (s0:num->int) (c:num->R) (u:num->num->int) (v:num->R).
       v (SUC m) IN ring_carrier k /\
       (!j. j IN 1..N ==> c j IN ring_carrier k) /\
       (!i. i IN 1..m ==>
            v i = ring_sum k (1..N) (\j. ring_mul k (c j) (ring_of_int k (u j
              i)))) /\
       ring_sum k (1..SUC m) (\i. ring_mul k (ring_of_int k (s0 i)) (v i)) =
       ring_0 k
       ==> ring_sum k (1..N)
            (\j. ring_mul k (c j)
                  (ring_of_int k (isum (1..m) (\i. s0 i * u j i)))) =
           ring_neg k (ring_mul k (ring_of_int k (s0 (SUC m))) (v (SUC m)))`,
    REPEAT GEN_TAC THEN INTRO_TAC "hv hc hr h0" THEN
    MP_TAC(ISPECL [`k:R ring`; `m:num`; `N:num`; `s0:num->int`;
                   `c:num->R`; `u:num->num->int`; `v:num->R`] pb_swap) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REMOVE_THEN "hr" (K ALL_TAC) THEN
    MATCH_MP_TAC pb_addneg THEN
    ASM_SIMP_TAC[RING_SUM; RING_MUL; RING_OF_INT] THEN
    REMOVE_THEN "h0" MP_TAC THEN ASM_SIMP_TAC[pb_dsplit]) in
  let pb_fin = prove
   (`!k:R ring A (a:R) (X:num->R) (c:num->R) N.
       A IN ring_carrier k /\ ring_unit k A /\ a IN ring_carrier k /\
       (!j. j IN 1..N ==> c j IN ring_carrier k) /\
       (!j. j IN 1..N ==> X j IN ring_carrier k) /\
       ring_sum k (1..N) (\j. ring_mul k (c j) (X j)) =
       ring_neg k (ring_mul k A a)
       ==> a = ring_sum k (1..N)
                (\j. ring_mul k (ring_mul k (ring_inv k A) (c j))
                      (ring_neg k (X j)))`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (1..N)
       (\j. ring_mul k (ring_neg k (ring_inv k A))
             (ring_mul k ((c:num->R) j) ((X:num->R) j)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_LMUL; FINITE_NUMSEG; RING_MUL; RING_NEG; RING_INV]
       THEN
      TRANS_TAC EQ_TRANS `ring_mul k (ring_mul k (ring_inv k A) A) (a:R)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_LINV; RING_MUL_LID];
        RING_TAC THEN ASM_SIMP_TAC[RING_INV; RING_SUM]];
      MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      RING_TAC THEN ASM_SIMP_TAC[RING_INV; RING_SUM]]) in
  let pb_stb = prove
   (`!k:R ring m (S:(num->int)->bool) (v:num->R) (s0:num->int) N
      (c:num->R) (u:num->num->int).
       field k /\ ring_char k = 0 /\
       (!i. i IN 1..SUC m ==> v i IN ring_carrier k) /\
       (!s. s IN S
            ==> ring_sum k (1..SUC m)
                  (\i. ring_mul k (ring_of_int k (s i)) (v i)) = ring_0 k) /\
       s0 IN S /\ ~(s0 (SUC m) = &0) /\
       (!j. j IN 1..N ==> c j IN ring_carrier k) /\
       (!j s. j IN 1..N /\ s IN S
              ==> isum (1..m)
                   (\i. (s0 (SUC m) * s i - s (SUC m) * s0 i) * u j i) = &0) /\
       (!i. i IN 1..m ==>
            v i = ring_sum k (1..N) (\j. ring_mul k (c j) (ring_of_int k (u j
              i))))
       ==> ?N (c:num->R) (w:num->num->int).
            (!j. j IN 1..N ==> c j IN ring_carrier k) /\
            (!j s. j IN 1..N /\ s IN S
                   ==> isum (1..SUC m) (\i. s i * w j i) = &0) /\
            (!i. i IN 1..SUC m ==>
                 v i = ring_sum k (1..N)
                        (\j. ring_mul k (c j) (ring_of_int k (w j i))))`,
    REPEAT GEN_TAC THEN INTRO_TAC "fk ch hv hs hs0 ha hc hw hr" THEN
    ABBREV_TAC `A = ring_of_int k ((s0:num->int) (SUC m)):R` THEN
    SUBGOAL_THEN `(A:R) IN ring_carrier k /\ ring_unit k A` STRIP_ASSUME_TAC
      THENL
     [EXPAND_TAC "A" THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_OF_INT; RING_OF_INT_EQ_0_CHAR_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(v:num->R) (SUC m) IN ring_carrier k` ASSUME_TAC THENL
     [USE_THEN "hv" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `N:num` THEN
    EXISTS_TAC `\j. ring_mul k (ring_inv k A) ((c:num->R) j)` THEN
    EXISTS_TAC
     `\j i. if i = SUC m
            then --(isum (1..m) (\i. (s0:num->int) i * (u:num->num->int) j i))
            else s0 (SUC m) * u j i` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "hc" MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_INV];
      MAP_EVERY X_GEN_TAC [`j:num`; `s:num->int`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`m:num`; `S:(num->int)->bool`; `s0:num->int`; `(u:num->num->int) j`;
        `\i. if i = SUC m
             then --(isum (1..m) (\i. (s0:num->int) i * (u:num->num->int) j i))
             else s0 (SUC m) * u j i`] pb_liftz) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `t:num->int` THEN DISCH_TAC THEN
          USE_THEN "hw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
          COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_CASES_TAC `i = SUC m` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `ring_sum k (1..N)
         (\j. ring_mul k (c j)
               (ring_of_int k (isum (1..m) (\i. (s0:num->int) i *
                                                  (u:num->num->int) j i)))) =
        ring_neg k (ring_mul k A ((v:num->R) (SUC m)))`
      ASSUME_TAC THENL
       [EXPAND_TAC "A" THEN MATCH_MP_TAC pb_s0eq THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "hs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[RING_OF_INT_NEG] THEN MATCH_MP_TAC pb_fin THEN
      ASM_SIMP_TAC[RING_OF_INT];
      TRANS_TAC EQ_TRANS
       `ring_sum k (1..N)
         (\j. ring_mul k ((c:num->R) j)
               (ring_of_int k ((u:num->num->int) j i)))` THEN
      CONJ_TAC THENL
       [USE_THEN "hr" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
         ASM_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[RING_OF_INT_MUL] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(c:num->R) j IN ring_carrier k` ASSUME_TAC THENL
       [USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul k (ring_mul k (ring_inv k A) A)
          (ring_mul k ((c:num->R) j) (ring_of_int k ((u:num->num->int) j i)))`
            THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_LINV; RING_MUL_LID; RING_MUL; RING_OF_INT];
        RING_TAC THEN ASM_SIMP_TAC[RING_INV; RING_OF_INT]]]) in
  let pb_key = prove
   (`!k:R ring.
       field k /\ ring_char k = 0
       ==> !m (S:(num->int)->bool) (v:num->R).
            (!i. i IN 1..m ==> v i IN ring_carrier k) /\
            (!s. s IN S
                 ==> ring_sum k (1..m)
                      (\i. ring_mul k (ring_of_int k (s i)) (v i)) = ring_0 k)
            ==> ?N (c:num->R) (w:num->num->int).
                  (!j. j IN 1..N ==> c j IN ring_carrier k) /\
                  (!j s. j IN 1..N /\ s IN S
                         ==> isum (1..m) (\i. s i * w j i) = &0) /\
                  (!i. i IN 1..m
                       ==> v i = ring_sum k (1..N)
                                  (\j. ring_mul k (c j) (ring_of_int k (w j
                                    i))))`,
    GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`0`; `\j:num. ring_0 (k:R ring)`; `\j:num i:num. &0:int`] THEN
      REWRITE_TAC[IN_NUMSEG; ARITH_RULE `~(1 <= j /\ j <= 0)`];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`S:(num->int)->bool`; `v:num->R`] THEN
    INTRO_TAC "hv hs" THEN
    SUBGOAL_THEN `!i. i IN 1..m ==> (v:num->R) i IN ring_carrier k`
    ASSUME_TAC THENL
     [USE_THEN "hv" MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
      MESON_TAC[ARITH_RULE `i <= m ==> i <= SUC m`];
      ALL_TAC] THEN
    SUBGOAL_THEN `(v:num->R) (SUC m) IN ring_carrier k` ASSUME_TAC THENL
     [USE_THEN "hv" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s:num->int. s IN S
          ==> ring_sum k (1..m)
               (\i. ring_mul k (ring_of_int k (s i)) ((v:num->R) i)) =
              ring_neg k (ring_mul k (ring_of_int k (s (SUC m))) (v (SUC m)))`
    (LABEL_TAC "hP") THENL
     [X_GEN_TAC `s:num->int` THEN DISCH_TAC THEN
      MATCH_MP_TAC pb_addneg THEN REWRITE_TAC[RING_SUM] THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_INT; GSYM pb_dsplit] THEN
      USE_THEN "hs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `?s0:num->int. s0 IN S /\ ~(s0 (SUC m) = &0)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `s0:num->int` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`IMAGE (\s:num->int. \i. s0 (SUC m) * s i - s (SUC m) * s0 i) S`;
        `v:num->R`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
        X_GEN_TAC `t:num->int` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[pb_dlin] THEN
        USE_THEN "hP" (fun th -> ASM_SIMP_TAC[th]) THEN
        RING_TAC THEN ASM_SIMP_TAC[RING_OF_INT];
        ALL_TAC] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`N:num`; `c:num->R`; `u:num->num->int`] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:R ring`; `m:num`; `S:(num->int)->bool`;
        `v:num->R`; `s0:num->int`; `N:num`; `c:num->R`; `u:num->num->int`]
        pb_stb) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`j:num`; `t:num->int`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`j:num`; `(\i. s0 (SUC m) * t i - t (SUC m) * s0 i):num->int`]) THEN
      REWRITE_TAC[IN_IMAGE] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXISTS_TAC `t:num->int` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[]];
      FIRST_X_ASSUM(MP_TAC o SPECL [`S:(num->int)->bool`; `v:num->R`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num->int` THEN DISCH_TAC THEN
        USE_THEN "hP" (fun th -> ASM_SIMP_TAC[th]) THEN
        SUBGOAL_THEN `(t:num->int) (SUC m) = &0` SUBST1_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO; RING_NEG_0];
        ALL_TAC] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`N:num`; `c:num->R`; `w:num->num->int`] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:R ring`; `m:num`; `S:(num->int)->bool`;
        `v:num->R`; `N:num`; `c:num->R`; `w:num->num->int`] pb_sta) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]) in
  let pb_indep = prove
   (`!k:R ring.
       field k /\ ring_char k = 0
       ==> !m n (B:num->num->int) (c:num->R).
            (!z:num->int.
                (!i. i IN 1..m ==> isum (1..n) (\j. B i j * z j) = &0)
                ==> !j. j IN 1..n ==> z j = &0) /\
            (!j. j IN 1..n ==> c j IN ring_carrier k) /\
            (!i. i IN 1..m
                 ==> ring_sum k (1..n)
                      (\j. ring_mul k (ring_of_int k (B i j)) (c j)) = ring_0 k)
            ==> !j. j IN 1..n ==> c j = ring_0 k`,
    GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN INTRO_TAC "hz hc h0" THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`n:num`; `IMAGE (\i:num. \j:num. (B:num->num->int) i j) (1..m)`;
      `c:num->R`] o MATCH_MP pb_key) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`N:num`; `d:num->R`; `w:num->num->int`] THEN
    INTRO_TAC "hd hw hr" THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "hz" (fun hz ->
      USE_THEN "hr" (fun th -> ASM_SIMP_TAC[th]) THEN LABEL_TAC "hz" hz) THEN
    TRANS_TAC EQ_TRANS `ring_sum k (1..N) (\l:num. ring_0 (k:R ring))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `(w:num->num->int) l j = &0` SUBST1_TAC THENL
       [USE_THEN "hz" (MP_TAC o SPEC `(w:num->num->int) l`) THEN
        ANTS_TAC THENL
         [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          USE_THEN "hw" (MP_TAC o SPECL
           [`l:num`; `\j:num. (B:num->num->int) i j`]) THEN
          REWRITE_TAC[IN_IMAGE] THEN ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[]];
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        SUBGOAL_THEN `(d:num->R) l IN ring_carrier k` ASSUME_TAC THENL
         [USE_THEN "hd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_RZERO]]];
      REWRITE_TAC[RING_SUM_0]]) in
  let pb_fg = prove
   (`!G. G subgroup_of special_linear_group integer_ring /\
         FINITE {left_coset (special_linear_group integer_ring) x G |
                 x IN group_carrier (special_linear_group integer_ring)}
         ==> ?m (g:num->int^2^2).
               (!i. i IN 1..m ==> g i IN G) /\
               group_carrier
                (subgroup_generated
                  (subgroup_generated (special_linear_group integer_ring) G)
                  (IMAGE g (1..m))) = G`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `finitely_generated_group
       (subgroup_generated (special_linear_group integer_ring)
         (G:int^2^2->bool))`
    MP_TAC THENL
     [MATCH_MP_TAC FINITELY_GENERATED_GROUP_FINITE_INDEX THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[finitely_generated_group] THEN
        EXISTS_TAC `{sl2_s,sl2_t}` THEN
        REWRITE_TAC[SUBGROUP_GENERATED_SL2_S_T; FINITE_INSERT; FINITE_EMPTY];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                     `G:int^2^2->bool`] CARD_EQ_LEFT_RIGHT_COSETS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP CARD_FINITE_CONG) THEN
      REWRITE_TAC[group_cosets] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[finitely_generated_group] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int^2^2->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `G INTER (s:int^2^2->bool)` FINITE_INDEX_NUMSEG) THEN
    ASM_SIMP_TAC[FINITE_INTER] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:num->int^2^2` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`CARD(G INTER (s:int^2^2->bool))`; `g:num->int^2^2`] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_THEN
     `G INTER s = IMAGE (g:num->int^2^2) (1..CARD(G INTER s))`
     (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `G INTER s =
      group_carrier(subgroup_generated (special_linear_group integer_ring)
                     (G:int^2^2->bool)) INTER s`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
    REWRITE_TAC[GSYM SUBGROUP_GENERATED_RESTRICT] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]) in
  let pb_eqgen = prove
   (`!G (V:B group) (e:R->B->B) m (g:num->int^2^2) f f'.
       G subgroup_of special_linear_group integer_ring /\
       group_carrier
        (subgroup_generated
          (subgroup_generated (special_linear_group integer_ring) G)
          (IMAGE g (1..m))) = G /\
       f IN period_parabolic_homs G (V,e) /\
       f' IN period_parabolic_homs G (V,e) /\
       (!i. i IN 1..m ==> f (g i) = f' (g i))
       ==> f = f'`,
    REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; FST] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
        (G:int^2^2->bool)`;
      `V:B group`; `IMAGE (g:num->int^2^2) (1..m)`;
      `f:int^2^2->B`; `f':int^2^2->B`] GROUP_HOMOMORPHISMS_EQ_ON_GENERATORS)
        THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]; MESON_TAC[]]) in
  let pb_ph =
    let phm = prove
     (`!(H:A group) (K:R ring) (P:A->bool).
         submodule K (product_module (group_carrier H) (\g:A. ring_module K))
          {f | f IN EXTENSIONAL (group_carrier H) /\
               group_homomorphism (H,FST(ring_module K)) f /\
               !g. g IN group_carrier H /\ P g
                   ==> f g = group_id(FST(ring_module K))}`,
      REPEAT GEN_TAC THEN REWRITE_TAC[product_module; ring_module] THEN
      SIMP_TAC[submodule; subgroup_of; PRODUCT_GROUP; FST; SND;
               RING_ADDITIVE_GROUP; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
               IN_ELIM_THM; IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
               RESTRICTION; GROUP_MUL] THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
      FIRST [W(fun (_,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_SIMP_TAC[];
             FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[IN]);
             SIMP_TAC[RING_ADD_LZERO; RING_0; RING_NEG_0; RING_MUL_RZERO]]) in
    prove
     (`!G (K:R ring).
            G subgroup_of special_linear_group integer_ring
            ==> submodule K (product_module G (\g:int^2^2. ring_module K))
                 (period_parabolic_homs G (ring_module K))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`subgroup_generated (special_linear_group integer_ring)
                       (G:int^2^2->bool)`; `K:R ring`;
                     `\g:int^2^2. ring_matrix_trace integer_ring g pow 2 = &4`]
        phm) THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; EXTENSION;
                  IN_ELIM_THM]) in
  let pb_pmod = prove
   (`!G (A:R ring).
       G subgroup_of special_linear_group integer_ring
       ==> module A
            (subgroup_generated
              (FST(product_module G (\g:int^2^2. ring_module A)))
              (period_parabolic_homs G (ring_module A)),
             SND(product_module G (\g:int^2^2. ring_module A)))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE THEN
    REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[pb_ph; MODULE_PRODUCT_MODULE; MODULE_RING_MODULE]) in
  let pb_pops = prove
   (`!G (A:R ring).
       G subgroup_of special_linear_group integer_ring
       ==> group_carrier
            (subgroup_generated
              (FST(product_module G (\g:int^2^2. ring_module A)))
              (period_parabolic_homs G (ring_module A))) =
           period_parabolic_homs G (ring_module A) /\
           (!f f'. group_mul
                    (subgroup_generated
                      (FST(product_module G (\g:int^2^2. ring_module A)))
                      (period_parabolic_homs G (ring_module A))) f f' =
                   RESTRICTION G (\x. ring_add A (f x) (f' x))) /\
           group_id
            (subgroup_generated
              (FST(product_module G (\g:int^2^2. ring_module A)))
              (period_parabolic_homs G (ring_module A))) =
           RESTRICTION G (\x. ring_0 A) /\
           (!c f. SND(product_module G (\g:int^2^2. ring_module A)) c f =
                  RESTRICTION G (\x. ring_mul A c (f x)))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `A:R ring` o MATCH_MP pb_ph) THEN
      REWRITE_TAC[product_module] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
      SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      REWRITE_TAC[SUBGROUP_GENERATED; product_module; PRODUCT_GROUP;
                  ring_module; RING_ADDITIVE_GROUP; FST; SND]]) in
  let pb_evhom = prove
   (`!G (A:R ring) m (g:num->int^2^2).
       G subgroup_of special_linear_group integer_ring /\
       (!i. i IN 1..m ==> g i IN G)
       ==> module_homomorphism A
            ((subgroup_generated
               (FST(product_module G (\g:int^2^2. ring_module A)))
               (period_parabolic_homs G (ring_module A)),
              SND(product_module G (\g:int^2^2. ring_module A))),
             free_module A (1..m))
            (\f. RESTRICTION (1..m) (\i. f (g i)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FREE_MODULE; module_homomorphism] THEN
    ASM_SIMP_TAC[pb_pops; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                 SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[period_parabolic_homs; IN_ELIM_THM;
          GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; ring_module;
          RING_ADDITIVE_GROUP]) THEN
        ASM_MESON_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `1..m` THEN
        REWRITE_TAC[FINITE_NUMSEG] THEN SET_TAC[]];
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `i IN 1..m` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `i IN 1..m` THEN ASM_SIMP_TAC[]]) in
  let pb_zbasis = prove
   (`!G m (g:num->int^2^2).
       G subgroup_of special_linear_group integer_ring /\
       (!i. i IN 1..m ==> g i IN G) /\
       group_carrier
        (subgroup_generated
          (subgroup_generated (special_linear_group integer_ring) G)
          (IMAGE g (1..m))) = G
       ==> ?n (b:num->int^2^2->int).
             (!i j. i IN 1..n /\ j IN 1..n /\ b i = b j ==> i = j) /\
             module_basis integer_ring
              (subgroup_generated
                (FST(product_module G (\g:int^2^2. ring_module integer_ring)))
                (period_parabolic_homs G (ring_module integer_ring)),
               SND(product_module G (\g:int^2^2. ring_module integer_ring)))
              (IMAGE b (1..n))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `integer_ring`; `m:num`;
                   `g:num->int^2^2`] pb_evhom) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `integer_ring`] pb_pmod) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `integer_ring`] pb_pops) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!f f'. f IN period_parabolic_homs G (ring_module
      integer_ring) /\ f' IN period_parabolic_homs G (ring_module integer_ring)
        /\
        (\f:int^2^2->int. RESTRICTION (1..m) (\i. f ((g:num->int^2^2) i))) f =
          (\f:int^2^2->int. RESTRICTION (1..m) (\i. f ((g:num->int^2^2) i))) f'
            ==> f = f'` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[ring_module] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`G:int^2^2->bool`; `ring_additive_group integer_ring`;
        `ring_mul integer_ring`; `m:num`; `g:num->int^2^2`;
        `f:int^2^2->int`; `f':int^2^2->int`] pb_eqgen) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num`
        THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `i:num`) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN `submodule integer_ring (free_module integer_ring (1..m))
      (group_image (subgroup_generated (FST(product_module G (\g:int^2^2.
        ring_module integer_ring))) (period_parabolic_homs G (ring_module
          integer_ring)),FST(free_module integer_ring (1..m)))
            (\f:int^2^2->int. RESTRICTION (1..m) (\i. f ((g:num->int^2^2)
              i))))` ASSUME_TAC THENL
     [REWRITE_TAC[group_image] THEN MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE
       THEN
      EXISTS_TAC `(subgroup_generated (FST(product_module G (\g:int^2^2.
        ring_module integer_ring))) (period_parabolic_homs G (ring_module
          integer_ring)), SND(product_module G (\g:int^2^2. ring_module
            integer_ring)))` THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBMODULE_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `module_isomorphism integer_ring ((subgroup_generated
      (FST(product_module G (\g:int^2^2. ring_module integer_ring)))
        (period_parabolic_homs G (ring_module integer_ring)),
          SND(product_module G (\g:int^2^2. ring_module
            integer_ring))),(subgroup_generated (FST(free_module integer_ring
              (1..m))) (group_image (subgroup_generated (FST(product_module G
                (\g:int^2^2. ring_module integer_ring))) (period_parabolic_homs
                  G (ring_module integer_ring)),FST(free_module integer_ring
                    (1..m))) (\f:int^2^2->int. RESTRICTION (1..m) (\i. f
                      ((g:num->int^2^2) i)))), SND(free_module integer_ring
                        (1..m)))) (\f:int^2^2->int. RESTRICTION (1..m) (\i. f
                          ((g:num->int^2^2) i)))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `(subgroup_generated (FST(product_module G
       (\g:int^2^2. ring_module integer_ring))) (period_parabolic_homs G
         (ring_module integer_ring)), SND(product_module G (\g:int^2^2.
           ring_module integer_ring)))`; `free_module integer_ring (1..m)`;
             `(\f:int^2^2->int. RESTRICTION (1..m) (\i. f ((g:num->int^2^2)
               i)))`]
        MODULE_ISOMORPHISM_ONTO_IMAGE) THEN
      REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `FST(free_module integer_ring (1..m))`;
      `SND(free_module integer_ring (1..m))`;
       `IMAGE (free_module_basis integer_ring (1..m)) (1..m)`;
       `group_image (subgroup_generated (FST(product_module G (\g:int^2^2.
         ring_module integer_ring))) (period_parabolic_homs G (ring_module
           integer_ring)),FST(free_module integer_ring (1..m)))
             (\f:int^2^2->int. RESTRICTION (1..m) (\i. f ((g:num->int^2^2)
               i)))`] PID_SUBMODULE_FINITE_BASIS) THEN
    ASM_SIMP_TAC[PAIR; PID_INTEGER_RING; MODULE_FREE_MODULE;
      MODULE_BASIS_FREE_MODULE; FINITE_IMAGE; FINITE_NUMSEG] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:(num->int)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`integer_ring`; `(subgroup_generated (FST(product_module G
      (\g:int^2^2. ring_module integer_ring))) (period_parabolic_homs G
        (ring_module integer_ring)), SND(product_module G (\g:int^2^2.
          ring_module integer_ring)))`; `(subgroup_generated (FST(free_module
            integer_ring (1..m))) (group_image (subgroup_generated
              (FST(product_module G (\g:int^2^2. ring_module integer_ring)))
                (period_parabolic_homs G (ring_module
                  integer_ring)),FST(free_module integer_ring (1..m)))
                    (\f:int^2^2->int. RESTRICTION (1..m) (\i. f
                      ((g:num->int^2^2) i)))), SND(free_module integer_ring
                        (1..m)))`; `(\f:int^2^2->int. RESTRICTION (1..m) (\i. f
                          ((g:num->int^2^2) i)))`]
      MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_SUBMODULE THEN
      ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
      DISCH_THEN(X_CHOOSE_THEN `h:(num->int)->int^2^2->int`
        STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `FINITE (IMAGE (h:(num->int)->int^2^2->int) b1) /\
                  module_basis integer_ring ((subgroup_generated
                    (FST(product_module G (\g:int^2^2. ring_module
                      integer_ring))) (period_parabolic_homs G (ring_module
                        integer_ring)), SND(product_module G (\g:int^2^2.
                          ring_module integer_ring)))) (IMAGE h b1)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE] THEN
      MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE_GEN THEN
      EXISTS_TAC `(subgroup_generated (FST(free_module integer_ring (1..m)))
        (group_image (subgroup_generated (FST(product_module G (\g:int^2^2.
          ring_module integer_ring))) (period_parabolic_homs G (ring_module
            integer_ring)),FST(free_module integer_ring (1..m)))
              (\f:int^2^2->int. RESTRICTION (1..m) (\i. f ((g:num->int^2^2)
                i)))), SND(free_module integer_ring (1..m)))` THEN
                  ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_SUBMODULE THEN
      ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
      ALL_TAC] THEN
    MP_TAC(ISPEC `IMAGE (h:(num->int)->int^2^2->int) b1` FINITE_INDEX_NUMSEG)
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num->int^2^2->int` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`CARD(IMAGE (h:(num->int)->int^2^2->int) b1)`; `b:num->int^2^2->int`] THEN
    ASM_MESON_TAC[]) in
  let pb_hgen = prove
   (`!G m (g:num->int^2^2).
       G subgroup_of special_linear_group integer_ring /\
       (!i. i IN 1..m ==> g i IN G) /\
       group_carrier
        (subgroup_generated
          (subgroup_generated (special_linear_group integer_ring) G)
          (IMAGE g (1..m))) = G
       ==> (!x e. (x,e) IN group_carrier(subgroup_generated (prod_group
         (subgroup_generated (special_linear_group integer_ring)
           (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
             (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
               (1..m))) ==> x IN G /\ e IN group_carrier(FST(free_module
                 integer_ring (1..m)))) /\
           (!i. i IN 1..m
                ==> (g i,free_module_basis integer_ring (1..m) i) IN
                  group_carrier(subgroup_generated (prod_group
                    (subgroup_generated (special_linear_group integer_ring)
                      (G:int^2^2->bool)) (FST(free_module integer_ring
                        (1..m)))) (IMAGE (\i. (g:num->int^2^2)
                          i,free_module_basis integer_ring (1..m) i) (1..m))))
                            /\
           (!x e y e'. (x,e) IN group_carrier(subgroup_generated (prod_group
             (subgroup_generated (special_linear_group integer_ring)
               (G:int^2^2->bool)) (FST(free_module integer_ring (1..m))))
                 (IMAGE (\i. (g:num->int^2^2) i,free_module_basis integer_ring
                   (1..m) i) (1..m))) /\ (y,e') IN
                     group_carrier(subgroup_generated (prod_group
                       (subgroup_generated (special_linear_group integer_ring)
                         (G:int^2^2->bool)) (FST(free_module integer_ring
                           (1..m)))) (IMAGE (\i. (g:num->int^2^2)
                             i,free_module_basis integer_ring (1..m) i) (1..m)))
               ==> (group_mul (special_linear_group integer_ring) x
                 y,RESTRICTION (1..m) (\i. e i + e' i)) IN
                   group_carrier(subgroup_generated (prod_group
                     (subgroup_generated (special_linear_group integer_ring)
                       (G:int^2^2->bool)) (FST(free_module integer_ring
                         (1..m)))) (IMAGE (\i. (g:num->int^2^2)
                           i,free_module_basis integer_ring (1..m) i) (1..m))))
                             /\
           (!x. x IN G ==> ?e. (x,e) IN group_carrier(subgroup_generated
             (prod_group (subgroup_generated (special_linear_group
               integer_ring) (G:int^2^2->bool)) (FST(free_module integer_ring
                 (1..m)))) (IMAGE (\i. (g:num->int^2^2) i,free_module_basis
                   integer_ring (1..m) i) (1..m))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (\i. (g:num->int^2^2) i,free_module_basis integer_ring
      (1..m) i) (1..m) SUBSET group_carrier(prod_group (subgroup_generated
        (special_linear_group integer_ring) (G:int^2^2->bool)) (FST(free_module
          integer_ring (1..m))))` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PROD_GROUP; IN_CROSS] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   FREE_MODULE_BASIS_IN_FREE_MODULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN 1..m
        ==> ((g:num->int^2^2) i,free_module_basis integer_ring (1..m) i) IN
          group_carrier(subgroup_generated (prod_group (subgroup_generated
            (special_linear_group integer_ring) (G:int^2^2->bool))
              (FST(free_module integer_ring (1..m)))) (IMAGE (\i.
                (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
                  (1..m)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x e y e'. (x,e) IN group_carrier(subgroup_generated
      (prod_group (subgroup_generated (special_linear_group integer_ring)
        (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE (\i.
          (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i) (1..m)))
            /\ (y,e') IN group_carrier(subgroup_generated (prod_group
              (subgroup_generated (special_linear_group integer_ring)
                (G:int^2^2->bool)) (FST(free_module integer_ring (1..m))))
                  (IMAGE (\i. (g:num->int^2^2) i,free_module_basis integer_ring
                    (1..m) i) (1..m)))
        ==> (group_mul (special_linear_group integer_ring) x y,
             RESTRICTION (1..m) (\i. (e:num->int) i + e' i)) IN
               group_carrier(subgroup_generated (prod_group (subgroup_generated
                 (special_linear_group integer_ring) (G:int^2^2->bool))
                   (FST(free_module integer_ring (1..m)))) (IMAGE (\i.
                     (g:num->int^2^2) i,free_module_basis integer_ring (1..m)
                       i) (1..m)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`subgroup_generated (prod_group (subgroup_generated
        (special_linear_group integer_ring) (G:int^2^2->bool)) (FST(free_module
          integer_ring (1..m)))) (IMAGE (\i. (g:num->int^2^2)
            i,free_module_basis integer_ring (1..m) i) (1..m))`;
              `(x:int^2^2,e:num->int)`; `(y:int^2^2,e':num->int)`]
        GROUP_MUL) THEN
      ASM_SIMP_TAC[SUBGROUP_GENERATED; PROD_GROUP; FREE_MODULE_OPERATIONS;
                   INTEGER_RING];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`prod_group (subgroup_generated (special_linear_group
       integer_ring) (G:int^2^2->bool)) (FST(free_module integer_ring
         (1..m)))`; `IMAGE (\i. (g:num->int^2^2) i,free_module_basis
           integer_ring (1..m) i) (1..m)`]
             GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
      ASM_SIMP_TAC[PROD_GROUP; SUBSET; IN_CROSS; FORALL_PAIR_THM;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th0 ->
      let th = check (fun th -> is_eq(concl th) &&
                       rand(concl th) = `G:int^2^2->bool`) th0 in
      GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
      EXISTS_TAC `group_id(FST(free_module integer_ring (1..m)))` THEN
      MP_TAC(ISPEC `subgroup_generated (prod_group (subgroup_generated
        (special_linear_group integer_ring) (G:int^2^2->bool)) (FST(free_module
          integer_ring (1..m)))) (IMAGE (\i. (g:num->int^2^2)
            i,free_module_basis integer_ring (1..m) i) (1..m))` GROUP_ID) THEN
      SIMP_TAC[SUBGROUP_GENERATED; PROD_GROUP];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `e:num->int`] THEN DISCH_TAC THEN
      EXISTS_TAC `group_inv(FST(free_module integer_ring (1..m))) e` THEN
      MP_TAC(ISPECL [`subgroup_generated (prod_group (subgroup_generated
        (special_linear_group integer_ring) (G:int^2^2->bool)) (FST(free_module
          integer_ring (1..m)))) (IMAGE (\i. (g:num->int^2^2)
            i,free_module_basis integer_ring (1..m) i) (1..m))`;
              `(x:int^2^2,e:num->int)`] GROUP_INV) THEN
      ASM_SIMP_TAC[SUBGROUP_GENERATED; PROD_GROUP];
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `e:num->int`)
        (X_CHOOSE_TAC `e':num->int`)) THEN
      EXISTS_TAC `group_mul(FST(free_module integer_ring (1..m))) e e'` THEN
      MP_TAC(ISPECL [`subgroup_generated (prod_group (subgroup_generated
        (special_linear_group integer_ring) (G:int^2^2->bool)) (FST(free_module
          integer_ring (1..m)))) (IMAGE (\i. (g:num->int^2^2)
            i,free_module_basis integer_ring (1..m) i) (1..m))`;
              `(x:int^2^2,e:num->int)`; `(y:int^2^2,e':num->int)`]
        GROUP_MUL) THEN
      ASM_SIMP_TAC[SUBGROUP_GENERATED; PROD_GROUP]]) in
  let pb_padd = prove
   (`!(A:R ring) m (v:num->R) (e:num->int) e'.
       (!i. i IN 1..m ==> v i IN ring_carrier A)
       ==> ring_sum A (1..m)
            (\i. ring_mul A
                  (ring_of_int A (RESTRICTION (1..m) (\i. e i + e' i) i))
                  (v i)) =
           ring_add A
            (ring_sum A (1..m) (\i. ring_mul A (ring_of_int A (e i)) (v i)))
            (ring_sum A (1..m) (\i. ring_mul A (ring_of_int A (e' i)) (v i)))`,
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_OF_INT];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; RING_OF_INT_ADD; RING_ADD_RDISTRIB; RING_OF_INT])
      in
  let pb_hev = prove
   (`!G m (g:num->int^2^2) (A:R ring) f.
       G subgroup_of special_linear_group integer_ring /\
       (!i. i IN 1..m ==> g i IN G) /\
       f IN period_parabolic_homs G (ring_module A)
       ==> !x e. (x,e) IN group_carrier(subgroup_generated (prod_group
         (subgroup_generated (special_linear_group integer_ring)
           (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
             (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
               (1..m))) ==> f x = ring_sum A (1..m) (\i. ring_mul A
                 (ring_of_int A (e i)) (f ((g:num->int^2^2) i)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_homomorphism (subgroup_generated (special_linear_group
      integer_ring) (G:int^2^2->bool), ring_additive_group (A:R ring))
        (f:int^2^2->R)` ASSUME_TAC THENL
     [UNDISCH_TAC `(f:int^2^2->R) IN period_parabolic_homs G (ring_module A)`
       THEN
      SIMP_TAC[period_parabolic_homs; IN_ELIM_THM; ring_module]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE;
      RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!i. i IN 1..m ==> (f:int^2^2->R) (g i) IN ring_carrier A`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`prod_group (subgroup_generated (special_linear_group
      integer_ring) (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))`;
        `ring_additive_group (A:R ring)`; `IMAGE (\i. (g:num->int^2^2)
          i,free_module_basis integer_ring (1..m) i) (1..m)`;
      `\p:int^2^2#(num->int). (f:int^2^2->R) (FST p)`;
      `\p:int^2^2#(num->int). ring_sum (A:R ring) (1..m)
         (\i. ring_mul A (ring_of_int A (SND p i))
                ((f:int^2^2->R) ((g:num->int^2^2) i)))`]
      GROUP_HOMOMORPHISMS_EQ_ON_GENERATORS) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
    [(REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; PROD_GROUP;
      IN_CROSS; FORALL_PAIR_THM; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN ASM_SIMP_TAC[]);
     (REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; PROD_GROUP;
      IN_CROSS; FORALL_PAIR_THM; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[RING_SUM; FREE_MODULE_OPERATIONS; INTEGER_RING] THEN
    ASM_SIMP_TAC[BETA_RULE(ISPECL [`A:R ring`; `m:num`;
      `\i. (f:int^2^2->R) ((g:num->int^2^2) i)`] pb_padd)]);
     (REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:int^2^2`; `e:num->int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum A (1..m)
      (\j. if j = k then (f:int^2^2->R) ((g:num->int^2^2) k) else ring_0 A)`
        THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[free_module_basis; RESTRICTION; INTEGER_RING] THEN
      REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_OF_INT_1; RING_OF_INT_0; RING_MUL_LID; RING_MUL_LZERO]
        THEN
      ASM_MESON_TAC[]])]) in
  let pb_psub = prove
   (`!(A:R ring) m (v:num->R) (e:num->int) e'.
       (!i. i IN 1..m ==> v i IN ring_carrier A)
       ==> ring_sum A (1..m)
            (\i. ring_mul A (ring_of_int A (e i - e' i)) (v i)) =
           ring_sub A
            (ring_sum A (1..m) (\i. ring_mul A (ring_of_int A (e i)) (v i)))
            (ring_sum A (1..m) (\i. ring_mul A (ring_of_int A (e' i)) (v i)))`,
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_OF_INT];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT_SUB; RING_SUB_RDISTRIB; RING_OF_INT]) in
  let pb_pdelta = prove
   (`!(A:R ring) m (v:num->R) k.
       k IN 1..m /\ (!i. i IN 1..m ==> v i IN ring_carrier A)
       ==> ring_sum A (1..m)
            (\i. ring_mul A
                  (ring_of_int A (free_module_basis integer_ring (1..m) k i))
                  (v i)) = v k`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum A (1..m) (\j. if j = k then (v:num->R) k else ring_0
      A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[free_module_basis; RESTRICTION; INTEGER_RING] THEN
      REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_OF_INT_1; RING_OF_INT_0; RING_MUL_LID; RING_MUL_LZERO]
        THEN
      ASM_MESON_TAC[];
      ASM_SIMP_TAC[RING_SUM_DELTA]]) in
  let pb_imgl = prove
   (`!G m (g:num->int^2^2) (A:R ring) f.
       G subgroup_of special_linear_group integer_ring /\
       (!i. i IN 1..m ==> g i IN G) /\
       group_carrier
        (subgroup_generated
          (subgroup_generated (special_linear_group integer_ring) G)
          (IMAGE g (1..m))) = G /\
       f IN period_parabolic_homs G (ring_module A)
       ==> (!x e e'. (x,e) IN group_carrier(subgroup_generated (prod_group
         (subgroup_generated (special_linear_group integer_ring)
           (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
             (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
               (1..m))) /\ (x,e') IN group_carrier(subgroup_generated
                 (prod_group (subgroup_generated (special_linear_group
                   integer_ring) (G:int^2^2->bool)) (FST(free_module
                     integer_ring (1..m)))) (IMAGE (\i. (g:num->int^2^2)
                       i,free_module_basis integer_ring (1..m) i) (1..m)))
                ==> ring_sum A (1..m)
                     (\i. ring_mul A (ring_of_int A (e i - e' i)) (f (g i))) =
                    ring_0 A) /\
           (!x e. (x,e) IN group_carrier(subgroup_generated (prod_group
             (subgroup_generated (special_linear_group integer_ring)
               (G:int^2^2->bool)) (FST(free_module integer_ring (1..m))))
                 (IMAGE (\i. (g:num->int^2^2) i,free_module_basis integer_ring
                   (1..m) i) (1..m))) /\
                  ring_matrix_trace integer_ring x pow 2 = &4
                ==> ring_sum A (1..m)
                     (\i. ring_mul A (ring_of_int A (e i)) (f (g i))) =
                    ring_0 A)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `m:num`; `g:num->int^2^2`; `A:R ring`;
      `f:int^2^2->R`] pb_hev) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `m:num`; `g:num->int^2^2`] pb_hgen) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "hev") THEN
    UNDISCH_TAC `(f:int^2^2->R) IN period_parabolic_homs G (ring_module A)` THEN
    REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; ring_module;
      period_parabolic_hom; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
      RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[pb_psub] THEN
      USE_THEN "hev" (MP_TAC o SPECL [`x:int^2^2`; `e:num->int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "hev" (MP_TAC o SPECL [`x:int^2^2`; `e':num->int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN `(f:int^2^2->R) x IN ring_carrier A` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_SIMP_TAC[RING_SUB_REFL]];
      USE_THEN "hev" (MP_TAC o SPECL [`x:int^2^2`; `e:num->int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_MESON_TAC[]]) in
  let pb_imgr = prove
   (`!G m (g:num->int^2^2) (A:R ring) (v:num->R).
       G subgroup_of special_linear_group integer_ring /\
       (!i. i IN 1..m ==> g i IN G) /\
       group_carrier
        (subgroup_generated
          (subgroup_generated (special_linear_group integer_ring) G)
          (IMAGE g (1..m))) = G /\
       (!i. i IN 1..m ==> v i IN ring_carrier A) /\
       (!x e e'. (x,e) IN group_carrier(subgroup_generated (prod_group
         (subgroup_generated (special_linear_group integer_ring)
           (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
             (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
               (1..m))) /\ (x,e') IN group_carrier(subgroup_generated
                 (prod_group (subgroup_generated (special_linear_group
                   integer_ring) (G:int^2^2->bool)) (FST(free_module
                     integer_ring (1..m)))) (IMAGE (\i. (g:num->int^2^2)
                       i,free_module_basis integer_ring (1..m) i) (1..m)))
                ==> ring_sum A (1..m)
                     (\i. ring_mul A (ring_of_int A (e i - e' i)) (v i)) =
                    ring_0 A) /\
       (!x e. (x,e) IN group_carrier(subgroup_generated (prod_group
         (subgroup_generated (special_linear_group integer_ring)
           (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
             (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
               (1..m))) /\
              ring_matrix_trace integer_ring x pow 2 = &4
              ==> ring_sum A (1..m)
                   (\i. ring_mul A (ring_of_int A (e i)) (v i)) = ring_0 A)
       ==> ?f. f IN period_parabolic_homs G (ring_module A) /\
               !i. i IN 1..m ==> f (g i) = v i`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "hd") (LABEL_TAC "hp")))))) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `m:num`; `g:num->int^2^2`] pb_hgen) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x e e'. (x,e) IN group_carrier(subgroup_generated
      (prod_group (subgroup_generated (special_linear_group integer_ring)
        (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE (\i.
          (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i) (1..m)))
            /\ (x,e') IN group_carrier(subgroup_generated (prod_group
              (subgroup_generated (special_linear_group integer_ring)
                (G:int^2^2->bool)) (FST(free_module integer_ring (1..m))))
                  (IMAGE (\i. (g:num->int^2^2) i,free_module_basis integer_ring
                    (1..m) i) (1..m))) ==> ring_sum A (1..m) (\i. ring_mul A
                      (ring_of_int A (e i)) ((v:num->R) i)) = ring_sum A (1..m)
                        (\i. ring_mul A (ring_of_int A (e' i)) ((v:num->R) i))`
    (LABEL_TAC "cons") THENL
     [REPEAT STRIP_TAC THEN
      REMOVE_THEN "hd" (MP_TAC o SPECL
       [`x:int^2^2`; `e:num->int`; `e':num->int`]) THEN
      ASM_SIMP_TAC[pb_psub; RING_SUB_EQ_0; RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN `?ff:int^2^2->R. ff IN EXTENSIONAL G /\
       !x e. (x,e) IN group_carrier(subgroup_generated (prod_group
         (subgroup_generated (special_linear_group integer_ring)
           (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
             (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
               (1..m))) ==> ff x = ring_sum A (1..m) (\i. ring_mul A
                 (ring_of_int A (e i)) ((v:num->R) i))`
    (X_CHOOSE_THEN `ff:int^2^2->R`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fval"))) THENL
     [EXISTS_TAC `RESTRICTION G (\x. ring_sum (A:R ring) (1..m)
        (\i. ring_mul A (ring_of_int A ((@e. (x,e) IN
          group_carrier(subgroup_generated (prod_group (subgroup_generated
            (special_linear_group integer_ring) (G:int^2^2->bool))
              (FST(free_module integer_ring (1..m)))) (IMAGE (\i.
                (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
                  (1..m)))) i)) ((v:num->R) i)))` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(x:int^2^2) IN G` ASSUME_TAC THENL [ASM_MESON_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "cons" MATCH_MP_TAC THEN EXISTS_TAC `x:int^2^2` THEN
      ASM_REWRITE_TAC[ETA_AX] THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ff:int^2^2->R` THEN
    REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; ring_module;
      period_parabolic_hom; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
      RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `?e:num->int. (x,e) IN group_carrier(subgroup_generated
        (prod_group (subgroup_generated (special_linear_group integer_ring)
          (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
            (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
              (1..m)))` (X_CHOOSE_TAC `e1:num->int`) THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      USE_THEN "fval" (MP_TAC o SPECL [`x:int^2^2`; `e1:num->int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[RING_SUM];
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?e:num->int. (x,e) IN group_carrier(subgroup_generated
        (prod_group (subgroup_generated (special_linear_group integer_ring)
          (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
            (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
              (1..m)))` (X_CHOOSE_TAC `e1:num->int`) THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `?e:num->int. (y,e) IN group_carrier(subgroup_generated
        (prod_group (subgroup_generated (special_linear_group integer_ring)
          (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
            (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
              (1..m)))` (X_CHOOSE_TAC `e2:num->int`) THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      USE_THEN "fval" (MP_TAC o SPECL
       [`group_mul (special_linear_group integer_ring) (x:int^2^2) y`;
        `RESTRICTION (1..m) (\i. (e1:num->int) i + e2 i)`]) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "fval" (MP_TAC o SPECL [`x:int^2^2`; `e1:num->int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "fval" (MP_TAC o SPECL [`y:int^2^2`; `e2:num->int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[pb_padd];
      X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
      SUBGOAL_THEN `?e:num->int. (x,e) IN group_carrier(subgroup_generated
        (prod_group (subgroup_generated (special_linear_group integer_ring)
          (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
            (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
              (1..m)))` (X_CHOOSE_TAC `e1:num->int`) THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      USE_THEN "fval" (MP_TAC o SPECL [`x:int^2^2`; `e1:num->int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "hp" MATCH_MP_TAC THEN EXISTS_TAC `x:int^2^2` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "fval" (MP_TAC o SPECL [`(g:num->int^2^2) k`;
        `free_module_basis integer_ring (1..m) k`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[pb_pdelta]]) in
  let pb_castp = prove
   (`!G (k:R ring) (h:int^2^2->int).
       G subgroup_of special_linear_group integer_ring /\
       h IN period_parabolic_homs G (ring_module integer_ring)
       ==> RESTRICTION G (\x. ring_of_int k (h x)) IN
           period_parabolic_homs G (ring_module k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    UNDISCH_TAC
     `(h:int^2^2->int) IN period_parabolic_homs G (ring_module integer_ring)`
       THEN
    REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; ring_module;
      period_parabolic_hom; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
      RING_ADDITIVE_GROUP; RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; INTEGER_RING] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; RING_OF_INT; RING_OF_INT_ADD; RING_OF_INT_0]) in
  let pb_castops = prove
   (`!G (k:R ring).
       G subgroup_of special_linear_group integer_ring
       ==> (!h h'. RESTRICTION G (\x. ring_of_int k (group_mul
         (subgroup_generated (FST(product_module G (\g:int^2^2. ring_module
           integer_ring))) (period_parabolic_homs G (ring_module
             integer_ring))) h h' x)) =
                   group_mul (subgroup_generated (FST(product_module G
                     (\g:int^2^2. ring_module k))) (period_parabolic_homs G
                       (ring_module k))) (RESTRICTION G (\x. ring_of_int k (h
                         x)))
                     (RESTRICTION G (\x. ring_of_int k (h' x)))) /\
           RESTRICTION G (\x. ring_of_int k (group_id (subgroup_generated
             (FST(product_module G (\g:int^2^2. ring_module integer_ring)))
               (period_parabolic_homs G (ring_module integer_ring))) x)) =
                 group_id (subgroup_generated (FST(product_module G
                   (\g:int^2^2. ring_module k))) (period_parabolic_homs G
                     (ring_module k))) /\
           (!a h. RESTRICTION G (\x. ring_of_int k (SND(product_module G
             (\g:int^2^2. ring_module integer_ring)) a h x)) =
                  SND(product_module G (\g:int^2^2. ring_module (k:R ring)))
                    (ring_of_int k a) (RESTRICTION G (\x. ring_of_int k (h
                      x))))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[pb_pops] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; INTEGER_RING] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL; RING_OF_INT_0]) in
  let pb_castspan = prove
   (`!G (k:R ring) n (b:num->int^2^2->int).
       G subgroup_of special_linear_group integer_ring /\
       module_basis integer_ring ((subgroup_generated (FST(product_module G
         (\g:int^2^2. ring_module integer_ring))) (period_parabolic_homs G
           (ring_module integer_ring))), SND(product_module G (\g:int^2^2.
             ring_module integer_ring))) (IMAGE b (1..n))
       ==> !h. h IN period_parabolic_homs G (ring_module integer_ring)
               ==> RESTRICTION G (\x. ring_of_int k (h x)) IN module_span k
                 ((subgroup_generated (FST(product_module G (\g:int^2^2.
                   ring_module (k:R ring)))) (period_parabolic_homs G
                     (ring_module k))), SND(product_module G (\g:int^2^2.
                       ring_module k))) (IMAGE (\l. RESTRICTION G (\x.
                         ring_of_int k ((b:num->int^2^2->int) l x))) (1..n))`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mb"))
      THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_castops) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pmod) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `integer_ring`] pb_pmod) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `integer_ring`] pb_pops) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "cz" o CONJUNCT1) THEN
    DISCH_THEN(LABEL_TAC "mz") THEN DISCH_THEN(LABEL_TAC "mk") THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `submodule (k:R ring) ((subgroup_generated (FST(product_module
      G (\g:int^2^2. ring_module (k:R ring)))) (period_parabolic_homs G
        (ring_module k))), SND(product_module G (\g:int^2^2. ring_module k)))
          (module_span k ((subgroup_generated (FST(product_module G
            (\g:int^2^2. ring_module (k:R ring)))) (period_parabolic_homs G
              (ring_module k))), SND(product_module G (\g:int^2^2. ring_module
                k))) (IMAGE (\l. RESTRICTION G (\x. ring_of_int k
                  ((b:num->int^2^2->int) l x))) (1..n)))` MP_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN USE_THEN "mk" ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[submodule; subgroup_of; SUBSET] THEN STRIP_TAC THEN
    USE_THEN "mz" (STRIP_ASSUME_TAC o REWRITE_RULE[module_def]) THEN
    SUBGOAL_THEN `!x. x IN group_carrier (subgroup_generated
      (FST(product_module G (\g:int^2^2. ring_module integer_ring)))
        (period_parabolic_homs G (ring_module integer_ring)))
                      ==> group_inv (subgroup_generated (FST(product_module G
                        (\g:int^2^2. ring_module integer_ring)))
                          (period_parabolic_homs G (ring_module integer_ring)))
                            x =
                          SND(product_module G (\g:int^2^2. ring_module
                            integer_ring))
                           (ring_neg integer_ring (ring_1 integer_ring)) x`
    (LABEL_TAC "inv") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "mz" (MP_TAC o MATCH_MP MODULE_NEG_SMUL) THEN
      DISCH_THEN(MP_TAC o SPECL [`ring_1 integer_ring`; `x:int^2^2->int`]) THEN
      ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
    X_GEN_TAC `h:int^2^2->int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:int^2^2->int) IN module_span integer_ring
      ((subgroup_generated (FST(product_module G (\g:int^2^2. ring_module
        integer_ring))) (period_parabolic_homs G (ring_module integer_ring))),
          SND(product_module G (\g:int^2^2. ring_module integer_ring))) (IMAGE
            b (1..n))` ASSUME_TAC THENL
     [USE_THEN "mb" (fun th -> REWRITE_TAC[CONJUNCT2(REWRITE_RULE[module_basis]
       th)]) THEN
      USE_THEN "cz" (fun th -> ASM_REWRITE_TAC[th]); ALL_TAC] THEN
    SUBGOAL_THEN `module_span integer_ring ((subgroup_generated
      (FST(product_module G (\g:int^2^2. ring_module integer_ring)))
        (period_parabolic_homs G (ring_module integer_ring))),
          SND(product_module G (\g:int^2^2. ring_module integer_ring))) (IMAGE
            b (1..n)) SUBSET
       {h | h IN group_carrier (subgroup_generated (FST(product_module G
         (\g:int^2^2. ring_module integer_ring))) (period_parabolic_homs G
           (ring_module integer_ring))) /\ RESTRICTION G (\x. ring_of_int k (h
             x)) IN module_span k ((subgroup_generated (FST(product_module G
               (\g:int^2^2. ring_module (k:R ring)))) (period_parabolic_homs G
                 (ring_module k))), SND(product_module G (\g:int^2^2.
                   ring_module k))) (IMAGE (\l. RESTRICTION G (\x. ring_of_int
                     k ((b:num->int^2^2->int) l x))) (1..n))}`
    MP_TAC THENL [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `h:int^2^2->int`) THEN ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
    [(REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL; GROUP_INV; RING_OF_INT; INTEGER_RING;
      IN_UNIV]);
     (REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `u:int^2^2->int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `l:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(b:num->int^2^2->int) l IN period_parabolic_homs G
      (ring_module integer_ring)`
    ASSUME_TAC THENL [USE_THEN "cz" (fun th -> ASM_MESON_TAC[th]); ALL_TAC] THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[pb_pops; SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC pb_castp THEN ASM_REWRITE_TAC[ETA_AX] THEN
      USE_THEN "mb" (MP_TAC o CONJUNCT1 o
        REWRITE_RULE[module_basis; module_independent]) THEN
      USE_THEN "cz" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]])])
        in
  let pb_comb = prove
   (`!G (k:R ring) n (b:num->int^2^2->int) N (c:num->R) (H:num->int^2^2->int).
       G subgroup_of special_linear_group integer_ring /\
       module_basis integer_ring ((subgroup_generated (FST(product_module G
         (\g:int^2^2. ring_module integer_ring))) (period_parabolic_homs G
           (ring_module integer_ring))), SND(product_module G (\g:int^2^2.
             ring_module integer_ring))) (IMAGE b (1..n)) /\
       (!j. j IN 1..N ==> c j IN ring_carrier k /\
            H j IN period_parabolic_homs G (ring_module integer_ring))
       ==> RESTRICTION G (\x. ring_sum k (1..N)
             (\j. ring_mul k (c j) (ring_of_int k (H j x)))) IN module_span k
               ((subgroup_generated (FST(product_module G (\g:int^2^2.
                 ring_module (k:R ring)))) (period_parabolic_homs G
                   (ring_module k))), SND(product_module G (\g:int^2^2.
                     ring_module k))) (IMAGE (\l. RESTRICTION G (\x.
                       ring_of_int k ((b:num->int^2^2->int) l x))) (1..n))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
      THEN
    SUBGOAL_THEN `submodule (k:R ring) ((subgroup_generated (FST(product_module
      G (\g:int^2^2. ring_module (k:R ring)))) (period_parabolic_homs G
        (ring_module k))), SND(product_module G (\g:int^2^2. ring_module (k:R
          ring)))) (module_span k ((subgroup_generated (FST(product_module G
            (\g:int^2^2. ring_module (k:R ring)))) (period_parabolic_homs G
              (ring_module k))), SND(product_module G (\g:int^2^2. ring_module
                k))) (IMAGE (\l. RESTRICTION G (\x. ring_of_int k
                  ((b:num->int^2^2->int) l x))) (1..n)))` MP_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
      MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pmod) THEN
        ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS(REWRITE_RULE[submodule; subgroup_of] th) in
      LABEL_TAC "id" (el 1 l) THEN LABEL_TAC "mul" (el 3 l) THEN LABEL_TAC "sm"
        (el 4 l)) THEN
    SPEC_TAC(`N:num`,`N:num`) THEN INDUCT_TAC THENL
     [DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; ARITH_EQ]
       THEN
      MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pops) THEN
        ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
        th)))]) THEN
      USE_THEN "id" ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "hj") THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "hj" MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
      DISCH_TAC] THEN
    SUBGOAL_THEN `(c:num->R) (SUC N) IN ring_carrier k /\
      (H:num->int^2^2->int) (SUC N) IN period_parabolic_homs G (ring_module
        integer_ring)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "hj" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
       ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC N`; RING_MUL;
      RING_OF_INT] THEN
    SUBGOAL_THEN `RESTRICTION G (\x. ring_add k (ring_sum k (1..N)
        (\j. ring_mul k ((c:num->R) j) (ring_of_int k ((H:num->int^2^2->int) j
          x))))
        (ring_mul k (c(SUC N)) (ring_of_int k (H (SUC N) x)))) =
      group_mul (subgroup_generated (FST(product_module G (\g:int^2^2.
        ring_module (k:R ring)))) (period_parabolic_homs G (ring_module k)))
          (RESTRICTION G (\x. ring_sum k (1..N)
        (\j. ring_mul k (c j) (ring_of_int k (H j x)))))
       (SND(product_module G (\g:int^2^2. ring_module k)) (c(SUC N))
         (RESTRICTION G (\x. ring_of_int k (H (SUC N) x))))` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pops) THEN
       ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`; `n:num`;
      `b:num->int^2^2->int`]
      pb_castspan) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]) in
  let pb_zlift = prove
   (`!G m (g:num->int^2^2) (w:num->int).
       G subgroup_of special_linear_group integer_ring /\
       (!i. i IN 1..m ==> g i IN G) /\
       group_carrier (subgroup_generated (subgroup_generated
         (special_linear_group integer_ring) G) (IMAGE g (1..m))) = G /\
       (!x e e'. (x,e) IN group_carrier(subgroup_generated (prod_group
         (subgroup_generated (special_linear_group integer_ring)
           (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
             (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
               (1..m))) /\ (x,e') IN group_carrier(subgroup_generated
                 (prod_group (subgroup_generated (special_linear_group
                   integer_ring) (G:int^2^2->bool)) (FST(free_module
                     integer_ring (1..m)))) (IMAGE (\i. (g:num->int^2^2)
                       i,free_module_basis integer_ring (1..m) i) (1..m)))
                 ==> isum (1..m) (\i. (e i - e' i) * w i) = &0) /\
       (!x e. (x,e) IN group_carrier(subgroup_generated (prod_group
         (subgroup_generated (special_linear_group integer_ring)
           (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
             (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
               (1..m))) /\ ring_matrix_trace integer_ring x pow 2 = &4
              ==> isum (1..m) (\i. e i * w i) = &0)
       ==> ?h. h IN period_parabolic_homs G (ring_module integer_ring) /\
               !i. i IN 1..m ==> h (g i) = w i`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC pb_imgr THEN
    REWRITE_TAC[INTEGER_RING_SUM; INTEGER_RING_OF_INT; INTEGER_RING; I_THM;
      IN_UNIV] THEN
    ASM_REWRITE_TAC[]) in
  let pb_pval = prove
   (`!G (A:R ring) f x.
       G subgroup_of special_linear_group integer_ring /\
       f IN period_parabolic_homs G (ring_module A) /\ x IN G
       ==> f x IN ring_carrier A`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[period_parabolic_homs; IN_ELIM_THM; ring_module] THEN
    REWRITE_TAC[group_homomorphism] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP]) in
  let pb_span = prove
   (`!G (k:R ring) m (g:num->int^2^2) n (b:num->int^2^2->int) f.
       field k /\ ring_char k = 0 /\
       G subgroup_of special_linear_group integer_ring /\
       (!i. i IN 1..m ==> g i IN G) /\
       group_carrier (subgroup_generated (subgroup_generated
         (special_linear_group integer_ring) G) (IMAGE g (1..m))) = G /\
       module_basis integer_ring ((subgroup_generated (FST(product_module G
         (\g:int^2^2. ring_module integer_ring))) (period_parabolic_homs G
           (ring_module integer_ring))), SND(product_module G (\g:int^2^2.
             ring_module integer_ring))) (IMAGE b (1..n)) /\
       f IN period_parabolic_homs G (ring_module k)
       ==> f IN module_span k ((subgroup_generated (FST(product_module G
         (\g:int^2^2. ring_module (k:R ring)))) (period_parabolic_homs G
           (ring_module k))), SND(product_module G (\g:int^2^2. ring_module
             k))) (IMAGE (\l. RESTRICTION G (\x. ring_of_int k
               ((b:num->int^2^2->int) l x))) (1..n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `m:num`; `g:num->int^2^2`; `k:R ring`;
      `f:int^2^2->R`] pb_imgl) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i1")
      (LABEL_TAC "i2")) THEN
    MP_TAC(SPEC `k:R ring` pb_key) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:num`;
      `{s:num->int | (?x e e'. (x,e) IN group_carrier(subgroup_generated
        (prod_group (subgroup_generated (special_linear_group integer_ring)
          (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
            (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
              (1..m))) /\ (x,e') IN group_carrier(subgroup_generated
                (prod_group (subgroup_generated (special_linear_group
                  integer_ring) (G:int^2^2->bool)) (FST(free_module
                    integer_ring (1..m)))) (IMAGE (\i. (g:num->int^2^2)
                      i,free_module_basis integer_ring (1..m) i) (1..m))) /\
                               s = (\i. e i - e' i)) \/
         (?x. (x,s) IN group_carrier(subgroup_generated (prod_group
           (subgroup_generated (special_linear_group integer_ring)
             (G:int^2^2->bool)) (FST(free_module integer_ring (1..m)))) (IMAGE
               (\i. (g:num->int^2^2) i,free_module_basis integer_ring (1..m) i)
                 (1..m))) /\ ring_matrix_trace integer_ring x pow 2 = &4)}`;
      `\i:num. (f:int^2^2->R) ((g:num->int^2^2) i)`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC pb_pval THEN
        EXISTS_TAC `G:int^2^2->bool` THEN ASM_SIMP_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]
          THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `c:num->R`
      (X_CHOOSE_THEN `w:num->num->int` (CONJUNCTS_THEN2 (LABEL_TAC "kc")
        (CONJUNCTS_THEN2 (LABEL_TAC "kw") (LABEL_TAC "kv" o BETA_RULE)))))) THEN
    SUBGOAL_THEN `!j. ?h. j IN 1..N ==>
        h IN period_parabolic_homs G (ring_module integer_ring) /\
        !i. i IN 1..m ==> h ((g:num->int^2^2) i) = (w:num->num->int) j i`
    MP_TAC THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC
       THEN
      MATCH_MP_TAC pb_zlift THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [USE_THEN "kw" (MP_TAC o SPECL [`j:num`; `(\i. (e:num->int) i - e' i)`]);
        USE_THEN "kw" (MP_TAC o SPECL [`j:num`; `e:num->int`])] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `H:num->int^2^2->int` (LABEL_TAC "H")) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`; `n:num`;
      `b:num->int^2^2->int`;
      `N:num`; `c:num->R`; `H:num->int^2^2->int`] pb_comb) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `f = RESTRICTION G (\x. ring_sum k (1..N)
        (\j. ring_mul k ((c:num->R) j) (ring_of_int k ((H:num->int^2^2->int) j
          x))))`
    (fun th -> SUBST1_TAC th THEN ASM_REWRITE_TAC[]) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `FST(ring_module (k:R ring))`;
      `SND(ring_module (k:R ring))`; `m:num`; `g:num->int^2^2`; `f:int^2^2->R`;
      `RESTRICTION G (\x. ring_sum k (1..N)
        (\j. ring_mul k ((c:num->R) j) (ring_of_int k ((H:num->int^2^2->int) j
          x))))`]
      pb_eqgen) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `module_span k ((subgroup_generated (FST(product_module G
       (\g:int^2^2. ring_module (k:R ring)))) (period_parabolic_homs G
         (ring_module k))), SND(product_module G (\g:int^2^2. ring_module k)))
           (IMAGE (\l. RESTRICTION G (\x. ring_of_int k ((b:num->int^2^2->int)
             l x))) (1..n)) SUBSET period_parabolic_homs G (ring_module k)`
               MP_TAC THENL
       [MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pops) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1 th)])
          THEN
        MATCH_MP_TAC MODULE_SPAN_SUBSET THEN
        MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pmod) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[]) in
  let pb_gsum = prove
   (`!G (k:R ring) (t:X->bool) (u:X->int^2^2->R).
       G subgroup_of special_linear_group integer_ring /\ FINITE t /\
       (!x. x IN t ==> u x IN period_parabolic_homs G (ring_module k))
       ==> group_sum (subgroup_generated (FST(product_module G (\g:int^2^2.
         ring_module (k:R ring)))) (period_parabolic_homs G (ring_module k))) t
           u = RESTRICTION G (\y. ring_sum k t (\x. u x y))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pops) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `abelian_group (subgroup_generated (FST(product_module G
      (\g:int^2^2. ring_module (k:R ring)))) (period_parabolic_homs G
        (ring_module k)))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pmod) THEN
      ASM_SIMP_TAC[module_def]; ALL_TAC] THEN
    SPEC_TAC(`t:X->bool`,`t:X->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG
      THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS; RING_SUM_CLAUSES]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:X`; `s:X->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; RING_SUM_CLAUSES]
      THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:X->int^2^2->R) a y IN ring_carrier k`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC pb_pval THEN EXISTS_TAC `G:int^2^2->bool` THEN
    ASM_REWRITE_TAC[]) in
  let pb_indexiff = prove
   (`!r (G:B group) (e:A->B->B) (b:num->B) n.
       module r (G,e) /\ (!i j. i IN 1..n /\ j IN 1..n /\ b i = b j ==> i = j)
         /\
       (!l. l IN 1..n ==> b l IN group_carrier G)
       ==> (module_independent r (G,e) (IMAGE b (1..n)) <=>
            !c. (!l. l IN 1..n ==> c l IN ring_carrier r) /\
                group_sum G (1..n) (\l. e (c l) (b l)) = group_id G
                ==> !l. l IN 1..n ==> c l = ring_0 r)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `abelian_group (G:B group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[module_def]; ALL_TAC] THEN
    SUBGOAL_THEN `!l. l IN 1..n ==> (@l'. l' IN 1..n /\ (b:num->B) l' = b l) =
      l`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[];
       ALL_TAC] THEN
    REWRITE_TAC[module_independent] THEN ASM_REWRITE_TAC[SUBSET;
      FORALL_IN_IMAGE] THEN
    EQ_TAC THENL
    [(  DISCH_TAC THEN X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`IMAGE (b:num->B) (1..n)`;
      `\x. (c:num->A) (@l. l IN 1..n /\ (b:num->B) l = x)`]) THEN
    UNDISCH_THEN
     `!i j. i IN 1..n /\ j IN 1..n /\ (b:num->B) i = b j ==> i = j`
     (fun th ->
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE; IN_IMAGE] THEN
      ASSUME_TAC th) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:B group`; `b:num->B`;
        `\x. (e:A->B->B) ((c:num->A) (@l. l IN 1..n /\ (b:num->B) l = x)) x`;
        `1..n`] GROUP_SUM_IMAGE) THEN
      ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
      TRANS_TAC EQ_TRANS `group_sum G (1..n) (\l. (e:A->B->B) ((c:num->A) l)
        ((b:num->B) l))` THEN
      CONJ_TAC THENL [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SIMP_TAC[]);
    (DISCH_THEN(LABEL_TAC "z") THEN
    MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
    USE_THEN "z" (MP_TAC o SPEC `\l. if (b:num->B) l IN t then (c:B->A)(b l)
      else ring_0 r`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
       ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `group_sum G {l | l IN 1..n /\ (b:num->B) l IN t}
        (\l. (e:A->B->B) (if b l IN t then (c:B->A)(b l) else ring_0 r) (b l))`
          THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN CONJ_TAC THENL
         [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
        X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        SUBGOAL_THEN `~((b:num->B) l IN t)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_0_SMUL) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `group_sum G {l | l IN 1..n /\ (b:num->B) l IN t}
        (\l. (e:A->B->B) ((c:B->A)(b l)) (b l))` THEN
      CONJ_TAC THENL [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:B group`; `b:num->B`; `\x. (e:A->B->B) ((c:B->A) x) x`;
        `{l | l IN 1..n /\ (b:num->B) l IN t}`] GROUP_SUM_IMAGE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `IMAGE (b:num->B) {l | l IN 1..n /\ b l IN t} = t`
        SUBST1_TAC THENL
       [ASM SET_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "y") THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?l. l IN 1..n /\ (b:num->B) l = x` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    REMOVE_THEN "y" (MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[])]) in
  let pb_castinj = prove
   (`!G (k:R ring) h h'.
       ring_char k = 0 /\ G subgroup_of special_linear_group integer_ring /\
       h IN period_parabolic_homs G (ring_module integer_ring) /\
       h' IN period_parabolic_homs G (ring_module integer_ring) /\
       RESTRICTION G (\x. ring_of_int k (h x)) =
       RESTRICTION G (\x. ring_of_int k (h' x))
       ==> h = h'`,
    REPEAT GEN_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `G:int^2^2->bool` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[period_parabolic_homs; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int^2^2`) THEN
    ASM_REWRITE_TAC[RING_OF_INT_EQ; INT_CONG_MOD_0]) in
  let pb_zcond = prove
   (`!G m (g:num->int^2^2) n (b:num->int^2^2->int).
       G subgroup_of special_linear_group integer_ring /\
       (!i. i IN 1..m ==> g i IN G) /\
       group_carrier (subgroup_generated (subgroup_generated
         (special_linear_group integer_ring) G) (IMAGE g (1..m))) = G /\
       (!i j. i IN 1..n /\ j IN 1..n /\ b i = b j ==> i = j) /\
       module_basis integer_ring ((subgroup_generated (FST(product_module G
         (\g:int^2^2. ring_module integer_ring))) (period_parabolic_homs G
           (ring_module integer_ring))), SND(product_module G (\g:int^2^2.
             ring_module integer_ring))) (IMAGE b (1..n))
       ==> !z. (!i. i IN 1..m ==> isum (1..n) (\l. b l (g i) * z l) = &0)
               ==> !l. l IN 1..n ==> z l = &0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `integer_ring`] pb_pops) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cz") (CONJUNCTS_THEN2 (LABEL_TAC
      "mz")
      (CONJUNCTS_THEN2 (LABEL_TAC "iz") (LABEL_TAC "sz")))) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `integer_ring`] pb_pmod) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "modz") THEN
    SUBGOAL_THEN `!l. l IN 1..n ==> (b:num->int^2^2->int) l IN
        period_parabolic_homs G (ring_module integer_ring)` (LABEL_TAC "bz")
          THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT1 o REWRITE_RULE[module_basis;
       module_independent]) THEN
      USE_THEN "cz" (fun th -> REWRITE_TAC[th; SUBSET; FORALL_IN_IMAGE]);
        ALL_TAC] THEN
    SUBGOAL_THEN `!c l. l IN 1..n ==> SND(product_module G (\g:int^2^2.
      ring_module integer_ring)) c ((b:num->int^2^2->int) l) IN
        period_parabolic_homs G (ring_module integer_ring)` (LABEL_TAC "smz")
          THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "modz" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
        REWRITE_RULE[module_def]) THEN
      USE_THEN "cz" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[INTEGER_RING;
        IN_UNIV] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`;
      `subgroup_generated (FST(product_module G (\g:int^2^2. ring_module
        integer_ring))) (period_parabolic_homs G (ring_module integer_ring))`;
      `SND(product_module G (\g:int^2^2. ring_module integer_ring))`;
      `b:num->int^2^2->int`; `n:num`] pb_indexiff) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "cz" (fun th -> REWRITE_TAC[th]) THEN
       ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[module_basis]);
       ALL_TAC] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `z:num->int` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[INTEGER_RING; IN_UNIV] th)) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `FST(ring_module integer_ring)`;
      `SND(ring_module integer_ring)`; `m:num`; `g:num->int^2^2`;
      `group_sum (subgroup_generated (FST(product_module G (\g:int^2^2.
        ring_module integer_ring))) (period_parabolic_homs G (ring_module
          integer_ring))) (1..n)
         (\l. SND(product_module G (\g:int^2^2. ring_module integer_ring))
           ((z:num->int) l) ((b:num->int^2^2->int) l))`;
      `group_id (subgroup_generated (FST(product_module G (\g:int^2^2.
        ring_module integer_ring))) (period_parabolic_homs G (ring_module
          integer_ring)))`]
      pb_eqgen) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      USE_THEN "cz" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
      REWRITE_TAC[GROUP_SUM];
      USE_THEN "cz" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
      REWRITE_TAC[GROUP_ID];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `integer_ring`; `1..n`;
      `\l. SND(product_module G (\g:int^2^2. ring_module integer_ring))
        ((z:num->int) l) ((b:num->int^2^2->int) l)`]
      pb_gsum) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[FINITE_NUMSEG];
        X_GEN_TAC `l:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        USE_THEN "smz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "iz" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sz" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RESTRICTION; INTEGER_RING_SUM; INTEGER_RING] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_MUL_SYM]) in
  let pb_kindep = prove
   (`!G (k:R ring) m (g:num->int^2^2) n (b:num->int^2^2->int).
       field k /\ ring_char k = 0 /\
       G subgroup_of special_linear_group integer_ring /\
       (!i. i IN 1..m ==> g i IN G) /\
       group_carrier (subgroup_generated (subgroup_generated
         (special_linear_group integer_ring) G) (IMAGE g (1..m))) = G /\
       (!i j. i IN 1..n /\ j IN 1..n /\ b i = b j ==> i = j) /\
       module_basis integer_ring ((subgroup_generated (FST(product_module G
         (\g:int^2^2. ring_module integer_ring))) (period_parabolic_homs G
           (ring_module integer_ring))), SND(product_module G (\g:int^2^2.
             ring_module integer_ring))) (IMAGE b (1..n))
       ==> (!i j. i IN 1..n /\ j IN 1..n /\
                  RESTRICTION G (\x. ring_of_int k (b i x)) =
                  RESTRICTION G (\x. ring_of_int k (b j x)) ==> i = j) /\
           module_independent k ((subgroup_generated (FST(product_module G
             (\g:int^2^2. ring_module (k:R ring)))) (period_parabolic_homs G
               (ring_module k))), SND(product_module G (\g:int^2^2. ring_module
                 (k:R ring))))
            (IMAGE (\l. RESTRICTION G (\x. ring_of_int k (b l x))) (1..n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!l. l IN 1..n ==> (b:num->int^2^2->int) l IN
        period_parabolic_homs G (ring_module integer_ring)` (LABEL_TAC "bz")
          THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT1 o REWRITE_RULE[module_basis;
       module_independent]) THEN
      MP_TAC(ISPECL [`G:int^2^2->bool`; `integer_ring`] pb_pops) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; SUBSET; FORALL_IN_IMAGE]);
        ALL_TAC] THEN
    SUBGOAL_THEN `!i j. i IN 1..n /\ j IN 1..n /\
                  RESTRICTION G (\x. ring_of_int k ((b:num->int^2^2->int) i x))
                    =
                  RESTRICTION G (\x. ring_of_int (k:R ring) (b j x)) ==> i = j`
    (LABEL_TAC "inj") THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o
       concl)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC pb_castinj THEN
      MAP_EVERY EXISTS_TAC [`G:int^2^2->bool`; `k:R ring`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "inj" ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:R ring`; `subgroup_generated (FST(product_module G
      (\g:int^2^2. ring_module (k:R ring)))) (period_parabolic_homs G
        (ring_module k))`;
      `SND(product_module G (\g:int^2^2. ring_module (k:R ring)))`;
      `\l. RESTRICTION G (\x. ring_of_int (k:R ring) ((b:num->int^2^2->int) l
        x))`; `n:num`]
      pb_indexiff) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pmod) THEN
         ASM_REWRITE_TAC[];
        REWRITE_TAC[] THEN USE_THEN "inj" ACCEPT_TAC;
        MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pops) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])
          THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC pb_castp THEN REWRITE_TAC[ETA_AX]
          THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `c:num->R` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
      "s0")) THEN
    MP_TAC(SPEC `k:R ring` pb_indep) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:num`; `n:num`;
      `\i l. (b:num->int^2^2->int) l ((g:num->int^2^2) i)`; `c:num->R`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC pb_zcond THEN EXISTS_TAC `G:int^2^2->bool` THEN
       ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "s0" (MP_TAC o C AP_THM `(g:num->int^2^2) i`) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`; `1..n`;
      `\l. SND(product_module G (\g:int^2^2. ring_module (k:R ring)))
        ((c:num->R) l)
           ((\l. RESTRICTION G (\x. ring_of_int k ((b:num->int^2^2->int) l x)))
             l)`]
      pb_gsum) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[FINITE_NUMSEG];
        X_GEN_TAC `l:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pmod) THEN
          ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[module_def])
          THEN
        MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pops) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])
          THEN
        DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          MATCH_MP_TAC pb_castp THEN REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[]]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pops) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    REMOVE_THEN "inj" (K ALL_TAC) THEN
    UNDISCH_THEN
     `!i j. i IN 1..n /\ j IN 1..n /\ (b:num->int^2^2->int) i = b j ==> i = j`
     (K ALL_TAC) THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[RING_OF_INT]) in
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `G:int^2^2->bool` pb_fg) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `g:num->int^2^2`
    STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC pb_zbasis THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `g:num->int^2^2`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `b:num->int^2^2->int`; `k:R ring`] THEN
    STRIP_TAC THEN
  MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`; `m:num`; `g:num->int^2^2`;
    `n:num`;
                 `b:num->int^2^2->int`] pb_kindep) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[module_basis] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_SUBSET THEN MATCH_MP_TAC pb_pmod THEN
     ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`G:int^2^2->bool`; `k:R ring`] pb_pops) THEN
      ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:int^2^2->R` THEN DISCH_TAC THEN
    MATCH_MP_TAC pb_span THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `g:num->int^2^2`] THEN ASM_REWRITE_TAC[]]);;
