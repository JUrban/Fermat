(* ========================================================================= *)
(* An auxiliary prime for the Ihara avoidance route. Let rb be an absolutely *)
(* irreducible residual                                                      *)
(* Galois representation of G_Q = Gal(qb/Q) over a finite field k of odd     *)
(* characteristic p, such that every rb g has trace x + y and determinant    *)
(* x y for some x, y in k, and rb is absolutely irreducible on every         *)
(* subgroup of index two.  Then for finite sets T of primes and Sg of        *)
(* ideals of the integers of Q there is a prime r, not in T, not 1 mod p,    *)
(* with (r) not in Sg and rb unramified at r, such that                      *)
(* r tr(rb f)^2 <> (r + 1)^2 det(rb f) for every Frobenius element f at r    *)
(* (IA_TW_AUX_PRIME_EXISTS).                                                 *)
(*                                                                           *)
(* Proof: a seed s in G_Q with chi s <> 1 (chi the cyclotomic character      *)
(* mod p) and chi s tr(rb s)^2 <> (1 + chi s)^2 det(rb s) is found by 2 x 2  *)
(* matrix arguments: diagonalize rb at a g where chi g generates the image   *)
(* of chi; if every element with chi <> 1 were bad, the off-diagonal         *)
(* entries would vanish on the kernel N of chi and, extended to G_Q, give    *)
(* a stable line (p >= 5), or for p = 3 the group rb(N) would be             *)
(* commutative on the index-two subgroup N, against absolute                 *)
(* irreducibility there.  Chebotarev density then turns the seed into        *)
(* the Frobenius elements of infinitely many primes, and the finitely        *)
(* many exceptions are avoided.  The helpers are local lets of the           *)
(* theorem; IA_K1_EIGEN_INDEP and IA_K1_DIAG2 repeat lemmas of               *)
(* FLT/galrepindex2.ml and FLT/galrepirred.ml.                               *)
(* ========================================================================= *)

needs "Library/dickson.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "FLT/galrep.ml";;
needs "FLT/cyclochar.ml";;
needs "FLT/galrepfrob.ml";;
needs "FLT/twprimes.ml";;
needs "FLT/twprimesq.ml";;
needs "FLT/galrepmatrix2.ml";;

(* ------------------------------------------------------------------------- *)
(* The auxiliary prime.                                                      *)
(* ------------------------------------------------------------------------- *)

let IA_TW_AUX_PRIME_EXISTS =
  let IA_K1_BAD_EIGEN = INTEGRAL_DOMAIN_RULE
   (`!(k:K ring) (c:K) (x:K) (y:K).
          integral_domain k /\ c IN ring_carrier k /\
          x IN ring_carrier k /\ y IN ring_carrier k
          ==> (ring_mul k c (ring_pow k (ring_add k x y) 2) =
               ring_mul k (ring_pow k (ring_add k (ring_1 k) c) 2)
                (ring_mul k x y) <=>
               x = ring_mul k c y \/ y = ring_mul k c x)`) in
  let IA_K1_POW_FIXED = prove
   (`!(G:A group) (a:A) (u:A) (i:num) (j:num).
          a IN group_carrier G /\ u IN group_carrier G /\
          group_pow G (group_conjugation G u (group_pow G a j)) i =
          group_conjugation G u a
          ==> group_pow G a (i * j) = a`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_conjugation G u (group_pow G (a:A) (i * j)) =
      group_conjugation G u a`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`G:A group`; `u:A`] GROUP_HOMOMORPHISM_CONJUGATION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th); GROUP_POW]) THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GROUP_POW_MUL];
      ASM_SIMP_TAC[group_conjugation; GROUP_MUL_LCANCEL; GROUP_MUL_RCANCEL;
                   GROUP_POW; GROUP_INV; GROUP_MUL]]) in
  let IA_K1_BAD_POW = prove
   (`!(k:K ring) (a:K^2^2) (x:K) (y:K) (c:K) (i:num) (j:num).
          field k /\ a IN group_carrier(general_linear_group k) /\
          x IN ring_carrier k /\ y IN ring_carrier k /\ c IN ring_carrier k /\
          ~(c = ring_1 k) /\
          ring_matrix_trace k a = ring_add k x y /\
          ring_matrix_det k a = ring_mul k x y /\
          group_pow (general_linear_group k) a (i * j) = a /\
          (x = ring_mul k c y \/ y = ring_mul k c x)
          ==> ring_mul k (ring_pow k c j)
               (ring_pow k (ring_matrix_trace k
                 (group_pow (general_linear_group k) a j)) 2) =
              ring_mul k (ring_pow k (ring_add k (ring_1 k) (ring_pow k c j)) 2)
               (ring_matrix_det k (group_pow (general_linear_group k) a j))`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN `~(ring_mul k x y = ring_0 (k:K ring))` ASSUME_TAC THENL
     [UNDISCH_TAC `(a:K^2^2) IN group_carrier(general_linear_group k)` THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(x:K = y)` ASSUME_TAC THENL
     [MP_TAC(INTEGRAL_DOMAIN_RULE
       `!(k:K ring) (c:K) (x:K) (y:K).
          integral_domain k /\ c IN ring_carrier k /\
          x IN ring_carrier k /\ y IN ring_carrier k /\
          ~(c = ring_1 k) /\ ~(ring_mul k x y = ring_0 k) /\
          (x = ring_mul k c y \/ y = ring_mul k c x)
          ==> ~(x = y)`) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `a:K^2^2`; `x:K`; `y:K`; `j:num`; `i:num`]
      GENERAL_LINEAR_GROUP_REGULAR_POW_2) THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `ring_pow k (c:K) j`; `ring_pow k (x:K) j`;
                   `ring_pow k (y:K) j`] IA_K1_BAD_EIGEN) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    ASM_SIMP_TAC[RING_MUL_POW]) in
  let IA_K1_CHI_FROBENIUS = prove
   (`!(qb:A ring) (k:K ring) (p:num) (r:num) (v:A->bool) (m:A->bool) (f:A->A).
          ring_char qb = 0 /\ algebraically_closed_field qb /\
          galois_extension(subfield_generated qb {},qb) I /\
          prime p /\ prime r /\ ~(r = p) /\ ring_char k = p /\
          valuation_lies_over qb (v,m) r /\
          is_frobenius_at (subfield_generated qb {},qb) I (v,m) r f
          ==> ring_of_int k (cyclotomic_character qb p f) = ring_of_num k r`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `r:num`]
      VALUATION_LIES_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `r:num`; `v:A->bool`; `m:A->bool`; `r:num`;
                   `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `v:A->bool`; `m:A->bool`; `r:num`; `p:num`;
                   `z:A`; `f:A->A`] QBAR_CYCLOTOMIC_FROBENIUS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `is_frobenius_at (subfield_generated (qb:A ring) {},
        qb) I (v,m) r (f:A->A)` THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      ASM_MESON_TAC[DIVIDES_PRIME_PRIME];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_EQ] THEN
    ASM_REWRITE_TAC[INT_REM_MOD_SELF]) in
  let IA_K1_SEED_QFORM = prove
   (`!(k:K ring) (u:K) (t:K) (a:K) (b:K) (c:K) (e:K).
          field k /\ u IN ring_carrier k /\ t IN ring_carrier k /\
          a IN ring_carrier k /\ b IN ring_carrier k /\
          c IN ring_carrier k /\ e IN ring_carrier k /\
          ~(u = ring_0 k) /\ ~(t = ring_0 k)
          ==> (ring_mul k t
                (ring_pow k (ring_matrix_trace k (ring_matrix_mul k
                  (ring_mat2 u (ring_0 k) (ring_0 k) (ring_mul k t u))
                  (ring_mat2 a b c e))) 2) =
               ring_mul k (ring_pow k (ring_add k (ring_1 k) t) 2)
                (ring_matrix_det k (ring_matrix_mul k
                  (ring_mat2 u (ring_0 k) (ring_0 k) (ring_mul k t u))
                  (ring_mat2 a b c e))) <=>
               ring_pow k (ring_add k a (ring_mul k t e)) 2 =
               ring_mul k (ring_pow k (ring_add k (ring_1 k) t) 2)
                (ring_sub k (ring_mul k a e) (ring_mul k b c)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_MUL;
                 RING_ADD] THEN
    let hyps = [`integral_domain(k:K ring)`; `(u:K) IN ring_carrier k`;
      `(t:K) IN ring_carrier k`; `(a:K) IN ring_carrier k`;
      `(b:K) IN ring_carrier k`; `(c:K) IN ring_carrier k`;
      `(e:K) IN ring_carrier k`] in
    W(fun (asl,w) ->
      let e1,e2 = dest_iff w in
      let w' = mk_iff(e1,mk_disj(`(t:K) = ring_0 k`,
                                 mk_disj(`(u:K) = ring_0 k`,e2))) in
      let tm = mk_imp(list_mk_conj hyps,w') in
      let th = INTEGRAL_DOMAIN_RULE(list_mk_forall(frees tm,tm)) in
      MP_TAC(SPEC_ALL th) THEN ASM_REWRITE_TAC[])) in
  let IA_K1_SEED_ROOTS = prove
   (`!(k:K ring) (a:K) (b:K) (c:K) (e:K) (t1:K) (t2:K) (t3:K).
          integral_domain k /\ ~(ring_of_num k 2 = ring_0 k) /\
          a IN ring_carrier k /\ b IN ring_carrier k /\
          c IN ring_carrier k /\ e IN ring_carrier k /\
          t1 IN ring_carrier k /\ t2 IN ring_carrier k /\
          t3 IN ring_carrier k /\
          ~(t1 = t2) /\ ~(t1 = t3) /\ ~(t2 = t3) /\
          ring_pow k (ring_add k a (ring_mul k t1 e)) 2 =
          ring_mul k (ring_pow k (ring_add k (ring_1 k) t1) 2)
           (ring_sub k (ring_mul k a e) (ring_mul k b c)) /\
          ring_pow k (ring_add k a (ring_mul k t2 e)) 2 =
          ring_mul k (ring_pow k (ring_add k (ring_1 k) t2) 2)
           (ring_sub k (ring_mul k a e) (ring_mul k b c)) /\
          ring_pow k (ring_add k a (ring_mul k t3 e)) 2 =
          ring_mul k (ring_pow k (ring_add k (ring_1 k) t3) 2)
           (ring_sub k (ring_mul k a e) (ring_mul k b c))
          ==> a = e /\ ring_mul k b c = ring_0 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
    W(fun (asl,w) ->
      let hyps = filter (fun t -> not(is_neg t)) (map (concl o snd) asl) in
      let cl = list_mk_disj [`(t1:K) = t2`; `(t1:K) = t3`; `(t2:K) = t3`;
                             `ring_of_num (k:K ring) 2 = ring_0 k`; w] in
      let tm = mk_imp(list_mk_conj hyps,cl) in
      MP_TAC(SPEC_ALL(INTEGRAL_DOMAIN_RULE(list_mk_forall(frees tm,tm)))) THEN
      ASM_REWRITE_TAC[])) in
  let IA_K1_GOOD_FROB = prove
   (`!(k:K ring) (a:K^2^2) (u:K^2^2) (x:K) (y:K) (c:K) (i:num) (j:num).
          field k /\
          a IN group_carrier(general_linear_group k) /\
          u IN group_carrier(general_linear_group k) /\
          x IN ring_carrier k /\ y IN ring_carrier k /\ c IN ring_carrier k /\
          ring_matrix_trace k a = ring_add k x y /\
          ring_matrix_det k a = ring_mul k x y /\
          group_pow (general_linear_group k)
           (group_conjugation (general_linear_group k) u
             (group_pow (general_linear_group k) a j)) i =
          group_conjugation (general_linear_group k) u a /\
          ~(ring_pow k c j = ring_1 k) /\
          ~(ring_mul k (ring_pow k c j)
             (ring_pow k (ring_matrix_trace k
               (group_conjugation (general_linear_group k) u
                 (group_pow (general_linear_group k) a j))) 2) =
            ring_mul k (ring_pow k (ring_add k (ring_1 k) (ring_pow k c j)) 2)
             (ring_matrix_det k
               (group_conjugation (general_linear_group k) u
                 (group_pow (general_linear_group k) a j))))
          ==> ~(ring_mul k c (ring_pow k (ring_matrix_trace k a) 2) =
                ring_mul k (ring_pow k (ring_add k (ring_1 k) c) 2)
                 (ring_matrix_det k a))`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `~(c:K = ring_1 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[RING_POW_ONE]) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow (general_linear_group k) (a:K^2^2) (i * j) = a`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IA_K1_POW_FIXED THEN EXISTS_TAC `u:K^2^2` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_trace k (group_conjugation (general_linear_group k) u
        (group_pow (general_linear_group k) a j)) =
      ring_matrix_trace k (group_pow (general_linear_group k) (a:K^2^2) j) /\
      ring_matrix_det k (group_conjugation (general_linear_group k) u
        (group_pow (general_linear_group k) a j)) =
      ring_matrix_det k (group_pow (general_linear_group k) (a:K^2^2) j)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MP_TAC(ISPECL [`k:K ring`; `general_linear_group(k:K ring):(K^2^2)group`;
        `\x:K^2^2. x`; `u:K^2^2`;
        `group_pow (general_linear_group k) (a:K^2^2) j`]
        GENERAL_LINEAR_GROUP_HOMOMORPHISM_CONJUGATE_TRACE_DET) THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; GROUP_POW; GROUP_INV; GROUP_MUL;
                   group_conjugation; GROUP_MUL_ASSOC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IA_K1_BAD_EIGEN; FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `a:K^2^2`; `x:K`; `y:K`; `c:K`; `i:num`; `j:num`]
      IA_K1_BAD_POW) THEN
    ASM_REWRITE_TAC[]) in
  let IA_K1_CHEB = prove
   (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool)
      (p:num) (T':num->bool) (s:A->A).
       ring_char qb = 0 /\ algebraically_closed_field qb /\
       galois_extension(subfield_generated qb {},qb) I /\
       prime p /\ ring_char k = p /\ FINITE Sg /\ FINITE T' /\
       residual_galois_rep (subfield_generated qb {},qb) I k rb /\
       s IN group_carrier(galois_group(subfield_generated qb {},qb) I)
       ==> ?r v m f c0 i j.
             prime r /\ ~(r IN T') /\ ~(r = p) /\
             ~(ideal_generated
                (ring_of_integers (subfield_generated qb {}))
                {ring_of_num qb r} IN Sg) /\
             galois_rep_unramified_at (subfield_generated qb {},qb)
               I (general_linear_group k) rb r /\
             valuation_lies_over qb (v,m) r /\
             is_frobenius_at (subfield_generated qb {},qb) I
               (v,m) r f /\
             f IN group_carrier
                   (galois_group(subfield_generated qb {},qb) I) /\
             c0 IN group_carrier
                    (galois_group(subfield_generated qb {},qb) I) /\
             rb s = group_conjugation (general_linear_group k) (rb c0)
                      (group_pow (general_linear_group k) (rb f) j) /\
             group_pow (general_linear_group k) (rb s) i =
             group_conjugation (general_linear_group k) (rb c0) (rb f) /\
             ring_of_int k (cyclotomic_character qb p s) =
             ring_pow k (ring_of_int k (cyclotomic_character qb p f)) j`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
      SIMP_TAC[field_extension];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `p:num`]
      CYCLOTOMIC_CHARACTER_MOD_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `p:num`]
      CYCLOTOMIC_CHARACTER_MOD_FINITE_LEVEL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[galois_rep_finite_level] THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:A->bool` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `residual_galois_rep (subfield_generated qb {},qb) I
      (k:K ring) (rb:(A->A)->K^2^2)` THEN
    REWRITE_TAC[residual_galois_rep; galois_rep_finite_level] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `s2:A->bool` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                   `qb:A ring`; `(s1 UNION s2):A->bool`]
      FINITE_GALOIS_SUBFIELDS_FINITE) THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`qb:A ring`; `e:A->bool`; `s:A->A`;
     `(p:num) INSERT (T' UNION
        {t | prime t /\
             ideal_generated (ring_of_integers(subfield_generated (qb:A ring)
               {})) {ring_of_num qb t} IN Sg})`]
     FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ_UNCOND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_UNION] THEN
      MATCH_MP_TAC FINITE_PRIMES_IDEAL_GENERATED_IN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; IN_UNION; IN_ELIM_THM; LEFT_IMP_EXISTS_THM;
                TAUT `~(a \/ b) <=> ~a /\ ~b`] THEN
    MAP_EVERY X_GEN_TAC [`r:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                         `c0:A->A`; `j:num`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(f:A->A) IN
                  group_carrier(galois_group(subfield_generated (qb:A
      ring) {},qb) (I:A->A))` ASSUME_TAC THENL
     [UNDISCH_TAC `is_frobenius_at
                   (subfield_generated (qb:A ring) {},qb)
       I (v,m) r (f:A->A)` THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`r:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                          `c0:A->A`; `i:num`; `j:num`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_FIXED_SUBFIELD THEN
      EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        free_in `s2:A->bool` (concl th) && is_forall (concl th))) THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    CONJ_TAC THENL
    [TRANS_TAC EQ_TRANS
     `(rb:(A->A)->K^2^2)
      (group_conjugation
       (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A)) c0
       (group_pow (galois_group(subfield_generated (qb:A ring) {},qb)
                   (I:A->A)) f j))` THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC (ISPECL
                     [`subfield_generated (qb:A ring) {}`; `qb:A ring`;
                      `I:A->A`; `general_linear_group(k:K ring):(K^2^2)group`;
                      `rb:(A->A)->K^2^2`; `s2:A->bool`]
                     GALOIS_REP_FIXED_SET_AGREE) THEN
       ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW] THEN ASM_SMT_TAC[SUBSET];
       MP_TAC(ASSUME `group_homomorphism
                      (galois_group(subfield_generated (qb:A ring) {},
                                    qb) (I:A->A), general_linear_group
                       (k:K ring)) (rb:(A->A)->K^2^2)`) THEN
       DISCH_THEN(fun th ->
                  ASM_SIMP_TAC(map BETA_RULE
                               [MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                                MATCH_MP GROUP_HOMOMORPHISM_INV th;
                                MATCH_MP GROUP_HOMOMORPHISM_POW th] @
                               [group_conjugation; GROUP_MUL; GROUP_INV;
                                GROUP_POW]))];
     ALL_TAC] THEN
    CONJ_TAC THENL
    [TRANS_TAC EQ_TRANS
     `(rb:(A->A)->K^2^2)
      (group_pow (galois_group(subfield_generated (qb:A ring) {},qb)
                  (I:A->A)) s i)` THEN
     CONJ_TAC THENL [MP_TAC(ASSUME
                            `group_homomorphism
                             (galois_group(subfield_generated (qb:A ring)
                                           {},qb) (I:A->A),
                              general_linear_group (k:K ring))
                             (rb:(A->A)->K^2^2)`) THEN
                     DISCH_THEN(fun th ->
                                ASM_SIMP_TAC(map BETA_RULE
                                             [MATCH_MP GROUP_HOMOMORPHISM_MUL
                                              th;
                                              MATCH_MP GROUP_HOMOMORPHISM_INV
                                              th;
                                              MATCH_MP GROUP_HOMOMORPHISM_POW
                                              th] @ [group_conjugation;
                                                     GROUP_MUL; GROUP_INV;
                                                     GROUP_POW])); ALL_TAC] THEN
     TRANS_TAC EQ_TRANS
       `(rb:(A->A)->K^2^2)
        (group_conjugation
         (galois_group(subfield_generated (qb:A ring) {},qb)
          (I:A->A)) c0 f)` THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC (ISPECL
                     [`subfield_generated (qb:A ring) {}`; `qb:A ring`;
                      `I:A->A`; `general_linear_group(k:K ring):(K^2^2)group`;
                      `rb:(A->A)->K^2^2`; `s2:A->bool`]
                     GALOIS_REP_FIXED_SET_AGREE) THEN
       ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW] THEN ASM_SMT_TAC[SUBSET];
       MP_TAC(ASSUME `group_homomorphism
                      (galois_group(subfield_generated (qb:A ring) {},
                                    qb) (I:A->A), general_linear_group
                       (k:K ring)) (rb:(A->A)->K^2^2)`) THEN
       DISCH_THEN(fun th ->
                  ASM_SIMP_TAC(map BETA_RULE
                               [MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                                MATCH_MP GROUP_HOMOMORPHISM_INV th;
                                MATCH_MP GROUP_HOMOMORPHISM_POW th] @
                               [group_conjugation; GROUP_MUL; GROUP_INV;
                                GROUP_POW]))];
     ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
      `ring_of_int (k:K ring)
       (cyclotomic_character (qb:A ring) p
        (group_conjugation
         (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A))
         c0 (group_pow (galois_group(subfield_generated (qb:A ring) {},
                                     qb) (I:A->A)) f j)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC (BETA_RULE(ISPECL
                              [`subfield_generated (qb:A ring) {}`;
                               `qb:A ring`; `I:A->A`;
                               `unit_group(k:K ring):K group`;
                               `\g:A->A. ring_of_int (k:K ring)
                                (cyclotomic_character (qb:A ring) p g)`;
                               `s1:A->bool`] GALOIS_REP_FIXED_SET_AGREE)) THEN
      ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW] THEN ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
      `group_conjugation (unit_group (k:K ring))
       (ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p c0))
       (group_pow (unit_group k)
        (ring_of_int (k:K ring) (cyclotomic_character (qb:A ring) p f)) j)` THEN
    CONJ_TAC THENL [MP_TAC(ASSUME `group_homomorphism
       (galois_group(subfield_generated (qb:A ring) {},qb) (I:A->A),
        unit_group (k:K ring))
       (\g:A->A. ring_of_int k (cyclotomic_character (qb:A ring) p g))`) THEN
     DISCH_THEN(fun th -> ASM_SIMP_TAC(map BETA_RULE
       [MATCH_MP GROUP_HOMOMORPHISM_MUL th; MATCH_MP GROUP_HOMOMORPHISM_INV th;
        MATCH_MP GROUP_HOMOMORPHISM_POW th] @
       [group_conjugation; GROUP_MUL; GROUP_INV; GROUP_POW])); ALL_TAC] THEN
    MP_TAC(ASSUME `group_homomorphism
                   (galois_group(subfield_generated (qb:A ring) {},qb)
                    (I:A->A), unit_group (k:K ring))
                   (\g:A->A. ring_of_int k
                    (cyclotomic_character (qb:A ring) p g))`) THEN
    DISCH_THEN(ASSUME_TAC o BETA_RULE o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
    MP_TAC(ISPECL [`unit_group(k:K ring)`;
                   `ring_of_int (k:K ring)
                    (cyclotomic_character (qb:A ring) p c0)`;
                   `group_pow (unit_group k)
                    (ring_of_int (k:K ring)
                     (cyclotomic_character (qb:A ring) p f)) j`]
           ABELIAN_GROUP_CONJUGATION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; GROUP_POW]; DISCH_THEN
                    SUBST1_TAC THEN REWRITE_TAC[UNIT_GROUP_POW]]) in
  let IA_K1_PRIME_FROM_SEED = prove
   (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool)
      (p:num) (T':num->bool) (s:A->A).
       ring_char qb = 0 /\ algebraically_closed_field qb /\
       galois_extension(subfield_generated qb {},qb) I /\
       prime p /\ ring_char k = p /\ FINITE Sg /\ FINITE T' /\
       residual_galois_rep (subfield_generated qb {},qb) I k rb /\
       (!g. g IN group_carrier(galois_group(subfield_generated qb
                                            {},qb) I)
            ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                      ring_matrix_trace k (rb g) = ring_add k x y /\
                      ring_matrix_det k (rb g) = ring_mul k x y) /\
       s IN group_carrier(galois_group(subfield_generated qb
                                       {},qb) I) /\
       ~(ring_of_int k (cyclotomic_character qb p s) = ring_1 k) /\
       ~(ring_mul k (ring_of_int k (cyclotomic_character qb p s))
         (ring_pow k (ring_matrix_trace k (rb s)) 2) =
         ring_mul k (ring_pow k
                     (ring_add k (ring_1 k)
                      (ring_of_int k (cyclotomic_character qb p s))) 2)
          (ring_matrix_det k (rb s)))
       ==> ?r. prime r /\ ~(r IN T') /\ ~((r == 1) (mod p)) /\
               ~(ideal_generated
                  (ring_of_integers (subfield_generated qb {}))
                  {ring_of_num qb r} IN Sg) /\
               galois_rep_unramified_at (subfield_generated qb {},qb)
                I (general_linear_group k) rb r /\
               (!(v:A->bool) (m:A->bool) (f:A->A).
                   valuation_lies_over qb (v,m) r /\
                   is_frobenius_at (subfield_generated qb {},qb) I
                     (v,m) r f
                   ==> ~(ring_mul k (ring_of_num k r)
                          (ring_pow k (ring_matrix_trace k (rb f)) 2) =
                         ring_mul k (ring_pow k (ring_of_num k (r + 1)) 2)
                          (ring_matrix_det k (rb f))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:K ring) /\
                  group_homomorphism(galois_group(subfield_generated (qb:A ring)
                                                  {},qb) (I:A->A),
                                     general_linear_group k)
      (rb:(A->A)->K^2^2)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[residual_galois_rep]; ALL_TAC] THEN
    SUBGOAL_THEN `!g:A->A. g IN
                  group_carrier(galois_group(subfield_generated (qb:A ring)
                                             {},qb) (I:A->A)) ==>
      (rb:(A->A)->K^2^2) g IN group_carrier(general_linear_group (k:K ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(galois_group(subfield_generated
                                                   (qb:A ring) {},qb)
                                      (I:A->A),general_linear_group (k:K ring))
        (rb:(A->A)->K^2^2)` THEN
      SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`;
      `Sg:(A->bool)->bool`; `p:num`; `T':num->bool`; `s:A->A`] IA_K1_CHEB) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`r:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                         `c0:A->A`; `i:num`; `j:num`] THEN
    STRIP_TAC THEN EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_of_int (k:K ring)
                  (cyclotomic_character (qb:A ring) p f) =
                  ring_of_num k r` ASSUME_TAC THENL
     [MATCH_MP_TAC IA_K1_CHI_FROBENIUS THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o check (is_exists o concl) o
      C MATCH_MP (ASSUME
                  `(f:A->A) IN group_carrier(galois_group(subfield_generated
                                                          (qb:A ring) {},qb)
                                             (I:A->A))`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:K` (X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(rb:(A->A)->K^2^2) s`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ring_of_int (k:K ring) (cyclotomic_character (qb:A ring)
        p s)`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ring_of_int (k:K ring) (cyclotomic_character (qb:A ring)
        p f)`)) THEN
    SUBGOAL_THEN
     `~(ring_mul k (ring_of_num k r)
         (ring_pow k (ring_matrix_trace k ((rb:(A->A)->K^2^2) f)) 2) =
        ring_mul k (ring_pow k
                    (ring_add k (ring_1 k) (ring_of_num (k:K ring) r))
         2) (ring_matrix_det k (rb f)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IA_K1_GOOD_FROB THEN
      MAP_EVERY EXISTS_TAC [`(rb:(A->A)->K^2^2) c0`; `x:K`; `y:K`; `i:num`;
                            `j:num`] THEN
      ASM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num (k:K ring) (r + 1) =
                  ring_add k (ring_1 k) (ring_of_num k r)` ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
      MATCH_MP_TAC RING_ADD_SYM THEN REWRITE_TAC[RING_OF_NUM; RING_1];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(ring_pow (k:K ring) (ring_of_num k r) j = ring_1 k)` THEN
      SUBGOAL_THEN `ring_of_num (k:K ring) r = ring_1 k` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ];
        REWRITE_TAC[RING_POW_ONE]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v':A->bool`; `m':A->bool`; `f':A->A`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `general_linear_group(k:K ring):(K^2^2)group`;
                   `rb:(A->A)->K^2^2`; `r:num`; `v:A->bool`; `m:A->bool`;
                   `v':A->bool`; `m':A->bool`; `f:A->A`; `f':A->A`]
      GALOIS_REP_FROBENIUS_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`;
                   `galois_group(subfield_generated (qb:A ring) {},qb)
                    (I:A->A)`; `rb:(A->A)->K^2^2`; `t:A->A`; `f:A->A`]
      GENERAL_LINEAR_GROUP_HOMOMORPHISM_CONJUGATE_TRACE_DET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GALOIS_GROUP; o_ASSOC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]) in
  let IA_K1_SEED_GEN = prove
   (`!(qb:A ring) (k:K ring) (p:num).
          ring_char qb = 0 /\ algebraically_closed_field qb /\
          galois_extension(subfield_generated qb {},qb) I /\
          prime p /\ ring_char k = p
          ==> ?g. g IN group_carrier(galois_group(subfield_generated qb
                                       {},qb) (I:A->A)) /\
                  (!i. 0 < i /\ i < p - 1
                       ==> ~(ring_pow k (ring_of_int k
                               (cyclotomic_character qb p g)) i = ring_1 k)) /\
                  (!h. h IN group_carrier(galois_group(subfield_generated qb
                                            {},qb) (I:A->A))
                       ==> ?m. ring_of_int k (cyclotomic_character qb p h) =
                               ring_pow k (ring_of_int k
                                 (cyclotomic_character qb p g)) m)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`; `z:A`]
      CYCLOTOMIC_CHARACTER_EPIMORPHISM) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; PRIME_IMP_NZ;
                 UNIT_GROUP_INTEGER_MOD_RING; group_epimorphism] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `p:num` PRIMITIVE_ROOT_MODULO_PRIME) THEN
    ASM_REWRITE_TAC[IN_NUMSEG] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `coprime(x:num,p)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`p:num`; `x:num`] PRIMITIVE_ROOT_IMP_COPRIME) THEN
      ASM_SIMP_TAC[PHI_PRIME; PRIME_IMP_NZ] THEN MESON_TAC[COPRIME_SYM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&x:int) IN IMAGE (cyclotomic_character (qb:A ring) p)
        (group_carrier(galois_group(subfield_generated qb {},qb)
                       (I:A->A)))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->A` (STRIP_ASSUME_TAC o GSYM)) THEN
    EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM RING_OF_NUM_EXP; GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[ORDER_DIVIDES] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      X_GEN_TAC `h:A->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `cyclotomic_character (qb:A ring) p h IN
                    IMAGE (&) {a | a < p /\ coprime(a,p)}` MP_TAC THENL
       [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`p:num`; `x:num`; `a:num`]
        PRIMITIVE_ROOT_SURJECTIVE_ALT) THEN
      ASM_SIMP_TAC[PHI_PRIME] THEN
      DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; GSYM RING_OF_NUM_EXP;
                      RING_OF_NUM_EQ]]) in
  let IA_K1_SEED_COMM = prove
   (`!(k:K ring) (x:K^2^2) (y:K^2^2).
          ring_matrix k x /\ ring_matrix k y /\
          x$1$1 = x$2$2 /\ y$1$1 = y$2$2 /\
          (ring_matrix_mul k x y)$1$1 = (ring_matrix_mul k x y)$2$2
          ==> ring_matrix_mul k x y = ring_matrix_mul k y x /\
              ring_mul k (x$1$2) (y$2$1) = ring_mul k (x$2$1) (y$1$2)`,
    REPEAT GEN_TAC THEN
    MAP_EVERY (fun t -> SUBST1_TAC(ISPEC t RING_MAT2_EXPAND))
     [`x:K^2^2`; `y:K^2^2`] THEN
    REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
    STRIP_TAC THEN POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT; RING_MAT2_EQ] THEN
    W(fun (asl,w) ->
      let hyps = filter (fun t -> not(is_neg t))
                   (map (concl o snd) asl) in
      let tm = mk_imp(list_mk_conj hyps,w) in
      MP_TAC(SPEC_ALL(RING_RULE(list_mk_forall(frees tm,tm)))) THEN
      ASM_REWRITE_TAC[])) in
  let IA_K1_SEED_DIAG =
    let IA_K1_EIGEN_INDEP = prove
     (`!(a:A ring) (m:A^2^2) (v:A^2) (w:A^2) c d.
            field a /\ ring_matrix a m /\
            ring_vector a v /\ ~(v = lambda i. ring_0 a) /\
            ring_vector a w /\ ~(w = lambda i. ring_0 a) /\
            c IN ring_carrier a /\ d IN ring_carrier a /\ ~(c = d) /\
            ring_matrix_vector_mul a m v = (lambda i. ring_mul a c (v$i)) /\
            ring_matrix_vector_mul a m w = (lambda i. ring_mul a d (w$i))
            ==> ~(ring_mul a (v$1) (w$2) = ring_mul a (v$2) (w$1))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
      MP_TAC(ISPECL [`a:A ring`; `m:A^2^2`; `v:A^2`]
             RING_MATRIX_VECTOR_MUL_2) THEN
      MP_TAC(ISPECL [`a:A ring`; `m:A^2^2`; `w:A^2`]
             RING_MATRIX_VECTOR_MUL_2) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
        GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
          concl th = `ring_matrix a (m:A^2^2)`)) THEN
      MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
          GEN_REWRITE_RULE I [RING_VECTOR_2] o check (fun th -> concl th = t)))
       [`ring_vector a (v:A^2)`; `ring_vector a (w:A^2)`] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN REPEAT STRIP_TAC THEN
      MAP_EVERY (fun t ->
        UNDISCH_TAC (subst [t,`u:A^2`] `~(u:A^2 = lambda i. ring_0 a)`))
       [`v:A^2`; `w:A^2`] THEN
      REWRITE_TAC[RING_VECTOR_2_EQ] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      MAP_EVERY ABBREV_TAC
       [`m11 = (m:A^2^2)$1$1`; `m12 = (m:A^2^2)$1$2`; `m21 = (m:A^2^2)$2$1`;
        `m22 = (m:A^2^2)$2$2`; `p1 = (v:A^2)$1`; `p2 = (v:A^2)$2`;
        `q1 = (w:A^2)$1`; `q2 = (w:A^2)$2`] THEN
      SUBGOAL_THEN
       `ring_mul a (ring_sub a c d) (ring_mul a p1 q1) = ring_0 a /\
        ring_mul a (ring_sub a c d) (ring_mul a p1 q2) = ring_0 a /\
        ring_mul a (ring_sub a c d) (ring_mul a p2 q1) = ring_0 a /\
        ring_mul a (ring_sub a c d) (ring_mul a p2 (q2:A)) = ring_0 a`
      MP_TAC THENL
       [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          not(can (find_term (fun t -> is_const t &&
            mem (fst(dest_const t)) ["$"; "ring_matrix_vector_mul"]))
              (concl th)) &&
          not(is_var(rhs(concl th)))))) THEN
        REPEAT(FIRST_X_ASSUM(MP_TAC o check mat2_carrier_mem)) THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
        REPEAT(FIRST_X_ASSUM(MP_TAC o check mat2_carrier_mem)) THEN
        CONV_TAC RING_RULE;
        ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_MUL;
                   RING_SUB_EQ_0] THEN
      SMT_TAC[]) in
    let IA_K1_DIAG2 = prove
     (`!(a:A ring) (m:A^2^2) x y.
            field a /\ ring_matrix a m /\
            x IN ring_carrier a /\ y IN ring_carrier a /\ ~(x = y) /\
            ring_matrix_trace a m = ring_add a x y /\
            ring_matrix_det a m = ring_mul a x y
            ==> ?c. c IN group_carrier(general_linear_group a) /\
                    ring_matrix_mul a c
                      (ring_matrix_mul a m (ring_matrix_inv a c)) =
                    ring_mat2 x (ring_0 a) (ring_0 a) y`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`a:A ring`; `m:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
        GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
          concl th = `ring_matrix a (m:A^2^2)`)) THEN
      ABBREV_TAC `n = ring_mat2 ((m:A^2^2)$1$1) (m$2$1) (m$1$2) (m$2$2)` THEN
      SUBGOAL_THEN
       `ring_matrix a (n:A^2^2) /\
        n$1$1 = (m:A^2^2)$1$1 /\ n$1$2 = m$2$1 /\ n$2$1 = m$1$2 /\
        n$2$2 = m$2$2`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "n" THEN
        ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_COMPONENT];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`a:A ring`; `n:A^2^2`; `x:A`]
             RING_MATRIX_2_EIGENVECTOR) THEN
      MP_TAC(ISPECL [`a:A ring`; `n:A^2^2`; `y:A`]
             RING_MATRIX_2_EIGENVECTOR) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul a (ring_sub a x ((m:A^2^2)$1$1)) (ring_sub a x (m$2$2)) =
        ring_mul a (m$2$1) (m$1$2) /\
        ring_mul a (ring_sub a y ((m:A^2^2)$1$1)) (ring_sub a y (m$2$2)) =
        ring_mul a (m$2$1) (m$1$2)`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ring_add a ((m:A^2^2)$1$1) (m$2$2) = ring_add a x y /\
          ring_sub a (ring_mul a (m$1$1) (m$2$2)) (ring_mul a (m$1$2) (m$2$1)) =
          ring_mul a x (y:A)`
        MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        MAP_EVERY (fun t -> UNDISCH_TAC
                   (subst [t,`z:A`] `(z:A) IN ring_carrier a`))
         [`(m:A^2^2)$1$1`; `(m:A^2^2)$1$2`; `(m:A^2^2)$2$1`; `(m:A^2^2)$2$2`;
          `x:A`; `y:A`] THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
        ASM_REWRITE_TAC[]] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `v:A^2` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`a:A ring`; `n:A^2^2`; `v:A^2`; `w:A^2`; `x:A`; `y:A`]
        IA_K1_EIGEN_INDEP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`a:A ring`; `n:A^2^2`; `v:A^2`]
             RING_MATRIX_VECTOR_MUL_2) THEN
      MP_TAC(ISPECL [`a:A ring`; `n:A^2^2`; `w:A^2`]
             RING_MATRIX_VECTOR_MUL_2) THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN REPEAT STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[RING_VECTOR_2]) THEN
      EXISTS_TAC `ring_mat2 ((v:A^2)$1) (v$2) ((w:A^2)$1) (w$2)` THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
        ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; FIELD_UNIT; RING_SUB; RING_MUL;
                     RING_SUB_EQ_0];
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC] THEN
      ABBREV_TAC `c = ring_mat2 ((v:A^2)$1) (v$2) ((w:A^2)$1) (w$2)` THEN
      SUBGOAL_THEN
       `ring_matrix_mul a c (m:A^2^2) =
        ring_matrix_mul a (ring_mat2 x (ring_0 a) (ring_0 a) y) c`
      ASSUME_TAC THENL
       [EXPAND_TAC "c" THEN SUBST1_TAC(ISPEC `m:A^2^2` RING_MAT2_EXPAND) THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_COMPONENT] THEN
        REWRITE_TAC[RING_MAT2_EQ] THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO;
                     RING_MUL] THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY (fun t -> UNDISCH_TAC
                   (subst [t,`z:A`] `(z:A) IN ring_carrier a`))
         [`(m:A^2^2)$1$1`; `(m:A^2^2)$1$2`; `(m:A^2^2)$2$1`;
          `(m:A^2^2)$2$2`] THEN
        UNDISCH_TAC `(v:A^2)$1 IN ring_carrier a /\ v$2 IN ring_carrier a` THEN
        UNDISCH_TAC `(w:A^2)$1 IN ring_carrier a /\ w$2 IN ring_carrier a` THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV] THEN
      ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
                   RING_MATRIX_MAT2;
                   RING_0; RING_MATRIX_MUL_RINV; RING_MATRIX_MUL_RID]) in
    prove
     (`!(k:K ring) (a:K^2^2) (w:K) (x:K) (y:K).
            field k /\ a IN group_carrier(general_linear_group k) /\
            w IN ring_carrier k /\ ~(w = ring_1 k) /\
            x IN ring_carrier k /\ y IN ring_carrier k /\
            ring_matrix_trace k a = ring_add k x y /\
            ring_matrix_det k a = ring_mul k x y /\
            ring_mul k w (ring_pow k (ring_matrix_trace k a) 2) =
            ring_mul k (ring_pow k (ring_add k (ring_1 k) w) 2)
             (ring_matrix_det k a)
            ==> ?c u. c IN group_carrier(general_linear_group k) /\
                      u IN ring_carrier k /\ ~(u = ring_0 k) /\
                      group_conjugation (general_linear_group k) c a =
                      ring_mat2 u (ring_0 k) (ring_0 k) (ring_mul k w u)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
      SUBGOAL_THEN
       `?u. u IN ring_carrier k /\
            ring_matrix_trace k (a:K^2^2) = ring_add k u (ring_mul k w u) /\
            ring_matrix_det k a = ring_mul k u (ring_mul k w u)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:K ring`; `w:K`; `x:K`; `y:K`] IA_K1_BAD_EIGEN) THEN
        UNDISCH_TAC
         `ring_mul k w (ring_pow k (ring_matrix_trace k (a:K^2^2)) 2) =
          ring_mul k (ring_pow k (ring_add k (ring_1 k) w) 2)
           (ring_matrix_det k a)` THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THENL
         [EXISTS_TAC `y:K` THEN ASM_REWRITE_TAC[] THEN
          ASM_MESON_TAC[RING_ADD_SYM; RING_MUL_SYM; RING_MUL];
          EXISTS_TAC `x:K` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> let t = concl th in
        is_eq t && (free_in `x:K` t || free_in `y:K` t)))) THEN
      SUBGOAL_THEN `ring_matrix k (a:K^2^2) /\
                    ring_unit k (ring_matrix_det k a)` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(a:K^2^2) IN group_carrier(general_linear_group k)` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(u:K = ring_0 k)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `ring_unit k (ring_matrix_det k (a:K^2^2))` THEN
        ASM_SIMP_TAC[FIELD_UNIT; RING_MUL_LZERO; RING_MUL_RZERO;
                     RING_MUL; RING_0];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; `a:K^2^2`; `u:K`; `ring_mul k w u:K`]
        IA_K1_DIAG2) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL] THEN
        MP_TAC(INTEGRAL_DOMAIN_RULE
         `!k:K ring u w. integral_domain k /\ u IN ring_carrier k /\
                         w IN ring_carrier k
                         ==> (u = ring_mul k w u <=>
                              u = ring_0 k \/ w = ring_1 k)`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:K^2^2` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`c:K^2^2`; `u:K`] THEN
      ASM_REWRITE_TAC[group_conjugation; GENERAL_LINEAR_GROUP]) in
  let IA_K1_SEED_EQN = prove
   (`!(G:H group) (k:K ring) (rb:H->K^2^2) (chi:H->K) (g:H) (c:K^2^2) (u:K).
          field k /\
          group_homomorphism(G,general_linear_group k) rb /\
          group_homomorphism(G,unit_group k) chi /\
          g IN group_carrier G /\
          c IN group_carrier(general_linear_group k) /\
          u IN ring_carrier k /\ ~(u = ring_0 k) /\
          group_conjugation (general_linear_group k) c (rb g) =
          ring_mat2 u (ring_0 k) (ring_0 k) (ring_mul k (chi g) u) /\
          (!h. h IN group_carrier G /\ ~(chi h = ring_1 k)
               ==> ring_mul k (chi h)
                    (ring_pow k (ring_matrix_trace k (rb h)) 2) =
                   ring_mul k (ring_pow k (ring_add k (ring_1 k) (chi h)) 2)
                    (ring_matrix_det k (rb h)))
          ==> !m n. n IN group_carrier G /\ chi n = ring_1 k /\
                    ~(ring_pow k (chi g) m = ring_1 k)
                    ==> let b = group_conjugation (general_linear_group k) c
                                  (rb n) in
                        ring_pow k (ring_add k (b$1$1)
                          (ring_mul k (ring_pow k (chi g) m) (b$2$2))) 2 =
                        ring_mul k (ring_pow k (ring_add k (ring_1 k)
                                     (ring_pow k (chi g) m)) 2)
                         (ring_sub k (ring_mul k (b$1$1) (b$2$2))
                                     (ring_mul k (b$1$2) (b$2$1)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN `!x. x IN group_carrier G
                      ==> (chi:H->K) x IN ring_carrier k /\
                          ~(chi x = ring_0 k)` ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    ABBREV_TAC `w = (chi:H->K) g` THEN
    SUBGOAL_THEN `(w:K) IN ring_carrier (k:K ring) /\ ~(w = ring_0 k)`
      STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `h = group_mul G (group_pow G g m) (n:H)` THEN
    SUBGOAL_THEN `(h:H) IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `(chi:H->K) h = ring_pow k w m` ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN
      FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GROUP_POW;
        MATCH_MP GROUP_HOMOMORPHISM_MUL th; MATCH_MP GROUP_HOMOMORPHISM_POW th;
        UNIT_GROUP; UNIT_GROUP_POW]) o check (fun th ->
          concl th = `group_homomorphism(G,unit_group k) (chi:H->K)`)) THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_homomorphism(G,general_linear_group k)
       (group_conjugation (general_linear_group k) c o (rb:H->K^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group(k:K ring):(K^2^2)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
      ALL_TAC] THEN
    ABBREV_TAC `b = group_conjugation (general_linear_group k) c
                      ((rb:H->K^2^2) n)` THEN
    SUBGOAL_THEN
     `group_conjugation (general_linear_group k) c ((rb:H->K^2^2) h) =
      ring_matrix_mul k
       (ring_mat2 (ring_pow k u m) (ring_0 k) (ring_0 k)
                  (ring_mul k (ring_pow k w m) (ring_pow k u m))) b`
    ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN EXPAND_TAC "b" THEN
      FIRST_ASSUM((fun th ->
        MP_TAC(SPECL [`group_pow G (g:H) m`; `n:H`]
          (REWRITE_RULE[o_THM] (MATCH_MP GROUP_HOMOMORPHISM_MUL th))) THEN
        MP_TAC(SPECL [`g:H`; `m:num`]
          (REWRITE_RULE[o_THM] (MATCH_MP GROUP_HOMOMORPHISM_POW th)))) o
        check (fun th ->
          free_in `group_conjugation (general_linear_group (k:K ring))
                     (c:K^2^2)` (concl th) && is_comb(concl th))) THEN
      ASM_SIMP_TAC[GROUP_POW] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      ASM_SIMP_TAC[RING_MAT2_DIAGONAL_POW; RING_MUL; GENERAL_LINEAR_GROUP;
                   RING_MUL_POW];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:H` o check (is_forall o concl) o
      check (fun th -> free_in `ring_matrix_trace (k:K ring):K^2^2->K`
             (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `general_linear_group(k:K ring):(K^2^2)group`;
                   `\x:K^2^2. x`; `c:K^2^2`; `(rb:H->K^2^2) h`]
      GENERAL_LINEAR_GROUP_HOMOMORPHISM_CONJUGATE_TRACE_DET) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `group_homomorphism(G,general_linear_group k) (rb:H->K^2^2)`)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group k)
       (group_mul (general_linear_group k) c ((rb:H->K^2^2) h))
       (group_inv (general_linear_group k) c) =
      group_conjugation (general_linear_group k) c (rb h)`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_conjugation] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GROUP_INV] THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `group_homomorphism(G,general_linear_group k) (rb:H->K^2^2)`)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix k (b:K^2^2)` MP_TAC THENL
     [EXPAND_TAC "b" THEN
      SUBGOAL_THEN `group_conjugation (general_linear_group k) c
          ((rb:H->K^2^2) n) IN group_carrier(general_linear_group k)` MP_TAC
      THENL
       [MATCH_MP_TAC GROUP_CONJUGATION THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
          `group_homomorphism(G,general_linear_group k) (rb:H->K^2^2)`)) THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[DIMINDEX_2;
      FORALL_1_2_2] (GEN_REWRITE_RULE I [ring_matrix] th))) THEN
    SUBST1_TAC(ISPEC `b:K^2^2` RING_MAT2_EXPAND) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC IA_K1_SEED_QFORM THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]) in
  let IA_K1_SEED_ROOT3 = prove
   (`!(k:K ring) (a:K) (b:K) (c:K) (e:K) (w:K).
          integral_domain k /\
          a IN ring_carrier k /\ b IN ring_carrier k /\
          c IN ring_carrier k /\ e IN ring_carrier k /\
          w IN ring_carrier k /\ ~(w = ring_1 k) /\
          ring_mul k w w = ring_1 k /\
          ring_pow k (ring_add k a (ring_mul k w e)) 2 =
          ring_mul k (ring_pow k (ring_add k (ring_1 k) w) 2)
           (ring_sub k (ring_mul k a e) (ring_mul k b c))
          ==> a = e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    W(fun (asl,w) ->
      let hyps = filter (fun t -> not(is_neg t)) (map (concl o snd) asl) in
      let cl = mk_disj(`(w:K) = ring_1 k`,w) in
      let tm = mk_imp(list_mk_conj hyps,cl) in
      MP_TAC(SPEC_ALL(INTEGRAL_DOMAIN_RULE(list_mk_forall(frees tm,tm)))) THEN
      ASM_REWRITE_TAC[])) in
  let IA_K1_SEED_TRI = prove
   (`!(G:H group) (k:K ring) (rb:H->K^2^2) (c:K^2^2).
          field k /\ group_homomorphism(G,general_linear_group k) rb /\
          c IN group_carrier(general_linear_group k) /\
          (!h. h IN group_carrier G
               ==> (group_conjugation (general_linear_group k) c (rb h))$2$1 =
                   ring_0 k)
          ==> ~(irreducible_group_module k G
                  (free_module k {i | i < dimindex(:2)}) (matrix_action k rb))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`; `rb:H->K^2^2`]
      IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `d = group_inv (general_linear_group k) (c:K^2^2)` THEN
    SUBGOAL_THEN
     `d IN group_carrier(general_linear_group k) /\
      group_mul (general_linear_group k) d c =
      group_id (general_linear_group k):K^2^2`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:K^2^2. x IN group_carrier(general_linear_group k)
                            ==> ring_matrix k x /\
                                ring_unit k (ring_matrix_det k x)`
    ASSUME_TAC THENL [SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `!h. h IN group_carrier G
                      ==> (rb:H->K^2^2) h IN
                        group_carrier(general_linear_group k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,general_linear_group k) (rb:H->K^2^2)`
      THEN SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    ABBREV_TAC `e1:K^2 = lambda i. if i = 1 then ring_1 k else ring_0 k` THEN
    SUBGOAL_THEN `ring_vector k (e1:K^2) /\ e1$1 = ring_1 k /\ e1$2 = ring_0 k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "e1" THEN
      SIMP_TAC[RING_VECTOR_2; LAMBDA_BETA; DIMINDEX_2; ARITH; RING_0; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix k (d:K^2^2) /\ ring_unit k (ring_matrix_det k d)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k (d:K^2^2)`)) THEN
    MP_TAC(ISPECL [`k:K ring`; `d:K^2^2`; `e1:K^2`]
           RING_MATRIX_VECTOR_MUL_2) THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO] THEN
    STRIP_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `ring_matrix_vector_mul k (d:K^2^2) e1`) THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> (p ==> q) ==> F`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
      UNDISCH_TAC `ring_unit k (ring_matrix_det k (d:K^2^2))` THEN
      SUBST1_TAC(ISPEC `d:K^2^2` RING_MAT2_EXPAND) THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MUL_LZERO; RING_MUL_RZERO;
                   RING_SUB_REFL; RING_0; FIELD_UNIT];
      ALL_TAC] THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
    X_GEN_TAC `h:H` THEN DISCH_TAC THEN
    ABBREV_TAC `x = group_conjugation (general_linear_group k) c
                      ((rb:H->K^2^2) h)` THEN
    SUBGOAL_THEN `x IN group_carrier(general_linear_group k) /\
                  ring_matrix k (x:K^2^2) /\ x$2$1 = ring_0 k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN ASM_SIMP_TAC[GROUP_CONJUGATION]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul k ((rb:H->K^2^2) h) d =
                  ring_matrix_mul k d (x:K^2^2)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
      THEN EXPAND_TAC "x" THEN EXPAND_TAC "d" THEN
      REWRITE_TAC[group_conjugation] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k (x:K^2^2)`)) THEN
    SUBGOAL_THEN `ring_matrix_vector_mul k (x:K^2^2) e1 =
                  (lambda i. ring_mul k (x$1$1) (e1$i))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `x:K^2^2`; `e1:K^2`]
        RING_MATRIX_VECTOR_MUL_2) THEN
      ASM_SIMP_TAC[RING_VECTOR_2_EQ; LAMBDA_BETA; DIMINDEX_2; ARITH;
                   RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
                   RING_MUL_LZERO; RING_ADD_LZERO; RING_0; RING_1];
      ALL_TAC] THEN
    REWRITE_TAC[ring_vector_line; IN_ELIM_THM] THEN
    EXISTS_TAC `(x:K^2^2)$1$1` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_VECTOR_MUL_LMUL]) in
  let IA_K1_SEED_DICHOT = prove
   (`!(k:K ring) (P:H->bool) (f:H->K^2^2).
          integral_domain k /\
          (!n. P n ==> f n$1$2 IN ring_carrier k /\ f n$2$1 IN
           ring_carrier k) /\
          (!n n'. P n /\ P n'
                  ==> ring_mul k (f n$1$2) (f n'$2$1) =
                      ring_mul k (f n$2$1) (f n'$1$2)) /\
          (!n. P n ==> ring_mul k (f n$1$2) (f n$2$1) = ring_0 k)
          ==> (!n. P n ==> f n$2$1 = ring_0 k) \/
              (!n. P n ==> f n$1$2 = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `?n1:H. P n1 /\ ~((f:H->K^2^2) n1$1$2 = ring_0 k)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `n1:H` STRIP_ASSUME_TAC) THEN
      DISJ1_TAC THEN X_GEN_TAC `n:H` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(f:H->K^2^2) n1$2$1 = ring_0 k` ASSUME_TAC THENL
       [ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul k ((f:H->K^2^2) n1$1$2) (f n$2$1) = ring_0 k`
      MP_TAC THENL
       [ASM_SMT_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
      ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
      ASM_MESON_TAC[]]) in
  let IA_K1_SEED_TRI2 = prove
   (`!(G:H group) (k:K ring) (rb:H->K^2^2) (c:K^2^2).
          field k /\ group_homomorphism(G,general_linear_group k) rb /\
          c IN group_carrier(general_linear_group k) /\
          (!h. h IN group_carrier G
               ==> (group_conjugation (general_linear_group k) c (rb h))$1$2 =
                   ring_0 k)
          ==> ~(irreducible_group_module k G
                  (free_module k {i | i < dimindex(:2)}) (matrix_action k rb))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `G:H group`; `rb:H->K^2^2`]
      IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `d = group_inv (general_linear_group k) (c:K^2^2)` THEN
    SUBGOAL_THEN
     `d IN group_carrier(general_linear_group k) /\
      group_mul (general_linear_group k) d c =
      group_id (general_linear_group k):K^2^2`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:K^2^2. x IN group_carrier(general_linear_group k)
                            ==> ring_matrix k x /\
                                ring_unit k (ring_matrix_det k x)`
    ASSUME_TAC THENL [SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `!h. h IN group_carrier G
                      ==> (rb:H->K^2^2) h IN
                        group_carrier(general_linear_group k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,general_linear_group k) (rb:H->K^2^2)`
      THEN SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    ABBREV_TAC `e2:K^2 = lambda i. if i = 2 then ring_1 k else ring_0 k` THEN
    SUBGOAL_THEN `ring_vector k (e2:K^2) /\ e2$1 = ring_0 k /\ e2$2 = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "e2" THEN
      SIMP_TAC[RING_VECTOR_2; LAMBDA_BETA; DIMINDEX_2; ARITH; RING_0; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix k (d:K^2^2) /\ ring_unit k (ring_matrix_det k d)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k (d:K^2^2)`)) THEN
    MP_TAC(ISPECL [`k:K ring`; `d:K^2^2`; `e2:K^2`]
           RING_MATRIX_VECTOR_MUL_2) THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_ADD_LZERO] THEN
    STRIP_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `ring_matrix_vector_mul k (d:K^2^2) e2`) THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> (p ==> q) ==> F`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_VECTOR_2; RING_VECTOR_2_EQ] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
      UNDISCH_TAC `ring_unit k (ring_matrix_det k (d:K^2^2))` THEN
      SUBST1_TAC(ISPEC `d:K^2^2` RING_MAT2_EXPAND) THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MUL_LZERO; RING_MUL_RZERO;
                   RING_SUB_REFL; RING_0; FIELD_UNIT];
      ALL_TAC] THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
    X_GEN_TAC `h:H` THEN DISCH_TAC THEN
    ABBREV_TAC `x = group_conjugation (general_linear_group k) c
                      ((rb:H->K^2^2) h)` THEN
    SUBGOAL_THEN `x IN group_carrier(general_linear_group k) /\
                  ring_matrix k (x:K^2^2) /\ x$1$2 = ring_0 k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN ASM_SIMP_TAC[GROUP_CONJUGATION]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul k ((rb:H->K^2^2) h) d =
                  ring_matrix_mul k d (x:K^2^2)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
      THEN EXPAND_TAC "x" THEN EXPAND_TAC "d" THEN
      REWRITE_TAC[group_conjugation] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix k (x:K^2^2)`)) THEN
    SUBGOAL_THEN `ring_matrix_vector_mul k (x:K^2^2) e2 =
                  (lambda i. ring_mul k (x$2$2) (e2$i))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `x:K^2^2`; `e2:K^2`]
        RING_MATRIX_VECTOR_MUL_2) THEN
      ASM_SIMP_TAC[RING_VECTOR_2_EQ; LAMBDA_BETA; DIMINDEX_2; ARITH;
                   RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
                   RING_MUL_LZERO; RING_ADD_LZERO; RING_0; RING_1];
      ALL_TAC] THEN
    REWRITE_TAC[ring_vector_line; IN_ELIM_THM] THEN
    EXISTS_TAC `(x:K^2^2)$2$2` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_VECTOR_MUL_LMUL]) in
  let IA_K1_SEED_EXT = prove
   (`!(G:H group) (k:K ring) (rb:H->K^2^2) (chi:H->K) (g:H) (c:K^2^2) (u:K).
          field k /\
          group_homomorphism(G,general_linear_group k) rb /\
          group_homomorphism(G,unit_group k) chi /\
          g IN group_carrier G /\
          c IN group_carrier(general_linear_group k) /\
          u IN ring_carrier k /\
          group_conjugation (general_linear_group k) c (rb g) =
          ring_mat2 u (ring_0 k) (ring_0 k) (ring_mul k (chi g) u) /\
          (!h. h IN group_carrier G ==> ?m. chi h = ring_pow k (chi g) m)
          ==> ((!n. n IN group_carrier G /\ chi n = ring_1 k
                    ==> (group_conjugation (general_linear_group k) c
                           (rb n))$2$1 = ring_0 k)
               ==> !h. h IN group_carrier G
                       ==> (group_conjugation (general_linear_group k) c
                              (rb h))$2$1 = ring_0 k) /\
              ((!n. n IN group_carrier G /\ chi n = ring_1 k
                    ==> (group_conjugation (general_linear_group k) c
                           (rb n))$1$2 = ring_0 k)
               ==> !h. h IN group_carrier G
                       ==> (group_conjugation (general_linear_group k) c
                              (rb h))$1$2 = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x. x IN group_carrier G
                      ==> (chi:H->K) x IN group_carrier(unit_group k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
      SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    ABBREV_TAC `w = (chi:H->K) g` THEN
    SUBGOAL_THEN `(w:K) IN group_carrier(unit_group k) /\
                  (w:K) IN ring_carrier k` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:H`) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit];
      ALL_TAC] THEN
    SUBGOAL_THEN `!h. h IN group_carrier G
                      ==> (rb:H->K^2^2) h IN
                        group_carrier(general_linear_group k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,general_linear_group k) (rb:H->K^2^2)`
      THEN SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_homomorphism(G,general_linear_group k)
       (group_conjugation (general_linear_group k) c o (rb:H->K^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group(k:K ring):(K^2^2)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h. h IN group_carrier G
          ==> ?n m. n IN group_carrier G /\ (chi:H->K) n = ring_1 k /\
                    group_conjugation (general_linear_group k) c
                      ((rb:H->K^2^2) h) =
                    ring_matrix_mul k
                     (ring_mat2 (ring_pow k u m) (ring_0 k) (ring_0 k)
                       (ring_mul k (ring_pow k w m) (ring_pow k u m)))
                     (group_conjugation (general_linear_group k) c (rb n))`
    MP_TAC THENL
     [X_GEN_TAC `h:H` THEN DISCH_TAC THEN
      SUBGOAL_THEN `?m. (chi:H->K) h = ring_pow k w m`
        (X_CHOOSE_TAC `m:num`) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `n = group_mul G (group_inv G (group_pow G g m)) (h:H)` THEN
      EXISTS_TAC `n:H` THEN EXISTS_TAC `m:num` THEN
      SUBGOAL_THEN `(n:H) IN group_carrier G /\
                    h = group_mul G (group_pow G g m) n`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "n" THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; GROUP_MUL_ASSOC;
                     GROUP_MUL_RINV; GROUP_MUL_LID];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `(chi:H->K) n = group_id(unit_group k)`
          (fun th -> REWRITE_TAC[th; UNIT_GROUP]) THEN
        EXPAND_TAC "n" THEN
        FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GROUP_POW; GROUP_INV;
          MATCH_MP GROUP_HOMOMORPHISM_MUL th;
          MATCH_MP GROUP_HOMOMORPHISM_INV th;
          MATCH_MP GROUP_HOMOMORPHISM_POW th; UNIT_GROUP_POW]) o
          check (fun th -> concl th =
            `group_homomorphism(G,unit_group k) (chi:H->K)`)) THEN
        MATCH_MP_TAC GROUP_MUL_LINV THEN REWRITE_TAC[GSYM UNIT_GROUP_POW] THEN
        ASM_SIMP_TAC[GROUP_POW];
        ALL_TAC] THEN
      FIRST_ASSUM((fun th ->
        MP_TAC(SPECL [`group_pow G (g:H) m`; `n:H`]
          (REWRITE_RULE[o_THM] (MATCH_MP GROUP_HOMOMORPHISM_MUL th))) THEN
        MP_TAC(SPECL [`g:H`; `m:num`]
          (REWRITE_RULE[o_THM] (MATCH_MP GROUP_HOMOMORPHISM_POW th)))) o
        check (fun th ->
          free_in `group_conjugation (general_linear_group (k:K ring))
                     (c:K^2^2)` (concl th) && is_comb(concl th))) THEN
      ASM_SIMP_TAC[GROUP_POW] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      ASM_SIMP_TAC[RING_MAT2_DIAGONAL_POW; RING_MUL; GENERAL_LINEAR_GROUP;
                   RING_MUL_POW];
      ALL_TAC] THEN
    DISCH_THEN(fun fac -> CONJ_TAC THEN (DISCH_TAC THEN X_GEN_TAC `h:H` THEN
      DISCH_TAC THEN MP_TAC(SPEC `h:H` fac) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:H`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ABBREV_TAC `b = group_conjugation (general_linear_group k) c
                      ((rb:H->K^2^2) n)` THEN
    SUBGOAL_THEN `ring_matrix k (b:K^2^2)` MP_TAC THENL
     [EXPAND_TAC "b" THEN
      SUBGOAL_THEN `group_conjugation (general_linear_group k) c
          ((rb:H->K^2^2) n) IN group_carrier(general_linear_group k)` MP_TAC
      THENL
       [MATCH_MP_TAC GROUP_CONJUGATION THEN ASM_SIMP_TAC[];
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[DIMINDEX_2;
      FORALL_1_2_2] (GEN_REWRITE_RULE I [ring_matrix] th))) THEN
    SUBST1_TAC(ISPEC `b:K^2^2` RING_MAT2_EXPAND) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT; RING_POW; RING_MUL;
                 RING_0; RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO]))) in
  let IA_K1_SEED_P5N = prove
   (`!(G:H group) (k:K ring) (rb:H->K^2^2) (chi:H->K) (g:H) (c:K^2^2) (u:K).
          field k /\ ~(ring_of_num k 2 = ring_0 k) /\
          group_homomorphism(G,general_linear_group k) rb /\
          group_homomorphism(G,unit_group k) chi /\
          g IN group_carrier G /\
          c IN group_carrier(general_linear_group k) /\
          u IN ring_carrier k /\ ~(u = ring_0 k) /\
          group_conjugation (general_linear_group k) c (rb g) =
          ring_mat2 u (ring_0 k) (ring_0 k) (ring_mul k (chi g) u) /\
          (!i. 0 < i /\ i < 4 ==> ~(ring_pow k (chi g) i = ring_1 k)) /\
          (!h. h IN group_carrier G /\ ~(chi h = ring_1 k)
               ==> ring_mul k (chi h)
                    (ring_pow k (ring_matrix_trace k (rb h)) 2) =
                   ring_mul k (ring_pow k (ring_add k (ring_1 k) (chi h)) 2)
                    (ring_matrix_det k (rb h)))
          ==> (!n. n IN group_carrier G /\ chi n = ring_1 k
                   ==> (group_conjugation (general_linear_group k) c
                          (rb n))$2$1 = ring_0 k) \/
              (!n. n IN group_carrier G /\ chi n = ring_1 k
                   ==> (group_conjugation (general_linear_group k) c
                          (rb n))$1$2 = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    MP_TAC(ISPECL [`G:H group`; `k:K ring`; `rb:H->K^2^2`; `chi:H->K`; `g:H`;
                   `c:K^2^2`; `u:K`] IA_K1_SEED_EQN) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x. x IN group_carrier G
                      ==> (chi:H->K) x IN ring_carrier k /\
                          ~(chi x = ring_0 k)` ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `!h. h IN group_carrier G
                      ==> (rb:H->K^2^2) h IN
                        group_carrier(general_linear_group k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,general_linear_group k) (rb:H->K^2^2)`
      THEN SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_homomorphism(G,general_linear_group k)
       (group_conjugation (general_linear_group k) c o (rb:H->K^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group(k:K ring):(K^2^2)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
      ALL_TAC] THEN
    ABBREV_TAC `w = (chi:H->K) g` THEN
    SUBGOAL_THEN `(w:K) IN ring_carrier (k:K ring) /\ ~(w = ring_0 k)`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "w" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_pow k (w:K) 1 = ring_1 k) /\
                  ~(ring_pow k (w:K) 2 = ring_1 k) /\
                  ~(ring_pow k (w:K) 3 = ring_1 k)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `w:K`] (INTEGRAL_DOMAIN_RULE
     `!(k:K ring) (w:K).
        integral_domain k /\ w IN ring_carrier k /\ ~(w = ring_0 k) /\
        ~(ring_pow k w 1 = ring_1 k) /\ ~(ring_pow k w 2 = ring_1 k)
        ==> ~(ring_pow k w 1 = ring_pow k w 2) /\
            ~(ring_pow k w 1 = ring_pow k w 3) /\
            ~(ring_pow k w 2 = ring_pow k w 3)`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. n IN group_carrier G /\ (chi:H->K) n = ring_1 k
          ==> ring_matrix k (group_conjugation (general_linear_group k) c
                               ((rb:H->K^2^2) n)) /\
              (group_conjugation (general_linear_group k) c (rb n))$1$2 IN
              ring_carrier k /\
              (group_conjugation (general_linear_group k) c (rb n))$2$1 IN
              ring_carrier k /\
              (group_conjugation (general_linear_group k) c (rb n))$1$1 =
              (group_conjugation (general_linear_group k) c (rb n))$2$2 /\
              ring_mul k
               ((group_conjugation (general_linear_group k) c (rb n))$1$2)
               ((group_conjugation (general_linear_group k) c (rb n))$2$1) =
              ring_0 k`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:H` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_matrix k (group_conjugation (general_linear_group k) c
                               ((rb:H->K^2^2) n))` ASSUME_TAC THENL
       [SUBGOAL_THEN `group_conjugation (general_linear_group k) c
            ((rb:H->K^2^2) n) IN group_carrier(general_linear_group k)` MP_TAC
        THENL
         [MATCH_MP_TAC GROUP_CONJUGATION THEN ASM_SIMP_TAC[];
          SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
        ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
        GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
          concl th = `ring_matrix k (group_conjugation (general_linear_group k)
                        c ((rb:H->K^2^2) n))`)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IA_K1_SEED_ROOTS THEN
      EXISTS_TAC `ring_pow k (w:K) 1` THEN EXISTS_TAC `ring_pow k (w:K) 2` THEN
      EXISTS_TAC `ring_pow k (w:K) 3` THEN ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n n'. n IN group_carrier G /\ (chi:H->K) n = ring_1 k /\
             n' IN group_carrier G /\ chi n' = ring_1 k
             ==> ring_mul k
                  ((group_conjugation (general_linear_group k) c
                     ((rb:H->K^2^2) n))$1$2)
                  ((group_conjugation (general_linear_group k) c (rb n'))$2$1) =
                 ring_mul k
                  ((group_conjugation (general_linear_group k) c (rb n))$2$1)
                  ((group_conjugation (general_linear_group k) c (rb n'))$1$2)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_mul G n n' IN group_carrier G /\
                    (chi:H->K)(group_mul G n n') = ring_1 k`
      STRIP_ASSUME_TAC THENL
       [FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GROUP_MUL;
          MATCH_MP GROUP_HOMOMORPHISM_MUL th; UNIT_GROUP; RING_MUL_LID;
          RING_1]) o check (fun th -> concl th =
            `group_homomorphism(G,unit_group k) (chi:H->K)`));
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul k
         (group_conjugation (general_linear_group k) c ((rb:H->K^2^2) n))
         (group_conjugation (general_linear_group k) c (rb n')) =
        group_conjugation (general_linear_group k) c (rb (group_mul G n n'))`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPECL [`n:H`; `n':H`] o REWRITE_RULE[o_THM] o
          MATCH_MP GROUP_HOMOMORPHISM_MUL o check (fun th ->
            free_in `group_conjugation (general_linear_group (k:K ring))
                       (c:K^2^2)` (concl th) && is_comb(concl th))) THEN
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`;
        `group_conjugation (general_linear_group k) c ((rb:H->K^2^2) n)`;
        `group_conjugation (general_linear_group k) c ((rb:H->K^2^2) n')`]
        IA_K1_SEED_COMM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`;
      `\n:H. n IN group_carrier G /\ (chi:H->K) n = ring_1 k`;
      `\n:H. group_conjugation (general_linear_group k) c ((rb:H->K^2^2) n)`]
      IA_K1_SEED_DICHOT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]) in
  let IA_K1_SEED_P5 = prove
   (`!(G:H group) (k:K ring) (rb:H->K^2^2) (chi:H->K) (g:H).
          field k /\ ~(ring_of_num k 2 = ring_0 k) /\
          group_homomorphism(G,general_linear_group k) rb /\
          group_homomorphism(G,unit_group k) chi /\
          g IN group_carrier G /\
          (!i. 0 < i /\ i < 4 ==> ~(ring_pow k (chi g) i = ring_1 k)) /\
          (!h. h IN group_carrier G ==> ?m. chi h = ring_pow k (chi g) m) /\
          (?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                 ring_matrix_trace k (rb g) = ring_add k x y /\
                 ring_matrix_det k (rb g) = ring_mul k x y) /\
          (!h. h IN group_carrier G /\ ~(chi h = ring_1 k)
               ==> ring_mul k (chi h)
                    (ring_pow k (ring_matrix_trace k (rb h)) 2) =
                   ring_mul k (ring_pow k (ring_add k (ring_1 k) (chi h)) 2)
                    (ring_matrix_det k (rb h)))
          ==> ~(irreducible_group_module k G
                  (free_module k {i | i < dimindex(:2)}) (matrix_action k rb))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(chi:H->K) g IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((chi:H->K) g = ring_1 k)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `1` o check (fun th ->
        free_in `ring_pow (k:K ring) ((chi:H->K) g)` (concl th) &&
        is_forall (concl th))) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[RING_POW_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `(rb:H->K^2^2) g`; `(chi:H->K) g`; `x:K`; `y:K`]
      IA_K1_SEED_DIAG) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `group_homomorphism(G,general_linear_group k) (rb:H->K^2^2)`
      THEN SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:K^2^2`; `u:K`] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:H group`; `k:K ring`; `rb:H->K^2^2`; `chi:H->K`; `g:H`;
                   `c:K^2^2`; `u:K`] IA_K1_SEED_P5N) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:H group`; `k:K ring`; `rb:H->K^2^2`; `chi:H->K`; `g:H`;
                   `c:K^2^2`; `u:K`] IA_K1_SEED_EXT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THENL
     [MATCH_MP_TAC IA_K1_SEED_TRI THEN EXISTS_TAC `c:K^2^2` THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC IA_K1_SEED_TRI2 THEN EXISTS_TAC `c:K^2^2` THEN
      ASM_SMT_TAC[]]) in
  let IA_K1_SEED_P3C = prove
   (`!(G:H group) (k:K ring) (rb:H->K^2^2) (chi:H->K) (g:H) (c:K^2^2) (u:K).
          field k /\
          group_homomorphism(G,general_linear_group k) rb /\
          group_homomorphism(G,unit_group k) chi /\
          g IN group_carrier G /\
          c IN group_carrier(general_linear_group k) /\
          u IN ring_carrier k /\ ~(u = ring_0 k) /\
          group_conjugation (general_linear_group k) c (rb g) =
          ring_mat2 u (ring_0 k) (ring_0 k) (ring_mul k (chi g) u) /\
          ~(chi g = ring_1 k) /\ ring_mul k (chi g) (chi g) = ring_1 k /\
          (!h. h IN group_carrier G /\ ~(chi h = ring_1 k)
               ==> ring_mul k (chi h)
                    (ring_pow k (ring_matrix_trace k (rb h)) 2) =
                   ring_mul k (ring_pow k (ring_add k (ring_1 k) (chi h)) 2)
                    (ring_matrix_det k (rb h)))
          ==> !n n'. n IN group_carrier G /\ chi n = ring_1 k /\
                     n' IN group_carrier G /\ chi n' = ring_1 k
                     ==> ring_matrix_mul k (rb n) (rb n') =
                         ring_matrix_mul k (rb n') (rb n)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    MP_TAC(ISPECL [`G:H group`; `k:K ring`; `rb:H->K^2^2`; `chi:H->K`; `g:H`;
                   `c:K^2^2`; `u:K`] IA_K1_SEED_EQN) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x. x IN group_carrier G
                      ==> (chi:H->K) x IN ring_carrier k /\
                          ~(chi x = ring_0 k)` ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `!h. h IN group_carrier G
                      ==> (rb:H->K^2^2) h IN
                        group_carrier(general_linear_group k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,general_linear_group k) (rb:H->K^2^2)`
      THEN SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_homomorphism(G,general_linear_group k)
       (group_conjugation (general_linear_group k) c o (rb:H->K^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group(k:K ring):(K^2^2)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
      ALL_TAC] THEN
    ABBREV_TAC `w = (chi:H->K) g` THEN
    SUBGOAL_THEN `(w:K) IN ring_carrier (k:K ring)` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. n IN group_carrier G /\ (chi:H->K) n = ring_1 k
          ==> ring_matrix k (group_conjugation (general_linear_group k) c
                               ((rb:H->K^2^2) n)) /\
              (group_conjugation (general_linear_group k) c (rb n))$1$1 =
              (group_conjugation (general_linear_group k) c (rb n))$2$2`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:H` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_matrix k (group_conjugation (general_linear_group k) c
                               ((rb:H->K^2^2) n))` ASSUME_TAC THENL
       [SUBGOAL_THEN `group_conjugation (general_linear_group k) c
            ((rb:H->K^2^2) n) IN group_carrier(general_linear_group k)` MP_TAC
        THENL
         [MATCH_MP_TAC GROUP_CONJUGATION THEN ASM_SIMP_TAC[];
          SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
        ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
        GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
          concl th = `ring_matrix k (group_conjugation (general_linear_group k)
                        c ((rb:H->K^2^2) n))`)) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `n:H`] o check (fun th ->
        is_forall(concl th))) THEN
      ASM_SIMP_TAC[RING_POW_1] THEN DISCH_TAC THEN
      MATCH_MP_TAC IA_K1_SEED_ROOT3 THEN
      MAP_EVERY EXISTS_TAC
       [`k:K ring`; `(group_conjugation (general_linear_group k) c
           ((rb:H->K^2^2) n))$1$2`;
        `(group_conjugation (general_linear_group k) c
           ((rb:H->K^2^2) n))$2$1`; `w:K`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n n'. n IN group_carrier G /\ n' IN group_carrier G
             ==> ring_matrix_mul k
                  (group_conjugation (general_linear_group k) c
                     ((rb:H->K^2^2) n))
                  (group_conjugation (general_linear_group k) c (rb n')) =
                 group_conjugation (general_linear_group k) c
                  (rb (group_mul G n n'))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`n:H`; `n':H`] o REWRITE_RULE[o_THM] o
        MATCH_MP GROUP_HOMOMORPHISM_MUL o check (fun th ->
          free_in `group_conjugation (general_linear_group (k:K ring))
                     (c:K^2^2)` (concl th) && is_comb(concl th))) THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n n'. n IN group_carrier G /\ (chi:H->K) n = ring_1 k /\
             n' IN group_carrier G /\ chi n' = ring_1 k
             ==> group_mul G n n' IN group_carrier G /\
                 chi(group_mul G n n') = ring_1 k`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GROUP_MUL;
        MATCH_MP GROUP_HOMOMORPHISM_MUL th; UNIT_GROUP; RING_MUL_LID;
        RING_1]) o check (fun th -> concl th =
          `group_homomorphism(G,unit_group k) (chi:H->K)`));
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`;
      `group_conjugation (general_linear_group k) c ((rb:H->K^2^2) n)`;
      `group_conjugation (general_linear_group k) c ((rb:H->K^2^2) n')`]
      IA_K1_SEED_COMM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_EQ; GROUP_MUL] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      GENERAL_LINEAR_GROUP]) o check (fun th -> concl th =
        `group_homomorphism(G,general_linear_group k) (rb:H->K^2^2)`))) in
  let IA_K1_SEED_P3 = prove
   (`!(G:H group) (k:K ring) (rb:H->K^2^2) (chi:H->K) (g:H).
          field k /\
          group_homomorphism(G,general_linear_group k) rb /\
          group_homomorphism(G,unit_group k) chi /\
          g IN group_carrier G /\
          ~(chi g = ring_1 k) /\ ring_mul k (chi g) (chi g) = ring_1 k /\
          (?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                 ring_matrix_trace k (rb g) = ring_add k x y /\
                 ring_matrix_det k (rb g) = ring_mul k x y) /\
          (!h. h IN group_carrier G /\ ~(chi h = ring_1 k)
               ==> ring_mul k (chi h)
                    (ring_pow k (ring_matrix_trace k (rb h)) 2) =
                   ring_mul k (ring_pow k (ring_add k (ring_1 k) (chi h)) 2)
                    (ring_matrix_det k (rb h))) /\
          absolutely_irreducible_group_module k
           (subgroup_generated G {h | h IN group_carrier G /\ chi h = ring_1 k})
           (free_module k {i | i < dimindex(:2)}) (matrix_action k rb)
          ==> F`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(chi:H->K) g IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `!h. h IN group_carrier G
                      ==> (rb:H->K^2^2) h IN
                        group_carrier(general_linear_group k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,general_linear_group k) (rb:H->K^2^2)`
      THEN SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `(rb:H->K^2^2) g`; `(chi:H->K) g`; `x:K`; `y:K`]
      IA_K1_SEED_DIAG) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:K^2^2`; `u:K`] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:H group`; `k:K ring`; `rb:H->K^2^2`; `chi:H->K`; `g:H`;
                   `c:K^2^2`; `u:K`] IA_K1_SEED_P3C) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `N = {h | h IN group_carrier G /\ (chi:H->K) h = ring_1 k}` THEN
    SUBGOAL_THEN `!h:H. h IN N <=>
                  h IN group_carrier G /\ (chi:H->K) h = ring_1 (k:K ring)`
    ASSUME_TAC THENL
    [EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(N:H->bool) subgroup_of G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:H group`; `unit_group(k:K ring)`; `chi:H->K`]
        SUBGROUP_GROUP_KERNEL) THEN
      ASM_REWRITE_TAC[group_kernel; UNIT_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `subgroup_generated G (N:H->bool)`;
                   `rb:H->K^2^2`]
                     ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (N:H->bool)`; `k:K ring`;
                   `rb:H->K^2^2`; `group_id(general_linear_group k):K^2^2`]
      IA_K1_SEED_TRI) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; GROUP_ID;
                 GROUP_CONJUGATION_BY_ID] THEN
    X_GEN_TAC `n0:H` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(rb:H->K^2^2) n0` o check (fun th ->
      free_in `ring_matrix_scalar (k:K ring):K->K^2^2` (concl th))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `(rb:H->K^2^2) n0 IN group_carrier(general_linear_group k)`
        MP_TAC THENL [ASM_SIMP_TAC[];
                      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
        X_GEN_TAC `m:H` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]];
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH]]) in
  let IA_K1_SEED_IDX2 = prove
   (`!(G:H group) (k:K ring) (chi:H->K) (g:H).
          group_homomorphism(G,unit_group k) chi /\
          g IN group_carrier G /\
          ~(chi g = ring_1 k) /\ ring_mul k (chi g) (chi g) = ring_1 k /\
          (!h. h IN group_carrier G ==> ?m. chi h = ring_pow k (chi g) m)
          ==> {h | h IN group_carrier G /\ chi h = ring_1 k} subgroup_of G /\
              {left_coset G x {h | h IN group_carrier G /\ chi h = ring_1 k} |
               x | x IN group_carrier G} HAS_SIZE 2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x. x IN group_carrier G
                      ==> (chi:H->K) x IN group_carrier(unit_group k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism(G,unit_group k) (chi:H->K)` THEN
      SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    ABBREV_TAC `w = (chi:H->K) g` THEN
    SUBGOAL_THEN `(w:K) IN group_carrier(unit_group k) /\
                  (w:K) IN ring_carrier k` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:H`) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m. ring_pow k (w:K) m = ring_1 k \/ ring_pow k w m = w`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[ring_pow] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_SIMP_TAC[RING_MUL_RID];
      ALL_TAC] THEN
    ABBREV_TAC `N = {h | h IN group_carrier G /\ (chi:H->K) h = ring_1 k}` THEN
    SUBGOAL_THEN `!h:H. h IN N <=>
                  h IN group_carrier G /\ (chi:H->K) h = ring_1 (k:K ring)`
    ASSUME_TAC THENL
    [EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(N:H->bool) subgroup_of G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:H group`; `unit_group(k:K ring)`; `chi:H->K`]
        SUBGROUP_GROUP_KERNEL) THEN
      ASM_REWRITE_TAC[group_kernel; UNIT_GROUP];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_INDEX_2_COSET THEN
    EXISTS_TAC `g:H` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:H` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(chi:H->K) x = w` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:H` o check (fun th ->
        free_in `ring_pow (k:K ring) (w:K)` (concl th) &&
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GROUP_INV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      MATCH_MP GROUP_HOMOMORPHISM_INV th]) o
      check (fun th -> concl th =
        `group_homomorphism(G,unit_group k) (chi:H->K)`)) THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV] THEN REWRITE_TAC[UNIT_GROUP]) in
  let IA_K1_SEED = prove
   (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (p:num).
       ring_char qb = 0 /\ algebraically_closed_field qb /\
       galois_extension(subfield_generated qb {},qb) I /\
       prime p /\ ~(p = 2) /\ ring_char k = p /\
       residual_galois_rep (subfield_generated qb {},qb) I k rb /\
       galois_rep_absolutely_irreducible (subfield_generated qb {},qb)
         I k rb /\
       (!g. g IN group_carrier(galois_group(subfield_generated qb
                                            {},qb)
                                I)
            ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                      ring_matrix_trace k (rb g) = ring_add k x y /\
                      ring_matrix_det k (rb g) = ring_mul k x y) /\
       (!u. u subgroup_of
        galois_group(subfield_generated qb {},qb) I /\
            {left_coset (galois_group(subfield_generated qb {},qb) I)
              g u |
             g | g IN group_carrier(galois_group(subfield_generated qb
                                    {},qb) I)}
            HAS_SIZE 2
            ==> absolutely_irreducible_group_module k
                  (subgroup_generated
                     (galois_group(subfield_generated qb {},qb) I) u)
                  (free_module k {i | i < dimindex(:2)}) (matrix_action k rb))
       ==> ?s. s IN group_carrier(galois_group(subfield_generated qb
                                    {},qb) I) /\
               ~(ring_of_int k (cyclotomic_character qb p s) = ring_1 k) /\
               ~(ring_mul k (ring_of_int k (cyclotomic_character qb p s))
                  (ring_pow k (ring_matrix_trace k (rb s)) 2) =
                 ring_mul k (ring_pow k (ring_add k (ring_1 k)
                   (ring_of_int k (cyclotomic_character qb p s))) 2)
                  (ring_matrix_det k (rb s)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
      SIMP_TAC[field_extension];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `p:num`]
      CYCLOTOMIC_CHARACTER_MOD_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:K ring))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_CHAR_UNIQUE] o
        check (fun th -> concl th = `ring_char (k:K ring) = p`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `irreducible_group_module (k:K ring)
       (galois_group(subfield_generated qb {},qb) (I:A->A))
       (free_module k {i | i < dimindex(:2)})
       (matrix_action k (rb:(A->A)->K^2^2))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated qb {}:A ring`; `qb:A ring`;
                     `I:A->A`; `k:K ring`; `rb:(A->A)->K^2^2`]
        GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_IMP_IRREDUCIBLE) THEN
      ASM_REWRITE_TAC[galois_rep_irreducible];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `p:num`] IA_K1_SEED_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
            ring_matrix_trace k ((rb:(A->A)->K^2^2) g) = ring_add k x y /\
            ring_matrix_det k (rb g) = ring_mul k x y`
    ASSUME_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(a /\ ~b /\ ~c) <=> a /\ ~b ==> c`]) THEN
    DISCH_TAC THEN ASM_CASES_TAC `p = 3` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `~(ring_of_int (k:K ring)
                      (cyclotomic_character (qb:A ring) 3 g) =
          ring_1 k)`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `1` o check (fun th -> is_forall(concl th) &&
          free_in `cyclotomic_character (qb:A ring) 3 g` (concl th))) THEN
        CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[RING_POW_1; RING_OF_INT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul k (ring_of_int k (cyclotomic_character (qb:A ring) 3 g))
          (ring_of_int k (cyclotomic_character qb 3 g)) = ring_1 (k:K ring)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `3`]
          CYCLOTOMIC_CHARACTER_MOD_PROPERTIES) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `g:A->A` o CONJUNCT1) THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
        SIMP_TAC[RING_POW_2; RING_OF_INT];
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`galois_group(subfield_generated qb {},qb) (I:A->A)`;
        `k:K ring`; `\h:A->A. ring_of_int (k:K ring)
                     (cyclotomic_character qb 3 h)`;
        `g:A->A`] IA_K1_SEED_IDX2)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`galois_group(subfield_generated qb {},qb) (I:A->A)`;
        `k:K ring`; `rb:(A->A)->K^2^2`;
        `\h:A->A. ring_of_int (k:K ring) (cyclotomic_character qb 3 h)`;
        `g:A->A`] IA_K1_SEED_P3) THEN
      REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `5 <= p` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_ODD) THEN
      ASM_REWRITE_TAC[ODD_EXISTS] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      UNDISCH_TAC `~(p = 3)` THEN UNDISCH_TAC `p = SUC(2 * m)` THEN
      MP_TAC(ARITH_RULE `m = 0 \/ m = 1 \/ 2 <= m`) THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[] THEN ARITH_TAC; ASM_REWRITE_TAC[] THEN ARITH_TAC;
        POP_ASSUM MP_TAC THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. 0 < i /\ i < 4
          ==> ~(ring_pow k
                (ring_of_int k (cyclotomic_character (qb:A ring) p g)) i =
                ring_1 (k:K ring))`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `5 <= p` THEN UNDISCH_TAC `0 < i /\ i < 4` THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated qb {},qb) (I:A->A)`;
      `k:K ring`; `rb:(A->A)->K^2^2`;
      `\h:A->A. ring_of_int (k:K ring) (cyclotomic_character qb p h)`;
      `g:A->A`] IA_K1_SEED_P5) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool)
     (p:num) (T:num->bool).
       ring_char qb = 0 /\ algebraically_closed_field qb /\
       galois_extension(subfield_generated qb {},qb) I /\
       prime p /\ ~(p = 2) /\ FINITE(ring_carrier k) /\ ring_char k = p /\
       FINITE Sg /\ FINITE T /\
       residual_galois_rep (subfield_generated qb {},qb) I k rb /\
       galois_rep_absolutely_irreducible (subfield_generated qb {},qb)
         I k rb /\
       (!g. g IN group_carrier(galois_group(subfield_generated qb
                                            {},qb)
                                I)
            ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                      ring_matrix_trace k (rb g) = ring_add k x y /\
                      ring_matrix_det k (rb g) = ring_mul k x y) /\
       (!u. u subgroup_of
        galois_group(subfield_generated qb {},qb) I /\
            {left_coset (galois_group(subfield_generated qb {},qb) I)
              g u |
             g | g IN group_carrier(galois_group(subfield_generated qb
                                    {},qb) I)}
            HAS_SIZE 2
            ==> absolutely_irreducible_group_module k
                  (subgroup_generated
                     (galois_group(subfield_generated qb {},qb) I) u)
                  (free_module k {i | i < dimindex(:2)}) (matrix_action k rb))
       ==> ?r. prime r /\ ~(r IN T) /\ ~((r == 1) (mod p)) /\
               ~(ideal_generated
                  (ring_of_integers (subfield_generated qb {}))
                  {ring_of_num qb r} IN Sg) /\
               galois_rep_unramified_at (subfield_generated qb {},qb)
                I (general_linear_group k) rb r /\
               (!(v:A->bool) (m:A->bool) (f:A->A).
                   valuation_lies_over qb (v,m) r /\
                   is_frobenius_at (subfield_generated qb {},qb) I
                     (v,m) r f
                   ==> ~(ring_mul k (ring_of_num k r)
                          (ring_pow k (ring_matrix_trace k (rb f)) 2) =
                         ring_mul k (ring_pow k (ring_of_num k (r + 1)) 2)
                          (ring_matrix_det k (rb f))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `p:num`]
      IA_K1_SEED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC IA_K1_PRIME_FROM_SEED THEN
    EXISTS_TAC `s:A->A` THEN ASM_REWRITE_TAC[]);;
