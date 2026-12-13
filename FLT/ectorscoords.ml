(* ========================================================================= *)
(* Coordinates of torsion bases under endomorphisms of an abelian group.     *)
(*                                                                           *)
(* Two lemmas, stated for an abstract abelian group G by existing constants  *)
(* only (no new constant): TORSION_BASIS_ENDOMORPHISM_IMAGE and              *)
(* TORSION_BASIS_DICYCLIC_RELATIONS.                                         *)
(*                                                                           *)
(* G:A group with abelian_group G; A[n] is {x | x IN group_carrier G /\      *)
(* group_pow G x n = group_id G}; a basis of A[n] is a pair (P,Q) such that  *)
(* every R in A[n] is group_mul G (group_pow G P a) (group_pow G Q b) for a  *)
(* unique (a,b) with a,b < n (the shape of ec_torsion_basis,                 *)
(* Elliptic/ecgalrep.ml); sigma, alpha, beta are group_endomorphism G; the   *)
(* order is group_element_order G; n nonzero is not assumed (the basis       *)
(* hypothesis at R = group_id G forces ~(n = 0)).                            *)
(*                                                                           *)
(* Summary: if for every prime p dividing n some x of order p has sigma x    *)
(* not a power of x, then (P', sigma P') is a basis of A[n] for some P':     *)
(* P' is built prime by prime (an element over x whose image under sigma     *)
(* stays independent modulo p) and the parts are combined by coprimality;    *)
(* the coordinates are injective, so a counting argument gives the basis.    *)
(* Under the dicyclic relations alpha^2 = -1, beta^2 + beta + 1 = 0 and      *)
(* alpha beta = beta^2 alpha, with ~(3 divides n), neither alpha nor beta is *)
(* a scalar on any A[p], so the first lemma applies to beta and to alpha.    *)
(* The helpers are local to each lemma.                                      *)
(* ========================================================================= *)

needs "Library/grouptheory.ml";;


(* Degenerate sanity: n = 1: A[1] = {group_id G}, (P,Q) = (id,id) is a basis *)
(* (only c = (0,0)), no prime divides 1, and P' = group_id G works since     *)
(* sigma(group_id G) = group_id G.  Small check: G = (Z/2)^2, n = 2,         *)
(* sigma(a,b) = (b,a+b): x = (1,0) has order 2 and sigma x = (0,1) is not    *)
(* in {0,x}; P' = (1,0), sigma P' = (0,1) is a basis.  With sigma = I the    *)
(* hypothesis fails at p = 2 and so does the conclusion.                     *)

let TORSION_BASIS_ENDOMORPHISM_IMAGE =
  let TBEI_POW_MOD = prove
   (`!G (x:A) n m. x IN group_carrier G /\ group_pow G x n = group_id G
                   ==> group_pow G x (m MOD n) = group_pow G x m`,
    (* Library/grouptheory.ml *)
    ACCEPT_TAC GROUP_POW_MOD) in
  let TBEI_COORDS = prove
   (`!G (P:A) Q n.
      P IN group_carrier G /\ group_pow G P n = group_id G /\
      Q IN group_carrier G /\ group_pow G Q n = group_id G /\
      (!R. R IN group_carrier G /\ group_pow G R n = group_id G
           ==> ?!c. FST c < n /\ SND c < n /\
                    R = group_mul G (group_pow G P (FST c))
                                    (group_pow G Q (SND c)))
      ==> ~(n = 0) /\
          !a b. group_mul G (group_pow G P a) (group_pow G Q b) = group_id G
                ==> n divides a /\ n divides b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_id G:A`) THEN
    REWRITE_TAC[GROUP_ID; GROUP_POW_ID; EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num#num` (MP_TAC o CONJUNCT1)) THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP (ARITH_RULE `x < n ==> ~(n = 0)`)) THEN
    ASM_REWRITE_TAC[DIVIDES_MOD] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`(a MOD n,b MOD n):num#num`; `(0,0):num#num`]) THEN
    ASM_SIMP_TAC[TBEI_POW_MOD; PAIR_EQ; MOD_LT_EQ; LT_NZ; GROUP_POW_0;
                 GROUP_MUL_LID; GROUP_ID]) in
  let TBEI_TORS_CLOSED = prove
   (`(!G (x:A) n k. x IN group_carrier G /\ group_pow G x n = group_id G
                    ==> group_pow G (group_pow G x k) n = group_id G) /\
     (!G (x:A) y n. abelian_group G /\ x IN group_carrier G /\
                    y IN group_carrier G /\
                    group_pow G x n = group_id G /\ group_pow G y n = group_id G
                    ==> group_pow G (group_mul G x y) n = group_id G)`,
    CONJ_TAC THENL
     [SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID];
      SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID; GROUP_ID]]) in
  let TBEI_BASE = prove
   (`!G (P:A) Q n p x.
      abelian_group G /\
      P IN group_carrier G /\ group_pow G P n = group_id G /\
      Q IN group_carrier G /\ group_pow G Q n = group_id G /\
      (!R. R IN group_carrier G /\ group_pow G R n = group_id G
           ==> ?!c. FST c < n /\ SND c < n /\
                    R = group_mul G (group_pow G P (FST c))
                                    (group_pow G Q (SND c))) /\
      prime p /\ p divides n /\
      x IN group_carrier G /\ group_pow G x p = group_id G
      ==> ?y. y IN group_carrier G /\ group_pow G y n = group_id G /\
              group_pow G y (n DIV p) = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`G:A group`; `P:A`; `Q:A`; `n:num`] TBEI_COORDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID; EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:num` (X_CHOOSE_THEN `c2:num`
      STRIP_ASSUME_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c1 * p:num`; `c2 * p:num`]) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; GSYM ABELIAN_GROUP_MUL_POW; GROUP_POW] THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[MESON[DIVIDES_LMUL2_EQ; MULT_SYM]
     `~(p = 0) ==> ((p * m) divides (c * p) <=> m divides c)`] THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a1:num` SUBST_ALL_TAC)
                               (X_CHOOSE_THEN `a2:num` SUBST_ALL_TAC)) THEN
    EXISTS_TAC `group_mul G (group_pow G P a1) (group_pow G (Q:A) a2)` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_POW; DIV_MULT] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TBEI_TORS_CLOSED; GROUP_POW];
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_POW_POW] THEN
      REWRITE_TAC[MULT_SYM]]) in
  let TBEI_INDEP = prove
   (`!G (sg:A->A) p x.
       abelian_group G /\ group_endomorphism G sg /\ prime p /\
       x IN group_carrier G /\ group_element_order G x = p /\
       (!k. ~(sg x = group_pow G x k))
       ==> !s t. group_mul G (group_pow G x s) (group_pow G (sg x) t) =
                 group_id G
                 ==> p divides s /\ p divides t`,
    REWRITE_TAC[group_endomorphism] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(sg:A->A) x IN group_carrier G` ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_element_order G ((sg:A->A) x) divides p`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[GROUP_ELEMENT_ORDER_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `(p:num) divides t` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `group_pow G ((sg:A->A) x) t = group_id G`
      ASSUME_TAC THENL
       [ASM_MESON_TAC[GROUP_POW_EQ_ID; DIVIDES_TRANS]; ALL_TAC] THEN
      UNDISCH_TAC `group_mul G (group_pow G x s)
                     (group_pow G ((sg:A->A) x) t) = group_id G` THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_POW] THEN
      ASM_MESON_TAC[GROUP_POW_EQ_ID];
      ALL_TAC] THEN
    MP_TAC(SPECL [`t:num`; `p:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL [ASM_MESON_TAC[prime];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G ((sg:A->A) x) (t * u) = sg x`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC (RAND_CONV) [GSYM(MATCH_MP GROUP_POW_1
        (ASSUME `(sg:A->A) x IN group_carrier G`))] THEN
      ASM_SIMP_TAC[GROUP_POW_EQ] THEN
      UNDISCH_TAC `group_element_order G ((sg:A->A) x) divides p` THEN
      UNDISCH_TAC `t * u = p * v + 1` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_pow G x (s * u)) ((sg:A->A) x) = group_id G`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM GROUP_POW_POW; GSYM ABELIAN_GROUP_MUL_POW; GROUP_POW;
                   GROUP_POW_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `?q. p = q + 1` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `p - 1` THEN
      ASM_MESON_TAC[PRIME_IMP_NZ; ARITH_RULE `~(p = 0) ==> p = (p - 1) + 1`];
      ALL_TAC] THEN
    UNDISCH_TAC `!k. ~((sg:A->A) x = group_pow G x k)` THEN
    REWRITE_TAC[NOT_FORALL_THM] THEN EXISTS_TAC `(q:num) * s * u` THEN
    MP_TAC(ISPECL [`G:A group`; `group_pow G (x:A) (s * u)`; `(sg:A->A) x`;
                   `group_pow G (x:A) (q * s * u)`] GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN CONV_TAC NUMBER_RULE) in
  let TBEI_KERNEL = prove
   (`!G (P:A) Q n.
       abelian_group G /\ ~(n = 0) /\
       P IN group_carrier G /\ Q IN group_carrier G /\
       (!p k s t. prime p /\ p * k = n /\
                  group_mul G (group_pow G (group_pow G P k) s)
                              (group_pow G (group_pow G Q k) t) = group_id G
                  ==> p divides s /\ p divides t)
       ==> !s t. group_mul G (group_pow G P s) (group_pow G Q t) = group_id G
                 ==> n divides s /\ n divides t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!m k. m * k = n
            ==> !s t. group_mul G (group_pow G P (k * s))
                                  (group_pow G (Q:A) (k * t)) = group_id G
                      ==> m divides s /\ m divides t`
    MP_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o SPECL [`n:num`; `1`]) THEN
      REWRITE_TAC[MULT_CLAUSES]] THEN
    MATCH_MP_TAC PRIME_FACTOR_INDUCT THEN
    CONJ_TAC THENL [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[DIVIDES_1]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `m:num`] THEN STRIP_TAC THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`s:num`; `t:num`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`p:num`; `m * k:num`; `s:num`; `t:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MULT_ASSOC] THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `\z:A. group_pow G z m`) THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_POW_POW;
                   GROUP_POW_ID] THEN
      REWRITE_TAC[MULT_AC];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_TAC `s':num` o REWRITE_RULE[divides])
     (X_CHOOSE_TAC `t':num` o REWRITE_RULE[divides])) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p * k:num`) THEN ANTS_TAC THENL
     [UNDISCH_TAC `((p:num) * m) * k = n` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[MULT_AC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`s':num`; `t':num`]) THEN ANTS_TAC THENL
     [UNDISCH_TAC `group_mul G (group_pow G P (k * s))
                     (group_pow G (Q:A) (k * t)) = group_id G` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE) in
  let TBEI_INJ = prove
   (`!G (P:A) Q n.
       abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
       group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
       (!s t. group_mul G (group_pow G P s) (group_pow G Q t) = group_id G
              ==> n divides s /\ n divides t)
       ==> !a b c d. a < n /\ b < n /\ c < n /\ d < n /\
                     group_mul G (group_pow G P a) (group_pow G Q b) =
                     group_mul G (group_pow G P c) (group_pow G Q d)
                     ==> a = c /\ b = d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a + (n - c):num`; `b + (n - d):num`]) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `!x y z w:A. x IN group_carrier G /\ y IN group_carrier G /\
                    z IN group_carrier G /\ w IN group_carrier G
                    ==> group_mul G (group_mul G x y) (group_mul G z w) =
                        group_mul G (group_mul G x z) (group_mul G y w)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
        AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[abelian_group]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SIMP_TAC[GROUP_POW_ADD; ASSUME `(P:A) IN group_carrier G`;
               ASSUME `(Q:A) IN group_carrier G`] THEN
      FIRST_ASSUM(MP_TAC o ISPECL
       [`group_pow G (P:A) a`; `group_pow G (P:A) (n - c)`;
        `group_pow G (Q:A) b`; `group_pow G (Q:A) (n - d)`]) THEN
      ANTS_TAC THENL
       [SIMP_TAC[GROUP_POW; ASSUME `(P:A) IN group_carrier G`;
                 ASSUME `(Q:A) IN group_carrier G`];
        DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC `group_mul G (group_pow G (P:A) a) (group_pow G Q b) =
                   group_mul G (group_pow G P c) (group_pow G Q d)` THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MP_TAC o ISPECL
       [`group_pow G (P:A) c`; `group_pow G (Q:A) d`;
        `group_pow G (P:A) (n - c)`; `group_pow G (Q:A) (n - d)`]) THEN
      ANTS_TAC THENL
       [SIMP_TAC[GROUP_POW; ASSUME `(P:A) IN group_carrier G`;
                 ASSUME `(Q:A) IN group_carrier G`];
        DISCH_THEN SUBST1_TAC] THEN
      SIMP_TAC[GSYM GROUP_POW_ADD; ASSUME `(P:A) IN group_carrier G`;
               ASSUME `(Q:A) IN group_carrier G`] THEN
      SIMP_TAC[ARITH_RULE `(c:num) < n ==> c + (n - c) = n`;
               ASSUME `(c:num) < n`; ASSUME `(d:num) < n`] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
      STRIP_TAC THEN
      SUBGOAL_THEN `!x y. (x:num) < n /\ y < n /\
        n divides x + (n - y) ==> x = y`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN SUBGOAL_THEN `((x:num) == y) (mod n)` MP_TAC THENL
         [MP_TAC(ARITH_RULE `(y:num) < n ==> n = y + (n - y)`) THEN
          ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(n:num) divides x + (n - y)` THEN
          SPEC_TAC(`n - y:num`,`z:num`) THEN CONV_TAC NUMBER_RULE;
          ASM_SIMP_TAC[CONG; MOD_LT]];
        ALL_TAC] THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let TBEI_TRANSFER =
    let cl = prove
     (`!G (X:A) Y n a b.
         abelian_group G /\ X IN group_carrier G /\
           group_pow G X n = group_id G /\
         Y IN group_carrier G /\ group_pow G Y n = group_id G
         ==> group_mul G (group_pow G X a) (group_pow G Y b)
           IN group_carrier G /\
             group_pow G (group_mul G (group_pow G X a) (group_pow G Y b)) n =
             group_id G`,
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_POW] THEN
      MATCH_MP_TAC(CONJUNCT2 TBEI_TORS_CLOSED) THEN
      ASM_SIMP_TAC[GROUP_POW; CONJUNCT1 TBEI_TORS_CLOSED]) in
    let fimg = `IMAGE (\c. group_mul G (group_pow G P (FST c))
                            (group_pow G (Q:A) (SND c))) (Sn:num#num->bool) =
                {R:A | R IN group_carrier G /\ group_pow G R n = group_id G}` in
    prove
   (`!G (P:A) Q P' Q' n.
       abelian_group G /\
       P IN group_carrier G /\ group_pow G P n = group_id G /\
       Q IN group_carrier G /\ group_pow G Q n = group_id G /\
       (!R. R IN group_carrier G /\ group_pow G R n = group_id G
            ==> ?!c. FST c < n /\ SND c < n /\
                     R = group_mul G (group_pow G P (FST c))
                                     (group_pow G Q (SND c))) /\
       P' IN group_carrier G /\ group_pow G P' n = group_id G /\
       Q' IN group_carrier G /\ group_pow G Q' n = group_id G /\
       (!a b c d. a < n /\ b < n /\ c < n /\ d < n /\
                  group_mul G (group_pow G P' a) (group_pow G Q' b) =
                  group_mul G (group_pow G P' c) (group_pow G Q' d)
                  ==> a = c /\ b = d)
       ==> !R. R IN group_carrier G /\ group_pow G R n = group_id G
               ==> ?!c. FST c < n /\ SND c < n /\
                        R = group_mul G (group_pow G P' (FST c))
                                        (group_pow G Q' (SND c))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `Sn = {x:num | x < n} CROSS {x:num | x < n}` THEN
    SUBGOAL_THEN `FINITE (Sn:num#num->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "Sn" THEN SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
       ALL_TAC] THEN
    SUBGOAL_THEN `!c:num#num. c IN Sn <=> FST c < n /\
      SND c < n` ASSUME_TAC THENL
     [EXPAND_TAC "Sn" THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND];
      ALL_TAC] THEN
    SUBGOAL_THEN fimg ASSUME_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `R:A` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `c:num#num` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC cl THEN ASM_REWRITE_TAC[];
        DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THEN
        REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(X_CHOOSE_TAC `c:num#num` o CONJUNCT1) THEN
        EXISTS_TAC `c:num#num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {R:A | R IN group_carrier G /\ group_pow G R n = group_id G}`
    ASSUME_TAC THENL
     [UNDISCH_TAC fimg THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD {R:A | R IN group_carrier G /\ group_pow G R n = group_id G} =
      CARD (Sn:num#num->bool)`
    ASSUME_TAC THENL
     [UNDISCH_TAC fimg THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`c:num#num`; `d:num#num`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `group_mul G (group_pow G P (FST(c:num#num)))
                                           (group_pow G (Q:A) (SND c))`) THEN
      ANTS_TAC THENL [MATCH_MP_TAC cl THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\c. group_mul G (group_pow G P' (FST c))
                            (group_pow G (Q':A) (SND c))) Sn =
      {R:A | R IN group_carrier G /\ group_pow G R n = group_id G}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN
        MATCH_MP_TAC cl THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `R:A` THEN STRIP_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(R:A) IN IMAGE (\c. group_mul G (group_pow G P' (FST c))
                                        (group_pow G (Q':A) (SND c))) Sn`
      MP_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> lhs(concl th) = `R:A`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> lhs(concl th) = `R:A`)) THEN
      REFL_TAC]) in
  let TBEI_COMBINE =
    let lem1 = prove
     (`!G (X:A) Y n a b p k.
         abelian_group G /\ X IN group_carrier G /\ Y IN group_carrier G /\
         group_pow G Y n = group_id G /\ p divides a /\ p * k = n
         ==> group_pow G (group_mul G (group_pow G X b) (group_pow G Y a)) k =
             group_pow G (group_pow G X k) b`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `group_pow G (Y:A) (a * k) = group_id G` ASSUME_TAC THENL
       [UNDISCH_TAC `(p:num) divides a` THEN REWRITE_TAC[divides] THEN
        DISCH_THEN(X_CHOOSE_THEN `x:num` SUBST1_TAC) THEN
        ONCE_REWRITE_TAC[ARITH_RULE `((p:num) * x) * k = (p * k) * x`] THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_POW_POW;
                   GROUP_MUL_RID] THEN
      AP_TERM_TAC THEN ARITH_TAC) in
    let lem2 = prove
     (`!G (sg:A->A) p y m.
         group_endomorphism G sg /\ y IN group_carrier G /\ prime p /\
         ~(p divides m) /\
         (!s t. group_mul G (group_pow G y s) (group_pow G (sg y) t) =
                group_id G ==> p divides s /\ p divides t)
         ==> !s t. group_mul G (group_pow G (group_pow G y m) s)
                               (group_pow G (sg(group_pow G y m)) t) =
                   group_id G ==> p divides s /\ p divides t`,
      REWRITE_TAC[group_endomorphism] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(sg:A->A) y IN group_carrier G` ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                    FORALL_IN_IMAGE]) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW
            (ASSUME `group_homomorphism (G,G) (sg:A->A)`); GROUP_POW_POW] THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ]) in
    prove
    (`!G (sg:A->A) n P1 P2 d1 d2.
       abelian_group G /\ group_endomorphism G sg /\
       P1 IN group_carrier G /\ group_pow G P1 n = group_id G /\
       P2 IN group_carrier G /\ group_pow G P2 n = group_id G /\
       coprime(d1,d2) /\
       (!p k. prime p /\ p divides d1 /\ p * k = n
              ==> !s t. group_mul G (group_pow G (group_pow G P1 k) s)
                           (group_pow G (sg(group_pow G P1 k)) t) = group_id G
                        ==> p divides s /\ p divides t) /\
       (!p k. prime p /\ p divides d2 /\ p * k = n
              ==> !s t. group_mul G (group_pow G (group_pow G P2 k) s)
                           (group_pow G (sg(group_pow G P2 k)) t) = group_id G
                        ==> p divides s /\ p divides t)
       ==> ?P. P IN group_carrier G /\ group_pow G P n = group_id G /\
               (!p k. prime p /\ p divides d1 * d2 /\ p * k = n
                      ==> !s t. group_mul G (group_pow G (group_pow G P k) s)
                                   (group_pow G (sg(group_pow G P k)) t) =
                                group_id G
                                ==> p divides s /\ p divides t)`,
     REPEAT GEN_TAC THEN STRIP_TAC THEN
     EXISTS_TAC `group_mul G (group_pow G P1 d2) (group_pow G (P2:A) d1)` THEN
     CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC(CONJUNCT2 TBEI_TORS_CLOSED) THEN
       ASM_SIMP_TAC[GROUP_POW; CONJUNCT1 TBEI_TORS_CLOSED];
       ALL_TAC] THEN
     MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN STRIP_TAC THEN
     SUBGOAL_THEN `(p:num) divides d1 \/ p divides d2` MP_TAC THENL
      [ASM_MESON_TAC[PRIME_DIVPROD]; ALL_TAC] THEN STRIP_TAC THENL
      [SUBGOAL_THEN `~((p:num) divides d2)` ASSUME_TAC THENL
        [ASM_MESON_TAC[coprime; PRIME_1]; ALL_TAC] THEN
       MP_TAC(ISPECL [`G:A group`; `P1:A`; `P2:A`; `n:num`; `d1:num`; `d2:num`;
                      `p:num`; `k:num`] lem1) THEN
       ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
       FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `k:num`] o
         check (fun th -> is_forall(concl th) && free_in
           `d1:num` (concl th))) THEN
       ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
       MATCH_MP_TAC lem2 THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_POW];
       SUBGOAL_THEN `~((p:num) divides d1)` ASSUME_TAC THENL
        [ASM_MESON_TAC[coprime; PRIME_1]; ALL_TAC] THEN
       SUBGOAL_THEN
        `group_mul G (group_pow G P1 d2) (group_pow G P2 d1) =
         group_mul G (group_pow G P2 d1) (group_pow G (P1:A) d2)`
       SUBST1_TAC THENL
        [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[abelian_group]) THEN
         ASM_SIMP_TAC[GROUP_POW];
         ALL_TAC] THEN
       MP_TAC(ISPECL [`G:A group`; `P2:A`; `P1:A`; `n:num`; `d2:num`; `d1:num`;
                      `p:num`; `k:num`] lem1) THEN
       ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
       FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `k:num`] o
         check (fun th -> is_forall(concl th) && free_in
           `d2:num` (concl th))) THEN
       ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
       MATCH_MP_TAC lem2 THEN ASM_REWRITE_TAC[] THEN
         ASM_SIMP_TAC[GROUP_POW]]) in
  let TBEI_GOOD = prove
   (`!G (sg:A->A) n P Q.
      abelian_group G /\ group_endomorphism G sg /\
      P IN group_carrier G /\ group_pow G P n = group_id G /\
      Q IN group_carrier G /\ group_pow G Q n = group_id G /\
      (!R. R IN group_carrier G /\ group_pow G R n = group_id G
           ==> ?!c. FST c < n /\ SND c < n /\
                    R = group_mul G (group_pow G P (FST c))
                                    (group_pow G Q (SND c))) /\
      (!p. prime p /\ p divides n
           ==> ?x. x IN group_carrier G /\ group_element_order G x = p /\
                   !k. ~(sg x = group_pow G x k))
      ==> !d. d divides n
              ==> ?P'. P' IN group_carrier G /\ group_pow G P' n = group_id G /\
                       (!p k. prime p /\ p divides d /\ p * k = n
                              ==> !s t. group_mul G
                                         (group_pow G (group_pow G P' k) s)
                                         (group_pow G
                                           (sg(group_pow G P' k)) t) =
                                        group_id G
                                        ==> p divides s /\ p divides t)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                         LABEL_TAC "hx" (last(CONJUNCTS th))) THEN
    MP_TAC(SPECL [`G:A group`; `P:A`; `Q:A`; `n:num`] TBEI_COORDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC PRIME_FACTOR_INDUCT THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[DIVIDES_ZERO];
      DISCH_TAC THEN EXISTS_TAC `group_id G:A` THEN
      REWRITE_TAC[GROUP_ID; GROUP_POW_ID; DIVIDES_ONE] THEN
      MESON_TAC[PRIME_1];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `d0:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
    DISCH_TAC THEN REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
     [ASM_MESON_TAC[DIVIDES_TRANS; DIVIDES_LMUL; DIVIDES_REFL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P0:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g0")))) THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `(p:num) divides n` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_TRANS; DIVIDES_RMUL; DIVIDES_REFL]; ALL_TAC] THEN
    ASM_CASES_TAC `(p:num) divides d0` THENL
     [EXISTS_TAC `P0:A` THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`q:num`; `k:num`] THEN STRIP_TAC THEN
      USE_THEN "g0" (MP_TAC o SPECL [`q:num`; `k:num`]) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME];
      ALL_TAC] THEN
    USE_THEN "hx" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `group_pow G (x:A) p = group_id G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_REFL]; ALL_TAC] THEN
    MP_TAC(SPECL [`G:A group`; `P:A`; `Q:A`; `n:num`; `p:num`; `x:A`]
      TBEI_BASE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!q k. prime q /\ q divides p /\ q * k = n
            ==> !s t. group_mul G (group_pow G (group_pow G y k) s)
                        (group_pow G ((sg:A->A)(group_pow G y k)) t) =
                      group_id G
                      ==> q divides s /\ q divides t`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`q:num`; `k:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `q:num = p` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
      SUBGOAL_THEN `k = n DIV p` SUBST1_TAC THENL
       [UNDISCH_TAC `(p:num) * k = n` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[DIV_MULT];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`G:A group`; `sg:A->A`; `p:num`; `x:A`] TBEI_INDEP) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime((p:num),d0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    MP_TAC(SPECL [`G:A group`; `sg:A->A`; `n:num`; `y:A`; `P0:A`;
                  `p:num`; `d0:num`] TBEI_COMBINE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC) in
  prove
   (`!G (sg:A->A) n P Q.
    abelian_group G /\ group_endomorphism G sg /\
    P IN group_carrier G /\ group_pow G P n = group_id G /\
    Q IN group_carrier G /\ group_pow G Q n = group_id G /\
    (!R. R IN group_carrier G /\ group_pow G R n = group_id G
         ==> ?!c. FST c < n /\ SND c < n /\
                  R = group_mul G (group_pow G P (FST c))
                                  (group_pow G Q (SND c))) /\
    (!p. prime p /\ p divides n
         ==> ?x. x IN group_carrier G /\ group_element_order G x = p /\
                 !k. ~(sg x = group_pow G x k))
    ==> ?P'. P' IN group_carrier G /\ group_pow G P' n = group_id G /\
             !R. R IN group_carrier G /\ group_pow G R n = group_id G
                 ==> ?!c. FST c < n /\ SND c < n /\
                          R = group_mul G (group_pow G P' (FST c))
                                          (group_pow G (sg P') (SND c))`,
    MAP_EVERY X_GEN_TAC [`G:A group`; `sg:A->A`; `n:num`; `P:A`; `Q:A`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`G:A group`; `P:A`; `Q:A`; `n:num`] TBEI_COORDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`G:A group`; `sg:A->A`; `n:num`; `P:A`; `Q:A`]
      TBEI_GOOD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[DIVIDES_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `P':A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gd")))) THEN
    EXISTS_TAC `P':A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_homomorphism (G,G) (sg:A->A)` ASSUME_TAC THENL
     [ASM_MESON_TAC[group_endomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `(sg:A->A) P' IN group_carrier G /\
                  sg(group_id G) = group_id G`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G ((sg:A->A) P') n = group_id G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW
            (ASSUME `group_homomorphism (G,G) (sg:A->A)`))];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s t. group_mul G (group_pow G P' s) (group_pow G ((sg:A->A) P') t) =
            group_id G ==> n divides s /\ n divides t`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TBEI_KERNEL THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`p:num`; `k:num`; `s:num`; `t:num`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `group_pow G ((sg:A->A) P') k = sg(group_pow G P' k)`
      SUBST_ALL_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW
            (ASSUME `group_homomorphism (G,G) (sg:A->A)`)];
        ALL_TAC] THEN
      USE_THEN "gd" (MP_TAC o SPECL [`p:num`; `k:num`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`G:A group`; `P':A`; `(sg:A->A) P'`; `n:num`] TBEI_INJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(SPECL [`G:A group`; `P:A`; `Q:A`; `P':A`; `(sg:A->A) P'`;
                        `n:num`] TBEI_TRANSFER) THEN
    ASM_REWRITE_TAC[]);;

(* The relations are alpha^2 = -1, beta^2 + beta + 1 = 0, alpha beta =       *)
(* beta^2 alpha, on all of G.                                                *)
(* Degenerate sanity: n = 1 (3 does not divide 1), G trivial,                *)
(* alpha = beta = I: the relations hold (G trivial) and P' = group_id G      *)
(* gives both conjuncts.  Small check: G = (Z/2)^2, n = 2,                   *)
(* beta(a,b) = (b,a+b), alpha(a,b) = (b,a): alpha^2 = I = -I,                *)
(* beta^2 + beta + I = 0, alpha(beta(a,b)) = (a+b,b) = beta(beta(alpha(a,b)))*)
(* and P' = (1,0) works in both conjuncts ((0,1) = beta P' = alpha P').      *)

let TORSION_BASIS_DICYCLIC_RELATIONS =
  let TBEI_POW_MOD = prove
   (`!G (x:A) n m. x IN group_carrier G /\ group_pow G x n = group_id G
                   ==> group_pow G x (m MOD n) = group_pow G x m`,
    (* Library/grouptheory.ml *)
    ACCEPT_TAC GROUP_POW_MOD) in
  let TBEI_COORDS = prove
   (`!G (P:A) Q n.
      P IN group_carrier G /\ group_pow G P n = group_id G /\
      Q IN group_carrier G /\ group_pow G Q n = group_id G /\
      (!R. R IN group_carrier G /\ group_pow G R n = group_id G
           ==> ?!c. FST c < n /\ SND c < n /\
                    R = group_mul G (group_pow G P (FST c))
                                    (group_pow G Q (SND c)))
      ==> ~(n = 0) /\
          !a b. group_mul G (group_pow G P a) (group_pow G Q b) = group_id G
                ==> n divides a /\ n divides b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_id G:A`) THEN
    REWRITE_TAC[GROUP_ID; GROUP_POW_ID; EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num#num` (MP_TAC o CONJUNCT1)) THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP (ARITH_RULE `x < n ==> ~(n = 0)`)) THEN
    ASM_REWRITE_TAC[DIVIDES_MOD] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`(a MOD n,b MOD n):num#num`; `(0,0):num#num`]) THEN
    ASM_SIMP_TAC[TBEI_POW_MOD; PAIR_EQ; MOD_LT_EQ; LT_NZ; GROUP_POW_0;
                 GROUP_MUL_LID; GROUP_ID]) in
  let TBEI_INDEP = prove
   (`!G (sg:A->A) p x.
       abelian_group G /\ group_endomorphism G sg /\ prime p /\
       x IN group_carrier G /\ group_element_order G x = p /\
       (!k. ~(sg x = group_pow G x k))
       ==> !s t. group_mul G (group_pow G x s) (group_pow G (sg x) t) =
                 group_id G
                 ==> p divides s /\ p divides t`,
    REWRITE_TAC[group_endomorphism] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(sg:A->A) x IN group_carrier G` ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_element_order G ((sg:A->A) x) divides p`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[GROUP_ELEMENT_ORDER_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `(p:num) divides t` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `group_pow G ((sg:A->A) x) t = group_id G`
      ASSUME_TAC THENL
       [ASM_MESON_TAC[GROUP_POW_EQ_ID; DIVIDES_TRANS]; ALL_TAC] THEN
      UNDISCH_TAC `group_mul G (group_pow G x s)
                     (group_pow G ((sg:A->A) x) t) = group_id G` THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_POW] THEN
      ASM_MESON_TAC[GROUP_POW_EQ_ID];
      ALL_TAC] THEN
    MP_TAC(SPECL [`t:num`; `p:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL [ASM_MESON_TAC[prime];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G ((sg:A->A) x) (t * u) = sg x`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC (RAND_CONV) [GSYM(MATCH_MP GROUP_POW_1
        (ASSUME `(sg:A->A) x IN group_carrier G`))] THEN
      ASM_SIMP_TAC[GROUP_POW_EQ] THEN
      UNDISCH_TAC `group_element_order G ((sg:A->A) x) divides p` THEN
      UNDISCH_TAC `t * u = p * v + 1` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_pow G x (s * u)) ((sg:A->A) x) = group_id G`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM GROUP_POW_POW; GSYM ABELIAN_GROUP_MUL_POW; GROUP_POW;
                   GROUP_POW_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `?q. p = q + 1` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `p - 1` THEN
      ASM_MESON_TAC[PRIME_IMP_NZ; ARITH_RULE `~(p = 0) ==> p = (p - 1) + 1`];
      ALL_TAC] THEN
    UNDISCH_TAC `!k. ~((sg:A->A) x = group_pow G x k)` THEN
    REWRITE_TAC[NOT_FORALL_THM] THEN EXISTS_TAC `(q:num) * s * u` THEN
    MP_TAC(ISPECL [`G:A group`; `group_pow G (x:A) (s * u)`; `(sg:A->A) x`;
                   `group_pow G (x:A) (q * s * u)`] GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN CONV_TAC NUMBER_RULE) in
  let TBEI_INJ = prove
   (`!G (P:A) Q n.
       abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
       group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
       (!s t. group_mul G (group_pow G P s) (group_pow G Q t) = group_id G
              ==> n divides s /\ n divides t)
       ==> !a b c d. a < n /\ b < n /\ c < n /\ d < n /\
                     group_mul G (group_pow G P a) (group_pow G Q b) =
                     group_mul G (group_pow G P c) (group_pow G Q d)
                     ==> a = c /\ b = d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a + (n - c):num`; `b + (n - d):num`]) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `!x y z w:A. x IN group_carrier G /\ y IN group_carrier G /\
                    z IN group_carrier G /\ w IN group_carrier G
                    ==> group_mul G (group_mul G x y) (group_mul G z w) =
                        group_mul G (group_mul G x z) (group_mul G y w)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
        AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[abelian_group]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SIMP_TAC[GROUP_POW_ADD; ASSUME `(P:A) IN group_carrier G`;
               ASSUME `(Q:A) IN group_carrier G`] THEN
      FIRST_ASSUM(MP_TAC o ISPECL
       [`group_pow G (P:A) a`; `group_pow G (P:A) (n - c)`;
        `group_pow G (Q:A) b`; `group_pow G (Q:A) (n - d)`]) THEN
      ANTS_TAC THENL
       [SIMP_TAC[GROUP_POW; ASSUME `(P:A) IN group_carrier G`;
                 ASSUME `(Q:A) IN group_carrier G`];
        DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC `group_mul G (group_pow G (P:A) a) (group_pow G Q b) =
                   group_mul G (group_pow G P c) (group_pow G Q d)` THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MP_TAC o ISPECL
       [`group_pow G (P:A) c`; `group_pow G (Q:A) d`;
        `group_pow G (P:A) (n - c)`; `group_pow G (Q:A) (n - d)`]) THEN
      ANTS_TAC THENL
       [SIMP_TAC[GROUP_POW; ASSUME `(P:A) IN group_carrier G`;
                 ASSUME `(Q:A) IN group_carrier G`];
        DISCH_THEN SUBST1_TAC] THEN
      SIMP_TAC[GSYM GROUP_POW_ADD; ASSUME `(P:A) IN group_carrier G`;
               ASSUME `(Q:A) IN group_carrier G`] THEN
      SIMP_TAC[ARITH_RULE `(c:num) < n ==> c + (n - c) = n`;
               ASSUME `(c:num) < n`; ASSUME `(d:num) < n`] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
      STRIP_TAC THEN
      SUBGOAL_THEN `!x y. (x:num) < n /\ y < n /\
        n divides x + (n - y) ==> x = y`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN SUBGOAL_THEN `((x:num) == y) (mod n)` MP_TAC THENL
         [MP_TAC(ARITH_RULE `(y:num) < n ==> n = y + (n - y)`) THEN
          ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(n:num) divides x + (n - y)` THEN
          SPEC_TAC(`n - y:num`,`z:num`) THEN CONV_TAC NUMBER_RULE;
          ASM_SIMP_TAC[CONG; MOD_LT]];
        ALL_TAC] THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let TBEI_ORDP = prove
   (`!G (P:A) Q n p.
      P IN group_carrier G /\ group_pow G P n = group_id G /\
      Q IN group_carrier G /\ group_pow G Q n = group_id G /\
      (!R. R IN group_carrier G /\ group_pow G R n = group_id G
           ==> ?!c. FST c < n /\ SND c < n /\
                    R = group_mul G (group_pow G P (FST c))
                                    (group_pow G Q (SND c))) /\
      prime p /\ p divides n
      ==> ?u. u IN group_carrier G /\ group_element_order G u = p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`G:A group`; `P:A`; `Q:A`; `n:num`] TBEI_COORDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "co")) THEN
    SUBGOAL_THEN `group_element_order G (P:A) = n` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN X_GEN_TAC `m:num` THEN
      EQ_TAC THEN DISCH_TAC THENL
       [USE_THEN "co" (MP_TAC o SPECL [`m:num`; `0`]) THEN
        ASM_SIMP_TAC[GROUP_POW_0; GROUP_MUL_RID; GROUP_POW; GROUP_ID;
                     DIVIDES_0];
        FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o
          REWRITE_RULE[divides]) THEN
        ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    EXISTS_TAC `group_pow G (P:A) k` THEN ASM_SIMP_TAC[GROUP_POW] THEN
    SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `(k:num) divides p * k` ASSUME_TAC THENL
     [MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT]) in
  let TBEI_SCAL = prove
   (`!G (sg:A->A) tu p u.
      abelian_group G /\ group_endomorphism G sg /\
      group_endomorphism G tu /\ prime p /\
      u IN group_carrier G /\ group_element_order G u = p /\
      (!x. x IN group_carrier G /\ group_element_order G x = p
           ==> ?k. sg x = group_pow G x k)
      ==> ?a. sg u = group_pow G u a /\ sg(tu u) = group_pow G (tu u) a`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                         LABEL_TAC "H" (last(CONJUNCTS th))) THEN
    SUBGOAL_THEN `group_homomorphism (G,G) (sg:A->A) /\
                  group_homomorphism (G,G) (tu:A->A)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[group_endomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `(tu:A->A) u IN group_carrier G` ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(sg:A->A)(group_mul G u (tu u)) =
                  group_mul G (sg u) (sg(tu u))` (LABEL_TAC "hm") THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G (u:A) p = group_id G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G ((tu:A->A) u) p = group_id G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW
            (ASSUME `group_homomorphism (G,G) (tu:A->A)`))] THEN
      ASM_SMT_TAC[group_homomorphism];
      ALL_TAC] THEN
    USE_THEN "H" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (LABEL_TAC "ea")) THEN
    EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `?j. (tu:A->A) u = group_pow G u j` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW
            (ASSUME `group_homomorphism (G,G) (sg:A->A)`);
                   GROUP_POW_POW; MULT_SYM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    MP_TAC(SPECL [`G:A group`; `tu:A->A`; `p:num`; `u:A`] TBEI_INDEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ind") THEN
    SUBGOAL_THEN `group_element_order G ((tu:A->A) u) = p` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN X_GEN_TAC `m:num` THEN
      EQ_TAC THEN DISCH_TAC THENL
       [USE_THEN "ind" (MP_TAC o SPECL [`0`; `m:num`]) THEN
        ASM_SIMP_TAC[GROUP_POW_0; GROUP_MUL_LID; GROUP_POW; GROUP_ID;
                     DIVIDES_0];
        FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o
          REWRITE_RULE[divides]) THEN
        ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID]];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_element_order G (group_mul G u ((tu:A->A) u)) = p`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE; GROUP_MUL;
                   ABELIAN_GROUP_MUL_POW] THEN
      X_GEN_TAC `m:num` THEN EQ_TAC THEN DISCH_TAC THENL
       [USE_THEN "ind" (MP_TAC o SPECL [`m:num`; `m:num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o
          REWRITE_RULE[divides]) THEN
        ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID; GROUP_MUL_LID;
                     GROUP_ID]];
      ALL_TAC] THEN
    USE_THEN "H" (MP_TAC o SPEC `(tu:A->A) u`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` (LABEL_TAC "eb")) THEN
    USE_THEN "H" (MP_TAC o SPEC `group_mul G u ((tu:A->A) u)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` (LABEL_TAC "ec")) THEN
    SUBGOAL_THEN
     `group_mul G (group_pow G u a) (group_pow G ((tu:A->A) u) b) =
      group_mul G (group_pow G u c) (group_pow G (tu u) c)` ASSUME_TAC THENL
     [REMOVE_THEN "ea" (SUBST1_TAC o SYM) THEN
      REMOVE_THEN "eb" (SUBST1_TAC o SYM) THEN
      REMOVE_THEN "hm" (SUBST1_TAC o SYM) THEN
      REMOVE_THEN "ec" SUBST1_TAC THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW];
      ALL_TAC] THEN
    MP_TAC(SPECL [`G:A group`; `u:A`; `(tu:A->A) u`; `p:num`] TBEI_INJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`a MOD p`; `b MOD p`; `c MOD p`; `c MOD p`]) THEN
    ASM_SIMP_TAC[MOD_LT_EQ; PRIME_IMP_NZ; TBEI_POW_MOD] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`G:A group`; `(tu:A->A) u`; `p:num`; `a:num`]
      TBEI_POW_MOD) THEN
    MP_TAC(ISPECL [`G:A group`; `(tu:A->A) u`; `p:num`; `b:num`]
      TBEI_POW_MOD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REFL_TAC) in
  let TBEI_FIX3 = prove
   (`!G (alpha:A->A) beta p u.
      group_endomorphism G alpha /\ group_endomorphism G beta /\
      (!x. x IN group_carrier G ==> alpha(alpha x) = group_inv G x) /\
      (!x. x IN group_carrier G
           ==> group_mul G (group_mul G (beta(beta x)) (beta x)) x =
               group_id G) /\
      prime p /\ u IN group_carrier G /\ group_element_order G u = p /\
      beta(beta(alpha u)) = beta(alpha u)
      ==> p = 3`,
    REWRITE_TAC[group_endomorphism] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ra") (CONJUNCTS_THEN2 (LABEL_TAC "rb")
       STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `(alpha:A->A) u IN group_carrier G /\
                  (beta:A->A)((alpha:A->A) u) IN group_carrier G /\
                  alpha(group_id G) = group_id G /\
                  beta(group_id G) = group_id G` STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G (u:A) p = group_id G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G ((beta:A->A)((alpha:A->A) u)) p = group_id G`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW
            (ASSUME `group_homomorphism (G,G) (beta:A->A)`));
                   GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW
            (ASSUME `group_homomorphism (G,G) (alpha:A->A)`))];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((beta:A->A)((alpha:A->A) u) = group_id G)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      REMOVE_THEN "rb" (MP_TAC o SPEC `(alpha:A->A) u`) THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN DISCH_TAC THEN
      REMOVE_THEN "ra" (MP_TAC o SPEC `u:A`) THEN ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_INV_EQ_ID] THEN
      DISCH_TAC THEN UNDISCH_TAC `group_element_order G (u:A) = p` THEN
      ASM_REWRITE_TAC[GROUP_ELEMENT_ORDER_ID] THEN ASM_MESON_TAC[PRIME_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_element_order G ((beta:A->A)((alpha:A->A) u)) = p`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `(beta:A->A)((alpha:A->A) u)`; `p:num`]
        GROUP_POW_EQ_ID) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[prime; GROUP_ELEMENT_ORDER_EQ_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G ((beta:A->A)((alpha:A->A) u)) 3 = group_id G`
    ASSUME_TAC THENL
     [REMOVE_THEN "rb" (MP_TAC o SPEC `(beta:A->A)((alpha:A->A) u)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[ARITH_RULE `3 = SUC 2`; group_pow] THEN
      ASM_SIMP_TAC[GROUP_POW_2; GROUP_MUL_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN `p divides 3` MP_TAC THENL
     [ASM_MESON_TAC[GROUP_POW_EQ_ID]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_3]) in
  let l331_common =
    MATCH_MP_TAC TORSION_BASIS_ENDOMORPHISM_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`P:A`; `Q:A`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 3)` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`G:A group`; `P:A`; `Q:A`; `n:num`; `p:num`] TBEI_ORDP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(a /\ b /\ c) <=> a /\ b ==> ~c`; NOT_FORALL_THM]) in
  prove
   (`!G (alpha:A->A) beta n P Q.
    abelian_group G /\ ~(3 divides n) /\
    group_endomorphism G alpha /\ group_endomorphism G beta /\
    (!x. x IN group_carrier G ==> alpha(alpha x) = group_inv G x) /\
    (!x. x IN group_carrier G
         ==> group_mul G (group_mul G (beta(beta x)) (beta x)) x =
             group_id G) /\
    (!x. x IN group_carrier G ==> alpha(beta x) = beta(beta(alpha x))) /\
    P IN group_carrier G /\ group_pow G P n = group_id G /\
    Q IN group_carrier G /\ group_pow G Q n = group_id G /\
    (!R. R IN group_carrier G /\ group_pow G R n = group_id G
         ==> ?!c. FST c < n /\ SND c < n /\
                  R = group_mul G (group_pow G P (FST c))
                                  (group_pow G Q (SND c)))
    ==> (?P'. P' IN group_carrier G /\ group_pow G P' n = group_id G /\
              !R. R IN group_carrier G /\ group_pow G R n = group_id G
                  ==> ?!c. FST c < n /\ SND c < n /\
                           R = group_mul G (group_pow G P' (FST c))
                                           (group_pow G (beta P') (SND c))) /\
        (?P'. P' IN group_carrier G /\ group_pow G P' n = group_id G /\
              !R. R IN group_carrier G /\ group_pow G R n = group_id G
                  ==> ?!c. FST c < n /\ SND c < n /\
                           R = group_mul G (group_pow G P' (FST c))
                                           (group_pow G (alpha P') (SND c)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_homomorphism (G,G) (alpha:A->A) /\
                  group_homomorphism (G,G) (beta:A->A)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[group_endomorphism]; ALL_TAC] THEN
    CONJ_TAC THEN l331_common THENL
     [MP_TAC(SPECL [`G:A group`; `beta:A->A`; `alpha:A->A`; `p:num`; `u:A`]
        TBEI_SCAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(beta:A->A)(beta((alpha:A->A) u)) = beta(alpha u)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `!x. x IN group_carrier G
                         ==> (alpha:A->A)(beta x) = beta(beta(alpha x))` THEN
        DISCH_THEN(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW
            (ASSUME `group_homomorphism (G,G) (alpha:A->A)`)];
        ALL_TAC] THEN
      MP_TAC(SPECL [`G:A group`; `alpha:A->A`; `beta:A->A`; `p:num`; `u:A`]
        TBEI_FIX3) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`G:A group`; `alpha:A->A`; `beta:A->A`; `p:num`; `u:A`]
        TBEI_SCAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(beta:A->A)(beta((alpha:A->A) u)) = beta(alpha u)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `!x. x IN group_carrier G
                         ==> (alpha:A->A)(beta x) = beta(beta(alpha x))` THEN
        DISCH_THEN(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW
            (ASSUME `group_homomorphism (G,G) (beta:A->A)`)];
        ALL_TAC] THEN
      MP_TAC(SPECL [`G:A group`; `alpha:A->A`; `beta:A->A`; `p:num`; `u:A`]
        TBEI_FIX3) THEN
      ASM_REWRITE_TAC[]]);;
