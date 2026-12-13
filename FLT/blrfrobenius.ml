(* ========================================================================= *)
(* Frobenius pencils and quadratic relations on torsion                      *)
(*                                                                           *)
(* (1) Over a field, a module endomorphism of a module with a finite basis   *)
(* has determinant 0 iff it kills a nonzero element; (2) for an abelian      *)
(* group W, an endomorphism psi, a prime p and integers m, n, the            *)
(* determinant over Z/p of the pencil x -> m x - n psi(x) on the p-torsion   *)
(* W[p] vanishes iff p divides the order of the kernel {x | m x = n psi(x)}  *)
(* (both groups finite); (3) on the m-torsion of a Galois module J over a    *)
(* ring r with p in the ideal m, the quadratic relations of Frobenius        *)
(* elements pass to every s in G that agrees on the m-torsion with a         *)
(* conjugate of a power of a Frobenius element: s^2 - t s + d = 0 for t, d   *)
(* in the trace and determinant cosets of rho s.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "Library/modules.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/linear_algebra.ml";;

(* ------------------------------------------------------------------------- *)
(* MTORSION_GALOIS_QUADRATIC_OF_FROBENIUS_DENSE: J is a G-module over a ring *)
(* r, m an ideal of r containing p, and rho : G -> GL_2(r/m). For primes l   *)
(* outside sx every Frobenius element s at l satisfies s^2 - tq(l) s + l = 0 *)
(* on the p-power torsion of J, and rho s has trace tq(l) + m and            *)
(* determinant l + m. Every s in G agrees on the m-torsion of J with g u^n   *)
(* g^-1 for a Frobenius element u and some g, n, where rho of the quotient   *)
(* is 1. Then every s in G satisfies s^2 - t s + d = 0 on the m-torsion, for *)
(* t and d in the trace and determinant cosets of rho s. The helpers are     *)
(* local lets: the tactics FOLD_PI_TAC and RING_GOAL_TAC, coset scalars and  *)
(* stability of the m-torsion, the trace/determinant recursion for powers of *)
(* a 2x2 matrix, the quadratic step of a module endomorphism, the expansion  *)
(* of powers of a Frobenius element on the m-torsion, a solving rule,        *)
(* coefficient rules and trace and determinant of a conjugate.               *)
(* ------------------------------------------------------------------------- *)

let MTORSION_GALOIS_QUADRATIC_OF_FROBENIUS_DENSE =
  let FOLD_PI_TAC =
    FIRST_ASSUM(fun hth ->
      let f l = GSYM(MATCH_MP l hth) in
      DEEP_ASM_SIMP_TAC(map f [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
                          RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_NEG;
                          RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1] @
                   [RING_ADD; RING_MUL; RING_SUB; RING_NEG; RING_0; RING_1])) in
  let RING_GOAL_TAC = W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_SIMP_TAC[] in
  let MTORSION_COSET_SMUL = prove
   (`!(r:H ring) m (J:B group) (e:H->B->B) a t x.
       ring_ideal r m /\ module r (J,e) /\ a IN ring_carrier r /\
       t IN ring_coset r m a /\ x IN group_carrier J /\
       (!c. c IN m ==> e c x = group_id J)
       ==> e t x = e a x`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_coset; IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(x':H) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[GROUP_MUL_RID]) in
  let MTORSION_ACT_STABLE = prove
   (`!(r:H ring) m (G:A group) (J:B group) (e:H->B->B) (act:A->B->B) s x.
       ring_ideal r m /\ group_module r G (J,e) act /\ s IN group_carrier G /\
       x IN group_carrier J /\ (!c. c IN m ==> e c x = group_id J)
       ==> act s x IN group_carrier J /\
           (!c. c IN m ==> e c (act s x) = group_id J)`,
    REWRITE_TAC[group_module; group_action; FST] THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[];
      SUBGOAL_THEN `(c:H) IN ring_carrier r` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `module_homomorphism (r:H ring) ((J:B group,e:H->B->B),(J,e))
          ((act:A->B->B) s)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`c:H`; `x:B`]) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `group_homomorphism (J:B group,J) ((act:A->B->B) s)` THEN
      SIMP_TAC[group_homomorphism]]) in
  let GL2_TRACE_DET_POW_STEP = prove
   (`!(k:K ring) (A:K^2^2) n.
       A IN group_carrier(general_linear_group k)
       ==> ring_matrix_trace k
             (group_pow (general_linear_group k) A (SUC(SUC n))) =
           ring_sub k
            (ring_mul k (ring_matrix_trace k A)
               (ring_matrix_trace k
                  (group_pow (general_linear_group k) A (SUC n))))
            (ring_mul k (ring_matrix_det k A)
               (ring_matrix_trace k (group_pow
                   (general_linear_group k) A n))) /\
           ring_matrix_det k (group_pow (general_linear_group k) A (SUC n)) =
           ring_mul k (ring_matrix_det k A)
             (ring_matrix_det k (group_pow (general_linear_group k) A n))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_pow (general_linear_group k) (A:K^2^2) n IN
      group_carrier(general_linear_group k)` MP_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    UNDISCH_TAC `(A:K^2^2) IN group_carrier(general_linear_group k)` THEN
    REWRITE_TAC[group_pow] THEN
    SPEC_TAC(`group_pow (general_linear_group k) (A:K^2^2) n`,`Y:K^2^2`) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_CAYLEY_HAMILTON_2; RING_MATRIX_DET_MUL]) in
  let MODULE_ENDO_QUADRATIC_STEP = prove
   (`!(r:H ring) (J:B group) (e:H->B->B) (f:B->B) T D y a b.
       module r (J,e) /\ module_homomorphism r ((J,e),(J,e)) f /\
       T IN ring_carrier r /\ D IN ring_carrier r /\
       a IN ring_carrier r /\ b IN ring_carrier r /\
       y IN group_carrier J /\ f y IN group_carrier J /\
       f (f y) = group_mul J (e T (f y)) (e (ring_neg r D) y)
       ==> f (group_mul J (e a (f y)) (e b y)) =
           group_mul J (e (ring_add r (ring_mul r a T) b) (f y))
                       (e (ring_neg r (ring_mul r a D)) y)`,
    REPEAT GEN_TAC THEN
        REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
    STRIP_TAC THEN MODULE_NORM_TAC[]) in
  let MTORSION_FROB_POW_EXPAND = prove
   (`!(r:H ring) m (G:A group) (J:B group) (e:H->B->B) (act:A->B->B)
      (rho:A->(H->bool)^2^2) u t0 d0.
       ring_ideal r m /\ group_module r G (J,e) act /\
       group_homomorphism (G,general_linear_group(quotient_ring r m)) rho /\
       u IN group_carrier G /\ t0 IN ring_carrier r /\ d0 IN ring_carrier r /\
       ring_matrix_trace (quotient_ring r m) (rho u) = ring_coset r m t0 /\
       ring_matrix_det (quotient_ring r m) (rho u) = ring_coset r m d0 /\
       (!y. y IN group_carrier J /\ (!c. c IN m ==> e c y = group_id J)
            ==> act u (act u y) =
                group_mul J (e t0 (act u y)) (e (ring_neg r d0) y))
       ==> !n. ?a b.
             a IN ring_carrier r /\ b IN ring_carrier r /\
             (!y. y IN group_carrier J /\ (!c. c IN m ==> e c y = group_id J)
                  ==> act (group_pow G u n) y =
                      group_mul J (e a (act u y)) (e b y)) /\
             ring_matrix_trace (quotient_ring r m) (rho (group_pow G u n)) =
             ring_coset r m (ring_add r (ring_mul r a t0) (ring_add r b b)) /\
             ring_matrix_trace (quotient_ring r m)
               (rho (group_pow G u (SUC n))) =
             ring_coset r m
              (ring_sub r (ring_mul r (ring_add r (ring_mul r a t0) b) t0)
                          (ring_add r (ring_mul r a d0) (ring_mul r a d0))) /\
             ring_matrix_det (quotient_ring r m) (rho (group_pow G u n)) =
             ring_coset r m
              (ring_add r (ring_add r (ring_mul r (ring_mul r a a) d0)
                                      (ring_mul r (ring_mul r a b) t0))
                          (ring_mul r b b))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST] o
      GEN_REWRITE_RULE I [group_module]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
    SUBGOAL_THEN
     `ring_homomorphism (r,quotient_ring r m) (ring_coset r (m:H->bool))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(rho:A->(H->bool)^2^2) u IN
      group_carrier(general_linear_group(quotient_ring r m))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism (G,general_linear_group(quotient_ring r m))
          (rho:A->(H->bool)^2^2)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (rho:A->(H->bool)^2^2) (group_pow G u n) =
          group_pow (general_linear_group(quotient_ring r m)) (rho u) n`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`G:A group`;
                     `general_linear_group(quotient_ring r (m:H->bool)):
                      ((H->bool)^2^2)group`;
                     `rho:A->(H->bool)^2^2`] GROUP_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    INDUCT_TAC THENL
     [MAP_EVERY EXISTS_TAC [`ring_0 (r:H ring)`; `ring_1 (r:H ring)`] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RING_0];
        REWRITE_TAC[RING_1];
        REPEAT STRIP_TAC THEN REWRITE_TAC[group_pow] THEN
        MODULE_ASM_SIMP_TAC[GROUP_MUL_LID];
        REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP] THEN
        SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_1] THEN
        REWRITE_TAC[ring_matrix_1] THEN
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN FOLD_PI_TAC THEN
        TRY(AP_TERM_TAC THEN RING_GOAL_TAC);
        ASM_SIMP_TAC[group_pow; GROUP_MUL_RID] THEN
        TRY(AP_TERM_TAC THEN RING_GOAL_TAC);
        REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1] THEN
        FOLD_PI_TAC THEN TRY(AP_TERM_TAC THEN RING_GOAL_TAC)];
      FIRST_X_ASSUM(X_CHOOSE_THEN `a:H`
          (X_CHOOSE_THEN `b:H` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_add r (ring_mul r a t0) (b:H)`;
           `ring_neg r (ring_mul r a (d0:H))`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_ADD; RING_MUL];
        ASM_SIMP_TAC[RING_NEG; RING_MUL];
        REPEAT STRIP_TAC THEN REWRITE_TAC[group_pow] THEN
        ASM_SIMP_TAC[GROUP_POW] THEN
        MATCH_MP_TAC MODULE_ENDO_QUADRATIC_STEP THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN TRY(AP_TERM_TAC THEN RING_GOAL_TAC);
        ASM_SIMP_TAC[GL2_TRACE_DET_POW_STEP] THEN FOLD_PI_TAC THEN
        TRY(AP_TERM_TAC THEN RING_GOAL_TAC);
        ASM_SIMP_TAC[GL2_TRACE_DET_POW_STEP] THEN FOLD_PI_TAC THEN
        TRY(AP_TERM_TAC THEN RING_GOAL_TAC)]]) in
  let MODULE_QUADRATIC_SOLVE = prove
   (`!(r:H ring) (J:B group) (e:H->B->B) X V y L.
       module r (J,e) /\ X IN group_carrier J /\ V IN group_carrier J /\
       y IN group_carrier J /\ L IN ring_carrier r /\
       group_mul J (group_mul J X (group_inv J V)) (e L y) = group_id J
       ==> X = group_mul J V (e (ring_neg r L) y)`,
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `group_mul J (group_mul J X (group_inv J V)) ((e:H->B->B) L y) =
      group_id J` THEN
    SUBGOAL_THEN
     `group_div J X (group_mul J V (e (ring_neg r L) y)) =
      group_mul J (group_mul J X (group_inv J V)) ((e:H->B->B) L y)`
    (SUBST1_TAC o SYM) THENL
     [REWRITE_TAC[group_div] THEN MODULE_NORM_TAC[GROUP_INV_MUL; GROUP_INV_INV];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`J:B group`; `X:B`;
                   `group_mul J V ((e:H->B->B) (ring_neg r L) y)`]
      GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MODULE_ASM_SIMP_TAC[GROUP_MUL; RING_NEG]) in
  let MODULE_COMB_RULES = prove
   (`!(r:H ring) (J:B group) (e:H->B->B).
       module r (J,e)
       ==> (!c a b z w.
              c IN ring_carrier r /\ a IN ring_carrier r /\
              b IN ring_carrier r /\ z IN group_carrier J /\
              w IN group_carrier J
              ==> e c (group_mul J (e a z) (e b w)) =
                  group_mul J (e (ring_mul r c a) z) (e (ring_mul r c b) w)) /\
           (!a b a' b' z w.
              a IN ring_carrier r /\ b IN ring_carrier r /\
              a' IN ring_carrier r /\ b' IN ring_carrier r /\
              z IN group_carrier J /\ w IN group_carrier J
              ==> group_mul J (group_mul J (e a z) (e b w))
                              (group_mul J (e a' z) (e b' w)) =
                  group_mul J (e (ring_add r a a') z)
                      (e (ring_add r b b') w)) /\
           (!a b c z w.
              a IN ring_carrier r /\ b IN ring_carrier r /\
              c IN ring_carrier r /\ z IN group_carrier J /\
              w IN group_carrier J
              ==> group_mul J (group_mul J (e a z) (e b w)) (e c w) =
                  group_mul J (e a z) (e (ring_add r b c) w))`,
    REPEAT STRIP_TAC THEN MODULE_NORM_TAC[]) in
  let GL_TRACE_DET_CONJUGATE = prove
   (`!(k:K ring) (X:K^N^N) Y.
       X IN group_carrier(general_linear_group k) /\
       Y IN group_carrier(general_linear_group k)
       ==> ring_matrix_trace k
             (group_mul (general_linear_group k) X
                (group_mul (general_linear_group k) Y
                   (group_inv (general_linear_group k) X))) =
           ring_matrix_trace k Y /\
           ring_matrix_det k
             (group_mul (general_linear_group k) X
                (group_mul (general_linear_group k) Y
                   (group_inv (general_linear_group k) X))) =
           ring_matrix_det k Y`,
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE];
      ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_INV;
                   RING_MATRIX_DET_INV] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul k (ring_matrix_det k (Y:K^N^N))
          (ring_mul k (ring_matrix_det k (X:K^N^N))
             (ring_inv k (ring_matrix_det k X)))` THEN
      CONJ_TAC THENL
       [W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN
        ASM_SIMP_TAC[RING_INV; RING_MATRIX_DET];
        ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID; RING_MATRIX_DET]]]) in
  prove
   (`!(r:H ring) (m:H->bool) (G:A group) (J:B group) (e:H->B->B)
     (act:A->B->B) (rho:A->(H->bool)^2^2) (tq:num->H) (frob:num->A->bool)
     (sx:num->bool) p.
       ring_ideal r m /\ group_module r G (J,e) act /\
       ring_of_num r p IN m /\ (!l. tq l IN ring_carrier r) /\
       group_homomorphism (G,general_linear_group(quotient_ring r m)) rho /\
       (!l s x. prime l /\ ~(l IN sx) /\ s IN group_carrier G /\ frob l s /\
                x IN group_carrier J /\
                (?n. group_pow J x (p EXP n) = group_id J)
                ==> group_mul J
                      (group_mul J (act s (act s x))
                         (group_inv J (e (tq l) (act s x))))
                      (group_pow J x l) = group_id J) /\
       (!l s. prime l /\ ~(l IN sx) /\ s IN group_carrier G /\ frob l s
              ==> ring_matrix_trace (quotient_ring r m) (rho s) =
                  ring_coset r m (tq l) /\
                  ring_matrix_det (quotient_ring r m) (rho s) =
                  ring_coset r m (ring_of_num r l)) /\
       (!s. s IN group_carrier G
            ==> ?l u g n h.
                  prime l /\ ~(l IN sx) /\ u IN group_carrier G /\
                  frob l u /\ g IN group_carrier G /\
                  h = group_mul G
                        (group_mul G g
                           (group_mul G (group_pow G u n) (group_inv G g)))
                        (group_inv G s) /\
                  rho h = group_id(general_linear_group(quotient_ring r m)) /\
                  (!x. x IN group_carrier J /\
                       (!c. c IN m ==> e c x = group_id J)
                       ==> act h x = x))
       ==> !s x t d.
             s IN group_carrier G /\ x IN group_carrier J /\
             (!c. c IN m ==> e c x = group_id J) /\
             t IN ring_matrix_trace (quotient_ring r m) (rho s) /\
             d IN ring_matrix_det (quotient_ring r m) (rho s)
             ==> group_mul J (act s (act s x)) (e d x) = e t (act s x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`s:A`; `x:B`; `t:H`; `d:H`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:A`) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `u:A`; `g:A`; `n:num`; `h:A`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST] o
      GEN_REWRITE_RULE I [group_module]) THEN
    SUBGOAL_THEN
     `(!g z. g IN group_carrier G /\ z IN group_carrier J
             ==> (act:A->B->B) g z IN group_carrier J) /\
      (!z. z IN group_carrier J ==> (act:A->B->B) (group_id G) z = z)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_action G (group_carrier J) (act:A->B->B)` THEN
      SIMP_TAC[group_action];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!w. w IN group_carrier G
           ==> (rho:A->(H->bool)^2^2) w IN
               group_carrier(general_linear_group(quotient_ring r m))) /\
      (!w1 w2. w1 IN group_carrier G /\ w2 IN group_carrier G
               ==> (rho:A->(H->bool)^2^2) (group_mul G w1 w2) =
                   group_mul (general_linear_group(quotient_ring r m))
                     (rho w1) (rho w2)) /\
      (!w. w IN group_carrier G
           ==> (rho:A->(H->bool)^2^2) (group_inv G w) =
               group_inv (general_linear_group(quotient_ring r m)) (rho w))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism (G,general_linear_group(quotient_ring r m))
          (rho:A->(H->bool)^2^2)` THEN
      SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A) IN group_carrier G` ASSUME_TAC THENL
     [DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G h s =
      group_mul G g (group_mul G (group_pow G u n) (group_inv G g)):A`
    ASSUME_TAC THENL
     [DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; GSYM GROUP_MUL_ASSOC;
                        GROUP_MUL_LINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o
      check (fun th -> is_eq(concl th) && lhs(concl th) = `h:A`)) THEN
    SUBGOAL_THEN
     `(rho:A->(H->bool)^2^2) s =
      rho (group_mul G g (group_mul G (group_pow G u n) (group_inv G g))) /\
      (!z. z IN group_carrier J /\ (!c. c IN m ==> (e:H->B->B) c z = group_id J)
           ==> (act:A->B->B)
                 (group_mul G g (group_mul G (group_pow G u n)
                    (group_inv G g))) z = act s z)`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `group_mul G h (s:A)`)) THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_LID];
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`r:H ring`; `m:H->bool`; `G:A group`; `J:B group`;
                       `e:H->B->B`; `act:A->B->B`; `s:A`; `z:B`]
          MTORSION_ACT_STABLE) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `group_carrier J:B->bool`; `act:A->B->B`;
                     `h:A`; `s:A`; `z:B`] GROUP_ACTION_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
            ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier J /\ (!c. c IN m ==> (e:H->B->B) c y = group_id J)
          ==> (act:A->B->B) u (act u y) =
              group_mul J (e ((tq:num->H) l) (act u y))
                          (e (ring_neg r (ring_of_num r l)) y)`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:B` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`l:num`; `u:A`; `y:B`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXISTS_TAC `1` THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[EXP_1; GSYM(MATCH_MP MODULE_OF_NUM_SMUL th)]);
        DISCH_TAC] THEN
      MATCH_MP_TAC MODULE_QUADRATIC_SOLVE THEN MODULE_ASM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier J
          ==> (act:A->B->B) (group_inv G g) (act g z) = z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `group_carrier J:B->bool`; `act:A->B->B`;
                     `group_inv G (g:A)`; `g:A`; `z:B`] GROUP_ACTION_MUL) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier J /\ (!c. c IN m ==> (e:H->B->B) c z = group_id J)
          ==> (act:A->B->B) s (act g z) = act g (act (group_pow G u n) z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:H ring`; `m:H->bool`; `G:A group`; `J:B group`;
                     `e:H->B->B`; `act:A->B->B`; `g:A`; `z:B`]
        MTORSION_ACT_STABLE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(act:A->B->B) g z` o check (fun th ->
        free_in `group_inv G (g:A)` (concl th) &&
        free_in `group_pow G (u:A) n` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`G:A group`; `group_carrier J:B->bool`; `act:A->B->B`;
                     `group_mul G g (group_mul G (group_pow G u n)
                        (group_inv G g)):A`; `g:A`;
                            `z:B`] GROUP_ACTION_MUL) THEN
      ANTS_TAC THENL [DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
                      DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `group_carrier J:B->bool`; `act:A->B->B`;
                     `g:A`; `group_pow G (u:A) n`; `z:B`] GROUP_ACTION_MUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; DISCH_THEN SUBST1_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; GSYM GROUP_MUL_ASSOC;
                        GROUP_MUL_LINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    ABBREV_TAC `y = (act:A->B->B) (group_inv G g) x` THEN
    SUBGOAL_THEN `(y:B) IN group_carrier J /\
                  (!c. c IN m ==> (e:H->B->B) c y = group_id J)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN
      MP_TAC(ISPECL [`r:H ring`; `m:H->bool`; `G:A group`; `J:B group`;
                     `e:H->B->B`; `act:A->B->B`; `group_inv G (g:A)`; `x:B`]
        MTORSION_ACT_STABLE) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `x = (act:A->B->B) g y` SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN
      MP_TAC(ISPECL [`G:A group`; `group_carrier J:B->bool`; `act:A->B->B`;
                     `g:A`; `group_inv G (g:A)`; `x:B`] GROUP_ACTION_MUL) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:A->B->B) (group_pow G u n) y IN group_carrier J /\
      (!c. c IN m ==> (e:H->B->B) c (act (group_pow G u n) y) = group_id J)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:H ring`; `m:H->bool`; `G:A group`; `J:B group`;
                     `e:H->B->B`; `act:A->B->B`; `group_pow G (u:A) n`; `y:B`]
        MTORSION_ACT_STABLE) THEN
      ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:A->B->B) s (act g y) = act g (act (group_pow G u n) y)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:A->B->B) s (act g (act (group_pow G u n) y)) =
      act g (act (group_pow G u n) (act (group_pow G u n) y))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:H ring`; `m:H->bool`; `G:A group`; `J:B group`;
                   `e:H->B->B`; `act:A->B->B`; `rho:A->(H->bool)^2^2`; `u:A`;
                   `(tq:num->H) l`; `ring_of_num (r:H ring) l`]
      MTORSION_FROB_POW_EXPAND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:H` (X_CHOOSE_THEN `b:H` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_matrix_trace (quotient_ring r m) ((rho:A->(H->bool)^2^2) s) =
      ring_coset r m (ring_add r (ring_mul r a ((tq:num->H) l))
                                 (ring_add r b b)) /\
      ring_matrix_det (quotient_ring r m) ((rho:A->(H->bool)^2^2) s) =
      ring_coset r m
       (ring_add r (ring_add r (ring_mul r (ring_mul r a a) (ring_of_num r l))
                               (ring_mul r (ring_mul r a b) ((tq:num->H) l)))
                   (ring_mul r b b))`
    ASSUME_TAC THENL
     [DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW;
         GL_TRACE_DET_CONJUGATE];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(t:H) IN
      ring_matrix_trace (quotient_ring r m) ((rho:A->(H->bool)^2^2) s)` THEN
    UNDISCH_TAC
     `(d:H) IN
      ring_matrix_det (quotient_ring r m) ((rho:A->(H->bool)^2^2) s)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`r:H ring`; `m:H->bool`; `G:A group`; `J:B group`;
                   `e:H->B->B`; `act:A->B->B`; `g:A`;
                   `y:B`]
      MTORSION_ACT_STABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:H ring`; `m:H->bool`; `G:A group`; `J:B group`;
                   `e:H->B->B`; `act:A->B->B`; `g:A`;
                   `(act:A->B->B) (group_pow G u n) y`]
      MTORSION_ACT_STABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(e:H->B->B) t (act g ((act:A->B->B) (group_pow G u n) y)) =
      e (ring_add r (ring_mul r a ((tq:num->H) l)) (ring_add r b b))
        (act g ((act:A->B->B) (group_pow G u n) y)) /\
      (e:H->B->B) d (act g y) =
      e (ring_add r (ring_add r (ring_mul r (ring_mul r a a) (ring_of_num r l))
                     (ring_mul r (ring_mul r a b) ((tq:num->H) l)))
           (ring_mul r b b)) (act g y)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MTORSION_COSET_SMUL THEN
      MAP_EVERY EXISTS_TAC [`r:H ring`; `m:H->bool`; `J:B group`] THEN
      DEEP_ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism (r:H ring) ((J:B group,e:H->B->B),(J,e))
        ((act:A->B->B) g)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `(act:A->B->B) g
        (group_mul J (act (group_pow G u n) (act (group_pow G u n) y))
           (e (ring_add r
                (ring_add r (ring_mul r (ring_mul r a a) (ring_of_num r l))
                     (ring_mul r (ring_mul r a b) ((tq:num->H) l)))
           (ring_mul r b b)) y))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> DEEP_ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th;
        GROUP_MUL; GROUP_POW; RING_ADD; RING_MUL; RING_OF_NUM]);
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(act:A->B->B) g
        (e (ring_add r (ring_mul r a ((tq:num->H) l)) (ring_add r b b))
           ((act:A->B->B) (group_pow G u n) y))` THEN
    CONJ_TAC THENL
     [ALL_TAC; FIRST_ASSUM(fun th -> DEEP_ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th;
        GROUP_MUL; GROUP_POW; RING_ADD; RING_MUL; RING_OF_NUM])] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:H ring`; `J:B group`; `e:H->B->B`; `(act:A->B->B) u`;
                   `(tq:num->H) l`; `ring_of_num (r:H ring) l`; `y:B`;
                   `a:H`; `b:H`] MODULE_ENDO_QUADRATIC_STEP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM]; DISCH_TAC] THEN
    FIRST_ASSUM(fun th -> DEEP_ASM_SIMP_TAC[MATCH_MP MODULE_COMB_RULES th;
      RING_ADD; RING_MUL; RING_NEG; RING_OF_NUM]) THEN
    BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN RING_GOAL_TAC);;
