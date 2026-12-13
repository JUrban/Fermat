(* ========================================================================= *)
(* Base change of completions of number fields and idempotent orbits.        *)
(*                                                                           *)
(* 1. A finite reduced algebra A over a field F that is not a field, with a  *)
(*    ring endomorphism s such that s^n = 1 for a prime n and whose fixed    *)
(*    points lie in the image of F, has an idempotent e with e s^i(e) = 0    *)
(*    for 0 < i < n and the sum of the s^i(e) over i < n equal to 1.         *)
(* 2. For hl : k -> l, hk : k -> k', hm : l -> m, hn : k' -> m with          *)
(*    m = k'l, [m:k'] = [l:k], v a nonzero prime of O_k with only one prime  *)
(*    w of O_l above it, [L_w:K_v] = [l:k] and vv a prime of O_k' above v,   *)
(*    the completion fibre of m above vv is K'_vv (x)_K_v L_w as a           *)
(*    K'_vv-algebra.                                                         *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "Algebra/completelocal.ml";;
needs "ANT/different.ml";;
needs "FLT/semilocal_ideles.ml";;

(* ------------------------------------------------------------------------- *)
(* With F the fixed ring as the image of h : F -> A. Local lets:             *)
(* ITER_RING_HOMOMORPHISM (a copy of RING_HOMOMORPHISM_ITER,                 *)
(* FLT/twtowerh1.ml) and IDEMPOTENT_OF_MAXIMAL_UNIQUE (a copy of             *)
(* IHARA_IDEMPOTENT_OF_MAXIMAL_UNIQUE, FLT/iharasplit.ml); then the          *)
(* primitive idempotent of a maximal ideal is orthogonal to its other        *)
(* iterates.                                                                 *)
(* ------------------------------------------------------------------------- *)
let IDEMPOTENT_ORBIT_PARTITION_OF_UNITY =
  let ITER_PRIME_PERIOD_FIXED = prove
   (`!(s:B->B) x i n.
       prime n /\ 0 < i /\ i < n /\ ITER n s x = x /\ ITER i s x = x
       ==> s x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!m p y. ITER (m + p) (s:B->B) y = ITER m s (ITER p s y)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; ITER]; ALL_TAC] THEN
    SUBGOAL_THEN `!p. ITER p (s:B->B) x = x ==> !k. ITER (k * p) s x = x`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ITER] THEN
      ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!p k. ITER p (s:B->B) x = x ==> ITER (1 + k * p) s x = s x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[num_CONV `1:num`;
         ITER];
      ALL_TAC] THEN
    MP_TAC(SPECL [`i:num`; `n:num`] BEZOUT_ADD) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `u:num`
      (X_CHOOSE_THEN `w:num` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC))))
          THEN
    SUBGOAL_THEN `(d:num) = 1` SUBST_ALL_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `d:num` o CONJUNCT2 o
        GEN_REWRITE_RULE I [prime]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
        SUBST_ALL_TAC) THEN
      UNDISCH_TAC `(n:num) divides i` THEN DISCH_THEN(MP_TAC o MATCH_MP
          DIVIDES_LE)
          THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC) THENL
     [SUBGOAL_THEN `ITER (u * i) (s:B->B) x = ITER (1 + w * n) s x` MP_TAC THENL
       [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC `(i:num) * u = n * w + 1` THEN CONV_TAC NUM_RING;
        ASM_SIMP_TAC[] THEN MESON_TAC[]];
      SUBGOAL_THEN `ITER (u * n) (s:B->B) x = ITER (1 + w * i) s x` MP_TAC THENL
       [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC `(n:num) * u = i * w + 1` THEN CONV_TAC NUM_RING;
        ASM_SIMP_TAC[] THEN MESON_TAC[]]]) in
  let FIELD_IMAGE_IDEMPOTENT_01 = prove
   (`!(f:A ring) (a:B ring) h x.
       field f /\ ring_homomorphism(f,a) h /\ ring_mul a x x = x /\
       (?c. c IN ring_carrier f /\ x = h c)
       ==> x = ring_0 a \/ x = ring_1 a`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)))) THEN
    ASM_CASES_TAC `c = ring_0(f:A ring)` THENL
     [DISJ1_TAC THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0];
      DISJ2_TAC THEN REWRITE_TAC[GSYM RING_UNIT_IDEMPOTENT_EQ_1] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `f:A ring` THEN ASM_SIMP_TAC[FIELD_UNIT]]) in
  let ITER_RING_HOMOMORPHISM = prove
   (`!r (f:A->A).
          ring_homomorphism(r,r) f ==> !n. ring_homomorphism(r,r) (ITER n f)`,
    (* Library/ringtheory.ml *)
    ACCEPT_TAC RING_HOMOMORPHISM_ITER) in
  let IDEMPOTENT_OF_MAXIMAL_UNIQUE = prove
   (`!(b:B ring) mm e e'.
          maximal_ideal b mm /\
          e IN ring_carrier b /\ ring_mul b e e = e /\ ~(e IN mm) /\
          (!J. maximal_ideal b J /\ ~(J = mm) ==> e IN J) /\
          e' IN ring_carrier b /\ ring_mul b e' e' = e' /\ ~(e' IN mm) /\
          (!J. maximal_ideal b J /\ ~(J = mm) ==> e' IN J)
          ==> e = e'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x y:B. x IN ring_carrier b /\ ring_mul b x x = x /\
              (!J. maximal_ideal b J /\ ~(J = mm) ==> x IN J) /\
              y IN ring_carrier b /\ ring_mul b y y = y /\ ~(y IN mm)
              ==> ring_mul b x (ring_sub b (ring_1 b) y) = ring_0 b`
    (fun th -> MP_TAC(SPECL [`e:B`; `e':B`] th) THEN
               MP_TAC(SPECL [`e':B`; `e:B`] th)) THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC JACOBSON_RADICAL_IDEMPOTENT THEN CONJ_TAC THENL
       [REWRITE_TAC[jacobson_radical; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1] THEN
        X_GEN_TAC `J:B->bool` THEN DISCH_TAC THEN
        SUBGOAL_THEN `ring_ideal b (J:B->bool)` ASSUME_TAC THENL
         [ASM_MESON_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
        ASM_CASES_TAC `J:B->bool = mm` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN
          MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `prime_ideal b (mm:B->bool)` MP_TAC THENL
           [MATCH_MP_TAC MAXIMAL_IMP_PRIME_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
            ALL_TAC] THEN
          REWRITE_TAC[prime_ideal] THEN
          DISCH_THEN(MP_TAC o SPECL [`y:B`; `ring_sub b (ring_1 b) y:B`] o
            CONJUNCT2) THEN
          ASM_SIMP_TAC[RING_SUB; RING_1] THEN
          SUBGOAL_THEN `ring_mul b y (ring_sub b (ring_1 b) y) = ring_0 b:B`
          SUBST1_TAC THENL
           [UNDISCH_TAC `ring_mul b y y:B = y` THEN RING_TAC THEN
            ASM_REWRITE_TAC[];
            ASM_SIMP_TAC[IN_RING_IDEAL_0]];
          MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
          ASM_SIMP_TAC[RING_SUB; RING_1]];
        UNDISCH_TAC `ring_mul b y y:B = y` THEN
        UNDISCH_TAC `ring_mul b x x:B = x` THEN RING_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN RING_TAC THEN ASM_REWRITE_TAC[]) in
  let IDEMPOTENT_BELOW_PRIMITIVE = prove
   (`!(a:B ring) E M0 g.
       (!M. maximal_ideal a M ==> E M IN ring_carrier a) /\
       (!M M'. maximal_ideal a M /\ maximal_ideal a M'
               ==> ring_mul a (E M) (E M') = if M = M' then E M else ring_0 a)
                   /\
       (!M M'. maximal_ideal a M /\ maximal_ideal a M'
               ==> (E M IN M' <=> ~(M = M'))) /\
       maximal_ideal a M0 /\
       g IN ring_carrier a /\ ring_mul a g g = g /\ ring_mul a (E M0) g = g
       ==> g = ring_0 a \/ g = E M0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!J. maximal_ideal a J /\ ~(J = M0) ==> (g:B) IN J`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_ideal a (J:B->bool)` ASSUME_TAC THENL
       [ASM_MESON_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th] THEN
        ASSUME_TAC th) THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(g:B) IN M0` THENL
     [DISJ1_TAC THEN MATCH_MP_TAC JACOBSON_RADICAL_IDEMPOTENT THEN
      ASM_REWRITE_TAC[jacobson_radical; IN_ELIM_THM] THEN
      X_GEN_TAC `J:B->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `J:B->bool = M0` THEN ASM_SIMP_TAC[];
      DISJ2_TAC THEN MATCH_MP_TAC IDEMPOTENT_OF_MAXIMAL_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`a:B ring`; `M0:B->bool`] THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `J:B->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]) in
  let ORBIT_PRIMITIVE_ORTHOGONAL = prove
   (`!(a:B ring) E M0 (s:B->B) n i.
       (!M. maximal_ideal a M ==> E M IN ring_carrier a) /\
       (!M M'. maximal_ideal a M /\ maximal_ideal a M'
               ==> ring_mul a (E M) (E M') = if M = M' then E M else ring_0 a)
                   /\
       (!M M'. maximal_ideal a M /\ maximal_ideal a M'
               ==> (E M IN M' <=> ~(M = M'))) /\
       maximal_ideal a M0 /\ ring_homomorphism(a,a) s /\ prime n /\
       (!x. x IN ring_carrier a ==> ITER n s x = x) /\
       ~(s(E M0) = E M0) /\ 0 < i /\ i < n
       ==> ring_mul a (E M0) (ITER i s (E M0)) = ring_0 a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!m p y. ITER (m + p) (s:B->B) y = ITER m s (ITER p s y)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; ITER]; ALL_TAC] THEN
    SUBGOAL_THEN `!k. ring_homomorphism(a,a) (ITER k (s:B->B))` ASSUME_TAC THENL
     [MATCH_MP_TAC ITER_RING_HOMOMORPHISM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k x. x IN ring_carrier a ==> ITER k (s:B->B) x IN ring_carrier a`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism] o
        SPEC `k:num`) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!k. ITER k (s:B->B) (ring_0 a) = ring_0 a` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal a (M0:B->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN `(E:(B->bool)->B) M0 IN ring_carrier a /\
                  ring_mul a (E M0) (E M0) = E M0 /\ ~(E M0 IN M0)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!k. ITER k (s:B->B) (E M0) IN ring_carrier a /\
                      ring_mul a (ITER k s (E M0)) (ITER k s (E M0)) =
                      ITER k s ((E:(B->bool)->B) M0)` ASSUME_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`a:B ring`; `a:B ring`; `ITER k (s:B->B)`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(E:(B->bool)->B) M0`;
                                 `(E:(B->bool)->B) M0`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier a ==> ITER (n - i) (s:B->B) (ITER i s y) = y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `ITER ((n - i) + i) (s:B->B) y` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        SUBGOAL_THEN `((n:num) - i) + i = n` SUBST1_TAC THENL
         [UNDISCH_TAC `(i:num) < n` THEN ARITH_TAC; ASM_SIMP_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:B ring`; `E:(B->bool)->B`; `M0:B->bool`;
             `ring_mul a ((E:(B->bool)->B) M0) (ITER i (s:B->B) (E M0))`]
      IDEMPOTENT_BELOW_PRIMITIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `i:num`) THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL];
        UNDISCH_TAC `ring_mul a (ITER i (s:B->B) (E M0)) (ITER i s (E M0)) =
                     ITER i s ((E:(B->bool)->B) M0)` THEN
        UNDISCH_TAC `ring_mul a ((E:(B->bool)->B) M0) (E M0) = E M0` THEN
        RING_TAC THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `ring_mul a ((E:(B->bool)->B) M0) (E M0) = E M0` THEN
        RING_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `ITER (n - i) (s:B->B) (ITER i s (E M0)) =
                  (E:(B->bool)->B) M0`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul a (ITER (n - i) (s:B->B) (E M0)) (E M0) =
                  ITER (n - i) s ((E:(B->bool)->B) M0)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`a:B ring`; `a:B ring`; `ITER (n - i) (s:B->B)`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(E:(B->bool)->B) M0`;
                                 `ITER i (s:B->B) ((E:(B->bool)->B) M0)`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:B ring`; `E:(B->bool)->B`; `M0:B->bool`;
                   `ITER (n - i) (s:B->B) ((E:(B->bool)->B) M0)`]
      IDEMPOTENT_BELOW_PRIMITIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [SUBGOAL_THEN `(E:(B->bool)->B) M0 = ring_0 a` ASSUME_TAC THENL
       [TRANS_TAC EQ_TRANS `ITER (i + (n - i)) (s:B->B) ((E:(B->bool)->B) M0)`
           THEN
        CONJ_TAC THENL
         [SUBGOAL_THEN `(i:num) + (n - i) = n` SUBST1_TAC THENL
           [UNDISCH_TAC `(i:num) < n` THEN ARITH_TAC; ASM_SIMP_TAC[]];
          ASM_REWRITE_TAC[]];
        ASM_SMT_TAC[IN_RING_IDEAL_0]];
      SUBGOAL_THEN `(s:B->B) ((E:(B->bool)->B) M0) = E M0` MP_TAC THENL
       [MATCH_MP_TAC ITER_PRIME_PERIOD_FIXED THEN
        MAP_EVERY EXISTS_TAC [`n - i:num`; `n:num`] THEN
        ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
        ASM_REWRITE_TAC[]]]) in
  prove
   (`!(f:A ring) (a:B ring) (h:A->B) (s:B->B) n.
        field f /\ finite_algebra (f,a) h /\
        (!z. ring_nilpotent a z ==> z = ring_0 a) /\
        ring_homomorphism(a,a) s /\ prime n /\
        (!x. x IN ring_carrier a ==> ITER n s x = x) /\
        (!x. x IN ring_carrier a /\ s x = x
             ==> ?c. c IN ring_carrier f /\ x = h c) /\
        ~field a
        ==> ?e. e IN ring_carrier a /\ ring_mul a e e = e /\
                (!i. 0 < i /\ i < n ==> ring_mul a e (ITER i s e) = ring_0 a) /\
                ring_sum a {i | i < n} (\i. ITER i s e) = ring_1 a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(f,a) (h:A->B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[finite_algebra]; ALL_TAC] THEN
    SUBGOAL_THEN `!m p y. ITER (m + p) (s:B->B) y = ITER m s (ITER p s y)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; ITER]; ALL_TAC] THEN
    SUBGOAL_THEN `!k. ring_homomorphism(a,a) (ITER k (s:B->B))` ASSUME_TAC THENL
     [MATCH_MP_TAC ITER_RING_HOMOMORPHISM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k x. x IN ring_carrier a ==> ITER k (s:B->B) x IN ring_carrier a`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism] o
        SPEC `k:num`) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!k. ITER k (s:B->B) (ring_0 a) = ring_0 a` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `trivial_ring(a:B ring)` THENL
     [EXISTS_TAC `ring_0 a:B` THEN ASM_REWRITE_TAC[RING_0] THEN
      UNDISCH_TAC `trivial_ring(a:B ring)` THEN REWRITE_TAC[trivial_ring] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `!x:B. x IN ring_carrier a ==> x = ring_0 a` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
      ASM_MESON_TAC[RING_MUL; RING_0; RING_SUM; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `artinian_ring(a:B ring)` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`f:A ring`; `a:B ring`; `h:A->B`; `{ring_0 f:A}`]
        FINITE_ALGEBRA_MAXIMAL_IDEAL_ARTINIAN) THEN
      ASM_SIMP_TAC[FIELD_IMP_NOETHERIAN_RING; MAXIMAL_IDEAL_0; IN_SING] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ARTINIAN_RING_IDEMPOTENTS) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `E:(B->bool)->B` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPEC `a:B ring` MAXIMAL_IDEAL_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `M0:B->bool`) THEN
    SUBGOAL_THEN `ring_ideal a (M0:B->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN `(E:(B->bool)->B) M0 IN ring_carrier a /\
                  ring_mul a (E M0) (E M0) = E M0 /\ ~(E M0 IN M0) /\
                  ~(E M0 = ring_0 a)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[IN_RING_IDEAL_0]; ALL_TAC] THEN
    ASM_CASES_TAC `(s:B->B) ((E:(B->bool)->B) M0) = E M0` THENL
     [SUBGOAL_THEN `(E:(B->bool)->B) M0 = ring_1 a` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`f:A ring`; `a:B ring`; `h:A->B`;
                       `(E:(B->bool)->B) M0`] FIELD_IMAGE_IDEMPOTENT_01) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `!J. maximal_ideal a J ==> J = (M0:B->bool)` ASSUME_TAC THENL
       [X_GEN_TAC `J:B->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        SUBGOAL_THEN `ring_1 a IN (J:B->bool)` MP_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SMT_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL];
        ALL_TAC] THEN
      SUBGOAL_THEN `M0 = {ring_0 a:B}` ASSUME_TAC THENL
       [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; IN_SING] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(x:B) IN jacobson_radical a` MP_TAC THENL
           [REWRITE_TAC[jacobson_radical; IN_ELIM_THM] THEN
            ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
            ALL_TAC] THEN
          FIRST_ASSUM(fun th ->
            REWRITE_TAC[MATCH_MP ARTINIAN_RING_JACOBSON_RADICAL th]) THEN
          REWRITE_TAC[radical; IN_ELIM_THM; IN_SING] THEN STRIP_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ring_nilpotent] THEN
          ASM_SMT_TAC[];
          REWRITE_TAC[SUBSET; IN_SING] THEN ASM_SMT_TAC[IN_RING_IDEAL_0]];
        ALL_TAC] THEN
      UNDISCH_TAC `~field(a:B ring)` THEN REWRITE_TAC[GSYM MAXIMAL_IDEAL_0] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `0 < (n:num)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!i. 0 < i /\ i < n ==>
        ring_mul a ((E:(B->bool)->B) M0) (ITER i (s:B->B) (E M0)) = ring_0 a`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ORBIT_PRIMITIVE_ORTHOGONAL THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!k. ITER k (s:B->B) (E M0) IN ring_carrier a /\
                      ring_mul a (ITER k s (E M0)) (ITER k s (E M0)) =
                      ITER k s ((E:(B->bool)->B) M0)` ASSUME_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`a:B ring`; `a:B ring`; `ITER k (s:B->B)`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(E:(B->bool)->B) M0`;
                                 `(E:(B->bool)->B) M0`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. i < j /\ j < n
            ==> ring_mul a (ITER i (s:B->B) ((E:(B->bool)->B) M0))
                           (ITER j s (E M0)) = ring_0 a`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_mul a (ITER i (s:B->B) ((E:(B->bool)->B) M0))
                   (ITER i s (ITER (j - i) s (E M0)))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN
        TRANS_TAC EQ_TRANS
         `ITER (i + (j - i)) (s:B->B) ((E:(B->bool)->B) M0)` THEN
        CONJ_TAC THENL
         [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`a:B ring`; `a:B ring`; `ITER i (s:B->B)`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(E:(B->bool)->B) M0`;
         `ITER (j - i) (s:B->B) ((E:(B->bool)->B) M0)`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `ring_mul a ((E:(B->bool)->B) M0)
                      (ITER (j - i) (s:B->B) (E M0)) = ring_0 a`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. i < n /\ j < n
            ==> ring_mul a (ITER i (s:B->B) ((E:(B->bool)->B) M0))
                           (ITER j s (E M0)) =
                if j = i then ITER i s (E M0) else ring_0 a`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_CASES_TAC `j:num = i` THEN ASM_REWRITE_TAC[]
         THEN
      SUBGOAL_THEN `i < j \/ j < (i:num)` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`a:B ring`; `ITER i (s:B->B) ((E:(B->bool)->B) M0)`;
                     `ITER j (s:B->B) ((E:(B->bool)->B) M0)`] RING_MUL_SYM) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> ring_mul a (ITER i (s:B->B) ((E:(B->bool)->B) M0))
                (ring_sum a {j | j < n} (\j. ITER j s (E M0))) =
              ITER i s (E M0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`a:B ring`; `\j. ITER j (s:B->B) ((E:(B->bool)->B) M0)`;
                     `ITER i (s:B->B) ((E:(B->bool)->B) M0)`; `{j:num | j < n}`]
        RING_SUM_LMUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS
       `ring_sum a {j:num | j < n}
          (\j. if j = i then ITER i (s:B->B) ((E:(B->bool)->B) M0)
               else ring_0 a)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul a
        (ring_sum a {i | i < n} (\i. ITER i (s:B->B) ((E:(B->bool)->B) M0)))
        (ring_sum a {i | i < n} (\i. ITER i s (E M0))) =
      ring_sum a {i | i < n} (\i. ITER i s (E M0))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`a:B ring`; `\i. ITER i (s:B->B) ((E:(B->bool)->B) M0)`;
        `ring_sum a {i | i < n} (\i. ITER i (s:B->B) ((E:(B->bool)->B) M0))`;
        `{i:num | i < n}`] RING_SUM_RMUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_SUM] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:B->B)
        (ring_sum a {i | i < n} (\i. ITER i s ((E:(B->bool)->B) M0))) =
      ring_sum a {i | i < n} (\i. ITER i s (E M0))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\i. ITER i (s:B->B) ((E:(B->bool)->B) M0)`;
                     `{i:num | i < n}`]
       (MATCH_MP RING_HOMOMORPHISM_SUM
         (ASSUME `ring_homomorphism(a,a) (s:B->B)`))) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_sum a {i | i < n}
          (\i. ITER (1 + i) (s:B->B) ((E:(B->bool)->B) M0))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN
        REWRITE_TAC[o_THM; IN_ELIM_THM; ITER; ARITH_RULE `1 + i = SUC i`];
        ALL_TAC] THEN
      SUBGOAL_THEN `{i:num | i < 1} = {0}` ASSUME_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`a:B ring`; `\i. ITER i (s:B->B) ((E:(B->bool)->B) M0)`;
                     `n:num`; `1:num`] RING_SUM_NUMSEG_LT_ADD) THEN
      SUBST1_TAC(ARITH_RULE `(n:num) + 1 = 1 + n`) THEN
      REWRITE_TAC[RING_SUM_NUMSEG_LT_ADD] THEN
      ASM_SIMP_TAC[RING_SUM_SING; ADD_CLAUSES; ITER] THEN
      MP_TAC(ISPECL [`a:B ring`;
        `ring_sum a {i | i < n} (\i. ITER i (s:B->B) ((E:(B->bool)->B) M0))`;
        `(E:(B->bool)->B) M0`] RING_ADD_SYM) THEN
      ASM_SIMP_TAC[RING_SUM; RING_ADD_LCANCEL];
      ALL_TAC] THEN
    EXISTS_TAC `(E:(B->bool)->B) M0` THEN REWRITE_TAC[CONJ_ASSOC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a:B ring`; `h:A->B`;
       `ring_sum a {i | i < n} (\i. ITER i (s:B->B) ((E:(B->bool)->B) M0))`]
      FIELD_IMAGE_IDEMPOTENT_01) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ACCEPT_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0:num`) THEN
    ASM_REWRITE_TAC[ITER] THEN ASM_SMT_TAC[RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Local lets: copies of ADIC_COMPLETION_FIELD_HOM_TOWER                     *)
(* (FLT/ideleclass_pgroup.ml), TENSOR_RING_FREE_BASIS                        *)
(* (FLT/heckereduced.ml) and CURVE_BASE_CHANGE_SPAN_JMUL, _SPAN_MUL,         *)
(* _SUBRING_GENERATED_SPAN (FLT/curvebcplaces.ml), then the fibre, basis     *)
(* and iso steps.                                                            *)
(* ------------------------------------------------------------------------- *)
let EXISTS_TENSOR_ADICCOMPLETION_ALGEQUIV_OF_BASECHANGE =
  let ADIC_COMPLETION_FIELD_HOM_TOWER = prove
   (`!(k:A ring) (l:B ring) (N:C ring) h j P W W' x.
          number_field k /\ number_field l /\ number_field N /\
          ring_homomorphism(k,l) h /\ ring_homomorphism(l,N) j /\
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
          prime_ideal (ring_of_integers N) W' /\ IMAGE j W SUBSET W' /\
          x IN ring_carrier(fraction_ring(adic_completion_ring
                                           (ring_of_integers k) P))
          ==> adic_completion_field_hom (ring_of_integers l,ring_of_integers N)
               j W W'
               (adic_completion_field_hom (ring_of_integers k,ring_of_integers
                   l)
                 h P W x) =
              adic_completion_field_hom (ring_of_integers k,ring_of_integers N)
               (j o h) P W' x`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B) /\
      ring_monomorphism(ring_of_integers l,ring_of_integers N) (j:B->C)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `N:C ring`; `j:B->C`; `W:B->bool`; `W':C->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier(ring_of_integers k) /\
           ((j:B->C) o (h:A->B)) a IN W'} = P`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B)
                   x IN W}` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN X_GEN_TAC `a:A` THEN
      ASM_CASES_TAC `a IN ring_carrier(ring_of_integers(k:A ring))` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:A->B) a IN ring_carrier(ring_of_integers l)`
        ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]
           o
          CONJUNCT1 o GEN_REWRITE_RULE I [ring_monomorphism] o
          check (fun th -> concl th =
            `ring_monomorphism(ring_of_integers k,ring_of_integers l)
             (h:A->B)`)) THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `{x | x IN ring_carrier(ring_of_integers l) /\ (j:B->C) x IN W'} = W`
           THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `(h:A->B) a`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[adic_completion_field_hom] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`; `ring_of_integers(l:B ring)`;
      `ring_of_integers(N:C ring)`; `h:A->B`; `j:B->C`;
      `P:A->bool`; `W:B->bool`; `W':C->bool`;
      `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) P)`;
      `fraction_ring(adic_completion_ring (ring_of_integers(l:B ring)) W)`;
      `fraction_ring(adic_completion_ring (ring_of_integers(N:C ring)) W')`;
      `ring_fractionate (adic_completion_ring (ring_of_integers(k:A ring)) P)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
      `ring_fractionate (adic_completion_ring (ring_of_integers(l:B ring)) W)
        {a | ring_regular (adic_completion_ring (ring_of_integers l) W) a}`;
      `ring_fractionate (adic_completion_ring (ring_of_integers(N:C ring)) W')
        {a | ring_regular (adic_completion_ring (ring_of_integers N) W') a}`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]) in
  let TENSOR_RING_FREE_BASIS = prove
   (`!(r:A ring) (s:B ring) (t:C ring) (h:A->B) (k:A->C) n (w:num->C).
          ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
          free_basis (r,t) k n w
          ==> free_basis (s,tensor_ring (r,s,t) (h,k))
                         (tensor_ring_inl (r,s,t) (h,k)) n
                         (tensor_ring_inr (r,s,t) (h,k) o w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(s:B ring,tensor_ring (r:A ring,s,t:C ring) (h,k))
                       (tensor_ring_inl (r,s,t) (h:A->B,k:A->C)) /\
      ring_homomorphism(t:C ring,tensor_ring (r:A ring,s:B ring,t) (h,k))
                       (tensor_ring_inr (r,s,t) (h:A->B,k:A->C))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                   RING_HOMOMORPHISM_TENSOR_RING_INR];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [free_basis]) THEN
    REWRITE_TAC[free_basis; o_THM] THEN
    MATCH_MP_TAC(TAUT `a /\ c /\ b ==> a /\ b /\ c`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `c:num->B` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN
       DISCH_TAC THEN
       ABBREV_TAC
        `bj = \(x:B) (y:C). ring_mul s x
                              ((h:A->B) (basis_coordinates (r,t) (k:A->C) n w y
                                j))` THEN
       SUBGOAL_THEN
        `module_bilinear (r:A ring)
           (algebra_module (r,s:B ring) (h:A->B),
            algebra_module (r,t:C ring) (k:A->C),
            algebra_module (r,s) h) (bj:B->C->B)`
       ASSUME_TAC THENL
        [EXPAND_TAC "bj" THEN
         REWRITE_TAC[algebra_module; MODULE_BILINEAR; RING_ADDITIVE_GROUP] THEN
         SUBGOAL_THEN
          `!y. y IN ring_carrier t
               ==> (h:A->B) (basis_coordinates (r,t) (k:A->C) n w y j) IN
                   ring_carrier s`
         ASSUME_TAC THENL
          [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
            BASIS_COORDINATES_IN_CARRIER];
           ALL_TAC] THEN
         REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
         ASM_SIMP_TAC[RING_MUL; RING_ADD_RDISTRIB; BASIS_COORDINATES_ADD;
                      BASIS_COORDINATES_LMUL; BASIS_COORDINATES_IN_CARRIER] THEN
         ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
                       RING_HOMOMORPHISM_IN_CARRIER;
                         BASIS_COORDINATES_IN_CARRIER;
                       RING_ADD_LDISTRIB; RING_MUL_ASSOC; RING_MUL_SYM;
                         RING_MUL];
         ALL_TAC] THEN
       MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s:B ring) (h:A->B)`;
                      `algebra_module (r,t:C ring) (k:A->C)`;
                      `algebra_module (r,s:B ring) (h:A->B)`; `bj:B->C->B`]
         TENSOR_LIFT_GEN) THEN
       ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
       ABBREV_TAC
        `L = tensor_lift (r:A ring)
               (algebra_module (r,s:B ring) (h:A->B),
                algebra_module (r,t:C ring) (k:A->C))
               (algebra_module (r,s) h) (bj:B->C->B)` THEN
       DISCH_THEN(CONJUNCTS_THEN2
         (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
         ASSUME_TAC) THEN
       ASM_SIMP_TAC[GSYM RING_ADDITIVE_GROUP_TENSOR_RING] THEN
       REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
       RULE_ASSUM_TAC(REWRITE_RULE[algebra_module; RING_ADDITIVE_GROUP]) THEN
       SUBGOAL_THEN
        `!i. i < n
             ==> (L:((B#C->A)->bool)->B)
                   (ring_mul (tensor_ring (r,s,t) (h,k))
                      (tensor_ring_inl (r,s:B ring,t:C ring) (h:A->B,k:A->C)
                         ((c:num->B) i))
                      (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i))) =
                 if i = j then c j else ring_0 s`
       ASSUME_TAC THENL
        [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
         ASM_SIMP_TAC[TENSOR_RING_MUL_INL_INR] THEN
         REWRITE_TAC[algebra_module] THEN ASM_SIMP_TAC[] THEN
         EXPAND_TAC "bj" THEN ASM_SIMP_TAC[BASIS_COORDINATES_BASIS] THEN
         ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THENL
          [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
            RING_HOMOMORPHISM_1) THEN
           ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
           MATCH_MP_TAC RING_MUL_RID THEN ASM_SIMP_TAC[];
           MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
             RING_HOMOMORPHISM_0) THEN
           ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
           MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[]];
         ALL_TAC] THEN
       TRANS_TAC EQ_TRANS
        `ring_sum s {i | i < n} (\i. if i = j then (c:num->B) j else ring_0
          s)` THEN
       CONJ_TAC THENL
        [REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
         ALL_TAC] THEN
       TRANS_TAC EQ_TRANS
        `ring_sum s {i | i < n}
           (\i. (L:((B#C->A)->bool)->B)
                   (ring_mul (tensor_ring (r,s,t) (h,k))
                      (tensor_ring_inl (r,s:B ring,t:C ring) (h:A->B,k:A->C)
                         ((c:num->B) i))
                      (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i))))` THEN
       CONJ_TAC THENL
        [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
       MP_TAC(ISPECL
        [`ring_additive_group (tensor_ring (r:A ring,s:B ring,t:C ring)
                                           (h:A->B,k:A->C))`;
         `ring_additive_group (s:B ring)`; `L:((B#C->A)->bool)->B`;
         `{i:num | i < n}`;
         `\i. ring_mul (tensor_ring (r,s,t) (h,k))
                (tensor_ring_inl (r,s:B ring,t:C ring) (h:A->B,k:A->C)
                   ((c:num->B) i))
                (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i))`]
         GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
       ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
                    GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_NUMSEG_LT;
                    FINITE_RESTRICT; o_DEF] THEN
       ANTS_TAC THENL
        [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
         MATCH_MP_TAC RING_MUL THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
         DISCH_THEN(SUBST1_TAC o SYM)] THEN
       ASM_REWRITE_TAC[] THEN
       FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
         GEN_REWRITE_RULE I [group_homomorphism] o check (fun th ->
           can (term_match [] `group_homomorphism (G,H) (f:X->Y)`) (concl
             th))) THEN
       REWRITE_TAC[RING_ADDITIVE_GROUP];
      SUBGOAL_THEN
        `group_carrier(FST(tensor_module (r:A ring)
            (algebra_module (r,s:B ring) (h:A->B),
             algebra_module (r,t:C ring) (k:A->C)))) SUBSET
         {x | ?c. (!i. i < n ==> c i IN ring_carrier s) /\
                  x = ring_sum (tensor_ring (r,s,t) (h,k)) {i | i < n}
                        (\i. ring_mul (tensor_ring (r,s,t) (h,k))
                               (tensor_ring_inl (r,s,t) (h,k) (c i))
                               (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i)))}`
       MP_TAC THENL
        [ALL_TAC;
         ASM_SIMP_TAC[GSYM RING_ADDITIVE_GROUP_TENSOR_RING;
           RING_ADDITIVE_GROUP] THEN
         REWRITE_TAC[SUBSET; IN_ELIM_THM]] THEN
       MP_TAC(REWRITE_RULE[GSYM(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
                                        algebra_module);
                           GSYM(ISPECL [`r:A ring`; `t:C ring`; `k:A->C`]
                                        algebra_module);
                           RING_ADDITIVE_GROUP]
        (ISPECL [`r:A ring`; `ring_additive_group (s:B ring)`;
                 `\a x. ring_mul (s:B ring) ((h:A->B) a) x`;
                 `ring_additive_group (t:C ring)`;
                 `\a y. ring_mul (t:C ring) ((k:A->C) a) y`]
          MODULE_SPAN_MODULE_TENSOR)) THEN
       DISCH_THEN(SUBST1_TAC o SYM) THEN
       MATCH_MP_TAC(REWRITE_RULE[submodule; PAIR] (ISPECL
        [`r:A ring`;
         `FST(tensor_module (r:A ring)
            (algebra_module (r,s:B ring) (h:A->B),
             algebra_module (r,t:C ring) (k:A->C)))`;
         `SND(tensor_module (r:A ring)
            (algebra_module (r,s:B ring) (h:A->B),
             algebra_module (r,t:C ring) (k:A->C)))`]
         MODULE_SPAN_MINIMAL)) THEN
       REPEAT CONJ_TAC THENL
        [ASM_SIMP_TAC[GSYM RING_ADDITIVE_GROUP_TENSOR_RING] THEN
          REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM]
              THEN
          SUBGOAL_THEN
           `!c. (!i. i < n ==> c i IN ring_carrier s)
                ==> !i. i < n
                        ==> ring_mul (tensor_ring (r,s,t) (h,k))
                              (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                                 (h:A->B,k:A->C) (c i))
                              (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i)) IN
                            ring_carrier (tensor_ring (r,s,t) (h,k))`
          ASSUME_TAC THENL
           [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
            ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
            ALL_TAC] THEN
          REPEAT CONJ_TAC THENL
           [SMT_TAC[RING_SUM];
            EXISTS_TAC `\i:num. ring_0 (s:B ring)` THEN REWRITE_TAC[RING_0] THEN
            CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
            REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
            MP_TAC(ISPECL [`s:B ring`; `tensor_ring (r:A ring,s:B ring,t:C ring)
                                          (h:A->B,k:A->C)`;
                           `tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                              (h:A->B,k:A->C)`] RING_HOMOMORPHISM_0) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
            MATCH_MP_TAC RING_MUL_LZERO THEN
            ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
            X_GEN_TAC `z:(B#C->A)->bool` THEN
            DISCH_THEN(X_CHOOSE_THEN `c:num->B` STRIP_ASSUME_TAC) THEN
            EXISTS_TAC `\i. ring_neg s ((c:num->B) i)` THEN
            ASM_SIMP_TAC[RING_NEG] THEN
            W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o lhand o snd) THEN
            ANTS_TAC THENL
             [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
               DISCH_THEN(SUBST1_TAC o SYM)] THEN
            MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
            X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
            MP_TAC(ISPECL [`s:B ring`; `tensor_ring (r:A ring,s:B ring,t:C ring)
                                          (h:A->B,k:A->C)`;
                           `tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                              (h:A->B,k:A->C)`] RING_HOMOMORPHISM_NEG) THEN
            ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
            CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LNEG THEN
            ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
            MAP_EVERY X_GEN_TAC [`z1:(B#C->A)->bool`; `z2:(B#C->A)->bool`] THEN
            DISCH_THEN(CONJUNCTS_THEN2
             (X_CHOOSE_THEN `c1:num->B` STRIP_ASSUME_TAC)
             (X_CHOOSE_THEN `c2:num->B` STRIP_ASSUME_TAC)) THEN
            EXISTS_TAC `\i. ring_add s ((c1:num->B) i) ((c2:num->B) i)` THEN
            ASM_SIMP_TAC[RING_ADD] THEN
            W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
            ANTS_TAC THENL
             [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
               DISCH_THEN(SUBST1_TAC o SYM)] THEN
            MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
            X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
            MP_TAC(ISPECL [`s:B ring`; `tensor_ring (r:A ring,s:B ring,t:C ring)
                                          (h:A->B,k:A->C)`;
                           `tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                              (h:A->B,k:A->C)`] RING_HOMOMORPHISM_ADD) THEN
            ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
            CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_RDISTRIB THEN
            ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
         REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`a:A`;
           `z:(B#C->A)->bool`] THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `c:num->B` STRIP_ASSUME_TAC)) THEN
          SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
           [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
             EXISTS_TAC `r:A ring` THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `!x. x IN ring_carrier s
                ==> tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                  (h:A->B,k:A->C) x IN
                    ring_carrier (tensor_ring (r,s,t) (h,k))`
          ASSUME_TAC THENL
           [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
            EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `!i. i < n
                ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
                      ((w:num->C) i) IN ring_carrier (tensor_ring (r,s,t)
                          (h,k))`
          ASSUME_TAC THENL
           [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
            EXISTS_TAC `t:C ring` THEN ASM_SIMP_TAC[];
            ALL_TAC] THEN
          EXISTS_TAC `\i. ring_mul s ((h:A->B) a) ((c:num->B) i)` THEN
          ASM_SIMP_TAC[RING_MUL] THEN
          MP_TAC(ISPECL
           [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`; `a:A`;
            `ring_sum (tensor_ring (r,s,t) (h,k)) {i | i < n}
              (\i. ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
                (h:A->B,k:A->C))
                     (tensor_ring_inl (r,s,t) (h,k) ((c:num->B) i))
                     (tensor_ring_inr (r,s,t) (h,k) ((w:num->C) i)))`]
            TENSOR_RING_SMUL) THEN
          ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
          ANTS_TAC THENL
           [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
            DISCH_THEN(SUBST1_TAC o SYM)] THEN
          MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`s:B ring`; `tensor_ring (r:A ring,s:B ring,t:C ring)
                                        (h:A->B,k:A->C)`;
                         `tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                            (h:A->B,k:A->C)`] RING_HOMOMORPHISM_MUL) THEN
          ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
          MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
         REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
          X_GEN_TAC `z:(B#C->A)->bool` THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC))) THEN
          SUBGOAL_THEN
           `(!x. x IN ring_carrier s
                 ==> tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                   (h:A->B,k:A->C) x IN
                     ring_carrier (tensor_ring (r,s,t) (h,k))) /\
            (!y. y IN ring_carrier t
                 ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring)
                   (h:A->B,k:A->C) y IN
                     ring_carrier (tensor_ring (r,s,t) (h,k))) /\
            (!i. (h:A->B) (basis_coordinates (r,t) (k:A->C) n (w:num->C) y i) IN
                 ring_carrier s) /\
            (!i. basis_coordinates (r,t) (k:A->C) n (w:num->C) y i IN
              ring_carrier r)`
          STRIP_ASSUME_TAC THENL
           [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
             [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
               EXISTS_TAC `s:B ring` THEN
              ASM_REWRITE_TAC[];
              MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
                EXISTS_TAC `t:C ring` THEN
              ASM_REWRITE_TAC[];
              MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
                EXISTS_TAC `r:A ring` THEN
              ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER];
              ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER]];
            ALL_TAC] THEN
          EXISTS_TAC `\i. ring_mul s (x:B)
                            ((h:A->B) (basis_coordinates (r,t) (k:A->C) n
                                         (w:num->C) y i))` THEN
          ASM_SIMP_TAC[RING_MUL] THEN
          MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                         `x:B`; `y:C`] TENSOR_RING_MUL_INL_INR) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          SUBGOAL_THEN
           `!i. (k:A->C) (basis_coordinates (r,t) k n (w:num->C) y i) IN
             ring_carrier t`
          ASSUME_TAC THENL
           [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
            EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) (y:C) =
            ring_sum (tensor_ring (r,s,t) (h,k)) {i | i < n}
              (\i. ring_mul (tensor_ring (r,s,t) (h,k))
                     (tensor_ring_inl (r,s,t) (h,k)
                        (h (basis_coordinates (r,t) k n (w:num->C) y i)))
                     (tensor_ring_inr (r,s,t) (h,k) (w i)))`
          SUBST1_TAC THENL
           [MP_TAC(ISPECL [`k:A->C`; `r:A ring`; `t:C ring`; `n:num`;
               `w:num->C`;
                           `y:C`] BASIS_COORDINATES_EXPAND) THEN
            ASM_REWRITE_TAC[] THEN
            DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM
              th]) THEN
            MP_TAC(ISPECL
               [`\i. ring_mul (t:C ring)
                       ((k:A->C) (basis_coordinates (r,t) k n (w:num->C) y
                         i)) (w i)`;
                `{i:num | i < n}`]
               (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
                 `ring_homomorphism(t:C ring,
                                    tensor_ring (r:A ring,s:B ring,t)
                                      (h:A->B,k:A->C))
                                   (tensor_ring_inr (r,s,t) (h,k))`))) THEN
              ANTS_TAC THENL
               [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
                 REPEAT STRIP_TAC THEN
                MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
                DISCH_THEN SUBST1_TAC] THEN
              REWRITE_TAC[o_DEF] THEN
              MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
              X_GEN_TAC `i:num` THEN DISCH_TAC THEN
              MP_TAC(ISPECL [`t:C ring`;
                             `tensor_ring (r:A ring,s:B ring,t:C ring)
                               (h:A->B,k:A->C)`;
                             `tensor_ring_inr (r:A ring,s:B ring,t:C ring)
                                (h:A->B,k:A->C)`] RING_HOMOMORPHISM_MUL) THEN
              ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
              MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`;
                `k:A->C`;
                             `basis_coordinates (r,t) (k:A->C) n (w:num->C) y
                                 i`]
                TENSOR_RING_INL_INR) THEN
              ASM_SIMP_TAC[];
            ALL_TAC] THEN
          W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
          ANTS_TAC THENL
           [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
            DISCH_THEN(SUBST1_TAC o SYM)] THEN
          MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`s:B ring`;
                         `tensor_ring (r:A ring,s:B ring,t:C ring)
                           (h:A->B,k:A->C)`;
                         `tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                            (h:A->B,k:A->C)`] RING_HOMOMORPHISM_MUL) THEN
          ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
          MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]]]) in
  let CURVE_BASE_CHANGE_SPAN_JMUL = prove
   (`!k' l' l (h':C->D) (j:B->D) w f.
          ring_homomorphism (k',l') h' /\ ring_homomorphism (l,l') j /\
          w SUBSET ring_carrier l /\ f IN ring_carrier l /\
          (!y. y IN w ==> ring_mul l f y IN w)
          ==> !x. x IN ring_span (k',l') h' (IMAGE j w)
                  ==> ring_mul l' (j f) x IN ring_span (k',l') h' (IMAGE j w)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(j:B->D) f IN ring_carrier l'` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`;
                   `IMAGE (j:B->D) w`] RING_SPAN_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN ring_span (k',l') (h':C->D) (IMAGE (j:B->D) w)
          ==> x IN ring_span (k',l') h' (IMAGE j w) /\
              ring_mul l' (j f) x IN ring_span (k',l') h' (IMAGE j w)`
    (fun th -> MESON_TAC[th]) THEN
    MATCH_MP_TAC ring_span_INDUCT THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_SPAN_0; RING_MUL_RZERO]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      REPEAT DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul l' ((j:B->D) f) (j y) = j(ring_mul l f y)` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; SUBSET]; ALL_TAC] THEN
      MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL; SUBSET];
      MAP_EVERY X_GEN_TAC [`x:D`; `y:D`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SPAN_ADD; RING_ADD_LDISTRIB];
      MAP_EVERY X_GEN_TAC [`a:C`; `x:D`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SPAN_MUL] THEN
      SUBGOAL_THEN
       `ring_mul l' ((j:B->D) f) (ring_mul l' ((h':C->D) a) x) =
        ring_mul l' (h' a) (ring_mul l' (j f) x)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_mul r a (ring_mul r b x) =
          ring_mul r b (ring_mul r a (x:D))`) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[RING_SPAN_MUL]]]) in
  (* Products: span(j w) times span(j n) lies in span(j n) when w n SUBSET n *)
  let CURVE_BASE_CHANGE_SPAN_MUL = prove
   (`!k' l' l (h':C->D) (j:B->D) w n.
          ring_homomorphism (k',l') h' /\ ring_homomorphism (l,l') j /\
          w SUBSET ring_carrier l /\ n SUBSET ring_carrier l /\
          (!f y. f IN w /\ y IN n ==> ring_mul l f y IN n)
          ==> !x y. x IN ring_span (k',l') h' (IMAGE j w) /\
                    y IN ring_span (k',l') h' (IMAGE j n)
                    ==> ring_mul l' x y IN ring_span (k',l') h' (IMAGE j n)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`;
                   `IMAGE (j:B->D) n`] RING_SPAN_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!y. y IN ring_span (k',l') (h':C->D) (IMAGE (j:B->D) n)
          ==> !x. x IN ring_span (k',l') h' (IMAGE j w)
                  ==> x IN ring_carrier l' /\
                      ring_mul l' x y IN ring_span (k',l') h' (IMAGE j n)`
    (fun th -> MESON_TAC[th]) THEN
    X_GEN_TAC `y:D` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:D) IN ring_carrier l'` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ring_span_INDUCT THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SPAN_0; RING_MUL_LZERO; RING_0]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN X_GEN_TAC `f:B` THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l:B ring`; `h':C->D`;
                     `j:B->D`; `n:B->bool`; `f:B`] CURVE_BASE_CHANGE_SPAN_JMUL)
                         THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[SUBSET];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`x1:D`; `x2:D`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SPAN_ADD; RING_ADD_RDISTRIB; RING_ADD];
      MAP_EVERY X_GEN_TAC [`a:C`; `x:D`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; GSYM RING_MUL_ASSOC; RING_SPAN_MUL]]) in
  (* The ring generated by h'(k') and j(w), w a subring of l, lies in the *)
  (* k'-span of j(w) *)
  let CURVE_BASE_CHANGE_SUBRING_GENERATED_SPAN = prove
   (`!k' l' l (h':C->D) (j:B->D) w.
          ring_homomorphism (k',l') h' /\ ring_homomorphism (l,l') j /\
          w subring_of l
          ==> ring_carrier
               (subring_generated l'
                 (IMAGE h' (ring_carrier k') UNION IMAGE j w)) SUBSET
              ring_span (k',l') h' (IMAGE j w)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    SUBGOAL_THEN `(j:B->D)(ring_1 l) IN ring_span (k',l') (h':C->D) (IMAGE j w)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_1];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(h':C->D) c = ring_mul l' (h' c) ((j:B->D)(ring_1 l))`
        SUBST1_TAC THENL
         [FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) o
            check (fun th ->
              concl th = `ring_homomorphism (l,l') (j:B->D)`)) THEN
          ASM_SMT_TAC[RING_MUL_RID; RING_HOMOMORPHISM_IN_CARRIER];
          MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[] THEN
          ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
        X_GEN_TAC `f:B` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SPAN_INC THEN
        ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET]];
      REWRITE_TAC[subring_of; RING_SPAN_SUBSET; RING_SPAN_0] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM((fun th ->
           REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) o
          check (fun th -> concl th = `ring_homomorphism (l,l') (j:B->D)`)) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_SPAN_NEG];
        ASM_SIMP_TAC[RING_SPAN_ADD];
        MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l:B ring`; `h':C->D`;
                       `j:B->D`; `w:B->bool`; `w:B->bool`]
                           CURVE_BASE_CHANGE_SPAN_MUL) THEN
        ASM_SIMP_TAC[]]]) in
  let PRIME_FIBRE_SING_BASECHANGE_SUBSET = prove
   (`!(k:A ring) (l:B ring) (k':C ring) (m:D ring) hl hk hm hn
      (v:A->bool) (w:B->bool) (vv:C->bool) (P:D->bool).
        ring_homomorphism(k,l) hl /\ ring_homomorphism(k,k') hk /\
        ring_homomorphism(l,m) hm /\ ring_homomorphism(k',m) hn /\
        (!a. a IN ring_carrier k ==> hm(hl a) = hn(hk a)) /\
        prime_ideal (ring_of_integers k) v /\
        prime_fibre (k,l) hl v = {w} /\ vv IN prime_fibre (k,k') hk v /\
        P IN prime_fibre (k',m) hn vv
        ==> IMAGE hm w SUBSET P`,
    REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `{y | y IN ring_carrier(ring_of_integers l) /\ (hm:B->D) y IN P} = w`
    (fun th -> REWRITE_TAC[GSYM th] THEN SET_TAC[]) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `s = {a:B->bool} ==> !x. x IN s ==> x = a`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `ring_of_integers(m:D ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`]
        RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(hm:B->D)((hl:A->B) a) = (hn:C->D)((hk:A->C) a)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      ASM SET_TAC[]]) in
  let BASECHANGE_COMPLETION_FIBRE_LMAP = prove
   (`!(k:A ring) (l:B ring) (k':C ring) (m:D ring) hl hk hm hn
      (v:A->bool) (w:B->bool) (vv:C->bool).
        number_field k /\ number_field l /\ number_field k' /\
        number_field m /\
        ring_homomorphism(k,l) hl /\ ring_homomorphism(k,k') hk /\
        ring_homomorphism(l,m) hm /\ ring_homomorphism(k',m) hn /\
        (!a. a IN ring_carrier k ==> hm(hl a) = hn(hk a)) /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        prime_fibre (k,l) hl v = {w} /\ vv IN prime_fibre (k,k') hk v
        ==> ring_homomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers l) w),
              completion_fibre (k',m) hn vv)
             (\y. RESTRICTION
                   {P | prime_ideal (ring_of_integers m) P /\
                        IMAGE hn vv SUBSET P}
                   (\P. adic_completion_field_hom
                         (ring_of_integers l,ring_of_integers m) hm w P y)) /\
            (!x. x IN ring_carrier
                       (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) v))
                 ==> RESTRICTION
                      {P | prime_ideal (ring_of_integers m) P /\
                           IMAGE hn vv SUBSET P}
                      (\P. adic_completion_field_hom
                            (ring_of_integers l,ring_of_integers m) hm w P
                            (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l)
                              hl v w x)) =
                     completion_fibre_hom (k',m) hn vv
                      (adic_completion_field_hom
                        (ring_of_integers k,ring_of_integers k') hk v vv x)) /\
            (!y. y IN ring_carrier l
                 ==> RESTRICTION
                      {P | prime_ideal (ring_of_integers m) P /\
                           IMAGE hn vv SUBSET P}
                      (\P. adic_completion_field_hom
                            (ring_of_integers l,ring_of_integers m) hm w P
                            (finite_adele_map (ring_of_integers l,l) I y w)) =
                     completion_fibre_map (k',m) hn vv (hm y))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) hl v` MP_TAC
        THENL
     [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    MP_TAC(ASSUME `(vv:C->bool) IN prime_fibre (k:A ring,k':C ring) hk v`) THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `~(w:B->bool = {ring_0 l})` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`;
                     `w:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers m) P /\ IMAGE (hn:C->D) vv SUBSET P
          ==> IMAGE (hm:B->D) w SUBSET P /\
              ring_monomorphism
               (fraction_ring(adic_completion_ring (ring_of_integers l) w),
                fraction_ring(adic_completion_ring (ring_of_integers m) P))
               (adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers m) hm w P) /\
              (!y. y IN ring_carrier l
                   ==> adic_completion_field_hom
                        (ring_of_integers l,ring_of_integers m) hm w P
                        (finite_adele_map (ring_of_integers l,l) I y w) =
                       finite_adele_map (ring_of_integers m,m) I (hm y) P)`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:D->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `IMAGE (hm:B->D) w SUBSET P` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `m:D ring`;
          `hl:A->B`; `hk:A->C`; `hm:B->D`; `hn:C->D`; `v:A->bool`;
          `w:B->bool`; `vv:C->bool`; `P:D->bool`]
          PRIME_FIBRE_SING_BASECHANGE_SUBSET) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `m:D ring`; `hm:B->D`; `w:B->bool`;
                     `P:D->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[completion_fibre; RING_HOMOMORPHISM_COMPONENTWISE] THEN
      CONJ_TAC THENL
       [SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
        ALL_TAC] THEN
      REWRITE_TAC[RESTRICTION; ETA_AX; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; ETA_AX];
      REWRITE_TAC[completion_fibre_hom] THEN BETA_TAC THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:D->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `IMAGE (hm:B->D) w SUBSET P` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      W(fun (asl,g) ->
        let x = rand(rand(lhs g)) in
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:D ring`; `hl:A->B`;
          `hm:B->D`; `v:A->bool`; `w:B->bool`; `P:D->bool`; x]
          ADIC_COMPLETION_FIELD_HOM_TOWER) THEN
        MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `m:D ring`; `hk:A->C`;
          `hn:C->D`; `v:A->bool`; `vv:C->bool`; `P:D->bool`; x]
          ADIC_COMPLETION_FIELD_HOM_TOWER)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      AP_THM_TAC THEN MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_EQ THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
      REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
      REWRITE_TAC[completion_fibre_map] THEN BETA_TAC THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]]) in
  let BASECHANGE_FREE_BASIS_IMAGE = prove
   (`!(k:A ring) (l:B ring) (k':C ring) (m:D ring) hl hk hm hn n (b:num->B).
        field k /\ field l /\ field k' /\ field m /\
        ring_homomorphism(k,l) hl /\ ring_homomorphism(k,k') hk /\
        ring_homomorphism(l,m) hm /\ ring_homomorphism(k',m) hn /\
        (!a. a IN ring_carrier k ==> hm(hl a) = hn(hk a)) /\
        extension_degree(k',m) hn = n /\
        ring_carrier(subring_generated m
          (IMAGE hn (ring_carrier k') UNION IMAGE hm (ring_carrier l))) =
        ring_carrier m /\
        free_basis (k,l) hl n b
        ==> free_basis (k',m) hn n (hm o b)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_monomorphism(l,m) (hm:B->D)` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `!t. t < n ==> (b:num->B) t IN ring_carrier l` ASSUME_TAC
    THENL [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `!t. t < n ==> (hm:B->D)((b:num->B) t) IN ring_carrier m`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC FREE_BASIS_SPANNING_DEGREE THEN
    ASM_REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `ring_spanning (k',m) (hn:C->D)
       (IMAGE ((hm:B->D) o (b:num->B)) {t | t < n})`
    MP_TAC THENL
     [REWRITE_TAC[RING_SPANNING_ALT] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM];
        ALL_TAC] THEN
      TRANS_TAC SUBSET_TRANS
       `ring_span (k',m) (hn:C->D) (IMAGE (hm:B->D) (ring_carrier l))` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rand(concl th) = `ring_carrier(m:D ring)`)) THEN
        MP_TAC(ISPECL [`k':C ring`; `m:D ring`; `l:B ring`; `hn:C->D`;
          `hm:B->D`; `ring_carrier(l:B ring)`]
          CURVE_BASE_CHANGE_SUBRING_GENERATED_SPAN) THEN
        ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET_RING_SPAN] THEN
      MATCH_MP_TAC(SET_RULE
       `(!y. y IN s ==> f y IN t) ==> u INTER IMAGE (f:B->D) s SUBSET t`) THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `y:B` o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [free_basis] o check (fun th ->
          concl th = `free_basis (k,l) (hl:A->B) n (b:num->B)`)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      MP_TAC(BETA_RULE(ISPECL [`l:B ring`; `m:D ring`; `hm:B->D`;
        `{t:num | t < n}`; `\t:num. (hl:A->B)((a:num->A) t)`; `b:num->B`]
        RING_HOMOMORPHISM_SUM_MUL)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SPAN_SUM THEN X_GEN_TAC `t:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(hm:B->D)((hl:A->B)((a:num->A) t)) = (hn:C->D)((hk:A->C)(a t))`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC RING_SPAN_MUL THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[] THEN
        REWRITE_TAC[IN_IMAGE; o_THM; IN_ELIM_THM] THEN
        EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`hn:C->D`; `k':C ring`; `m:D ring`; `n:num`;
                   `(hm:B->D) o (b:num->B)`] FREE_BASIS_SPANNING_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[o_THM] THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`hl:A->B`; `k:A ring`; `l:B ring`; `n:num`; `b:num->B`]
        FREE_BASIS_FIELD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_monomorphism (l,m) (hm:B->D)` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_THM]]) in
  let SING_FIBRE_ADIC_COMPLETION_FREE_BASIS = prove
   (`!(k:A ring) (l:B ring) hl (v:A->bool) (w:B->bool) n (b:num->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) hl /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        prime_fibre (k,l) hl v = {w} /\
        extension_degree
         (fraction_ring(adic_completion_ring (ring_of_integers k) v),
          fraction_ring(adic_completion_ring (ring_of_integers l) w))
         (adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) hl v w) = n /\
        free_basis (k,l) hl n b
        ==> free_basis
             (fraction_ring(adic_completion_ring (ring_of_integers k) v),
              fraction_ring(adic_completion_ring (ring_of_integers l) w))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) hl v w) n
             (\i. finite_adele_map (ring_of_integers l,l) I (b i) w)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) hl v`
    MP_TAC THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`;
                   `w:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `field(fraction_ring(adic_completion_ring (ring_of_integers k)
                            (v:A->bool)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                     `v:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                   RING_OF_INTEGERS];
      ALL_TAC] THEN
    MATCH_MP_TAC FREE_BASIS_SPANNING_DEGREE THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`; `n:num`;
                   `b:num->B`] FREE_BASIS_COMPLETION_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `prime_fibre (k:A ring,l:B ring) hl v = {w:B->bool}` THEN
    REWRITE_TAC[prime_fibre] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[completion_fibre; completion_fibre_hom;
                    completion_fibre_map; o_DEF; free_basis] THEN
    BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(BETA_RULE(REWRITE_RULE[IN_SING](ISPECL
      [`\P:B->bool. fraction_ring(adic_completion_ring (ring_of_integers l) P)`;
       `{w:B->bool}`; `w:B->bool`] RING_HOMOMORPHISM_PRODUCT_PROJECTION))) THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `finite_adele_map (ring_of_integers l,l) I ((b:num->B) i) w =
        (\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x w)
        (RESTRICTION {w:B->bool}
          (finite_adele_map (ring_of_integers l,l) I (b i)))`
      SUBST1_TAC THENL
       [BETA_TAC THEN REWRITE_TAC[RESTRICTION; IN_SING]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC
       `product_ring {w:B->bool}
         (\P:B->bool. fraction_ring(adic_completion_ring
                                     (ring_of_integers l) P))` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `RESTRICTION {w:B->bool}
       (\P:B->bool. y:(num->B->bool)#(num->B->bool)->bool)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[RESTRICTION; IN_SING] THEN
      GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->(num->A->bool)#(num->A->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
    EXISTS_TAC `c:num->(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`product_ring {w:B->bool}
        (\P:B->bool. fraction_ring(adic_completion_ring
                                    (ring_of_integers l) P))`;
      `fraction_ring(adic_completion_ring (ring_of_integers l) (w:B->bool))`;
      `\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x w`;
      `{i:num | i < n}`;
      `\i. RESTRICTION {w:B->bool}
            (\P:B->bool. adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) (hl:A->B) v P
               ((c:num->(num->A->bool)#(num->A->bool)->bool) i))`;
      `\i. RESTRICTION {w:B->bool}
            (finite_adele_map (ring_of_integers l,l) I ((b:num->B) i))`]
     RING_HOMOMORPHISM_SUM_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN BETA_TAC THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
       [`fraction_ring(adic_completion_ring (ring_of_integers k)
                         (v:A->bool))`;
        `product_ring {w:B->bool}
          (\P:B->bool. fraction_ring(adic_completion_ring
                                      (ring_of_integers l) P))`;
        `\a. RESTRICTION {w:B->bool}
              (\P:B->bool. adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) (hl:A->B) v P a)`;
        `(c:num->(num->A->bool)#(num->A->bool)->bool) i`]
       RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o BETA_RULE) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RESTRICTION; IN_SING] THEN BETA_TAC THEN
    DISCH_THEN ACCEPT_TAC) in
  let FREE_BASIS_ALGEBRA_HOM_ISOMORPHISM = prove
   (`!(r:A ring) (s:B ring) (t:C ring) h k ph n (x:num->B) (y:num->C).
        field r /\ ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(s,t) ph /\
        (!a. a IN ring_carrier r ==> ph(h a) = k a) /\
        free_basis (r,s) h n x /\ free_basis (r,t) k n y /\
        (!i. i < n ==> ph(x i) = y i)
        ==> ring_isomorphism(s,t) ph`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. (!i. i < n ==> c i IN ring_carrier r)
          ==> (ph:B->C)(ring_sum s {i | i < n}
                           (\i. ring_mul s ((h:A->B)(c i)) ((x:num->B) i))) =
              ring_sum t {i | i < n}
                (\i. ring_mul t ((k:A->C)(c i)) ((y:num->C) i))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(BETA_RULE(ISPECL [`s:B ring`; `t:C ring`; `ph:B->C`;
        `{i:num | i < n}`; `\i. (h:A->B)((c:num->A) i)`; `x:num->B`]
        RING_HOMOMORPHISM_SUM_MUL)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; FREE_BASIS_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
      X_GEN_TAC `z:B` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `z:B` o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [free_basis] o check (fun th ->
          concl th = `free_basis (r,s) (h:A->B) n (x:num->B)`)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num->A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      SUBGOAL_THEN `!i. i < n ==> (c:num->A) i = ring_0 r` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
          GEN_REWRITE_RULE I [free_basis] o check (fun th ->
            concl th = `free_basis (r,t) (k:A->C) n (y:num->C)`)) THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
         `(ph:B->C)(ring_sum s {i | i < n}
            (\i. ring_mul s ((h:A->B)((c:num->A) i)) ((x:num->B) i)))` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_MUL_LZERO; FREE_BASIS_IN_CARRIER];
      ASM_REWRITE_TAC[RING_EPIMORPHISM; ring_image] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `z:C` THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `z:C` o CONJUNCT1 o CONJUNCT2 o
          GEN_REWRITE_RULE I [free_basis] o check (fun th ->
            concl th = `free_basis (r,t) (k:A->C) n (y:num->C)`)) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:num->A`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        EXISTS_TAC
         `ring_sum s {i | i < n}
            (\i. ring_mul s ((h:A->B)((c:num->A) i)) ((x:num->B) i))` THEN
        ASM_SIMP_TAC[RING_SUM]]]) in
  prove
   (`!(k:A ring) (l:B ring) (k':C ring) (m:D ring) hl hk hm hn
     (v:A->bool) (w:B->bool) (vv:C->bool) kv lw kvv.
        number_field k /\ number_field l /\ number_field k' /\
        number_field m /\
        ring_homomorphism(k,l) hl /\ ring_homomorphism(k,k') hk /\
        ring_homomorphism(l,m) hm /\ ring_homomorphism(k',m) hn /\
        (!a. a IN ring_carrier k ==> hm(hl a) = hn(hk a)) /\
        extension_degree(k',m) hn = extension_degree(k,l) hl /\
        ring_carrier(subring_generated m
          (IMAGE hn (ring_carrier k') UNION IMAGE hm (ring_carrier l))) =
        ring_carrier m /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        prime_fibre (k,l) hl v = {w} /\ vv IN prime_fibre (k,k') hk v /\
        kv = fraction_ring(adic_completion_ring (ring_of_integers k) v) /\
        lw = fraction_ring(adic_completion_ring (ring_of_integers l) w) /\
        kvv = fraction_ring(adic_completion_ring (ring_of_integers k') vv) /\
        extension_degree(kv,lw)
          (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) hl v w) =
        extension_degree(k,l) hl
        ==> ?e. ring_isomorphism
                  (completion_fibre (k',m) hn vv,
                   tensor_ring (kv,kvv,lw)
                     (adic_completion_field_hom
                        (ring_of_integers k,ring_of_integers k') hk v vv,
                      adic_completion_field_hom
                        (ring_of_integers k,ring_of_integers l) hl v w)) e /\
                (!a. a IN ring_carrier kvv
                     ==> e(completion_fibre_hom (k',m) hn vv a) =
                         tensor_ring_inl (kv,kvv,lw)
                           (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers k') hk v vv,
                            adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) hl v w)
                           a)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    ABBREV_TAC `n = extension_degree(k:A ring,l:B ring) hl` THEN
    SUBGOAL_THEN `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) hl v`
    MP_TAC THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    MP_TAC(ASSUME `(vv:C->bool) IN prime_fibre (k:A ring,k':C ring) hk v`) THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `hk:A->C`; `v:A->bool`;
      `vv:C->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`;
      `w:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(fraction_ring(adic_completion_ring (ring_of_integers
        (k':C ring)) (vv:C->bool)))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k':C ring`; `k':C ring`; `I:C->C`;
                     `vv:C->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                   RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `m:D ring`;
      `hl:A->B`; `hk:A->C`; `hm:B->D`; `hn:C->D`; `v:A->bool`; `w:B->bool`;
      `vv:C->bool`] BASECHANGE_COMPLETION_FIBRE_LMAP) THEN
    ASM_REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `m:D ring`; `hn:C->D`; `vv:C->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) (v:A->bool))`; `fraction_ring(adic_completion_ring
        (ring_of_integers (k':C ring)) (vv:C->bool))`;
        `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        (w:B->bool))`; `completion_fibre (k':C ring,m:D ring) (hn:C->D) vv`;
        `adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (k':C ring)) (hk:A->C) v vv`;
        `adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (hl:A->B) v w`;
      `(completion_fibre_hom (k':C ring,m:D ring) (hn:C->D) vv) o
          (adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers (k':C ring)) (hk:A->C) v vv)`;
          `completion_fibre_hom (k':C ring,m:D ring) (hn:C->D) vv`; `\y.
          RESTRICTION {P | prime_ideal (ring_of_integers (m:D ring)) P /\ IMAGE
          (hn:C->D) vv SUBSET P} (\P. adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers m) (hm:B->D) w P y)`]
          TENSOR_RING_LIFT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; algebra_homomorphism;
                   o_THM];
      ALL_TAC] THEN
    REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`]
      NUMBER_FIELD_FREE_BASIS_INTEGRAL) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num->B` (fun th ->
      let th1 = CONJUNCT1 th in
      ASSUME_TAC th1 THEN
      ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [free_basis] th1)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `m:D ring`;
      `hl:A->B`; `hk:A->C`; `hm:B->D`; `hn:C->D`; `n:num`; `b:num->B`]
      BASECHANGE_FREE_BASIS_IMAGE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `m:D ring`; `hn:C->D`; `vv:C->bool`; `n:num`;
      `(hm:B->D) o (b:num->B)`] FREE_BASIS_COMPLETION_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`;
      `w:B->bool`; `n:num`; `b:num->B`]
      SING_FIBRE_ADIC_COMPLETION_FREE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(BETA_RULE(CONJUNCT1(GEN_REWRITE_RULE I [free_basis] th)))) THEN
    MP_TAC(ISPECL [`fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) (v:A->bool))`; `fraction_ring(adic_completion_ring
        (ring_of_integers (k':C ring)) (vv:C->bool))`;
        `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        (w:B->bool))`; `adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (k':C ring)) (hk:A->C) v vv`;
        `adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (hl:A->B) v w`; `n:num`; `(\i.
        finite_adele_map (ring_of_integers l,l) I ((b:num->B) i) (w:B->bool))`]
      TENSOR_RING_FREE_BASIS) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`fraction_ring(adic_completion_ring (ring_of_integers (k':C
        ring)) (vv:C->bool))`; `tensor_ring (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring))
        (v:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers (k':C
        ring)) (vv:C->bool)),fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) (w:B->bool))) (adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (k':C ring)) (hk:A->C) v
        vv,adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (hl:A->B) v w)`; `completion_fibre
        (k':C ring,m:D ring) (hn:C->D) vv`; `tensor_ring_inl
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers (k':C
        ring)) (vv:C->bool)),fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) (w:B->bool))) (adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (k':C ring)) (hk:A->C) v
        vv,adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (hl:A->B) v w)`;
        `completion_fibre_hom (k':C ring,m:D ring) (hn:C->D) vv`;
        `tensor_ring_lift (fraction_ring(adic_completion_ring (ring_of_integers
        (k:A ring)) (v:A->bool)),fraction_ring(adic_completion_ring
        (ring_of_integers (k':C ring))
        (vv:C->bool)),fraction_ring(adic_completion_ring (ring_of_integers (l:B
        ring)) (w:B->bool)),completion_fibre (k':C ring,m:D ring) (hn:C->D) vv)
        (adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (k':C ring)) (hk:A->C) v
        vv,adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (hl:A->B) v w,(completion_fibre_hom
        (k':C ring,m:D ring) (hn:C->D) vv) o (adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (k':C ring)) (hk:A->C) v
        vv)) (completion_fibre_hom (k':C ring,m:D ring) (hn:C->D) vv,\y.
        RESTRICTION {P | prime_ideal (ring_of_integers (m:D ring)) P /\ IMAGE
        (hn:C->D) vv SUBSET P} (\P. adic_completion_field_hom (ring_of_integers
        (l:B ring),ring_of_integers m) (hm:B->D) w P y))`; `n:num`;
      `tensor_ring_inr (fraction_ring(adic_completion_ring (ring_of_integers
          (k:A ring)) (v:A->bool)),fraction_ring(adic_completion_ring
          (ring_of_integers (k':C ring))
          (vv:C->bool)),fraction_ring(adic_completion_ring (ring_of_integers
          (l:B ring)) (w:B->bool))) (adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (k':C ring)) (hk:A->C)
          v vv,adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers (l:B ring)) (hl:A->B) v w) o (\i.
          finite_adele_map (ring_of_integers l,l) I ((b:num->B) i)
          (w:B->bool))`; `completion_fibre_map (k':C ring,m:D ring) (hn:C->D)
          vv o ((hm:B->D) o (b:num->B))`]
      FREE_BASIS_ALGEBRA_HOM_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM; o_THM];
      ALL_TAC] THEN
    REWRITE_TAC[ring_isomorphism] THEN DISCH_THEN(CHOOSE_THEN MP_TAC) THEN
    DISCH_TAC THEN
    W(fun (asl,g) -> EXISTS_TAC(rand(rand(concl(snd(hd asl)))))) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_ISOMORPHISMS_SYM; RING_ISOMORPHISMS_IMP_ISOMORPHISM];
      ALL_TAC] THEN
    X_GEN_TAC `a:(num->C->bool)#(num->C->bool)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `tensor_ring_inl (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring))
        (v:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers (k':C
        ring)) (vv:C->bool)),fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) (w:B->bool))) (adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (k':C ring)) (hk:A->C) v
        vv,adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (hl:A->B) v w) a IN
        ring_carrier(tensor_ring (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring))
        (v:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers (k':C
        ring)) (vv:C->bool)),fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) (w:B->bool))) (adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (k':C ring)) (hk:A->C) v
        vv,adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (hl:A->B) v w))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
         `fraction_ring(adic_completion_ring (ring_of_integers (k':C ring))
         (vv:C->bool))` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `completion_fibre_hom (k':C ring,m:D ring) (hn:C->D) vv a =
        tensor_ring_lift (fraction_ring(adic_completion_ring (ring_of_integers
        (k:A ring)) (v:A->bool)),fraction_ring(adic_completion_ring
        (ring_of_integers (k':C ring))
        (vv:C->bool)),fraction_ring(adic_completion_ring (ring_of_integers (l:B
        ring)) (w:B->bool)),completion_fibre (k':C ring,m:D ring) (hn:C->D) vv)
        (adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (k':C ring)) (hk:A->C) v
        vv,adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (hl:A->B) v w,(completion_fibre_hom
        (k':C ring,m:D ring) (hn:C->D) vv) o (adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (k':C ring)) (hk:A->C) v
        vv)) (completion_fibre_hom (k':C ring,m:D ring) (hn:C->D) vv,\y.
        RESTRICTION {P | prime_ideal (ring_of_integers (m:D ring)) P /\ IMAGE
        (hn:C->D) vv SUBSET P} (\P. adic_completion_field_hom (ring_of_integers
        (l:B ring),ring_of_integers m) (hm:B->D) w P y))(tensor_ring_inl
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers (k':C
        ring)) (vv:C->bool)),fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) (w:B->bool))) (adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (k':C ring)) (hk:A->C) v
        vv,adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (hl:A->B) v w) a)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]);;
