(* ========================================================================= *)
(* Linear systems, with no new constant. Points chosen under a Riemann-Roch  *)
(* hypothesis, values at places, principal divisors and pencils.             *)
(*                                                                           *)
(* A degree-1 place lowers ell by at most 1, and by exactly 1 unless it is a *)
(* base point; distinct degree-1 base points of L(d) number at most deg d    *)
(* (CURVE_LSPACE_BASE_POINTS_CARD). Under the Riemann-Roch hypothesis, deg   *)
(* kc = 2g - 2 and ell(d) = deg d + 1 - g in degree > 2g - 2                 *)
(* (CURVE_RR_HYPOTHESIS_DEGREE, _ELL); hence the choices of points           *)
(* (CURVE_RR_POINTS_ELL_ONE, CURVE_RR_BLOCKS_ELL_ONE,                        *)
(* CURVE_RR_INFINITE_POINTS_ELL_ZERO, CURVE_RR_DEGREE_PRED_GENUS_ELL_ZERO;   *)
(* with no RR hypothesis CURVE_LSPACE_BLOCKS_DROP and                        *)
(* CURVE_LSPACE_POINTS_ELL_ZERO), a degree-0 divisor as points minus a       *)
(* multiple of one place (CURVE_DEGREE_ZERO_POINTS_REPRESENTATIVE),          *)
(* effective representatives (CURVE_RR_EFFECTIVE_REPRESENTATIVE), a          *)
(* criterion for principal divisors (CURVE_RR_PRINCIPAL_CRITERION) and       *)
(* prescribed values (CURVE_RR_PRESCRIBED_VALUES, _LEADING, by               *)
(* interpolation at degree-1 places). Values: in the order                   *)
(* form (CURVE_HAS_VALUE_ORD), under automorphisms                           *)
(* (CURVE_HAS_VALUE_AUTOMORPHISM), prescribed at finitely many places        *)
(* (CURVE_PRESCRIBED_VALUES_EXIST). Pencils: over an infinite k a            *)
(* base-point-free finite-dimensional v inside L(d) contains a               *)
(* base-point-free pencil (CURVE_LSPACE_PENCIL_EXISTS), and the              *)
(* base-point-free pencil trick (CURVE_LSPACE_PENCIL_DIMENSION).             *)
(*                                                                           *)
(* ell d is the module_dimension of the span of curve_lspace; where a        *)
(* theorem does not make the L-spaces finite dimensional, L(0) finite is     *)
(* added after curve_over. The RR hypothesis is kc a divisor with            *)
(*   !d'. d' IN                                                              *)
(*        group_carrier(free_abelian_group {w | curve_place (k,l) h w})      *)
(*        ==> &(ell d') - &(ell (frag_sub kc d')) =                          *)
(*            curve_divisor_degree (k,l) h d' + &1 - &g                      *)
(* (ell written out). g has the value c at w (the residue of g is c) when    *)
(*   g IN w /\ (g = h c \/ &0 < curve_ord l w (ring_sub l g (h c))).         *)
(* Some hypotheses are kept as stated where the proofs do not need them.     *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 60 theorems of this file are kept.  *)

needs "FLT/curvepoles.ml";;

(* ------------------------------------------------------------------------- *)
(* Dimensions of L-spaces, base points, sums of points                       *)
(* ------------------------------------------------------------------------- *)

(* submodules s SUBSET t, t finite-dimensional: dim s <= dim t, and s = t    *)
(* when the dimensions agree                                                 *)
let SUBMODULE_GENERATED_DIMENSION_MONO = prove
 (`!k (M:B group#(A->B->B)) s t.
        field k /\ module k M /\ submodule k M s /\ submodule k M t /\
        s SUBSET t /\
        finitely_generated_module k (submodule_generated k M t)
        ==> module_dimension k (submodule_generated k M s) <=
            module_dimension k (submodule_generated k M t) /\
            (module_dimension k (submodule_generated k M s) =
             module_dimension k (submodule_generated k M t)
             ==> s = t)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                       `t:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule_generated k (G,e) (s:B->bool) = (subgroup_generated G s,e) /\
    submodule_generated k (G,e) (t:B->bool) =
    (subgroup_generated G t,e:A->B->B)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; FST; SND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module k (subgroup_generated G (t:B->bool),e:A->B->B) /\
    submodule k (subgroup_generated G t,e) (s:B->bool) /\
    submodule k (subgroup_generated G t,e) t /\
    group_carrier(subgroup_generated G t) = t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_OF_SUBGROUP_GENERATED;
                 SUBSET_REFL] THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(subgroup_generated G (t:B->bool),e:A->B->B)`;
                   `t:B->bool`; `s:B->bool`]
      MODULE_DIMENSION_QUOTIENT_NESTED) THEN
    ASM_SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; FST; SND;
                 SUBGROUP_GENERATED_IDEMPOT; SUBSET_REFL] THEN
    ARITH_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `subgroup_generated G (t:B->bool)`;
                   `e:A->B->B`; `s:B->bool`]
      SUBMODULE_DIMENSION_EQ_IMP_CARRIER) THEN
    ASM_SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; FST; SND;
                 SUBGROUP_GENERATED_IDEMPOT]]);;

(* L(D) inside a finite-dimensional L(E): ell D <= ell E, and L(D) = L(E)    *)
(* when ell D = ell E                                                        *)
let CURVE_LSPACE_DIMENSION_MONO = prove
 (`!k l (h:A->B) d e.
        field_extension (k,l) h /\
        curve_lspace (k,l) h d SUBSET curve_lspace (k,l) h e /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h e))
        ==> module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d)) <=
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h e)) /\
            (module_dimension k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d)) =
             module_dimension k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h e))
             ==> curve_lspace (k,l) h d = curve_lspace (k,l) h e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBMODULE_GENERATED_DIMENSION_MONO THEN
  ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; FIELD_EXTENSION_IMP_HOMOMORPHISM]);;

(* z in L(D) outside L(D - P), P a degree-1 place: ell(D - P) + 1 = ell D    *)
let CURVE_LSPACE_DIMENSION_DROP = prove
 (`!k l (h:A->B) d w z.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d)) /\
        z IN curve_lspace (k,l) h d /\
        ~(z IN curve_lspace (k,l) h (frag_sub d (frag_of w)))
        ==> module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h (frag_sub d (frag_of w)))) + 1 =
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `w:B->bool`] CURVE_LSPACE_DIMENSION_SUB_OF) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub d (frag_of (w:B->bool))`; `d:(B->bool)frag`]
    CURVE_LSPACE_DIMENSION_MONO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_MONO THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF; BETA_THM] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `curve_lspace (k,l) (h:A->B) (frag_sub d (frag_of w)) =
    curve_lspace (k,l) h d`
  THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN ARITH_TAC);;

(* a sum of points of s lies in the free abelian group on s                  *)
let ITERATE_FRAG_OF_IN_FREE_ABELIAN_GROUP = prove
 (`!(s:A->bool) (q:K->A) t.
        (!i. i IN t ==> q i IN s)
        ==> iterate frag_add t (\i. frag_of (q i)) IN
            group_carrier(free_abelian_group s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`\i. frag_of((q:K->A) i)`; `t:K->bool`] FRAG_SUPPORT_SUM) THEN
  REWRITE_TAC[BETA_THM; FRAG_SUPPORT_OF] THEN ASM SET_TAC[]);;

(* a sum of degree-1 places indexed by t has degree CARD t                   *)
let CURVE_DIVISOR_DEGREE_ITERATE_POINTS = prove
 (`!k l (h:A->B) (q:K->B->bool) t.
        FINITE t /\ (!i. i IN t ==> curve_place_degree (k,l) h (q i) = 1)
        ==> curve_divisor_degree (k,l) h
             (iterate frag_add t (\i. frag_of (q i))) = &(CARD t)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_ITERATE; CURVE_DIVISOR_DEGREE_OF] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `isum (t:K->bool) (\i. &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[ISUM_CONST; INT_MUL_RID]]);;

(* the sum of the points of a finite set t is 1 on t and 0 off t             *)
let DEST_FRAG_ITERATE_FRAG_OF = prove
 (`!(t:A->bool) a.
        FINITE t
        ==> dest_frag (iterate frag_add t frag_of) a =
            if a IN t then &1 else &0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DEST_FRAG_SUM; DEST_FRAG_OF] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `isum (t:A->bool) (\i. if i = a then &1 else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    ASM_CASES_TAC `(a:A) = x` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[ISUM_DELTA]]);;

(* the points of a set t SUBSET s sum into the free abelian group on s       *)
let ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP = prove
 (`!(s:A->bool) t.
        t SUBSET s
        ==> iterate frag_add t frag_of IN
            group_carrier(free_abelian_group s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `\x:A. x`; `t:A->bool`]
    ITERATE_FRAG_OF_IN_FREE_ABELIAN_GROUP) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]);;

(* the sum of a finite set of degree-1 places has degree CARD t              *)
let CURVE_DIVISOR_DEGREE_ITERATE_SET = prove
 (`!k l (h:A->B) t.
        FINITE t /\ (!w. w IN t ==> curve_place_degree (k,l) h w = 1)
        ==> curve_divisor_degree (k,l) h (iterate frag_add t frag_of) =
            &(CARD t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `\x:B->bool. x`;
                 `t:(B->bool)->bool`] CURVE_DIVISOR_DEGREE_ITERATE_POINTS) THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* a nonzero z in L(D) lies in L(D - P) for at most deg D degree-1 P         *)
let CURVE_LSPACE_BASE_POINTS_CARD = prove
 (`!k l (h:A->B) d z t.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        z IN curve_lspace (k,l) h d /\ ~(z = ring_0 l) /\ FINITE t /\
        (!w. w IN t
             ==> curve_place (k,l) h w /\ curve_place_degree (k,l) h w = 1 /\
                 z IN curve_lspace (k,l) h (frag_sub d (frag_of w)))
        ==> &(CARD t) <= curve_divisor_degree (k,l) h d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:B) IN ring_carrier l /\
    (!w. curve_place (k,l) (h:A->B) w
         ==> &0 <= curve_ord l w z + dest_frag d w) /\
    (!w. w IN t ==> &1 <= curve_ord l w z + dest_frag d w)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z:B) IN curve_lspace (k,l) (h:A->B) d` THEN
    ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `(w:B->bool) IN t` THEN
    FIRST_X_ASSUM(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_SUB; DEST_FRAG_OF;
                    BETA_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
     `frag_sub (frag_add d p)
       (iterate frag_add t (frag_of:(B->bool)->(B->bool)frag))`]
     CURVE_DIVISOR_DEGREE_NONNEG) THEN
  SUBGOAL_THEN
   `iterate frag_add t (frag_of:(B->bool)->(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_ADD; BETA_THM] THEN
    ASM_SIMP_TAC[DEST_FRAG_ITERATE_FRAG_OF] THEN
    COND_CASES_TAC THENL
     [MP_TAC(MP (SPEC `w:B->bool` (ASSUME
       `!w. w IN t ==> &1 <= curve_ord l w (z:B) + dest_frag d w`))
       (ASSUME `(w:B->bool) IN t`)) THEN
      INT_ARITH_TAC;
      MP_TAC(MP (SPEC `w:B->bool` (ASSUME
       `!w. curve_place (k,l) (h:A->B) w
            ==> &0 <= curve_ord l w (z:B) + dest_frag d w`))
       (ASSUME `curve_place (k,l) (h:A->B) w`)) THEN
      INT_ARITH_TAC];
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_ADD] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:(B->bool)->bool`]
      CURVE_DIVISOR_DEGREE_ITERATE_SET) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* if ell D is nonzero and s has more than deg D + CARD c degree-1 places,   *)
(* one of them outside c lowers ell by 1                                     *)
let CURVE_LSPACE_GOOD_POINT = prove
 (`!k l (h:A->B) d s c.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d)) /\
        ~(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d)) = 0) /\
        FINITE s /\
        (!w. w IN s
             ==> curve_place (k,l) h w /\ curve_place_degree (k,l) h w = 1) /\
        FINITE c /\
        curve_divisor_degree (k,l) h d + &(CARD c) < &(CARD s)
        ==> ?w. w IN s /\ ~(w IN c) /\
                module_dimension k
                 (submodule_generated k (algebra_module (k,l) h)
                   (curve_lspace (k,l) h (frag_sub d (frag_of w)))) + 1 =
                module_dimension k
                 (submodule_generated k (algebra_module (k,l) h)
                   (curve_lspace (k,l) h d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_LSPACE_DIMENSION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `bp = {w | w IN s /\
              (z:B) IN
              curve_lspace (k,l) (h:A->B) (frag_sub d (frag_of w))}` THEN
  SUBGOAL_THEN `FINITE(bp:(B->bool)->bool) /\ bp SUBSET s` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "bp" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[]; SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`; `z:B`;
                 `bp:(B->bool)->bool`] CURVE_LSPACE_BASE_POINTS_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "bp" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `~((s:(B->bool)->bool) SUBSET bp UNION c)` MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`s:(B->bool)->bool`; `(bp:(B->bool)->bool) UNION c`]
      CARD_SUBSET) THEN
    MP_TAC(ISPECL [`bp:(B->bool)->bool`; `c:(B->bool)->bool`]
      CARD_UNION_LE) THEN
    ASM_REWRITE_TAC[FINITE_UNION; GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_UNION; NOT_FORALL_THM; NOT_IMP; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~((z:B) IN curve_lspace (k,l) (h:A->B) (frag_sub d (frag_of w)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `~((w:B->bool) IN bp)` THEN EXPAND_TAC "bp" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_LSPACE_DIMENSION_DROP THEN EXISTS_TAC `z:B` THEN
  ASM_SIMP_TAC[]);;

(* sums of frags over the j < n                                              *)
let ITERATE_FRAG_ADD_NUMSEG_CLAUSES = prove
 (`(!f:num->A frag. iterate frag_add {j | j < 0} f = frag_0) /\
   (!(f:num->A frag) n.
        iterate frag_add {j | j < SUC n} f =
        frag_add (f n) (iterate frag_add {j | j < n} f)) /\
   (!(f:num->A frag) g n.
        (!j. j < n ==> f j = g j)
        ==> iterate frag_add {j | j < n} f = iterate frag_add {j | j < n} g)`,
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NUMSEG_CLAUSES_LT; MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD;
                NEUTRAL_FRAG_ADD];
    REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
    SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; FINITE_NUMSEG_LT;
             IN_ELIM_THM; LT_REFL];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    ASM_SIMP_TAC[IN_ELIM_THM]]);;

(* if deg d < CARD s, some n <= ell d distinct degree-1 places of s lower    *)
(* ell by exactly n                                                          *)
let CURVE_LSPACE_POINTS_DROP = prove
 (`!k l (h:A->B) d s n.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        (!w. curve_place (k,l) h w ==> ~(curve_place_degree (k,l) h w = 0)) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        n <= module_dimension k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d)) /\
        FINITE s /\
        (!w. w IN s
             ==> curve_place (k,l) h w /\ curve_place_degree (k,l) h w = 1) /\
        curve_divisor_degree (k,l) h d < &(CARD s)
        ==> ?q. (!i j. i < n /\ j < n /\ q i = q j ==> i = j) /\
                (!j. j < n ==> q j IN s) /\
                module_dimension k
                 (submodule_generated k (algebra_module (k,l) h)
                   (curve_lspace (k,l) h
                     (frag_sub d (iterate frag_add {j | j < n}
                                   (\j. frag_of (q j)))))) + n =
                module_dimension k
                 (submodule_generated k (algebra_module (k,l) h)
                   (curve_lspace (k,l) h d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `n <= module_dimension k
          (submodule_generated k (algebra_module (k,l) (h:A->B))
            (curve_lspace (k,l) h d))` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `\j:num. {}:B->bool` THEN
    REWRITE_TAC[LT; ITERATE_FRAG_ADD_NUMSEG_CLAUSES; ADD_CLAUSES;
                FRAG_MODULE `frag_sub (d:(B->bool)frag) frag_0 = d`];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `iterate frag_add {j | j < n} (\j. frag_of ((q:num->B->bool) j)) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h
     (iterate frag_add {j | j < n} (\j. frag_of (q j))) = &n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ITERATE_FRAG_OF_IN_FREE_ABELIAN_GROUP THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:num->B->bool`;
                     `{j:num | j < n}`] CURVE_DIVISOR_DEGREE_ITERATE_POINTS)
                         THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_sub d
     (iterate frag_add {j | j < n} (\j. frag_of ((q:num->B->bool) j)))
    IN group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h
     (frag_sub d (iterate frag_add {j | j < n} (\j. frag_of (q j)))) =
    curve_divisor_degree (k,l) h d - &n`
  MP_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_SUB];
    ALL_TAC] THEN
  ABBREV_TAC
   `D = frag_sub d (iterate frag_add {j | j < n}
                     (\j. frag_of ((q:num->B->bool) j)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `D:(B->bool)frag`;
                 `s:(B->bool)->bool`; `IMAGE (q:num->B->bool) {j | j < n}`]
    CURVE_LSPACE_GOOD_POINT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_LSPACE_FINITE; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num->B->bool`; `{j:num | j < n}`] CARD_IMAGE_LE) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; GSYM INT_OF_NUM_LE] THEN
    SPEC_TAC(`CARD(IMAGE (q:num->B->bool) {j | j < n})`,`cq:num`) THEN
    GEN_TAC THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\j. if j = n then w else (q:num->B->bool) j` THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN REWRITE_TAC[LT] THEN
    UNDISCH_TAC `~((w:B->bool) IN IMAGE (q:num->B->bool) {j | j < n})` THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    ASM_CASES_TAC `i:num = n` THEN ASM_CASES_TAC `j:num = n` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[LT_REFL];
    X_GEN_TAC `j:num` THEN REWRITE_TAC[LT] THEN
    ASM_CASES_TAC `j:num = n` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[ITERATE_FRAG_ADD_NUMSEG_CLAUSES] THEN
    SUBGOAL_THEN
     `iterate frag_add {j | j < n}
       (\j. frag_of (if j = n then w else (q:num->B->bool) j)) =
      iterate frag_add {j | j < n} (\j. frag_of (q j))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 ITERATE_FRAG_ADD_NUMSEG_CLAUSES)) THEN
      SIMP_TAC[LT_IMP_NE];
      ALL_TAC] THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_sub (d:(B->bool)frag) (frag_add x y) =
      frag_sub (frag_sub d y) x`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Riemann-Roch hypothesis, one point at a time                          *)
(* ------------------------------------------------------------------------- *)

(* the RR hypothesis gives deg kc = 2g - 2                                   *)
let CURVE_RR_HYPOTHESIS_DEGREE = prove
 (`!k l (h:A->B) kc g.
        kc IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!d'. d' IN
              group_carrier(free_abelian_group {w | curve_place (k,l) h w})
              ==> &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h d'))) -
                  &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h (frag_sub kc d')))) =
                  curve_divisor_degree (k,l) h d' + &1 - &g)
        ==> curve_divisor_degree (k,l) h kc = &2 * &g - &2`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `frag_0:(B->bool)frag` th) THEN
                       MP_TAC(SPEC `kc:(B->bool)frag` th)) THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_0;
                  FRAG_MODULE `frag_sub (kc:(B->bool)frag) kc = frag_0`;
                  FRAG_MODULE `frag_sub (kc:(B->bool)frag) frag_0 = kc`] THEN
  INT_ARITH_TAC);;

(* the RR hypothesis gives ell d = deg d + 1 - g in degree > 2g - 2          *)
let CURVE_RR_HYPOTHESIS_ELL = prove
 (`!k l (h:A->B) kc g d.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        kc IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!d'. d' IN
              group_carrier(free_abelian_group {w | curve_place (k,l) h w})
              ==> &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h d'))) -
                  &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h (frag_sub kc d')))) =
                  curve_divisor_degree (k,l) h d' + &1 - &g) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        &2 * &g - &2 < curve_divisor_degree (k,l) h d
        ==> &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) =
            curve_divisor_degree (k,l) h d + &1 - &g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`;
                 `g:num`] CURVE_RR_HYPOTHESIS_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub kc d:(B->bool)frag`]
    CURVE_LSPACE_DIMENSION_0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_SUB] THEN
    ASM_INT_ARITH_TAC;
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:(B->bool)frag` o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Points making ell vanish; degree-0 divisors                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_RR_INFINITE_POINTS_ELL_ZERO = prove
 (`!k l (h:A->B) kc g d s.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        kc IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!d'. d' IN
              group_carrier(free_abelian_group {w | curve_place (k,l) h w})
              ==> &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h d'))) -
                  &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h (frag_sub kc d')))) =
                  curve_divisor_degree (k,l) h d' + &1 - &g) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        s SUBSET {w | curve_place (k,l) h w} /\ INFINITE s
        ==> ?t. FINITE t /\ t SUBSET s /\
                CARD t = module_dimension k
                          (submodule_generated k (algebra_module (k,l) h)
                            (curve_lspace (k,l) h d)) /\
                module_dimension k
                 (submodule_generated k (algebra_module (k,l) h)
                   (curve_lspace (k,l) h
                     (frag_sub d (iterate frag_add t frag_of)))) = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> curve_place_degree (k,l) h w = 1`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CURVE_PLACE_DEGREE_ALGCLOSED]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`num_of_int(abs(curve_divisor_degree (k,l) (h:A->B) d)) + 1`;
    `s:(B->bool)->bool`] CHOOSE_SUBSET_STRONG) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[INFINITE]; ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `n = module_dimension k
         (submodule_generated k (algebra_module (k,l) (h:A->B))
           (curve_lspace (k,l) h d))` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `s0:(B->bool)->bool`; `n:num`] CURVE_LSPACE_POINTS_DROP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `!w. w IN s0 ==> curve_place (k,l) (h:A->B) w` MP_TAC
      THENL [ASM SET_TAC[]; ASM_MESON_TAC[]];
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `(x:num) + n = n <=> x = 0`] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (q:num->B->bool) {j | j < n}` THEN
  SUBGOAL_THEN
   `iterate frag_add (IMAGE (q:num->B->bool) {j | j < n}) frag_of =
    iterate frag_add {j | j < n} (\j. frag_of (q j))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`q:num->B->bool`; `frag_of:(B->bool)->(B->bool)frag`;
                   `{j:num | j < n}`]
      (MATCH_MP ITERATE_IMAGE MONOIDAL_FRAG_ADD)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]; REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM SET_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* on a curve an element with a pole has a zero                              *)
let CURVE_OVER_ZERO_EXISTS = prove
 (`!k l (h:A->B) p y.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        curve_place (k,l) h p /\ y IN ring_carrier l /\ ~(y = ring_0 l) /\
        curve_ord l p y < &0
        ==> ?w. curve_place (k,l) h w /\ &0 < curve_ord l w y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM; INT_NOT_LT]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub (frag_neg e) (frag_of (p:B->bool))`]
    CURVE_DIVISOR_DEGREE_NONNEG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_NEG; DEST_FRAG_OF; BETA_THM] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC `w:B->bool` (ASSUME
     `!w. ~curve_place (k,l) (h:A->B) w \/ curve_ord l w (y:B) <= &0`)) THEN
    REWRITE_TAC[ASSUME `curve_place (k,l) (h:A->B) w`] THEN
    ASM_CASES_TAC `w:B->bool = p` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `curve_ord l p (y:B) < &0` THEN INT_ARITH_TAC;
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_NEG;
                CURVE_DIVISOR_DEGREE_OF] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`]
      CURVE_PLACE_DEGREE_GE_1) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC]);;

(* a curve with a place over an infinite k has infinitely many places (the   *)
(* zeros of t - a for a pole t)                                              *)
let CURVE_OVER_PLACES_INFINITE = prove
 (`!k l (h:A->B).
        field_extension (k,l) h /\ curve_over (k,l) h /\
        INFINITE(ring_carrier k) /\ (?w. curve_place (k,l) h w)
        ==> INFINITE {w | curve_place (k,l) h w}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `p:B->bool`)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
                 `--(&1):int`] CURVE_ORD_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> ?w. curve_place (k,l) (h:A->B) w /\
                &0 < curve_ord l w (ring_sub l t (h a))`
  MP_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_OVER_ZERO_EXISTS THEN EXISTS_TAC `p:B->bool` THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier l /\ curve_ord l p (h a) = &0`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; CURVE_ORD_CONST];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `curve_ord l p ((h:A->B) a) = --(&1)` THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(h:A->B) a = ring_0 l` THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THENL [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ring_sub] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
                   `(h:A->B) a`] CURVE_ORD_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `t:B`;
                   `ring_neg l ((h:A->B) a)`] CURVE_ORD_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN
    ANTS_TAC THENL [INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `zw:A->B->bool`) THEN
  MATCH_MP_TAC INFINITE_SUPERSET THEN
  EXISTS_TAC `IMAGE (zw:A->B->bool) (ring_carrier k)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC INFINITE_IMAGE THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) (zw a) /\
    &0 < curve_ord l (zw a) (ring_sub l t (h a)) /\
    &0 < curve_ord l (zw a) (ring_sub l t (h b))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `(zw:A->B->bool) a = zw b` THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ (h:A->B) b IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) a = h b)` ASSUME_TAC THENL
   [MP_TAC(CONJUNCT2(REWRITE_RULE[ring_monomorphism]
      (ASSUME `ring_monomorphism (k,l) (h:A->B)`))) THEN
    DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord l ((zw:A->B->bool) a) (ring_sub l ((h:A->B) a) (h b)) = &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(zw:A->B->bool) a`;
                   `ring_sub k (a:A) b`] CURVE_ORD_CONST) THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub l t ((h:A->B) a) = ring_0 l) /\
    ~(ring_sub l t ((h:A->B) b) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_ORD_0; INT_LT_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(zw:A->B->bool) a`;
                 `ring_sub l t ((h:A->B) a)`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN
  MP_TAC(RING_RULE
   `ring_add (l:B ring) (ring_sub l t ((h:A->B) b))
      (ring_neg l (ring_sub l t (h a))) =
    ring_sub l (h a) (h b)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(zw:A->B->bool) a`;
                 `ring_sub l t ((h:A->B) b)`;
                 `ring_neg l (ring_sub l t ((h:A->B) a))`] CURVE_ORD_ADD) THEN
  ASM_SIMP_TAC[RING_SUB; RING_NEG; RING_NEG_EQ_0; RING_SUB_EQ_0] THEN
  UNDISCH_TAC
   `&0 < curve_ord l ((zw:A->B->bool) a) (ring_sub l t ((h:A->B) a))` THEN
  UNDISCH_TAC
   `&0 < curve_ord l ((zw:A->B->bool) a) (ring_sub l t ((h:A->B) b))` THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Values at places                                                          *)
(* ------------------------------------------------------------------------- *)

(* The left side: g in O_w with the residue of h c                           *)
let CURVE_HAS_VALUE_ORD = prove
 (`!k l (h:A->B) w g c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        c IN ring_carrier k
        ==> (g IN w /\
             ring_sub l g (h c) IN
             {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} <=>
             g IN w /\ (g = h c \/ &0 < curve_ord l w (ring_sub l g (h c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(g:B) IN w` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_sub l (g:B) ((h:A->B) c) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
    `ring_sub l (g:B) ((h:A->B) c)`] CURVE_PLACE_IDEAL_ORD) THEN
  ASM_SIMP_TAC[MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL
    (ASSUME `curve_place (k,l) (h:A->B) w`)] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUB_EQ_0 THEN ASM SET_TAC[]);;

(* At a degree-1 place, y has the value a iff y in w and curve_eval y = a    *)
let CURVE_HAS_VALUE_EVAL = prove
 (`!k l (h:A->B) w y a.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        y IN ring_carrier l /\ a IN ring_carrier k
        ==> (y IN w /\ (y = h a \/ &0 < curve_ord l w (ring_sub l y (h a))) <=>
             y IN w /\ curve_eval (k,l) h w y = a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `y:B = (h:A->B) a` THENL
   [ASM_SIMP_TAC[CURVE_EVAL_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`;
                 `a:A`] CURVE_EVAL_EQ_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN MESON_TAC[]);;

let CURVE_PLACE_RESIDUE_CONSTANT_ALGCLOSED = prove
 (`!k l (h:A->B) w x.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_place (k,l) h w /\ ~(curve_place_degree (k,l) h w = 0) /\
        x IN w
        ==> ?c. c IN ring_carrier k /\
                ring_sub l x (h c) IN
                {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_DEGREE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`; `x:B`]
    CURVE_EVAL_EXISTS) THEN
  ASM_SIMP_TAC[MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL
    (ASSUME `curve_place (k,l) (h:A->B) w`)] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`;
    `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
    `x:B`; `(h:A->B) c`] VALUATION_SUBRING_IDEAL_SUB_SYM) THEN
  ASM_SIMP_TAC[MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL
    (ASSUME `curve_place (k,l) (h:A->B) w`)] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Effective divisors, L-spaces and the set of places                        *)
(* ------------------------------------------------------------------------- *)

(* An effective divisor of degree 0 is 0 when place degrees are nonzero      *)
let CURVE_DIVISOR_EFFECTIVE_DEGREE_ZERO = prove
 (`!k l (h:A->B) e.
        (!w. curve_place (k,l) h w ==> ~(curve_place_degree (k,l) h w = 0)) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> &0 <= dest_frag e w) /\
        curve_divisor_degree (k,l) h e = &0
        ==> !w. curve_place (k,l) h w ==> dest_frag e w = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `v:B->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM INT_LE_ANTISYM] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= curve_divisor_degree (k,l) (h:A->B) (frag_sub e (frag_of v))`
  MP_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_DEGREE_NONNEG THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM; DEST_FRAG_SUB; DEST_FRAG_OF] THEN
    X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[INT_SUB_RZERO] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF] THEN
  SUBGOAL_THEN `1 <= curve_place_degree (k,l) (h:A->B) v` MP_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`]; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC);;

(* A degree-0 divisor z with ell(z) nonzero is principal                     *)
let CURVE_PRINCIPAL_OF_ELL_NONZERO = prove
 (`!k l (h:A->B) z.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        (!w. curve_place (k,l) h w ==> ~(curve_place_degree (k,l) h w = 0)) /\
        z IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h z = &0 /\
        ~(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h z)) = 0)
        ==> z IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:(B->bool)frag`]
    CURVE_LSPACE_DIMENSION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(f:B) IN curve_lspace (k,l) (h:A->B) z` THEN
  ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:B` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `df:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_add df z:(B->bool)frag`]
    CURVE_DIVISOR_EFFECTIVE_DEGREE_ZERO) THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_ADD;
               DEST_FRAG_ADD; INT_ADD_LID] THEN
  DISCH_TAC THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_inv l f:B` THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
  ASM_SIMP_TAC[] THEN INT_ARITH_TAC);;

(* A finitely generated L(d) with a nonzero element has ell(d) nonzero       *)
let CURVE_LSPACE_DIMENSION_POS = prove
 (`!k l (h:A->B) d x.
        field_extension (k,l) h /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d)) /\
        x IN curve_lspace (k,l) h d /\ ~(x = ring_0 l)
        ==> ~(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d)) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_LSPACE_SUBMODULE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  UNDISCH_TAC
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h d))` THEN
  UNDISCH_TAC `(x:B) IN curve_lspace (k,l) (h:A->B) d` THEN
  ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE_GENERATED] THEN
  REWRITE_TAC[algebra_module] THEN
  SPEC_TAC(`curve_lspace (k,l) (h:A->B) d`,`s:B->bool`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `subgroup_generated (ring_additive_group l) (s:B->bool)`;
                 `\a x. ring_mul l ((h:A->B) a) x`]
    MODULE_DIMENSION_ZERO_TRIVIAL) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [submodule]) THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED); RING_ADDITIVE_GROUP] THEN
  DISCH_TAC THEN DISCH_THEN(fun th ->
    UNDISCH_TAC `(x:B) IN s` THEN REWRITE_TAC[th; IN_SING]) THEN
  ASM_REWRITE_TAC[]);;

(* L(d) is closed under f + h(a) g                                           *)
let CURVE_LSPACE_LINEAR = prove
 (`!k l (h:A->B) d a f g.
        field_extension (k,l) h /\ a IN ring_carrier k /\
        f IN curve_lspace (k,l) h d /\ g IN curve_lspace (k,l) h d
        ==> ring_add l f (ring_mul l (h a) g) IN curve_lspace (k,l) h d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_LSPACE_SUBMODULE) THEN
  ASM_REWRITE_TAC[algebra_module; submodule; subgroup_of;
                  RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;
