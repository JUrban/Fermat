(* ========================================================================= *)
(* The rational Tate module of the Picard group of a curve in characteristic *)
(* zero. For an abelian group g and a prime p, the rational Tate module of g *)
(* at p is a module over the p-adic numbers; when g is p-divisible and its   *)
(* p^n-torsion has p^(n d) elements for all n, a basis of the p^n-torsion at *)
(* each level gives a basis of the Tate module over the p-adic integers and  *)
(* a basis of size d of the rational Tate module, so its dimension is d. For *)
(* Pic0 of a curve over an algebraically closed field of characteristic 0    *)
(* (divisible, with p^n-torsion of size p^(2 g n)) the dimension is 2 g.     *)
(*                                                                           *)
(* Main theorem:                                                             *)
(*   CURVE_PIC0_RATIONAL_TATE_MODULE_DIMENSION                               *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 35 theorems of this file are kept.  *)

needs "FLT/curveabelthm.ml";;
needs "FLT/curvetatepair.ml";;

(* ------------------------------------------------------------------------- *)
(* The rational Tate module as a module over the p-adic numbers.             *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_SMUL_EQ = prove
 (`!(g:A group) p c y j a k.
     prime p /\ abelian_group g /\
     c IN ring_carrier(padic_number_field p) /\
     y IN group_carrier(FST(rational_tate_module g p)) /\
     a IN ring_carrier(padic_integer_ring p) /\
     ring_mul (padic_number_field p) c
      (ring_of_num (padic_number_field p) (p EXP j)) =
     padic_integer_inclusion p a /\
     group_pow g (y 0) (p EXP k) = group_id g
     ==> SND(rational_tate_module g p) c y =
         (\n. group_pow g (y (n + j)) (padic_appr p (n + j + k) a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (y:num->A) n IN group_carrier g` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:A) m m' q. x IN group_carrier g /\ group_pow g x q = group_id g /\
                   (m == m') (mod q)
                   ==> group_pow g x m = group_pow g x m'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `q:num` THEN
    ASM_SMT_TAC[GROUP_POW_EQ_ID];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions] o
    MATCH_MP PADIC_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `!J A K t A' K'.
      A IN ring_carrier(padic_integer_ring p) /\
      ring_mul (padic_number_field p) c
       (ring_of_num (padic_number_field p) (p EXP J)) =
      padic_integer_inclusion p A /\
      group_pow g ((y:num->A) 0) (p EXP K) = group_id g /\
      A' IN ring_carrier(padic_integer_ring p) /\
      ring_mul (padic_number_field p) c
       (ring_of_num (padic_number_field p) (p EXP (J + t))) =
      padic_integer_inclusion p A' /\
      group_pow g (y 0) (p EXP K') = group_id g
      ==> !n. group_pow g (y (n + J)) (padic_appr p (n + J + K) A) =
              group_pow g (y (n + (J + t)))
                (padic_appr p (n + (J + t) + K') A')`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eA")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "eA'") ASSUME_TAC))))) THEN
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `A' = ring_mul (padic_integer_ring p) A
            (ring_of_num (padic_integer_ring p) (p EXP t))`
    SUBST_ALL_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
      FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th);
        RING_OF_NUM; ASSUME `A IN ring_carrier(padic_integer_ring p)`]) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)]) THEN
      USE_THEN "eA" (SUBST1_TAC o SYM) THEN
      USE_THEN "eA'" (SUBST1_TAC o SYM) THEN
      SIMP_TAC[GSYM RING_MUL_ASSOC; RING_OF_NUM; GSYM RING_OF_NUM_MUL;
               EXP_ADD; ASSUME `c IN ring_carrier(padic_number_field p)`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `y:num->A`; `t:num`; `n + J:num`;
                   `K:num`] RATIONAL_TATE_MODULE_CHAIN) THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `y:num->A`; `t:num`; `n + J:num`;
                   `K':num`] RATIONAL_TATE_MODULE_CHAIN) THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `y:num->A`; `0`; `n + J + t:num`;
                   `K':num`] RATIONAL_TATE_MODULE_CHAIN) THEN
    ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `group_pow g ((y:num->A) (n + J)) (padic_appr p (n + J + t + K') A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_POW_PADIC_APPR_CONG THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `p EXP (n + J + t + K') = p EXP (n + J + K') * p EXP t`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
        ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID]];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `group_pow g (group_pow g ((y:num->A) (n + J + t)) (p EXP t))
                  (padic_appr p (n + J + t + K') A)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_POW] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `p EXP (n + J + t + K')` THEN
    ASM_SIMP_TAC[PADIC_APPR_MUL; RING_OF_NUM; PADIC_APPR_RING_OF_NUM] THEN
    REWRITE_TAC[CONG_RMOD; CONG] THEN CONV_TAC MOD_DOWN_CONV THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n J A K.
      A IN ring_carrier(padic_integer_ring p) /\
      ring_mul (padic_number_field p) c
       (ring_of_num (padic_number_field p) (p EXP J)) =
      padic_integer_inclusion p A /\
      group_pow g ((y:num->A) 0) (p EXP K) = group_id g
      ==> group_pow g (y (n + J)) (padic_appr p (n + J + K) A) =
          group_pow g (y (n + j)) (padic_appr p (n + j + k) a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    DISJ_CASES_TAC(ARITH_RULE `J <= j \/ j <= (J:num)`) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      REWRITE_RULE[LE_EXISTS]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rational_tate_module; SND] THEN BETA_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP PADIC_NUMBER_FIELD_PRESENTATION
      (CONJ (ASSUME `prime p`) th))) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN MESON_TAC[];
    FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP PADIC_NUMBER_FIELD_PRESENTATION
      (CONJ (ASSUME `prime p`) th))) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN SMT_TAC[];
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]]);;

let PADIC_NUMBER_FIELD_PRESENTATION_SHIFT = prove
 (`!p c j a t.
     prime p /\ c IN ring_carrier(padic_number_field p) /\
     a IN ring_carrier(padic_integer_ring p) /\
     ring_mul (padic_number_field p) c
      (ring_of_num (padic_number_field p) (p EXP j)) =
     padic_integer_inclusion p a
     ==> ring_mul (padic_number_field p) c
          (ring_of_num (padic_number_field p) (p EXP (j + t))) =
         padic_integer_inclusion p
          (ring_mul (padic_integer_ring p) a
            (ring_of_num (padic_integer_ring p) (p EXP t)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions] o
    MATCH_MP PADIC_NUMBER_FIELD) THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
    (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th);
    RING_OF_NUM; ASSUME `a IN ring_carrier(padic_integer_ring p)`]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
    (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)]) THEN
  UNDISCH_TAC
   `ring_mul (padic_number_field p) c
     (ring_of_num (padic_number_field p) (p EXP j)) =
    padic_integer_inclusion p a` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[GSYM RING_MUL_ASSOC; RING_OF_NUM; GSYM RING_OF_NUM_MUL;
           EXP_ADD; ASSUME `c IN ring_carrier(padic_number_field p)`]);;
let RATIONAL_TATE_MODULE_KILL = prove
 (`!(g:A group) p y k n m.
     abelian_group g /\ y IN group_carrier(FST(rational_tate_module g p)) /\
     group_pow g (y 0) (p EXP k) = group_id g /\ n + k <= m
     ==> group_pow g (y n) (p EXP m) = group_id g`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST1_TAC o
    REWRITE_RULE[LE_EXISTS]) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `y:num->A`; `0`; `n:num`; `k:num`]
    RATIONAL_TATE_MODULE_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:num->A) n IN group_carrier g` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `p EXP ((n + k) + d) = p EXP (n + k) * p EXP d`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID]]);;
let RATIONAL_TATE_MODULE_SMUL_CLOSED = prove
 (`!(g:A group) p c y j a k.
     prime p /\ abelian_group g /\
     c IN ring_carrier(padic_number_field p) /\
     y IN group_carrier(FST(rational_tate_module g p)) /\
     a IN ring_carrier(padic_integer_ring p) /\
     ring_mul (padic_number_field p) c
      (ring_of_num (padic_number_field p) (p EXP j)) =
     padic_integer_inclusion p a /\
     group_pow g (y 0) (p EXP k) = group_id g
     ==> SND(rational_tate_module g p) c y
           IN group_carrier(FST(rational_tate_module g p)) /\
         group_pow g (SND(rational_tate_module g p) c y 0) (p EXP (j + k)) =
         group_id g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (y:num->A) n IN group_carrier g` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. group_pow g ((y:num->A) (SUC n)) p = y n` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n m. n + k <= m ==> group_pow g ((y:num->A) n) (p EXP m) = group_id g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[RATIONAL_TATE_MODULE_KILL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow g (group_pow g ((y:num->A) j) (padic_appr p (j + k) a))
      (p EXP (j + k)) = group_id g`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; LE_REFL; GROUP_POW_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow g (group_pow g ((y:num->A) (SUC(n + j)))
                      (padic_appr p (SUC(n + j + k)) a)) p =
        group_pow g (y (n + j)) (padic_appr p (n + j + k) a)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GROUP_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM GROUP_POW_POW] THEN
    MATCH_MP_TAC GROUP_POW_PADIC_APPR_CONG THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
                 `c:(num->int->bool)#(num->int->bool)->bool`;
                 `y:num->A`; `j:num`; `a:num->int->bool`; `k:num`]
    RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE; ADD_CLAUSES; GROUP_POW] THEN
  ASM_MESON_TAC[]);;
let RATIONAL_TATE_MODULE_SMUL_MUL = prove
 (`!(g:A group) p c x y.
     prime p /\ abelian_group g /\
     c IN ring_carrier(padic_number_field p) /\
     x IN group_carrier(FST(rational_tate_module g p)) /\
     y IN group_carrier(FST(rational_tate_module g p))
     ==> SND(rational_tate_module g p) c
          (group_mul (FST(rational_tate_module g p)) x y) =
         group_mul (FST(rational_tate_module g p))
          (SND(rational_tate_module g p) c x)
          (SND(rational_tate_module g p) c y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:(num->int->bool)#(num->int->bool)->bool`]
    PADIC_NUMBER_FIELD_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `a:num->int->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?k1. group_pow g ((x:num->A) 0) (p EXP k1) = group_id g`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `?k2. group_pow g ((y:num->A) 0) (p EXP k2) = group_id g`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (x:num->A) n IN group_carrier g /\ (y:num->A) n IN group_carrier g`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow g ((x:num->A) 0) (p EXP (k1 + k2)) = group_id g /\
    group_pow g ((y:num->A) 0) (p EXP (k1 + k2)) = group_id g`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RATIONAL_TATE_MODULE_KILL THENL
     [EXISTS_TAC `k1:num`; EXISTS_TAC `k2:num`] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow g (group_mul (FST(rational_tate_module g p)) x y 0)
      (p EXP (k1 + k2)) = group_id (g:A group)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_TATE_MODULE_MUL_ID; ABELIAN_GROUP_MUL_POW;
                 GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST(rational_tate_module g p)) x y IN
    group_carrier(FST(rational_tate_module (g:A group) p))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
                 `c:(num->int->bool)#(num->int->bool)->bool`;
                 `group_mul (FST(rational_tate_module g p)) x (y:num->A)`;
                 `j:num`; `a:num->int->bool`; `k1 + k2:num`]
    RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
                 `c:(num->int->bool)#(num->int->bool)->bool`;
                 `x:num->A`; `j:num`; `a:num->int->bool`; `k1 + k2:num`]
    RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
                 `c:(num->int->bool)#(num->int->bool)->bool`;
                 `y:num->A`; `j:num`; `a:num->int->bool`; `k1 + k2:num`]
    RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[RATIONAL_TATE_MODULE_MUL_ID; FUN_EQ_THM] THEN BETA_TAC THEN
  X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW]);;
let RATIONAL_TATE_MODULE_SMUL_ADD = prove
 (`!(g:A group) p c d x.
     prime p /\ abelian_group g /\
     c IN ring_carrier(padic_number_field p) /\
     d IN ring_carrier(padic_number_field p) /\
     x IN group_carrier(FST(rational_tate_module g p))
     ==> SND(rational_tate_module g p) (ring_add (padic_number_field p) c d)
          x =
         group_mul (FST(rational_tate_module g p))
          (SND(rational_tate_module g p) c x)
          (SND(rational_tate_module g p) d x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:(num->int->bool)#(num->int->bool)->bool`]
    PADIC_NUMBER_FIELD_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j1:num` (X_CHOOSE_THEN `a:num->int->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`p:num`; `d:(num->int->bool)#(num->int->bool)->bool`]
    PADIC_NUMBER_FIELD_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j2:num` (X_CHOOSE_THEN `b:num->int->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?k. group_pow g ((x:num->A) 0) (p EXP k) = group_id g`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (x:num->A) n IN group_carrier g` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n m. n + k <= m ==> group_pow g ((x:num->A) n) (p EXP m) = group_id g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[RATIONAL_TATE_MODULE_KILL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:A) m m' q. z IN group_carrier g /\ group_pow g z q = group_id g /\
                   (m == m') (mod q)
                   ==> group_pow g z m = group_pow g z m'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `q:num` THEN
    ASM_SMT_TAC[GROUP_POW_EQ_ID];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions] o
    MATCH_MP PADIC_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `ring_mul (padic_number_field p) c
     (ring_of_num (padic_number_field p) (p EXP (j1 + j2))) =
    padic_integer_inclusion p
     (ring_mul (padic_integer_ring p) a
       (ring_of_num (padic_integer_ring p) (p EXP j2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PADIC_NUMBER_FIELD_PRESENTATION_SHIFT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (padic_number_field p) d
     (ring_of_num (padic_number_field p) (p EXP (j1 + j2))) =
    padic_integer_inclusion p
     (ring_mul (padic_integer_ring p) b
       (ring_of_num (padic_integer_ring p) (p EXP j1)))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN
    MATCH_MP_TAC PADIC_NUMBER_FIELD_PRESENTATION_SHIFT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (padic_integer_ring p) a
     (ring_of_num (padic_integer_ring p) (p EXP j2))
    IN ring_carrier(padic_integer_ring p) /\
    ring_mul (padic_integer_ring p) b
     (ring_of_num (padic_integer_ring p) (p EXP j1))
    IN ring_carrier(padic_integer_ring p) /\
    ring_add (padic_number_field p) c d
    IN ring_carrier(padic_number_field p)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_ADD];
                          ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (padic_integer_ring p)
     (ring_mul (padic_integer_ring p) a
       (ring_of_num (padic_integer_ring p) (p EXP j2)))
     (ring_mul (padic_integer_ring p) b
       (ring_of_num (padic_integer_ring p) (p EXP j1)))
    IN ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (padic_number_field p) (ring_add (padic_number_field p) c d)
     (ring_of_num (padic_number_field p) (p EXP (j1 + j2))) =
    padic_integer_inclusion p
     (ring_add (padic_integer_ring p)
       (ring_mul (padic_integer_ring p) a
         (ring_of_num (padic_integer_ring p) (p EXP j2)))
       (ring_mul (padic_integer_ring p) b
         (ring_of_num (padic_integer_ring p) (p EXP j1))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_OF_NUM;
      MATCH_MP RING_HOMOMORPHISM_ADD
       (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
    `ring_add (padic_number_field p) c d`; `x:num->A`; `j1 + j2:num`;
    `ring_add (padic_integer_ring p)
      (ring_mul (padic_integer_ring p) a
        (ring_of_num (padic_integer_ring p) (p EXP j2)))
      (ring_mul (padic_integer_ring p) b
        (ring_of_num (padic_integer_ring p) (p EXP j1)))`; `k:num`]
    RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
    `c:(num->int->bool)#(num->int->bool)->bool`; `x:num->A`; `j1 + j2:num`;
    `ring_mul (padic_integer_ring p) a
      (ring_of_num (padic_integer_ring p) (p EXP j2))`; `k:num`]
    RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
    `d:(num->int->bool)#(num->int->bool)->bool`; `x:num->A`; `j1 + j2:num`;
    `ring_mul (padic_integer_ring p) b
      (ring_of_num (padic_integer_ring p) (p EXP j1))`; `k:num`]
    RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[RATIONAL_TATE_MODULE_MUL_ID; FUN_EQ_THM] THEN BETA_TAC THEN
  X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[GSYM GROUP_POW_ADD; PADIC_APPR_ADD] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `p EXP (n + (j1 + j2) + k)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    REWRITE_TAC[CONG_LMOD; CONG_REFL]]);;
let RATIONAL_TATE_MODULE_SMUL_ASSOC = prove
 (`!(g:A group) p c d x.
     prime p /\ abelian_group g /\
     c IN ring_carrier(padic_number_field p) /\
     d IN ring_carrier(padic_number_field p) /\
     x IN group_carrier(FST(rational_tate_module g p))
     ==> SND(rational_tate_module g p) (ring_mul (padic_number_field p) c d)
          x =
         SND(rational_tate_module g p) c (SND(rational_tate_module g p) d x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:(num->int->bool)#(num->int->bool)->bool`]
    PADIC_NUMBER_FIELD_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j1:num` (X_CHOOSE_THEN `a:num->int->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`p:num`; `d:(num->int->bool)#(num->int->bool)->bool`]
    PADIC_NUMBER_FIELD_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j2:num` (X_CHOOSE_THEN `b:num->int->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?k. group_pow g ((x:num->A) 0) (p EXP k) = group_id g`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (x:num->A) n IN group_carrier g` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n m. n + k <= m ==> group_pow g ((x:num->A) n) (p EXP m) = group_id g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[RATIONAL_TATE_MODULE_KILL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:A) m m' q. z IN group_carrier g /\ group_pow g z q = group_id g /\
                   (m == m') (mod q)
                   ==> group_pow g z m = group_pow g z m'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `q:num` THEN
    ASM_SMT_TAC[GROUP_POW_EQ_ID];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions] o
    MATCH_MP PADIC_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `ring_mul (padic_integer_ring p) a b
    IN ring_carrier(padic_integer_ring p) /\
    ring_mul (padic_number_field p) c d
    IN ring_carrier(padic_number_field p)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (padic_number_field p) (ring_mul (padic_number_field p) c d)
     (ring_of_num (padic_number_field p) (p EXP (j1 + j2))) =
    padic_integer_inclusion p (ring_mul (padic_integer_ring p) a b)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_mul (padic_number_field p)
       (ring_mul (padic_number_field p) c
         (ring_of_num (padic_number_field p) (p EXP j1)))
       (ring_mul (padic_number_field p) d
         (ring_of_num (padic_number_field p) (p EXP j2)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXP_ADD; RING_OF_NUM_MUL] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (r:B ring) (ring_mul r c d) (ring_mul r x y) =
        ring_mul r (ring_mul r c x) (ring_mul r d y)`) THEN
      ASM_SIMP_TAC[RING_OF_NUM];
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
    `d:(num->int->bool)#(num->int->bool)->bool`; `x:num->A`; `j2:num`;
    `b:num->int->bool`; `k:num`] RATIONAL_TATE_MODULE_SMUL_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
    `c:(num->int->bool)#(num->int->bool)->bool`;
    `SND(rational_tate_module g p)
      (d:(num->int->bool)#(num->int->bool)->bool) (x:num->A)`;
    `j1:num`; `a:num->int->bool`; `j2 + k:num`]
    RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
    `d:(num->int->bool)#(num->int->bool)->bool`; `x:num->A`; `j2:num`;
    `b:num->int->bool`; `k:num`] RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
    `ring_mul (padic_number_field p) c d`; `x:num->A`; `j1 + j2:num`;
    `ring_mul (padic_integer_ring p) a b`; `k:num`]
    RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN
  ASM_SIMP_TAC[GROUP_POW_POW; PADIC_APPR_MUL] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `p EXP (n + j1 + j2 + k)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    REWRITE_TAC[CONG_LMOD] THEN MESON_TAC[MULT_SYM; CONG_REFL]]);;
let RATIONAL_TATE_MODULE_SMUL_1 = prove
 (`!(g:A group) p x.
     prime p /\ abelian_group g /\
     x IN group_carrier(FST(rational_tate_module g p))
     ==> SND(rational_tate_module g p) (ring_1(padic_number_field p)) x = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `?k. group_pow g ((x:num->A) 0) (p EXP k) = group_id g`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (x:num->A) n IN group_carrier g` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n m. n + k <= m ==> group_pow g ((x:num->A) n) (p EXP m) = group_id g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_MESON_TAC[RATIONAL_TATE_MODULE_KILL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:A) m m' q. z IN group_carrier g /\ group_pow g z q = group_id g /\
                   (m == m') (mod q)
                   ==> group_pow g z m = group_pow g z m'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `q:num` THEN
    ASM_MESON_TAC[GROUP_POW_EQ_ID];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions] o
    MATCH_MP PADIC_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `ring_mul (padic_number_field p) (ring_1(padic_number_field p))
     (ring_of_num (padic_number_field p) (p EXP 0)) =
    padic_integer_inclusion p (ring_1(padic_integer_ring p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXP; RING_OF_NUM_1] THEN SIMP_TAC[RING_MUL_LID; RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
      (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
    `ring_1(padic_number_field p)`; `x:num->A`; `0`;
    `ring_1(padic_integer_ring p)`; `k:num`] RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; ADD_CLAUSES] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[GSYM RING_OF_NUM_1] THEN
  ASM_SIMP_TAC[PADIC_APPR_RING_OF_NUM] THEN
  TRANS_TAC EQ_TRANS `group_pow g ((x:num->A) n) 1` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[GROUP_POW_1]] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `p EXP (n + k)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    REWRITE_TAC[CONG_LMOD; CONG_REFL]]);;
let MODULE_RATIONAL_TATE_MODULE = prove
 (`!(g:A group) p.
     prime p /\ abelian_group g
     ==> module (padic_number_field p) (rational_tate_module g p)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN REWRITE_TAC[module_def] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_TATE_MODULE_ABELIAN];
    MAP_EVERY X_GEN_TAC
     [`c:(num->int->bool)#(num->int->bool)->bool`; `x:num->A`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:(num->int->bool)#(num->int->bool)->bool`]
      PADIC_NUMBER_FIELD_PRESENTATION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?k. group_pow g ((x:num->A) 0) (p EXP k) = group_id g`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE];
      ASM_MESON_TAC[RATIONAL_TATE_MODULE_SMUL_CLOSED]];
    ASM_SIMP_TAC[RATIONAL_TATE_MODULE_SMUL_MUL];
    ASM_SIMP_TAC[RATIONAL_TATE_MODULE_SMUL_ADD];
    ASM_SIMP_TAC[RATIONAL_TATE_MODULE_SMUL_ASSOC];
    ASM_SIMP_TAC[RATIONAL_TATE_MODULE_SMUL_1]]);;

(* ------------------------------------------------------------------------- *)
(* Bases of the prime-power torsion of an abelian group.                     *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_GROUP_SUM_COMPONENT = prove
 (`!(g:A group) p k (f:K->num->A) n.
     abelian_group g /\ FINITE k /\
     (!i. i IN k ==> f i IN group_carrier(FST(rational_tate_module g p)))
     ==> group_sum (FST(rational_tate_module g p)) k f n =
         group_sum g k (\i. f i n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`FST(rational_tate_module (g:A group) p)`; `g:A group`;
                 `\y:num->A. y n`; `k:K->bool`; `f:K->num->A`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RATIONAL_TATE_MODULE_ABELIAN; FINITE_RESTRICT] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; RATIONAL_TATE_MODULE_MUL_ID; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]);;

let GROUP_POW_EQ_MOD_EXPONENT = prove
 (`!(g:A group) b N x y.
     b IN group_carrier g /\ group_pow g b N = group_id g /\ (x == y) (mod N)
     ==> group_pow g b x = group_pow g b y`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
  MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `N:num` THEN
  ASM_MESON_TAC[GROUP_POW_EQ_ID]);;

let ABELIAN_GROUP_PRIME_POWER_TORSION_BASIS_KERNEL = prove
 (`!(g:A group) p n (s:K->bool) (b:K->A).
     abelian_group g /\ prime p /\ FINITE s /\
     (!i. i IN s ==> b i IN group_carrier g /\
                     group_pow g (b i) (p EXP n) = group_id g) /\
     (!c. (!i. i IN s ==> c i < p) /\
          group_sum g s (\i. group_pow g (b i) (p EXP (n - 1) * c i)) =
          group_id g
          ==> !i. i IN s ==> c i = 0)
     ==> !c. (!i. i IN s ==> c i < p EXP n) /\
             group_sum g s (\i. group_pow g (b i) (c i)) = group_id g
             ==> !i. i IN s ==> c i = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c:K->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. m <= n ==> !i:K. i IN s ==> (p EXP m) divides (c i)`
   (MP_TAC o SPEC `n:num`) THENL
   [ALL_TAC;
    REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[DIVIDES_LE; NOT_LT]] THEN
  INDUCT_TAC THEN REWRITE_TAC[EXP; DIVIDES_1] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `!i:K. i IN s ==> (c i DIV p EXP m) MOD p = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `\i:K. (c i DIV p EXP m) MOD p`) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[MOD_LT_EQ]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_pow (g:A group)
       (group_sum g (s:K->bool) (\i:K. group_pow g ((b:K->A) i) ((c:K->num) i)))
       (p EXP (n - 1 - m))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[GROUP_POW_ID]] THEN
    MP_TAC(ISPECL [`g:A group`; `s:K->bool`;
      `\i:K. group_pow (g:A group) ((b:K->A) i) ((c:K->num) i)`;
                   `p EXP (n - 1 - m)`] GROUP_SUM_POW) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_POW] THEN REWRITE_TAC[pairwise] THEN
      ASM_SMT_TAC[abelian_group; GROUP_POW];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_POW] THEN MATCH_MP_TAC GROUP_POW_EQ_MOD_EXPONENT THEN
    EXISTS_TAC `p EXP n` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN
    ASM_REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC) THEN
    ASM_SIMP_TAC[DIV_MULT; EXP_EQ_0] THEN
    MP_TAC(SPECL [`e:num`; `p:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`e DIV p`,`q:num`) THEN SPEC_TAC(`e MOD p`,`r:num`) THEN
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `p EXP (n - 1) = p EXP m * p EXP (n - 1 - m) /\
      p EXP n = p * p EXP m * p EXP (n - 1 - m)`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 EXP); GSYM EXP_ADD] THEN
      CONJ_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. p EXP m divides x /\ (x DIV p EXP m) MOD p = 0
        ==> (p * p EXP m) divides x`
   (fun th -> ASM_SMT_TAC[th]) THEN
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC) THEN
  ASM_SIMP_TAC[DIV_MULT; EXP_EQ_0; MOD_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN EXISTS_TAC `q:num` THEN
  REWRITE_TAC[MULT_AC]);;

let ABELIAN_GROUP_PRIME_POWER_TORSION_BASIS_INJECTIVE = prove
 (`!(g:A group) p n (s:K->bool) (b:K->A).
     abelian_group g /\ prime p /\ FINITE s /\
     (!i. i IN s ==> b i IN group_carrier g /\
                     group_pow g (b i) (p EXP n) = group_id g) /\
     (!c. (!i. i IN s ==> c i < p) /\
          group_sum g s (\i. group_pow g (b i) (p EXP (n - 1) * c i)) =
          group_id g
          ==> !i. i IN s ==> c i = 0)
     ==> !c c'. (!i. i IN s ==> c i < p EXP n /\ c' i < p EXP n) /\
                group_sum g s (\i. group_pow g (b i) (c i)) =
                group_sum g s (\i. group_pow g (b i) (c' i))
                ==> !i. i IN s ==> c i = c' i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    ABELIAN_GROUP_PRIME_POWER_TORSION_BASIS_KERNEL) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:K->num`; `c':K->num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((p:num) = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y N. x < N /\ y < N /\ (x + (N - y)) MOD N = 0 ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(x + (N - y)) MOD N = 0` THEN ASM_SIMP_TAC[MOD_EQ_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` MP_TAC) THEN
    ASM_CASES_TAC `(q:num) = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `(q:num) = 1` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `2 * N <= q * (N:num)` MP_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i:K. (c i + (p EXP n - c' i)) MOD p EXP n`) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[MOD_LT_EQ; EXP_EQ_0]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_mul (g:A group)
     (group_sum g s (\i:K. group_pow g ((b:K->A) i) ((c:K->num) i)))
     (group_sum g s (\i:K. group_pow g (b i) (p EXP n - (c':K->num) i)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`g:A group`; `s:K->bool`;
      `\i:K. group_pow (g:A group) ((b:K->A) i) ((c:K->num) i)`;
      `\i:K. group_pow (g:A group) ((b:K->A) i) (p EXP n - (c':K->num) i)`]
      GROUP_SUM_MUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_POW] THEN REWRITE_TAC[pairwise] THEN
      ASM_SMT_TAC[abelian_group; GROUP_POW];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
    MATCH_MP_TAC GROUP_POW_EQ_MOD_EXPONENT THEN EXISTS_TAC `p EXP n` THEN
    ASM_SIMP_TAC[CONG_LMOD; CONG_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`g:A group`; `s:K->bool`;
      `\i:K. group_pow (g:A group) ((b:K->A) i) ((c':K->num) i)`;
      `\i:K. group_pow (g:A group) ((b:K->A) i) (p EXP n - (c':K->num) i)`]
      GROUP_SUM_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_POW] THEN REWRITE_TAC[pairwise] THEN
    ASM_SMT_TAC[abelian_group; GROUP_POW];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ_ID THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
  ASM_SIMP_TAC[ARITH_RULE `(y:num) < N ==> y + (N - y) = N`]);;

let ABELIAN_GROUP_PRIME_POWER_TORSION_BASIS_SURJECTIVE = prove
 (`!(g:A group) p n (s:K->bool) (b:K->A).
     abelian_group g /\ prime p /\ FINITE s /\
     (!i. i IN s ==> b i IN group_carrier g /\
                     group_pow g (b i) (p EXP n) = group_id g) /\
     (!c. (!i. i IN s ==> c i < p) /\
          group_sum g s (\i. group_pow g (b i) (p EXP (n - 1) * c i)) =
          group_id g
          ==> !i. i IN s ==> c i = 0) /\
     {u | u IN group_carrier g /\ group_pow g u (p EXP n) = group_id g}
     HAS_SIZE p EXP (n * CARD s)
     ==> !u. u IN group_carrier g /\ group_pow g u (p EXP n) = group_id g
             ==> ?c. (!i. i IN s ==> c i < p EXP n) /\
                     group_sum g s (\i. group_pow g (b i) (c i)) = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:A group`; `p:num`; `n:num`; `s:K->bool`; `b:K->A`]
    ABELIAN_GROUP_PRIME_POWER_TORSION_BASIS_INJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`0`; `p EXP n`; `{m:num | m < p EXP n}`; `CARD(s:K->bool)`;
                 `s:K->bool`] HAS_SIZE_FUNSPACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_LT; HAS_SIZE];
    REWRITE_TAC[EXP_EXP; IN_ELIM_THM] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\c:K->num. group_sum (g:A group) s
                        (\i. group_pow g ((b:K->A) i) (c i)))
          {c | (!i. i IN s ==> c i < p EXP n) /\ (!i. ~(i IN s) ==> c i = 0)} =
    {u | u IN group_carrier g /\ group_pow g u (p EXP n) = group_id g}`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
     MESON_TAC[]] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `c:K->num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\x:A. x IN group_carrier g`; `g:A group`; `s:K->bool`;
        `\i:K. group_pow (g:A group) ((b:K->A) i) ((c:K->num) i)`]
        GROUP_SUM_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[GROUP_ID; GROUP_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`g:A group`; `s:K->bool`;
      `\i:K. group_pow (g:A group) ((b:K->A) i) ((c:K->num) i)`; `p EXP n`]
      GROUP_SUM_POW) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_POW] THEN REWRITE_TAC[pairwise] THEN
      ASM_SMT_TAC[abelian_group; GROUP_POW];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ_ID THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `CARD {c:K->num | (!i. i IN s ==> c i < p EXP n) /\
                                 (!i. ~(i IN s) ==> c i = 0)}` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[HAS_SIZE]] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[HAS_SIZE]] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
    MAP_EVERY X_GEN_TAC [`c:K->num`; `c':K->num`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
    ASM_CASES_TAC `(i:K) IN s` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A basis of the Tate module from bases of the torsion levels.              *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_PRIME_TORSION_FP_BASIS = prove
 (`!(g:A group) p d.
     abelian_group g /\ prime p /\
     {u | u IN group_carrier g /\ group_pow g u p = group_id g} HAS_SIZE
     p EXP d
      ==> ?B. B SUBSET
            {u | u IN group_carrier g /\ group_pow g u p = group_id g} /\
             B HAS_SIZE d /\
             !c. (!u. u IN B ==> c u < p) /\
                 group_sum g B (\u. group_pow g u (c u)) = group_id g
                 ==> !u. u IN B ==> c u = 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((p:num) = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{u:A | u IN group_carrier g /\ group_pow g u p = group_id g} subgroup_of g`
  ASSUME_TAC THENL
   [    MP_TAC(ISPECL [`\k:num. k divides p`; `g:A group`]
      SUBGROUP_OF_TORSION_GENERAL) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[DIVIDES_1] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `lcm(m:num,n)` THEN ASM_REWRITE_TAC[LCM_DIVIDES];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN group_carrier g` THEN ASM_SIMP_TAC[GROUP_POW_EQ_ID];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = {u:A | u IN group_carrier g /\ group_pow g u p = group_id g}` THEN
  SUBGOAL_THEN
   `module (integer_mod_ring p)
      (subgroup_generated g (t:A->bool),
       (\n x. group_zpow (subgroup_generated g t) x n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_MOD_RING_KILLED THEN
    ASM_SIMP_TAC[MODULE_INTEGER_RING_ZPOW; ABELIAN_SUBGROUP_GENERATED] THEN
    REWRITE_TAC[FST; SND; GROUP_ZPOW_POW; GROUP_POW_SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN
    EXPAND_TAC "t" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated g t) = (t:A->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
                    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `subgroup_generated g (t:A->bool)`;
                 `\n x. group_zpow (subgroup_generated g (t:A->bool)) x n`]
    MODULE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:A->bool`) THEN EXISTS_TAC `B:A->bool` THEN
  SUBGOAL_THEN `(B:A->bool) SUBSET t` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(t:A->bool) /\ CARD t = p EXP d` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(B:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`;
      `subgroup_generated g (t:A->bool),
       (\n x. group_zpow (subgroup_generated g (t:A->bool)) x n)`]
      CARD_MODULE_DIMENSION) THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                 FINITE_IMP_FINITELY_GENERATED_MODULE; FST;
                 CARD_INTEGER_MOD_RING] THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `subgroup_generated g (t:A->bool)`;
                   `\n x. group_zpow (subgroup_generated g (t:A->bool)) x n`;
                   `B:A->bool`] MODULE_DIMENSION_EQ_CARD) THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING] THEN DISCH_THEN(K ALL_TAC) THEN
    ASM_REWRITE_TAC[EQ_EXP] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:A->num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [module_basis]) THEN
  REWRITE_TAC[module_independent] THEN
  DISCH_THEN(MP_TAC o SPECL [`B:A->bool`; `\u:A. &(c u):int`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[SUBSET_REFL; INTEGER_MOD_RING_CLAUSES; LE_1; IN_ELIM_THM;
               INT_POS; INT_OF_NUM_LT; INT_OF_NUM_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GROUP_ZPOW_POW; GROUP_POW_SUBGROUP_GENERATED] THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED] THEN
  TRANS_TAC EQ_TRANS `group_sum g (B:A->bool) (\u. group_pow g u (c u))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
  ASM_SMT_TAC[SUBSET; GROUP_POW; GROUP_POW_SUBGROUP_GENERATED]);;

let TATE_MODULE_BASIS_EXISTS = prove
 (`!(g:A group) p d.
     abelian_group g /\ prime p /\
     (!x. x IN group_carrier g
          ==> ?z. z IN group_carrier g /\ group_pow g z p = x) /\
     {u | u IN group_carrier g /\ group_pow g u p = group_id g} HAS_SIZE
     p EXP d
     ==> ?X. X SUBSET group_carrier(tate_module g p) /\ X HAS_SIZE d /\
             !c. (!x. x IN X ==> c x < p) /\
                 group_sum g X (\x. group_pow g (x 1) (c x)) = group_id g
                 ==> !x. x IN X ==> c x = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
    `d:num`] ABELIAN_GROUP_PRIME_TORSION_FP_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?L:A->num->A. !u. u IN B
        ==> L u IN group_carrier(tate_module g p) /\ L u 1 = u`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC TATE_MODULE_LIFT THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[EXP_1];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (L:A->num->A) B` THEN
  SUBGOAL_THEN `!u v. u IN B /\ v IN B /\ (L:A->num->A) u = L v ==> u = v`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:(num->A)->num` THEN
  MP_TAC(ISPECL [`g:A group`; `L:A->num->A`;
                 `\x:num->A. group_pow g (x 1) ((c:(num->A)->num) x)`;
                 `B:A->bool`] GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; o_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\u:A. (c:(num->A)->num) (L u)`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `group_sum g B (\u:A. group_pow g ((L:A->num->A) u 1) (c (L u)))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]);;

let ABELIAN_GROUP_PRIME_TORSION_INDEPENDENT_SUBSET = prove
 (`!(g:A group) p (X:(num->A)->bool) t.
     abelian_group g /\ ~(p = 0) /\ t SUBSET X /\
     (!x. x IN X ==> x 1 IN group_carrier g) /\
     (!c. (!x. x IN X ==> c x < p) /\
          group_sum g X (\x. group_pow g (x 1) (c x)) = group_id g
          ==> !x. x IN X ==> c x = 0)
     ==> !c. (!x. x IN t ==> c x < p) /\
             group_sum g t (\x. group_pow g (x 1) (c x)) = group_id g
             ==> !x. x IN t ==> c x = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c:(num->A)->num` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\x:num->A. if x IN t then (c:(num->A)->num) x else 0`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[LT_NZ];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum g t (\x:num->A. group_pow g (x 1)
        (if x IN t then (c:(num->A)->num) x else 0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN ASM_SIMP_TAC[GROUP_POW_0];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum g t (\x:num->A. group_pow g (x 1) ((c:(num->A)->num) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[]; ASM_REWRITE_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num->A`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET]]);;

let TATE_MODULE_IN_RATIONAL_TATE_MODULE = prove
 (`!(g:A group) p x.
     abelian_group g /\ x IN group_carrier(tate_module g p)
     ==> x IN group_carrier(FST(rational_tate_module g p)) /\
         x 0 = group_id g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `x:num->A`] IN_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:num->A) 0 = group_id g` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[EXP] THEN
    MESON_TAC[GROUP_POW_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE; GROUP_POW_ID] THEN ASM_MESON_TAC[]);;

let TATE_MODULE_LEVEL_INDEPENDENT = prove
 (`!(g:A group) p (X:(num->A)->bool) t n f.
     abelian_group g /\ prime p /\ FINITE X /\
     X SUBSET group_carrier(tate_module g p) /\ t SUBSET X /\
     (!c. (!x. x IN X ==> c x < p) /\
          group_sum g X (\x. group_pow g (x 1) (c x)) = group_id g
          ==> !x. x IN X ==> c x = 0) /\
     (!x. x IN t ==> f x < p EXP n) /\
     group_sum g t (\x. group_pow g (x n) (f x)) = group_id g
     ==> !x. x IN t ==> f x = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXP; ARITH_RULE `x < 1 <=> x = 0`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->A. x IN X
       ==> !m. x m IN group_carrier g /\
               group_pow g (x m) (p EXP m) = group_id g`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:num->A) IN group_carrier(tate_module g p)` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_TATE_MODULE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->A. x IN X
       ==> !e. group_pow g (x n) (p EXP (n - 1) * e) = group_pow g (x 1) e`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN X_GEN_TAC `e:num` THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `x:num->A`; `1`; `n - 1`]
      TATE_MODULE_COMPONENT_POW) THEN
    SUBGOAL_THEN `1 + (n - 1) = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `n:num`; `t:(num->A)->bool`;
                 `\x:num->A. x n`]
                   ABELIAN_GROUP_PRIME_POWER_TORSION_BASIS_KERNEL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET];
      ASM SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `c:(num->A)->num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `X:(num->A)->bool`;
                   `t:(num->A)->bool`]
                     ABELIAN_GROUP_PRIME_TORSION_INDEPENDENT_SUBSET) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN ASM_MESON_TAC[];
      DISCH_THEN MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `group_sum g t (\x:num->A. group_pow g (x n)
        (p EXP (n - 1) * (c:(num->A)->num) x))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let PADIC_NUMBER_FIELD_COMMON_DENOMINATOR = prove
 (`!p (t:K->bool) c.
     prime p /\ FINITE t /\
     (!x. x IN t ==> c x IN ring_carrier(padic_number_field p))
     ==> ?j a. !x. x IN t
               ==> a x IN ring_carrier(padic_integer_ring p) /\
                   ring_mul (padic_number_field p) (c x)
                    (ring_of_num (padic_number_field p) (p EXP j)) =
                   padic_integer_inclusion p (a x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?jj aa. !x:K. x IN t
       ==> aa x IN ring_carrier(padic_integer_ring p) /\
           ring_mul (padic_number_field p) (c x)
            (ring_of_num (padic_number_field p) (p EXP jj x)) =
           padic_integer_inclusion p (aa x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PADIC_NUMBER_FIELD_PRESENTATION THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?J. !x:K. x IN t ==> (jj:K->num) x <= J` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `IMAGE (jj:K->num) t` num_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  EXISTS_TAC `J:num` THEN
  EXISTS_TAC `\x:K. ring_mul (padic_integer_ring p) (aa x)
     (ring_of_num (padic_integer_ring p) (p EXP (J - (jj:K->num) x)))` THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(jj:K->num) x <= J` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC) THEN
  REWRITE_TAC[ADD_SUB2] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_OF_NUM];
    MATCH_MP_TAC PADIC_NUMBER_FIELD_PRESENTATION_SHIFT THEN ASM_SIMP_TAC[]]);;

let PADIC_NUMBER_FIELD_MUL_PRIME_POWER_EQ_0 = prove
 (`!p c j.
     prime p /\ c IN ring_carrier(padic_number_field p) /\
     ring_mul (padic_number_field p) c
      (ring_of_num (padic_number_field p) (p EXP j)) =
     padic_integer_inclusion p (ring_0(padic_integer_ring p))
     ==> c = ring_0(padic_number_field p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_NUMBER_FIELD) THEN
  REWRITE_TAC[field_of_fractions; RING_MONOMORPHISM_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `padic_integer_inclusion p (ring_0(padic_integer_ring p)) =
    ring_0(padic_number_field p)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (padic_number_field p) (p EXP j) =
      ring_0(padic_number_field p))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num (padic_number_field p) (p EXP j) =
      padic_integer_inclusion p (ring_of_num (padic_integer_ring p) (p EXP j))`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_of_num (padic_integer_ring p) (p EXP j) =
      ring_0(padic_integer_ring p)`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `padic_appr p (SUC j)`) THEN
    ASM_SIMP_TAC[PADIC_APPR_RING_OF_NUM; PADIC_APPR_0; PRIME_IMP_NZ] THEN
    SUBGOAL_THEN `p EXP j < p EXP (SUC j)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LT_EXP; PRIME_GE_2; ARITH_RULE `j < SUC j`]; ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT; EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_MESON_TAC[FIELD_MUL_EQ_0; RING_OF_NUM]);;

let PADIC_APPR_EVENTUALLY_ZERO = prove
 (`!p a J. ~(p = 0) /\ a IN ring_carrier(padic_integer_ring p) /\
           (!n. padic_appr p (n + J) a = 0)
           ==> a = ring_0(padic_integer_ring p)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PADIC_APPR_EQ; RING_0; PADIC_APPR_0] THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(SPECL [`p:num`; `m:num`; `(m:num) + J`; `a:num->int->bool`]
    PADIC_APPR_CONG) THEN
  ASM_REWRITE_TAC[LE_ADD] THEN
  MP_TAC(SPECL [`p:num`; `m:num`; `a:num->int->bool`] PADIC_APPR) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[CONG_SYM] THEN REWRITE_TAC[CONG_0] THEN
  MESON_TAC[DIVIDES_LE; NOT_LT]);;

let RATIONAL_TATE_MODULE_GROUP_SUM_SMUL_COMPONENT = prove
 (`!(g:A group) p (t:(num->A)->bool) c a J n.
     prime p /\ abelian_group g /\ FINITE t /\
     t SUBSET group_carrier(tate_module g p) /\
     (!x. x IN t
          ==> c x IN ring_carrier(padic_number_field p) /\
              a x IN ring_carrier(padic_integer_ring p) /\
              ring_mul (padic_number_field p) (c x)
               (ring_of_num (padic_number_field p) (p EXP J)) =
              padic_integer_inclusion p (a x))
     ==> group_sum (FST(rational_tate_module g p)) t
          (\x. SND(rational_tate_module g p) (c x) x) n =
         group_sum g t
          (\x. group_pow g (x (n + J)) (padic_appr p (n + J) (a x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:num->A. x IN t
       ==> x IN group_carrier(FST(rational_tate_module g p)) /\
           x 0 = group_id g`
  ASSUME_TAC THENL [ASM_SMT_TAC[TATE_MODULE_IN_RATIONAL_TATE_MODULE; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->A. x IN t
       ==> SND(rational_tate_module g p) (c x) x IN
           group_carrier(FST(rational_tate_module g p)) /\
           SND(rational_tate_module g p) (c x) x =
           (\n. group_pow g (x (n + J)) (padic_appr p (n + J) (a x)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_pow g ((x:num->A) 0) (p EXP 0) = group_id g`
    ASSUME_TAC THENL
    [ASM_SIMP_TAC[EXP; GROUP_POW_1; GROUP_POW_ID]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`g:A group`; `p:num`;
        `(c:(num->A)->(num->int->bool)#(num->int->bool)->bool) x`;
        `x:num->A`; `J:num`; `(a:(num->A)->num->int->bool) x`; `0`]
        RATIONAL_TATE_MODULE_SMUL_CLOSED) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      MP_TAC(ISPECL [`g:A group`; `p:num`;
        `(c:(num->A)->(num->int->bool)#(num->int->bool)->bool) x`;
        `x:num->A`; `J:num`; `(a:(num->A)->num->int->bool) x`; `0`]
        RATIONAL_TATE_MODULE_SMUL_EQ) THEN
      ASM_SIMP_TAC[ADD_CLAUSES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `t:(num->A)->bool`;
    `\x:num->A. SND(rational_tate_module g p) (c x) x`;
      `n:num`] RATIONAL_TATE_MODULE_GROUP_SUM_COMPONENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    BETA_TAC THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
  BETA_TAC THEN ASM_SIMP_TAC[]);;

let RATIONAL_TATE_MODULE_INDEPENDENT = prove
 (`!(g:A group) p (X:(num->A)->bool).
     prime p /\ abelian_group g /\ FINITE X /\
     X SUBSET group_carrier(tate_module g p) /\
     (!c. (!x. x IN X ==> c x < p) /\
          group_sum g X (\x. group_pow g (x 1) (c x)) = group_id g
          ==> !x. x IN X ==> c x = 0)
     ==> module_independent (padic_number_field p)
          (rational_tate_module g p) X`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM PAIR] THEN
  REWRITE_TAC[module_independent] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[TATE_MODULE_IN_RATIONAL_TATE_MODULE;
     SUBSET]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`t:(num->A)->bool`;
    `c:(num->A)->(num->int->bool)#(num->int->bool)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `t:(num->A)->bool`;
    `c:(num->A)->(num->int->bool)#(num->int->bool)->bool`]
      PADIC_NUMBER_FIELD_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num`
    (X_CHOOSE_TAC `a:(num->A)->num->int->bool`)) THEN
  SUBGOAL_THEN
   `!x:num->A. x IN t
       ==> (a:(num->A)->num->int->bool) x = ring_0(padic_integer_ring p)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!n x:num->A. x IN t
         ==> padic_appr p (n + J) ((a:(num->A)->num->int->bool) x) = 0`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`g:A group`; `p:num`; `X:(num->A)->bool`;
        `t:(num->A)->bool`; `(n:num) + J`;
        `\x:num->A. padic_appr p (n + J) ((a:(num->A)->num->int->bool) x)`]
        TATE_MODULE_LEVEL_INDEPENDENT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[PADIC_APPR; PRIME_IMP_NZ]; ALL_TAC] THEN
      MP_TAC(ISPECL [`g:A group`; `p:num`; `t:(num->A)->bool`;
        `c:(num->A)->(num->int->bool)#(num->int->bool)->bool`;
        `a:(num->A)->num->int->bool`; `J:num`;
          `n:num`] RATIONAL_TATE_MODULE_GROUP_SUM_SMUL_COMPONENT) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[SUBSET_TRANS]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[RATIONAL_TATE_MODULE_MUL_ID];
      ALL_TAC] THEN
    X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
      MATCH_MP_TAC PADIC_APPR_EVENTUALLY_ZERO THEN
    EXISTS_TAC `J:num` THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
  MATCH_MP_TAC PADIC_NUMBER_FIELD_MUL_PRIME_POWER_EQ_0 THEN EXISTS_TAC `J:num`
    THEN ASM_SMT_TAC[]);;

let RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE = prove
 (`!(g:A group) p y k.
     prime p /\ abelian_group g /\
     y IN group_carrier(FST(rational_tate_module g p)) /\
     group_pow g (y 0) (p EXP k) = group_id g
     ==> (\n. group_pow g (y n) (p EXP k)) IN
         group_carrier(tate_module g p) /\
         SND(rational_tate_module g p)
          (ring_of_num (padic_number_field p) (p EXP k)) y =
         (\n. group_pow g (y n) (p EXP k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. group_pow g ((y:num->A) n) (p EXP (n + k)) = group_id g`
  ASSUME_TAC THENL [ASM_MESON_TAC[RATIONAL_TATE_MODULE_CHAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `y:num->A`] IN_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [SIMP_TAC[IN_TATE_MODULE; ASSUME `abelian_group(g:A group)`] THEN
    REWRITE_TAC[GSYM FORALL_AND_THM] THEN
    X_GEN_TAC `n:num` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW];
      ASM_SIMP_TAC[GROUP_POW_POW; GSYM EXP_ADD] THEN
      ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `group_pow g (group_pow g ((y:num->A) (SUC n)) (p EXP k)) p =
        group_pow g (group_pow g (y (SUC n)) p) (p EXP k)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_POW_POW; MULT_SYM]; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`;
    `ring_of_num (padic_number_field p) (p EXP k)`; `y:num->A`; `0`;
    `ring_of_num (padic_integer_ring p) (p EXP k)`; `k:num`]
    RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM; EXP; RING_OF_NUM_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_NUMBER_FIELD) THEN
    REWRITE_TAC[field_of_fractions] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT1 o CONJUNCT2) THEN
    SIMP_TAC[RING_MUL_RID; RING_OF_NUM] THEN DISCH_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; ADD_CLAUSES] THEN X_GEN_TAC `n:num` THEN
  SIMP_TAC[PADIC_APPR_RING_OF_NUM; ASSUME `prime p`] THEN
  MATCH_MP_TAC GROUP_POW_EQ_MOD_EXPONENT THEN
  EXISTS_TAC `p EXP (n + k)` THEN ASM_SIMP_TAC[CONG_LMOD; CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The span, a basis and the dimension of the rational Tate module.          *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_LEVEL_COEFFICIENTS_COMPATIBLE = prove
 (`!(g:A group) p (X:(num->A)->bool) (u:num->A) n c c'.
     abelian_group g /\ prime p /\ FINITE X /\
     X SUBSET group_carrier(tate_module g p) /\
     (!c. (!x. x IN X ==> c x < p) /\
          group_sum g X (\x. group_pow g (x 1) (c x)) = group_id g
          ==> !x. x IN X ==> c x = 0) /\
     u IN group_carrier(tate_module g p) /\
     (!x. x IN X ==> c x < p EXP n /\ c' x < p EXP (SUC n)) /\
     group_sum g X (\x. group_pow g (x n) (c x)) = u n /\
     group_sum g X (\x. group_pow g (x (SUC n)) (c' x)) = u (SUC n)
     ==> !x. x IN X ==> c' x MOD (p EXP n) = c x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXP; ARITH_RULE `x < 1 <=> x = 0`]) THEN
    ASM_SIMP_TAC[EXP; MOD_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->A. x IN X
       ==> !m. x m IN group_carrier g /\
               group_pow g (x m) (p EXP m) = group_id g /\
               group_pow g (x (SUC m)) p = x m`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:num->A) IN group_carrier(tate_module g p)` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_TATE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow g ((u:num->A) (SUC n)) p = u n` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:num->A) IN group_carrier(tate_module g p)` THEN
    ASM_SIMP_TAC[IN_TATE_MODULE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum g X (\x:num->A. group_pow g (x n) (c' x MOD (p EXP n))) =
    group_sum g X (\x. group_pow g (x n) (c x))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_sum g X (\x:num->A. group_pow g (x n) (c' x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:num->A` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC GROUP_POW_EQ_MOD_EXPONENT THEN
      EXISTS_TAC `p EXP n` THEN ASM_SIMP_TAC[CONG_LMOD; CONG_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `group_pow g (group_sum g X
        (\x:num->A. group_pow g (x (SUC n)) (c' x))) p` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`g:A group`; `X:(num->A)->bool`;
                   `\x:num->A. group_pow g (x (SUC n)) (c' x)`; `p:num`]
      ABELIAN_GROUP_SUM_POW) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_POW];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:num->A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:num->A) n = group_pow g (x (SUC n)) p` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `n:num`; `X:(num->A)->bool`;
                 `\x:num->A. x n`]
                   ABELIAN_GROUP_PRIME_POWER_TORSION_BASIS_INJECTIVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `d:(num->A)->num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum g X (\x:num->A. group_pow g (x n)
        (p EXP (n - 1) * (d:(num->A)->num) x))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:num->A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `x:num->A`; `1`; `n - 1`]
      TATE_MODULE_COMPONENT_POW) THEN
    SUBGOAL_THEN `1 + (n - 1) = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o GSYM) THEN ASM SET_TAC[];
    DISCH_THEN(MP_TAC o SPECL
     [`\x:num->A. c' x MOD (p EXP n)`; `c:(num->A)->num`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MOD_LT_EQ; EXP_EQ_0; PRIME_IMP_NZ]]);;

let TATE_MODULE_LEVEL_COEFFICIENTS_EXIST = prove
 (`!(g:A group) p (X:(num->A)->bool) (u:num->A).
     abelian_group g /\ prime p /\ FINITE X /\
     X SUBSET group_carrier(tate_module g p) /\
     (!c. (!x. x IN X ==> c x < p) /\
          group_sum g X (\x. group_pow g (x 1) (c x)) = group_id g
          ==> !x. x IN X ==> c x = 0) /\
     (!n. {z | z IN group_carrier g /\ group_pow g z (p EXP n) = group_id g}
          HAS_SIZE p EXP (n * CARD X)) /\
     u IN group_carrier(tate_module g p)
     ==> ?C. !n. (!x. x IN X ==> C n x < p EXP n) /\
                 group_sum g X (\x. group_pow g (x n) (C n x)) = u n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:num->A. x IN X
       ==> !m. x m IN group_carrier g /\
               group_pow g (x m) (p EXP m) = group_id g`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:num->A) IN group_carrier(tate_module g p)` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_TATE_MODULE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (u:num->A) m IN group_carrier g /\
        group_pow g (u m) (p EXP m) = group_id g`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(u:num->A) IN group_carrier(tate_module g p)` THEN
    ASM_SIMP_TAC[IN_TATE_MODULE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?c:(num->A)->num. (!x. x IN X ==> c x < p EXP n) /\
        group_sum g X (\x. group_pow g (x n) (c x)) = u n`
  MP_TAC THENL [ALL_TAC; REWRITE_TAC[SKOLEM_THM] THEN MESON_TAC[]] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
   [EXISTS_TAC `\x:num->A. 0` THEN
    ASM_REWRITE_TAC[EXP; ARITH_RULE `0 < 1`; GROUP_POW_0; GROUP_SUM_ID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[EXP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[GROUP_POW_1] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `n:num`; `X:(num->A)->bool`;
                 `\x:num->A. x n`]
                   ABELIAN_GROUP_PRIME_POWER_TORSION_BASIS_SURJECTIVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `d:(num->A)->num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum g X (\x:num->A. group_pow g (x n)
        (p EXP (n - 1) * (d:(num->A)->num) x))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:num->A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `x:num->A`; `1`; `n - 1`]
      TATE_MODULE_COMPONENT_POW) THEN
    SUBGOAL_THEN `1 + (n - 1) = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o GSYM) THEN ASM SET_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let TATE_MODULE_PADIC_COMBINATION = prove
 (`!(g:A group) p (X:(num->A)->bool) (u:num->A).
     abelian_group g /\ prime p /\ FINITE X /\
     X SUBSET group_carrier(tate_module g p) /\
     (!c. (!x. x IN X ==> c x < p) /\
          group_sum g X (\x. group_pow g (x 1) (c x)) = group_id g
          ==> !x. x IN X ==> c x = 0) /\
     (!n. {z | z IN group_carrier g /\ group_pow g z (p EXP n) = group_id g}
          HAS_SIZE p EXP (n * CARD X)) /\
     u IN group_carrier(tate_module g p)
     ==> ?al. (!x. x IN X ==> al x IN ring_carrier(padic_integer_ring p)) /\
              u = group_sum (FST(rational_tate_module g p)) X
                    (\x. SND(rational_tate_module g p)
                          (padic_integer_inclusion p (al x)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `X:(num->A)->bool`; `u:num->A`]
    TATE_MODULE_LEVEL_COEFFICIENTS_EXIST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `C:num->(num->A)->num`)] THEN
  SUBGOAL_THEN
   `!x:num->A. x IN X
       ==> ?a. a IN ring_carrier(padic_integer_ring p) /\
               !n. padic_appr p n a = C n x`
  MP_TAC THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `\n. (C:num->(num->A)->num) n x`]
      PADIC_OF_APPR) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `X:(num->A)->bool`; `u:num->A`;
                   `n:num`; `(C:num->(num->A)->num) n`;
                   `(C:num->(num->A)->num) (SUC n)`]
                     TATE_MODULE_LEVEL_COEFFICIENTS_COMPATIBLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPEC `x:num->A`)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[CONG_SYM] THEN REWRITE_TAC[CONG_LMOD; CONG_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `al:(num->A)->num->int->bool` o
    REWRITE_RULE[SKOLEM_THM] o
    GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  EXISTS_TAC `al:(num->A)->num->int->bool` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_NUMBER_FIELD) THEN
  REWRITE_TAC[field_of_fractions; RING_MONOMORPHISM_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(padic_integer_ring p)
        ==> padic_integer_inclusion p a IN
            ring_carrier(padic_number_field p)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (padic_integer_ring p,padic_number_field p)
                        (padic_integer_inclusion p)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `X:(num->A)->bool`;
                 `\x:num->A. padic_integer_inclusion p (al x)`;
                 `al:(num->A)->num->int->bool`; `0`;
                   `n:num`] RATIONAL_TATE_MODULE_GROUP_SUM_SMUL_COMPONENT) THEN
  REWRITE_TAC[ADD_CLAUSES; EXP] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM_1; RING_MUL_RID];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum g X (\x:num->A. group_pow g (x n) (C n x))` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]);;

let RATIONAL_TATE_MODULE_SPAN = prove
 (`!(g:A group) p (X:(num->A)->bool).
     abelian_group g /\ prime p /\ FINITE X /\
     X SUBSET group_carrier(tate_module g p) /\
     (!c. (!x. x IN X ==> c x < p) /\
          group_sum g X (\x. group_pow g (x 1) (c x)) = group_id g
          ==> !x. x IN X ==> c x = 0) /\
     (!n. {z | z IN group_carrier g /\ group_pow g z (p EXP n) = group_id g}
          HAS_SIZE p EXP (n * CARD X))
     ==> module_span (padic_number_field p) (rational_tate_module g p) X =
         group_carrier(FST(rational_tate_module g p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_NUMBER_FIELD) THEN
  REWRITE_TAC[field_of_fractions; RING_MONOMORPHISM_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(padic_integer_ring p)
        ==> padic_integer_inclusion p a IN
            ring_carrier(padic_number_field p)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (padic_integer_ring p,padic_number_field p)
                        (padic_integer_inclusion p)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `X SUBSET module_span (padic_number_field p) (rational_tate_module g p)
               (X:(num->A)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`;
                   `FST(rational_tate_module (g:A group) p)`;
                   `SND(rational_tate_module (g:A group) p)`;
                   `X:(num->A)->bool`] MODULE_SPAN_SUPERSET) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[TATE_MODULE_IN_RATIONAL_TATE_MODULE;
      SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(rational_tate_module (g:A group) p))
        ==> SND(rational_tate_module g p) (ring_1(padic_number_field p)) z =
            z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`;
                   `FST(rational_tate_module (g:A group) p)`;
                   `SND(rational_tate_module (g:A group) p)`]
      MODULE_1_SMUL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_RATIONAL_TATE_MODULE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`;
                   `FST(rational_tate_module (g:A group) p)`;
                   `SND(rational_tate_module (g:A group) p)`;
                   `X:(num->A)->bool`] MODULE_SPAN_SUBSET) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_RATIONAL_TATE_MODULE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?k. group_pow g ((y:num->A) 0) (p EXP k) = group_id g`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `y:num->A`;
    `k:num`] RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = \n. group_pow g ((y:num->A) n) (p EXP k)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `X:(num->A)->bool`; `w:num->A`]
    TATE_MODULE_PADIC_COMBINATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:(num->A)->num->int->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(ring_of_num (padic_number_field p) (p EXP k) =
      ring_0(padic_number_field p))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `ring_1(padic_number_field p)`; `k:num`]
      PADIC_NUMBER_FIELD_MUL_PRIME_POWER_EQ_0) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID; RING_OF_NUM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:num->A) =
    SND(rational_tate_module g p)
     (ring_inv (padic_number_field p)
       (ring_of_num (padic_number_field p) (p EXP k))) w`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `SND(rational_tate_module (g:A group) p)
       (ring_mul (padic_number_field p)
         (ring_inv (padic_number_field p)
           (ring_of_num (padic_number_field p) (p EXP k)))
         (ring_of_num (padic_number_field p) (p EXP k))) y` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_LINV; RING_OF_NUM];
      ASM_SIMP_TAC[RATIONAL_TATE_MODULE_SMUL_ASSOC; RING_INV; RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (padic_number_field p) (rational_tate_module g p)
     (module_span (padic_number_field p) (rational_tate_module g p)
       (X:(num->A)->bool))`
  MP_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_RATIONAL_TATE_MODULE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBMODULE_GEN] THEN STRIP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN SIMP_TAC[RING_INV; RING_OF_NUM] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_SUM THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN ASM SET_TAC[]);;

let RATIONAL_TATE_MODULE_BASIS = prove
 (`!(g:A group) p d.
     abelian_group g /\ prime p /\
     (!x. x IN group_carrier g
          ==> ?z. z IN group_carrier g /\ group_pow g z p = x) /\
     (!n. {z | z IN group_carrier g /\ group_pow g z (p EXP n) = group_id g}
          HAS_SIZE p EXP (n * d))
     ==> ?X. module_basis (padic_number_field p) (rational_tate_module g p) X /\
             X HAS_SIZE d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `d:num`] TATE_MODULE_BASIS_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[EXP_1; MULT_CLAUSES] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:(num->A)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `X:(num->A)->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE (X:(num->A)->bool) /\ CARD X = d` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[module_basis] THEN
  REWRITE_TAC[PAIR] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RATIONAL_TATE_MODULE_INDEPENDENT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RATIONAL_TATE_MODULE_SPAN THEN ASM_REWRITE_TAC[]]);;

let RATIONAL_TATE_MODULE_DIMENSION = prove
 (`!(g:A group) p d.
     abelian_group g /\ prime p /\
     (!x. x IN group_carrier g
          ==> ?z. z IN group_carrier g /\ group_pow g z p = x) /\
     (!n. {z | z IN group_carrier g /\ group_pow g z (p EXP n) = group_id g}
          HAS_SIZE p EXP (n * d))
     ==> module_dimension (padic_number_field p) (rational_tate_module g p) =
         d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `d:num`] RATIONAL_TATE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:(num->A)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_NUMBER_FIELD) THEN
  REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_number_field p`;
                 `FST(rational_tate_module (g:A group) p)`;
                 `SND(rational_tate_module (g:A group) p)`;
                 `X:(num->A)->bool`; `d:num`] MODULE_DIMENSION_UNIQUE) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_RATIONAL_TATE_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The dimension for Pic0 of a curve in characteristic zero.                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_RATIONAL_TATE_MODULE_DIMENSION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
     algebraically_closed_field k /\ ring_char k = 0 /\
     finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\ prime p
     ==> module_dimension (padic_number_field p)
           (rational_tate_module (curve_pic0 (k,l) h) p) =
         2 * curve_genus (k,l) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_CHAR0_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RATIONAL_TATE_MODULE_DIMENSION THEN
    ASM_SIMP_TAC[ABELIAN_CURVE_PIC0] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CURVE_PIC0_DIVISIBLE THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN EXISTS_TAC `t:B` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[transcendental_over];
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`; `n:num`]
      CURVE_PIC0_PRIME_POWER_TORSION_CARD) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Nondegeneracy of the divisorial Weil pairing of a curve over an           *)
(* algebraically closed field of characteristic 0.                           *)
(* ------------------------------------------------------------------------- *)

(* A divisorial Weil pairing is nondegenerate on the n-torsion of Pic0       *)
(* (CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_CHAR_ZERO, its divisibility      *)
(* hypothesis discharged by CURVE_PIC0_ZDIVISIBLE).                          *)
let CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_CURVE = prove
 (`!k l (h:A->B) n e t.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        t = {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id(curve_pic0 (k,l) h)}
        ==> !x x'. x IN t /\ x' IN t /\ (!y. y IN t ==> e x y = e x' y)
                   ==> x = x'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
                 `t:((B->bool)frag->bool)->bool`]
    CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_CHAR_ZERO) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l2:B ring`; `h2:A->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `y:(B->bool)frag->bool`] THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PIC0_ZDIVISIBLE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL THEN EXISTS_TAC `w:B` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
               RING_CHAR_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC RING_CHAR_EQ_0_FIELD_HOMOMORPHISM THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h2:A->B`] THEN
  ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM;
                FIELD_IMP_NONTRIVIAL_RING]);;
