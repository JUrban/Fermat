(* ========================================================================= *)
(* The presentation PSL2(Z) = Z/2 * Z/3 as a universal property: S^2 =     *)
(* (ST)^3 = -I in SL2(Z), a hom out of SL2(Z) is fixed by its values at S  *)
(* and ST, and any s, r with s^2 = r^3 = 1 are the values of one such hom. *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

needs "Library/sl2z.ml";;

(* Helper: S^2 = (ST)^3 = -I in SL2(Z).                                      *)
let SL2_S_ST_RELATIONS = prove
 (`group_pow (special_linear_group integer_ring) sl2_s 2 =
   (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) /\
   group_pow (special_linear_group integer_ring)
    (group_mul (special_linear_group integer_ring) sl2_s sl2_t) 3 =
   (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2)`,
  let pow3 = prove
   (`!G x:A. group_pow G x 3 =
             group_mul G x (group_mul G x (group_mul G x (group_id G)))`,
    REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; group_pow])
  and pow2 = prove
   (`!G x:A. group_pow G x 2 = group_mul G x (group_mul G x (group_id G))`,
    REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_pow]) in
  REWRITE_TAC[pow2; pow3; sl2_s; sl2_t; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              RING_MAT2_EQ] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The universal property: s of order dividing 2, r of order dividing 3.     *)
let SL2_INTEGER_HOMOMORPHISM_EXISTS_S_ST =
  let p0_l1 = prove
   (`!x y:int.
       (~(abs x = abs y) /\ x * y < &0
        ==> ~(abs(--y) = abs x) /\ &0 < --y * x) /\
       (&0 < x * y
        ==> ~(abs(--y) = abs(x + y)) /\ --y * (x + y) < &0 /\
            ~(abs(--x - y) = abs x) /\ (--x - y) * x < &0)`,
    REPEAT GEN_TAC THEN CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN FIRST_ASSUM(MP_TAC o REWRITE_RULE[INT_MUL_POS_LT]) THEN
    MP_TAC(SPEC `x:int` INT_LE_SQUARE) THEN
    MP_TAC(SPEC `y:int` INT_LE_SQUARE) THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC) in
  let p0_l2 = prove
   (`!red ss sr.
       (red [] /\
        (!h t. red (CONS h t) <=>
               h < 3 /\ red t /\ (~(t = []) ==> (h = 0 <=> ~(HD t = 0))))) /\
       (ss [] = [0] /\
        (!h t. ss (CONS h t) = if h = 0 then t else CONS 0 (CONS h t))) /\
       (sr [] = [1] /\
        (!h t. sr (CONS h t) =
               if h = 1 then CONS 2 t else if h = 2 then t
               else CONS 1 (CONS h t)))
       ==> (!w. red w ==> red (ss w) /\ red (sr w)) /\
           (!w. red w ==> ss (ss w) = w /\ sr (sr (sr w)) = w) /\
           (!h t. red (CONS h t)
                  ==> (h = 0 ==> ss t = CONS 0 t) /\
                      (h = 1 ==> sr t = CONS 1 t) /\
                      (h = 2 ==> sr (sr t) = CONS 2 t))`,
    let wtac =
      ASM_REWRITE_TAC[NOT_CONS_NIL; HD; TL;
                      ARITH_RULE `!n. n < 3 <=> n = 0 \/ n = 1 \/ n = 2`] THEN
      REPEAT STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        let l,r = dest_eq(concl th) in is_var l && is_numeral r))) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ARITH_EQ]) THEN
      TRY(FIRST_ASSUM CONTR_TAC) THEN
      ASM_REWRITE_TAC[NOT_CONS_NIL; HD; TL; ARITH_EQ; ARITH] in
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `w:num list` list_CASES) THEN wtac;
      GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `w:num list` list_CASES) THENL
       [wtac;
        STRUCT_CASES_TAC(ISPEC `t:num list` list_CASES) THEN wtac];
      REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `t:num list` list_CASES) THEN
      wtac]) in
  let p0_l3 = prove
   (`!G (a:A) b z ss sr ev.
       a IN group_carrier G /\ b IN group_carrier G /\ z IN group_carrier G /\
       group_mul G a a = z /\ group_mul G b (group_mul G b b) = z /\
       group_mul G z z = group_id G /\
       (ss [] = [0] /\
        (!h t. ss (CONS h t) = if h = 0 then t else CONS 0 (CONS h t))) /\
       (sr [] = [1] /\
        (!h t. sr (CONS h t) =
               if h = 1 then CONS 2 t else if h = 2 then t
               else CONS 1 (CONS h t))) /\
       (ev [] = group_id G /\
        (!h t. ev (CONS h t) =
               group_mul G (if h = 0 then a else if h = 1 then b
                            else group_mul G b b) (ev t)))
       ==> (!w. ev w IN group_carrier G) /\
           (!w. ev (ss w) = group_mul G a (ev w) \/
                ev (ss w) = group_mul G z (group_mul G a (ev w))) /\
           (!w. ev (sr w) = group_mul G b (ev w) \/
                ev (sr w) = group_mul G z (group_mul G b (ev w)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!w. (ev:num list->A) w IN group_carrier G` ASSUME_TAC THENL
     [LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
      REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier G
           ==> group_mul G a (group_mul G a x) = group_mul G z x) /\
      (!x. x IN group_carrier G
           ==> group_mul G (group_mul G b b) x =
               group_mul G b (group_mul G b x)) /\
      (!x. x IN group_carrier G
           ==> group_mul G b (group_mul G b (group_mul G b x)) =
               group_mul G z x) /\
      (!x:A. x IN group_carrier G ==> group_mul G z (group_mul G z x) = x)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
          lhs(concl th) = `group_mul G (a:A) a`)) THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
        FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
          lhs(concl th) = `group_mul G (b:A) (group_mul G b b)`)) THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LID]];
      ALL_TAC] THEN
    CONJ_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
    (ASM_CASES_TAC `h = 0` THENL
     [ALL_TAC;
      ASM_CASES_TAC `h = 1` THENL [ALL_TAC; ASM_CASES_TAC `h = 2`]]) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_SIMP_TAC[]) in
  let p0_l4a = prove
   (`!red ev.
       (red [] /\
        (!h t. red (CONS h t) <=>
               h < 3 /\ red t /\ (~(t = []) ==> (h = 0 <=> ~(HD t = 0))))) /\
       (ev [] = group_id (special_linear_group integer_ring) /\
        (!h t. ev (CONS h t) =
               group_mul (special_linear_group integer_ring)
                (if h = 0 then sl2_s
                 else if h = 1
                 then group_mul (special_linear_group integer_ring) sl2_s sl2_t
                 else group_mul (special_linear_group integer_ring)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t))
                (ev t)))
       ==> !w. red w /\ ~(w = []) /\ ~(w = [0])
               ==> !a b c d e.
                     ring_mat2 a b c d = ev w /\
                     (if LAST w = 0 then e = --(&1) else e = &1)
                     ==> ~(abs(a + b * e) = abs(c + d * e)) /\
                         (HD w = 0 ==> &0 < (a + b * e) * (c + d * e)) /\
                         (~(HD w = 0) ==> (a + b * e) * (c + d * e) < &0)`,
    let stac =
      STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        let l,r = dest_eq(concl th) in is_var l && is_numeral r))) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ARITH_EQ]) THEN
      TRY(FIRST_ASSUM CONTR_TAC) THEN
      REWRITE_TAC[ARITH_EQ] in
    let btac =
      stac THEN
      REWRITE_TAC[sl2_s; sl2_t; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                  RING_MAT2_EQ] THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)
                                 SUBST1_TAC) THEN
      CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] in
    let itac =
      stac THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `e:int`] THEN
      (SUBGOAL_THEN
        `?a' b' c' d'. ring_mat2 a' b' c' d' = (ev:num list->int^2^2) t`
        (REPEAT_TCL CHOOSE_THEN ASSUME_TAC) THENL
        [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC]) THEN
      FIRST_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[sl2_s; sl2_t; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                  RING_MAT2_EQ] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)
                                 ASSUME_TAC) THEN
      REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`a':int`; `b':int`; `c':int`; `d':int`;
                                 `e:int`]) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`a' + b' * e:int`; `c' + d' * e:int`] p0_l1) THEN
      INT_ARITH_TAC in
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC list_INDUCT THEN
    REWRITE_TAC[NOT_CONS_NIL] THEN
    MAP_EVERY X_GEN_TAC [`h:num`; `t:num list`] THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    ASM_CASES_TAC `t:num list = []` THENL
     [ASM_REWRITE_TAC[LAST; HD; CONS_11;
                      ARITH_RULE `!n. n < 3 <=> n = 0 \/ n = 1 \/ n = 2`] THEN
      btac;
      ALL_TAC] THEN
    ASM_CASES_TAC `t = [0]` THENL
     [ASM_REWRITE_TAC[LAST; HD; CONS_11; NOT_CONS_NIL;
                      ARITH_RULE `!n. n < 3 <=> n = 0 \/ n = 1 \/ n = 2`] THEN
      btac;
      ASM_REWRITE_TAC[LAST; HD; CONS_11;
                      ARITH_RULE `!n. n < 3 <=> n = 0 \/ n = 1 \/ n = 2`] THEN
      itac]) in
  let p0_l4 = prove
   (`!red ev.
       (red [] /\
        (!h t. red (CONS h t) <=>
               h < 3 /\ red t /\ (~(t = []) ==> (h = 0 <=> ~(HD t = 0))))) /\
       (ev [] = group_id (special_linear_group integer_ring) /\
        (!h t. ev (CONS h t) =
               group_mul (special_linear_group integer_ring)
                (if h = 0 then sl2_s
                 else if h = 1
                 then group_mul (special_linear_group integer_ring) sl2_s sl2_t
                 else group_mul (special_linear_group integer_ring)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t))
                (ev t)))
       ==> !w. red w /\ ~(w = [])
               ==> ~(ev w = ring_mat2 (&1) (&0) (&0) (&1)) /\
                   ~(ev w = ring_mat2 (--(&1)) (&0) (&0) (--(&1)))`,
    let tac x y =
      ASM_CASES_TAC `LAST (w:num list) = 0` THEN
      REMOVE_THEN "pp" (MP_TAC o SPECL
        [x; `&0:int`; `&0:int`; y;
         `if LAST (w:num list) = 0 then --(&1) else (&1:int)`]) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] in
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "pp" (MATCH_MP p0_l4a th) THEN
                         STRIP_ASSUME_TAC th) THEN
    X_GEN_TAC `w:num list` THEN STRIP_TAC THEN
    ASM_CASES_TAC `w = [0]` THENL
     [ASM_REWRITE_TAC[sl2_s; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                      RING_MAT2_EQ] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    REMOVE_THEN "pp" (MP_TAC o SPEC `w:num list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "pp") THEN
    (CONJ_TAC THEN DISCH_TAC THENL
      [tac `&1:int` `&1:int`; tac `--(&1):int` `--(&1):int`])) in
  let p0_l5 = prove
   (`!red ss sr ev.
       (red [] /\
        (!h t. red (CONS h t) <=>
               h < 3 /\ red t /\ (~(t = []) ==> (h = 0 <=> ~(HD t = 0))))) /\
       (ss [] = [0] /\
        (!h t. ss (CONS h t) = if h = 0 then t else CONS 0 (CONS h t))) /\
       (sr [] = [1] /\
        (!h t. sr (CONS h t) =
               if h = 1 then CONS 2 t else if h = 2 then t
               else CONS 1 (CONS h t))) /\
       (ev [] = group_id (special_linear_group integer_ring) /\
        (!h t. ev (CONS h t) =
               group_mul (special_linear_group integer_ring)
                (if h = 0 then sl2_s
                 else if h = 1
                 then group_mul (special_linear_group integer_ring) sl2_s sl2_t
                 else group_mul (special_linear_group integer_ring)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t))
                (ev t)))
       ==> !w2 w1. red w1 /\ red w2 /\
                   (ev w1 = ev w2 \/
                    ev w1 = group_mul (special_linear_group integer_ring)
                             (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) (ev w2))
                   ==> w1 = w2`,
    let expand =
      SUBGOAL_THEN
       `?a' b' c' d'. ring_mat2 a' b' c' d' = (ev:num list->int^2^2) t`
       (REPEAT_TCL CHOOSE_THEN (SUBST_ALL_TAC o SYM)) THENL
       [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC] in
    let ctac =
      REWRITE_TAC[sl2_s; sl2_t; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                  RING_MAT2_EQ] THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC in
    let ftac =
      REMOVE_THEN "l2b" (MP_TAC o SPEC `w1:num list`) THEN
      REMOVE_THEN "l2c" (fun th -> USE_THEN "rc" (MP_TAC o MATCH_MP th)) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN MESON_TAC[] in
    let c0 =
      SUBGOAL_THEN `(ss:num list->num list) w1 = t` ASSUME_TAC THENL
       [REMOVE_THEN "ih" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN expand THEN
        USE_THEN "evss" (LABEL_TAC "e1" o SPEC `w1:num list`) THEN
        REMOVE_THEN "hw" (DISJ_CASES_THEN SUBST_ALL_TAC) THEN
        REMOVE_THEN "e1" (DISJ_CASES_THEN SUBST1_TAC) THEN ctac;
        ftac] in
    let c1 =
      SUBGOAL_THEN `(sr:num list->num list) (sr w1) = t` ASSUME_TAC THENL
       [REMOVE_THEN "ih" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN expand THEN
        USE_THEN "evsr" (LABEL_TAC "e1" o SPEC `w1:num list`) THEN
        USE_THEN "evsr"
          (LABEL_TAC "e2" o SPEC `(sr:num list->num list) w1`) THEN
        REMOVE_THEN "hw" (DISJ_CASES_THEN SUBST_ALL_TAC) THEN
        REMOVE_THEN "e1" (DISJ_CASES_THEN SUBST_ALL_TAC) THEN
        REMOVE_THEN "e2" (DISJ_CASES_THEN SUBST1_TAC) THEN ctac;
        ftac] in
    let c2 =
      SUBGOAL_THEN `(sr:num list->num list) w1 = t` ASSUME_TAC THENL
       [REMOVE_THEN "ih" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN expand THEN
        USE_THEN "evsr" (LABEL_TAC "e1" o SPEC `w1:num list`) THEN
        REMOVE_THEN "hw" (DISJ_CASES_THEN SUBST_ALL_TAC) THEN
        REMOVE_THEN "e1" (DISJ_CASES_THEN SUBST1_TAC) THEN ctac;
        ftac] in
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let r,rest = CONJ_PAIR th in
      let s,rest = CONJ_PAIR rest in
      let sr,e = CONJ_PAIR rest in
      LABEL_TAC "l4" (MATCH_MP p0_l4 (CONJ r e)) THEN
      MP_TAC(MATCH_MP p0_l2 (CONJ r (CONJ s sr))) THEN
      STRIP_ASSUME_TAC th) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l2a")
      (CONJUNCTS_THEN2 (LABEL_TAC "l2b") (LABEL_TAC "l2c"))) THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`; `sl2_s`;
      `group_mul (special_linear_group integer_ring) sl2_s sl2_t`;
      `ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`;
      `ss:num list->num list`; `sr:num list->num list`;
      `ev:num list->int^2^2`] p0_l3) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[sl2_s; sl2_t; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                  SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "evss") (LABEL_TAC "evsr"))) THEN
    MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
     [X_GEN_TAC `w1:num list` THEN ASM_CASES_TAC `w1:num list = []` THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REMOVE_THEN "l4" (MP_TAC o SPEC `w1:num list`) THEN
      ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
      CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
      X_GEN_TAC `h:num` THEN X_GEN_TAC `t:num list` THEN
      DISCH_THEN(LABEL_TAC "ih") THEN X_GEN_TAC `w1:num list` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rw1")
        (CONJUNCTS_THEN2 (LABEL_TAC "rc") MP_TAC)) THEN
      SUBGOAL_THEN `h < 3 /\ red (t:num list)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `h = 0 \/ h = 1 \/ h = 2` MP_TAC THENL
       [UNDISCH_TAC `h < 3` THEN ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(LABEL_TAC "hw") THENL
       [c0; c1; c2]]) in
  let p0_l6 = prove
   (`!red ss sr ev.
       (red [] /\
        (!h t. red (CONS h t) <=>
               h < 3 /\ red t /\ (~(t = []) ==> (h = 0 <=> ~(HD t = 0))))) /\
       (ss [] = [0] /\
        (!h t. ss (CONS h t) = if h = 0 then t else CONS 0 (CONS h t))) /\
       (sr [] = [1] /\
        (!h t. sr (CONS h t) =
               if h = 1 then CONS 2 t else if h = 2 then t
               else CONS 1 (CONS h t))) /\
       (ev [] = group_id (special_linear_group integer_ring) /\
        (!h t. ev (CONS h t) =
               group_mul (special_linear_group integer_ring)
                (if h = 0 then sl2_s
                 else if h = 1
                 then group_mul (special_linear_group integer_ring) sl2_s sl2_t
                 else group_mul (special_linear_group integer_ring)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t))
                (ev t)))
       ==> !g. g IN group_carrier (special_linear_group integer_ring)
               ==> ?w. red w /\
                       (g = ev w \/
                        g = group_mul (special_linear_group integer_ring)
                             (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) (ev w))`,
    let sinv = prove
     (`group_inv (special_linear_group integer_ring) sl2_s =
       ring_mat2 (&0) (&1) (--(&1)) (&0)`,
      REWRITE_TAC[sl2_s] THEN
      MP_TAC(ISPECL [`&0:int`; `--(&1):int`; `&1:int`; `&0:int`]
        (CONJUNCT1(CONJUNCT2 SPECIAL_LINEAR_GROUP_INTEGER_MAT2))) THEN
      CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[])
    and tinv = prove
     (`group_inv (special_linear_group integer_ring) sl2_t =
       ring_mat2 (&1) (--(&1)) (&0) (&1)`,
      REWRITE_TAC[sl2_t] THEN
      MP_TAC(ISPECL [`&1:int`; `&1:int`; `&0:int`; `&1:int`]
        (CONJUNCT1(CONJUNCT2 SPECIAL_LINEAR_GROUP_INTEGER_MAT2))) THEN
      CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[]) in
    let expand =
      SUBGOAL_THEN
       `?a' b' c' d'. ring_mat2 a' b' c' d' = (ev:num list->int^2^2) w`
       (REPEAT_TCL CHOOSE_THEN (SUBST_ALL_TAC o SYM)) THENL
       [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC] in
    let ctac =
      REWRITE_TAC[sl2_s; sl2_t; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                  RING_MAT2_EQ] THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC in
    let cS =
      CONJ_TAC THEN (EXISTS_TAC `(ss:num list->num list) w` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        USE_THEN "evss" (DISJ_CASES_THEN SUBST1_TAC o SPEC `w:num list`) THEN
        expand THEN ctac])
    and cT =
      CONJ_TAC THENL
       [EXISTS_TAC `(ss:num list->num list) ((sr:num list->num list) w)` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          USE_THEN "evss" (DISJ_CASES_THEN SUBST1_TAC o
                           SPEC `(sr:num list->num list) w`) THEN
          USE_THEN "evsr" (DISJ_CASES_THEN SUBST1_TAC o SPEC `w:num list`) THEN
          expand THEN ctac];
        EXISTS_TAC `(sr:num list->num list)
                    ((sr:num list->num list) ((ss:num list->num list) w))` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          USE_THEN "evsr" (DISJ_CASES_THEN SUBST1_TAC o
            SPEC `(sr:num list->num list) ((ss:num list->num list) w)`) THEN
          USE_THEN "evsr" (DISJ_CASES_THEN SUBST1_TAC o
            SPEC `(ss:num list->num list) w`) THEN
          USE_THEN "evss" (DISJ_CASES_THEN SUBST1_TAC o SPEC `w:num list`) THEN
          expand THEN ctac]] in
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let r,rest = CONJ_PAIR th in
      let s,rest = CONJ_PAIR rest in
      let sr,e = CONJ_PAIR rest in
      LABEL_TAC "l2a" (CONJUNCT1(MATCH_MP p0_l2 (CONJ r (CONJ s sr)))) THEN
      STRIP_ASSUME_TAC th) THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`; `sl2_s`;
      `group_mul (special_linear_group integer_ring) sl2_s sl2_t`;
      `ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`;
      `ss:num list->num list`; `sr:num list->num list`;
      `ev:num list->int^2^2`] p0_l3) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[sl2_s; sl2_t; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                  SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "evss") (LABEL_TAC "evsr"))) THEN
    MATCH_MP_TAC(REWRITE_RULE[SL2_INTEGER_GENERATED_BY_S_T] (BETA_RULE
     (ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
              `\g:int^2^2. ?u. red u /\
                 (g = (ev:num list->int^2^2) u \/
                  g = group_mul (special_linear_group integer_ring)
                       (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) (ev u))`;
              `{sl2_s, sl2_t}`] SUBGROUP_GENERATED_INDUCT_LEFT))) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `[]:num list` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 MP_TAC
        (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `w:num list`
          (CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN SUBST1_TAC)))))) THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC[sinv; tinv] THENL [cS; cT; cS; cT]]) in
  let p0_l7 = prove
   (`!red ss sr ev.
       (red [] /\
        (!h t. red (CONS h t) <=>
               h < 3 /\ red t /\ (~(t = []) ==> (h = 0 <=> ~(HD t = 0))))) /\
       (ss [] = [0] /\
        (!h t. ss (CONS h t) = if h = 0 then t else CONS 0 (CONS h t))) /\
       (sr [] = [1] /\
        (!h t. sr (CONS h t) =
               if h = 1 then CONS 2 t else if h = 2 then t
               else CONS 1 (CONS h t))) /\
       (ev [] = group_id (special_linear_group integer_ring) /\
        (!h t. ev (CONS h t) =
               group_mul (special_linear_group integer_ring)
                (if h = 0 then sl2_s
                 else if h = 1
                 then group_mul (special_linear_group integer_ring) sl2_s sl2_t
                 else group_mul (special_linear_group integer_ring)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t))
                (ev t)))
       ==> !w y.
            (y = ev w \/
             y = group_mul (special_linear_group integer_ring)
                  (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) (ev w))
            ==> (group_mul (special_linear_group integer_ring) sl2_s y =
                 ev (ss w) \/
                 group_mul (special_linear_group integer_ring) sl2_s y =
                 group_mul (special_linear_group integer_ring)
                  (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) (ev (ss w))) /\
                (group_mul (special_linear_group integer_ring)
                  (group_inv (special_linear_group integer_ring) sl2_s) y =
                 ev (ss w) \/
                 group_mul (special_linear_group integer_ring)
                  (group_inv (special_linear_group integer_ring) sl2_s) y =
                 group_mul (special_linear_group integer_ring)
                  (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) (ev (ss w))) /\
                (group_mul (special_linear_group integer_ring) sl2_t y =
                 ev (ss (sr w)) \/
                 group_mul (special_linear_group integer_ring) sl2_t y =
                 group_mul (special_linear_group integer_ring)
                  (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) (ev (ss (sr w)))) /\
                (group_mul (special_linear_group integer_ring)
                  (group_inv (special_linear_group integer_ring) sl2_t) y =
                 ev (sr (sr (ss w))) \/
                 group_mul (special_linear_group integer_ring)
                  (group_inv (special_linear_group integer_ring) sl2_t) y =
                 group_mul (special_linear_group integer_ring)
                  (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))
                  (ev (sr (sr (ss w)))))`,
    let sinv = prove
     (`group_inv (special_linear_group integer_ring) sl2_s =
       ring_mat2 (&0) (&1) (--(&1)) (&0)`,
      REWRITE_TAC[sl2_s] THEN
      MP_TAC(ISPECL [`&0:int`; `--(&1):int`; `&1:int`; `&0:int`]
        (CONJUNCT1(CONJUNCT2 SPECIAL_LINEAR_GROUP_INTEGER_MAT2))) THEN
      CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[])
    and tinv = prove
     (`group_inv (special_linear_group integer_ring) sl2_t =
       ring_mat2 (&1) (--(&1)) (&0) (&1)`,
      REWRITE_TAC[sl2_t] THEN
      MP_TAC(ISPECL [`&1:int`; `&1:int`; `&0:int`; `&1:int`]
        (CONJUNCT1(CONJUNCT2 SPECIAL_LINEAR_GROUP_INTEGER_MAT2))) THEN
      CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[]) in
    let expand =
      SUBGOAL_THEN
       `?a' b' c' d'. ring_mat2 a' b' c' d' = (ev:num list->int^2^2) w`
       (REPEAT_TCL CHOOSE_THEN (SUBST_ALL_TAC o SYM)) THENL
       [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC] in
    let ctac =
      REWRITE_TAC[sl2_s; sl2_t; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                  RING_MAT2_EQ] THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC in
    let sS =
      USE_THEN "evss" (DISJ_CASES_THEN SUBST1_TAC o SPEC `w:num list`) THEN
      expand THEN ctac
    and sT =
      USE_THEN "evss" (DISJ_CASES_THEN SUBST1_TAC o
                       SPEC `(sr:num list->num list) w`) THEN
      USE_THEN "evsr" (DISJ_CASES_THEN SUBST1_TAC o SPEC `w:num list`) THEN
      expand THEN ctac
    and sTi =
      USE_THEN "evsr" (DISJ_CASES_THEN SUBST1_TAC o
        SPEC `(sr:num list->num list) ((ss:num list->num list) w)`) THEN
      USE_THEN "evsr" (DISJ_CASES_THEN SUBST1_TAC o
        SPEC `(ss:num list->num list) w`) THEN
      USE_THEN "evss" (DISJ_CASES_THEN SUBST1_TAC o SPEC `w:num list`) THEN
      expand THEN ctac in
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let r,rest = CONJ_PAIR th in
      let s,rest = CONJ_PAIR rest in
      let sr,e = CONJ_PAIR rest in
      LABEL_TAC "l2a" (CONJUNCT1(MATCH_MP p0_l2 (CONJ r (CONJ s sr)))) THEN
      STRIP_ASSUME_TAC th) THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`; `sl2_s`;
      `group_mul (special_linear_group integer_ring) sl2_s sl2_t`;
      `ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`;
      `ss:num list->num list`; `sr:num list->num list`;
      `ev:num list->int^2^2`] p0_l3) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[sl2_s; sl2_t; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                  SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "evss") (LABEL_TAC "evsr"))) THEN
    REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[sinv; tinv] THEN REPEAT CONJ_TAC THENL
     [sS; sS; sT; sTi; sS; sS; sT; sTi]) in
  let p0_l8 = prove
   (`!red ss sr ev.
       (red [] /\
        (!h t. red (CONS h t) <=>
               h < 3 /\ red t /\ (~(t = []) ==> (h = 0 <=> ~(HD t = 0))))) /\
       (ss [] = [0] /\
        (!h t. ss (CONS h t) = if h = 0 then t else CONS 0 (CONS h t))) /\
       (sr [] = [1] /\
        (!h t. sr (CONS h t) =
               if h = 1 then CONS 2 t else if h = 2 then t
               else CONS 1 (CONS h t))) /\
       (ev [] = group_id (special_linear_group integer_ring) /\
        (!h t. ev (CONS h t) =
               group_mul (special_linear_group integer_ring)
                (if h = 0 then sl2_s
                 else if h = 1
                 then group_mul (special_linear_group integer_ring) sl2_s sl2_t
                 else group_mul (special_linear_group integer_ring)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t)
                       (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t))
                (ev t)))
       ==> !w g. red w /\
                 (g = ev w \/
                  g = group_mul (special_linear_group integer_ring)
                       (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) (ev w))
                 ==> (@u. red u /\
                          (g = ev u \/
                           g = group_mul (special_linear_group integer_ring)
                                (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))
                                (ev u))) = w`,
    let expand2 =
      SUBGOAL_THEN
       `?a b c d a' b' c' d'.
           ring_mat2 a b c d = (ev:num list->int^2^2) u /\
           ring_mat2 a' b' c' d' = (ev:num list->int^2^2) w`
       (REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN (SUBST_ALL_TAC o SYM))) THENL
       [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC] in
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "l5" o MATCH_MP p0_l5) THEN
    X_GEN_TAC `w:num list` THEN X_GEN_TAC `g:int^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN SUBST1_TAC)) THEN
    (MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `u:num list` THEN BETA_TAC THEN
     EQ_TAC THENL
      [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
       DISCH_THEN(fun th -> REMOVE_THEN "l5" MATCH_MP_TAC THEN
         ASM_REWRITE_TAC[] THEN MP_TAC th) THEN
       expand2 THEN
       REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
       CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
       DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]])) in
  prove
   (`!(H:B group) s r.
      s IN group_carrier H /\ r IN group_carrier H /\
      group_pow H s 2 = group_id H /\ group_pow H r 3 = group_id H
      ==> ?f. group_homomorphism (special_linear_group integer_ring,H) f /\
              f sl2_s = s /\
              f (group_mul (special_linear_group integer_ring) sl2_s sl2_t) =
              r`,
    let pow3 = prove
     (`!G x:A. group_pow G x 3 =
               group_mul G x (group_mul G x (group_mul G x (group_id G)))`,
      REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; group_pow])
    and pow2 = prove
     (`!G x:A. group_pow G x 2 = group_mul G x (group_mul G x (group_id G))`,
      REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_pow]) in
    let rex tm = MP_TAC(prove_recursive_functions_exist list_RECURSION tm) THEN
                 REWRITE_TAC[] THEN DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) in
    let ante th =
      MP_TAC(ISPECL [`red:num list->bool`; `ss:num list->num list`;
                     `sr:num list->num list`; `evG:num list->int^2^2`] th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul (H:B group) s s = group_id H /\
                  group_mul H r (group_mul H r r) = group_id H`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`group_pow (H:B group) s 2 = group_id H`;
                             `group_pow (H:B group) r 3 = group_id H`] THEN
      ASM_SIMP_TAC[pow2; pow3; GROUP_MUL_RID];
      ALL_TAC] THEN
    rex `(red:num list->bool) [] = T /\
         (!h t. red (CONS h t) =
                (h < 3 /\ red t /\
                 (~(t = []) ==> (h = 0 <=> ~(HD t = 0)))))` THEN
    rex `(ss:num list->num list) [] = [0] /\
         (!h t. ss (CONS h t) = if h = 0 then t else CONS 0 (CONS h t))` THEN
    rex `(sr:num list->num list) [] = [1] /\
         (!h t. sr (CONS h t) =
                if h = 1 then CONS 2 t else if h = 2 then t
                else CONS 1 (CONS h t))` THEN
    rex `(evG:num list->int^2^2) [] =
         group_id (special_linear_group integer_ring) /\
         (!h t. evG (CONS h t) =
                group_mul (special_linear_group integer_ring)
                 (if h = 0 then sl2_s
                  else if h = 1
                  then group_mul (special_linear_group integer_ring) sl2_s sl2_t
                  else group_mul (special_linear_group integer_ring)
                        (group_mul (special_linear_group integer_ring)
                          sl2_s sl2_t)
                        (group_mul (special_linear_group integer_ring)
                          sl2_s sl2_t))
                 (evG t))` THEN
    rex `(evH:num list->B) [] = group_id (H:B group) /\
         (!h t. evH (CONS h t) =
                group_mul H (if h = 0 then s else if h = 1 then r
                             else group_mul H r r) (evH t))` THEN
    MP_TAC(ISPECL [`red:num list->bool`; `ss:num list->num list`;
                   `sr:num list->num list`] p0_l2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "l2a" o CONJUNCT1)] THEN
    ante p0_l6 THEN DISCH_THEN(LABEL_TAC "l6") THEN
    ante p0_l7 THEN DISCH_THEN(LABEL_TAC "l7") THEN
    ante p0_l8 THEN DISCH_THEN(LABEL_TAC "l8") THEN
    MP_TAC(ISPECL [`H:B group`; `s:B`; `r:B`; `group_id H:B`;
                   `ss:num list->num list`; `sr:num list->num list`;
                   `evH:num list->B`] p0_l3) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hc") MP_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hs") (LABEL_TAC "hr")) THEN
    SUBGOAL_THEN
     `sl2_s IN group_carrier (special_linear_group integer_ring) /\
      sl2_t IN group_carrier (special_linear_group integer_ring)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[sl2_s; sl2_t; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    ABBREV_TAC
     `f = \g:int^2^2. (evH:num list->B)
            (@u. red u /\
                 (g = (evG:num list->int^2^2) u \/
                  g = group_mul (special_linear_group integer_ring)
                       (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) (evG u)))` THEN
    SUBGOAL_THEN
     `!w g. red w /\
            (g = (evG:num list->int^2^2) w \/
             g = group_mul (special_linear_group integer_ring)
                  (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) (evG w))
            ==> (f:int^2^2->B) g = evH w`
    (LABEL_TAC "fw") THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
        EXPAND_TAC "f" THEN BETA_TAC THEN AP_TERM_TAC THEN
        USE_THEN "l8" (fun l8 -> ACCEPT_TAC(MATCH_MP l8 th)));
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:int^2^2->B) (group_id (special_linear_group integer_ring)) =
      group_id H`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC
        [SYM(ASSUME `(evH:num list->B) [] = group_id (H:B group)`)]
      THEN USE_THEN "fw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier (special_linear_group integer_ring)
          ==> (f:int^2^2->B) x IN group_carrier H`
    (LABEL_TAC "fin") THENL
     [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "f" THEN BETA_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier (special_linear_group integer_ring)
          ==> (f:int^2^2->B)
               (group_mul (special_linear_group integer_ring) sl2_s z) =
              group_mul H s (f z) /\
              f (group_mul (special_linear_group integer_ring)
                  (group_inv (special_linear_group integer_ring) sl2_s) z) =
              group_mul H s (f z) /\
              f (group_mul (special_linear_group integer_ring) sl2_t z) =
              group_mul H s (group_mul H r (f z)) /\
              f (group_mul (special_linear_group integer_ring)
                  (group_inv (special_linear_group integer_ring) sl2_t) z) =
              group_mul H r (group_mul H r (group_mul H s (f z)))`
    (LABEL_TAC "fg") THENL
     [X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN
      REMOVE_THEN "l6" (MP_TAC o SPEC `z:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num list`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dz"))) THEN
      SUBGOAL_THEN
       `red ((ss:num list->num list) w) /\
        red ((ss:num list->num list) ((sr:num list->num list) w)) /\
        red ((sr:num list->num list) ((sr:num list->num list)
             ((ss:num list->num list) w)))`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "dz" (fun dz -> USE_THEN "l7" (fun l7 ->
        MAP_EVERY ASSUME_TAC
         (CONJUNCTS(MATCH_MP (SPECL [`w:num list`; `z:int^2^2`] l7) dz)))) THEN
      USE_THEN "dz" (fun dz -> USE_THEN "fw" (fun fw ->
        ASSUME_TAC(MATCH_MP fw
          (CONJ (ASSUME `(red:num list->bool) w`) dz)))) THEN
      SUBGOAL_THEN
       `(f:int^2^2->B)
         (group_mul (special_linear_group integer_ring) sl2_s z) =
        evH ((ss:num list->num list) w) /\
        f (group_mul (special_linear_group integer_ring)
            (group_inv (special_linear_group integer_ring) sl2_s) z) =
        evH (ss w) /\
        f (group_mul (special_linear_group integer_ring) sl2_t z) =
        evH (ss ((sr:num list->num list) w)) /\
        f (group_mul (special_linear_group integer_ring)
            (group_inv (special_linear_group integer_ring) sl2_t) z) =
        evH (sr (sr (ss w)))`
      (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT CONJ_TAC THEN USE_THEN "fw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:int^2^2->B) sl2_s = s` ASSUME_TAC THENL
     [REMOVE_THEN "fg" (MP_TAC o SPEC
        `group_id (special_linear_group integer_ring:(int^2^2)group)`) THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:int^2^2->B)
       (group_mul (special_linear_group integer_ring) sl2_s sl2_t) = r`
    ASSUME_TAC THENL
     [USE_THEN "fg" (MP_TAC o SPEC `sl2_t`) THEN
      REMOVE_THEN "fg" (MP_TAC o SPEC
        `group_id (special_linear_group integer_ring:(int^2^2)group)`) THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID; GROUP_MUL_LID; GROUP_MUL_ASSOC;
                   GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    REMOVE_THEN "fw" (K ALL_TAC) THEN EXISTS_TAC `f:int^2^2->B` THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC(REWRITE_RULE[SL2_INTEGER_GENERATED_BY_S_T] (BETA_RULE
     (ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
              `\x:int^2^2. !y. y IN group_carrier
                                 (special_linear_group integer_ring)
                 ==> (f:int^2^2->B)
                      (group_mul (special_linear_group integer_ring) x y) =
                     group_mul (H:B group) (f x) (f y)`;
              `{sl2_s, sl2_t}`] SUBGROUP_GENERATED_INDUCT_LEFT))) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
        (DISJ_CASES_THEN SUBST_ALL_TAC)
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "py")))) THEN
      CONJ_TAC THEN X_GEN_TAC `v:int^2^2` THEN DISCH_TAC THEN
      (SUBGOAL_THEN
       `(f:int^2^2->B) y IN group_carrier H /\ f v IN group_carrier H /\
        r IN group_carrier H /\ s IN group_carrier H`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV]]);;
