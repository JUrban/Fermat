(* ========================================================================= *)
(* V-rings: rings with a num-valued order function that is additive on       *)
(* products, ultrametric and complete; power series over them; sums of       *)
(* null families and two-sided Laurent tails over them.                      *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* The order filtration vfilt r v n (elements of order >= n, and 0) and the  *)
(* notion of a V-ring. The order v is only used on nonzero elements.         *)
(* ------------------------------------------------------------------------- *)

let vfilt = new_definition
 `vfilt (r:A ring) (v:A->num) n =
        {x | x IN ring_carrier r /\ (x = ring_0 r \/ n <= v x)}`;;

let vring = new_definition
 `vring (r:A ring) (v:A->num) <=>
        ~(ring_1 r = ring_0 r) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
               ~(x = ring_0 r) /\ ~(y = ring_0 r)
               ==> ~(ring_mul r x y = ring_0 r) /\
                   v(ring_mul r x y) = v x + v y) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
               ~(x = ring_0 r) /\ ~(y = ring_0 r) /\
               ~(ring_add r x y = ring_0 r)
               ==> MIN (v x) (v y) <= v(ring_add r x y)) /\
        (!u. (!n. u n IN ring_carrier r) /\
             (!n. ring_sub r (u(SUC n)) (u n) IN vfilt r v n)
             ==> ?a. a IN ring_carrier r /\
                     !n. ring_sub r a (u n) IN vfilt r v n)`;;

(* ------------------------------------------------------------------------- *)
(* Basic facts about V-rings and their filtrations.                          *)
(* ------------------------------------------------------------------------- *)

let VRING_ALT = prove
 (`!(r:A ring) v.
        vring r v ==>
        ~(ring_1 r = ring_0 r) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
               ~(x = ring_0 r) /\ ~(y = ring_0 r)
               ==> ~(ring_mul r x y = ring_0 r) /\
                   v(ring_mul r x y) = v x + v y) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
               ~(x = ring_0 r) /\ ~(y = ring_0 r) /\
               ~(ring_add r x y = ring_0 r)
               ==> MIN (v x) (v y) <= v(ring_add r x y))`,
  SIMP_TAC[vring]);;

let VRING_1 = prove
 (`!(r:A ring) v. vring r v ==> v(ring_1 r) = 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VRING_ALT) THEN
  FIRST_X_ASSUM(K ALL_TAC o SPEC `ring_1 r:A`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_1 r:A`; `ring_1 r:A`]) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_LID] THEN ARITH_TAC);;

let VRING_NEG = prove
 (`!(r:A ring) v x.
        vring r v /\ x IN ring_carrier r /\ ~(x = ring_0 r)
        ==> ~(ring_neg r x = ring_0 r) /\ v(ring_neg r x) = v x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG_EQ_0] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VRING_1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VRING_ALT) THEN
  SUBGOAL_THEN `v(ring_neg r (ring_1 r):A) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC o SPEC `x:A`) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_neg r (ring_1 r):A`; `ring_neg r (ring_1 r):A`]) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1; RING_NEG_EQ_0; RING_MUL_LNEG;
                 RING_MUL_RNEG; RING_NEG_NEG; RING_MUL_LID] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_neg r x:A = ring_mul r (ring_neg r (ring_1 r)) x`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_LNEG; RING_1; RING_MUL_LID]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o SPEC `x:A`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_neg r (ring_1 r):A`; `x:A`]) THEN
  ASM_SIMP_TAC[RING_NEG; RING_1; RING_NEG_EQ_0] THEN ARITH_TAC);;

let RING_IDEAL_VFILT = prove
 (`!(r:A ring) v n. vring r v ==> ring_ideal r (vfilt r v n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VRING_ALT) THEN
  REWRITE_TAC[ring_ideal; vfilt; SUBSET; IN_ELIM_THM; RING_0] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `x:A = ring_0 r` THEN
    ASM_SIMP_TAC[RING_NEG_0; RING_NEG; VRING_NEG; RING_0];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    ASM_CASES_TAC `x:A = ring_0 r` THEN ASM_SIMP_TAC[RING_ADD_LZERO] THEN
    ASM_CASES_TAC `y:A = ring_0 r` THEN ASM_SIMP_TAC[RING_ADD_RZERO] THEN
    ASM_CASES_TAC `ring_add r x y:A = ring_0 r` THEN
    ASM_SIMP_TAC[RING_ADD] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    ASM_CASES_TAC `x:A = ring_0 r` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_0] THEN
    ASM_CASES_TAC `y:A = ring_0 r` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_0] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN ASM_ARITH_TAC]);;

let VFILT_MUL = prove
 (`!(r:A ring) v a b x y.
        vring r v /\ x IN vfilt r v a /\ y IN vfilt r v b
        ==> ring_mul r x y IN vfilt r v (a + b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vfilt; IN_ELIM_THM] THEN
  ASM_CASES_TAC `x:A = ring_0 r` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_0] THEN
  ASM_CASES_TAC `y:A = ring_0 r` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_0] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN DISJ2_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VRING_ALT) THEN
  FIRST_X_ASSUM(K ALL_TAC o SPECL [`x:A`; `y:A`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_ARITH_TAC);;

let VFILT_MONO = prove
 (`!(r:A ring) v m n. m <= n ==> vfilt r v n SUBSET vfilt r v m`,
  REWRITE_TAC[vfilt; SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE_TRANS]);;

let VRING_ADD_STRICT = prove
 (`!(r:A ring) v x y.
        vring r v /\ x IN ring_carrier r /\ ~(x = ring_0 r) /\
        y IN vfilt r v (v x + 1)
        ==> ~(ring_add r x y = ring_0 r) /\ v(ring_add r x y) = v x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vfilt; IN_ELIM_THM] THEN
  ASM_CASES_TAC `y:A = ring_0 r` THEN ASM_SIMP_TAC[RING_ADD_RZERO] THEN
  STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VRING_ALT) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_ADD_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `x:A`] VRING_NEG) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`x:A`; `y:A`] th) THEN
    MP_TAC(SPECL [`ring_add r x y:A`; `ring_neg r y:A`] th)) THEN
  ASM_SIMP_TAC[RING_ADD; RING_NEG; RING_NEG_EQ_0; VRING_NEG] THEN
  ASM_SIMP_TAC[RING_RULE
   `ring_add (r:A ring) (ring_add r x y) (ring_neg r y) = x`] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A V-ring is an integral domain.                                           *)
(* ------------------------------------------------------------------------- *)

let VRING_INTEGRAL_DOMAIN = prove
 (`!(r:A ring) v. vring r v ==> integral_domain r`,
  REWRITE_TAC[vring; integral_domain] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Power series in finitely many variables over a V-ring, with the order     *)
(* min over nonzero coefficients of v(coefficient) + weighted degree (any    *)
(* weights wt i, 0 allowed), again form a V-ring.                            *)
(* ------------------------------------------------------------------------- *)

let vpowser = new_definition
 `vpowser (r:A ring) (v:A->num) (s:V->bool) (wt:V->num) p =
        minimal k. ?m. ~(p m = ring_0 r) /\
                       k = v(p m) + nsum s (\i. wt i * m i)`;;

let VRING_POWSER = prove
 (`!(r:A ring) v (s:V->bool) wt.
        vring r v /\ FINITE s
        ==> vring (powser_ring r s) (vpowser r v s wt)`,
  let vpowser_min = prove
   (`!(r:A ring) v (s:V->bool) wt p m.
          ~(p m = ring_0 r)
          ==> ?m0. ~(p m0 = ring_0 r) /\
                   vpowser r v s wt p = v(p m0) + nsum s (\i. wt i * m0 i) /\
                   !m. ~(p m = ring_0 r)
                       ==> vpowser r v s wt p <=
                           v(p m) + nsum s (\i. wt i * m i)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[vpowser] THEN
    MP_TAC(ISPEC
     `\k. ?m. ~((p:(V->num)->A) m = ring_0 r) /\
              k = (v:A->num)(p m) + nsum s (\i. (wt:V->num) i * m i)`
     MINIMAL) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m0:V->num` STRIP_ASSUME_TAC)
      ASSUME_TAC) THEN
    EXISTS_TAC `m0:V->num` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m':V->num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC
      `(v:A->num)((p:(V->num)->A) m') + nsum s (\i. (wt:V->num) i * m' i)`) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]) in
  let vpowser_least = prove
   (`!(r:A ring) v (s:V->bool) wt lo p m.
          woset lo /\ fld lo = (:V) /\ ring_powerseries r p /\
          ~(p m = ring_0 r)
          ==> ?m0. ~(p m0 = ring_0 r) /\
                   vpowser r v s wt p = v(p m0) + nsum s (\i. wt i * m0 i) /\
                   (!m. ~(p m = ring_0 r)
                        ==> vpowser r v s wt p <=
                            v(p m) + nsum s (\i. wt i * m i)) /\
                   (!m. ~(p m = ring_0 r) /\
                        v(p m) + nsum s (\i. wt i * m i) = vpowser r v s wt p
                        ==> monomial_le lo m0 m)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `s:V->bool`; `wt:V->num`;
                   `p:(V->num)->A`; `m:V->num`] vpowser_min) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:V->num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `lo:V->V->bool` WOSET_MONOMIAL_LE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[woset; FLD_MONOMIAL_LE] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{m:V->num | ~(p m = ring_0 r) /\
                  (v:A->num)(p m) + nsum s (\i. (wt:V->num) i * m i) =
                  vpowser r v s wt p}` o last o CONJUNCTS) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_POWERSERIES_MONOMIAL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m0:V->num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m0:V->num` THEN ASM_SMT_TAC[]) in
  let vpowser_mul = prove
   (`!(r:A ring) v (s:V->bool) wt p q.
          vring r v /\ FINITE s /\
          p IN ring_carrier(powser_ring r s) /\
          q IN ring_carrier(powser_ring r s) /\
          ~(p = poly_0 r) /\ ~(q = poly_0 r)
          ==> ~(poly_mul r p q = poly_0 r) /\
              vpowser r v s wt (poly_mul r p q) =
              vpowser r v s wt p + vpowser r v s wt q`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING; IN_ELIM_THM; POLY_0; FUN_EQ_THM;
                                NOT_FORALL_THM]) THEN
    REWRITE_TAC[POLY_0; FUN_EQ_THM; NOT_FORALL_THM] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `mq:V->num`) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `mp:V->num`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VRING_ALT) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_powerseries]) THEN
    X_CHOOSE_THEN `lo:V->V->bool` STRIP_ASSUME_TAC (ISPEC `(:V)` WO) THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `s:V->bool`; `wt:V->num`;
      `lo:V->V->bool`; `q:(V->num)->A`; `mq:V->num`] vpowser_least) THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `s:V->bool`; `wt:V->num`;
      `lo:V->V->bool`; `p:(V->num)->A`; `mp:V->num`] vpowser_least) THEN
    ASM_REWRITE_TAC[ring_powerseries] THEN
    ABBREV_TAC `a = vpowser r v s wt (p:(V->num)->A)` THEN
    ABBREV_TAC `b = vpowser r v s wt (q:(V->num)->A)` THEN
    DISCH_THEN(X_CHOOSE_THEN `m0:V->num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pa")
     (CONJUNCTS_THEN2 (LABEL_TAC "pb") (LABEL_TAC "pl"))))) THEN
    DISCH_THEN(X_CHOOSE_THEN `n0:V->num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "qa")
     (CONJUNCTS_THEN2 (LABEL_TAC "qb") (LABEL_TAC "ql"))))) THEN
    SUBGOAL_THEN
     `!m1 m2:V->num.
        nsum s (\i. wt i * monomial_mul m1 m2 i) =
        nsum s (\i. wt i * m1 i) + nsum s (\i. (wt:V->num) i * m2 i)`
    (LABEL_TAC "add") THENL
     [REWRITE_TAC[monomial_mul; LEFT_ADD_DISTRIB] THEN ASM_SIMP_TAC[NSUM_ADD];
      ALL_TAC] THEN
    SUBGOAL_THEN `monomial (:V) m0 /\ monomial (:V) n0` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_POWERSERIES_MONOMIAL; ring_powerseries]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m:V->num. poly_mul (r:A ring) p q m IN
                 vfilt r v ((a + b) - nsum s (\i. (wt:V->num) i * m i))`
    (LABEL_TAC "F2") THENL
     [X_GEN_TAC `m:V->num` THEN REWRITE_TAC[poly_mul] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_SIMP_TAC[RING_IDEAL_VFILT] THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_CASES_TAC `(p:(V->num)->A) m1 = ring_0 r` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; vfilt; IN_ELIM_THM; RING_0] THEN
      ASM_CASES_TAC `(q:(V->num)->A) m2 = ring_0 r` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_0; RING_MUL] THEN
      USE_THEN "pb" (fun th -> MP_TAC(MP (SPEC `m1:V->num` th)
        (ASSUME `~((p:(V->num)->A) m1 = ring_0 r)`))) THEN
      USE_THEN "qb" (fun th -> MP_TAC(MP (SPEC `m2:V->num` th)
        (ASSUME `~((q:(V->num)->A) m2 = ring_0 r)`))) THEN
      USE_THEN "pa" MP_TAC THEN USE_THEN "qa" MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m1 m2:V->num.
        monomial_mul m1 m2 = monomial_mul m0 n0 /\
        ~((p:(V->num)->A) m1 = ring_0 r) /\ ~((q:(V->num)->A) m2 = ring_0 r) /\
        ~(m1 = m0 /\ m2 = n0)
        ==> (v:A->num)(p m0) + v(q n0) < v(p m1) + v(q m2)`
    (LABEL_TAC "uniq") THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN
      REWRITE_TAC[TAUT
       `a /\ b /\ c /\ ~d ==> ~e <=> a /\ b /\ c /\ e ==> d`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `v((p:(V->num)->A) m1) + nsum s (\i. (wt:V->num) i * m1 i) = a /\
        v((q:(V->num)->A) m2) + nsum s (\i. wt i * m2 i) = b`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(AP_TERM `\m:V->num. nsum s (\i. (wt:V->num) i * m i)`
         (ASSUME `monomial_mul m1 m2 = monomial_mul m0 (n0:V->num)`)) THEN
        USE_THEN "add" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "pb" (fun th -> MP_TAC(MP (SPEC `m1:V->num` th)
          (ASSUME `~((p:(V->num)->A) m1 = ring_0 r)`))) THEN
        USE_THEN "qb" (fun th -> MP_TAC(MP (SPEC `m2:V->num` th)
          (ASSUME `~((q:(V->num)->A) m2 = ring_0 r)`))) THEN
        USE_THEN "pa" MP_TAC THEN USE_THEN "qa" MP_TAC THEN
        UNDISCH_TAC
         `(v:A->num)((p:(V->num)->A) m1) + v((q:(V->num)->A) m2) <=
          v(p m0) + v(q n0)`
        THEN ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "pl" (fun th -> ASSUME_TAC(MP (SPEC `m1:V->num` th)
        (CONJ (ASSUME `~((p:(V->num)->A) m1 = ring_0 r)`)
              (ASSUME `v((p:(V->num)->A) m1) +
                       nsum s (\i. (wt:V->num) i * m1 i) = a`)))) THEN
      USE_THEN "ql" (fun th -> ASSUME_TAC(MP (SPEC `m2:V->num` th)
        (CONJ (ASSUME `~((q:(V->num)->A) m2 = ring_0 r)`)
              (ASSUME `v((q:(V->num)->A) m2) +
                       nsum s (\i. (wt:V->num) i * m2 i) = b`)))) THEN
      MP_TAC(ISPECL [`r:A ring`; `p:(V->num)->A`; `m1:V->num`]
        RING_POWERSERIES_MONOMIAL) THEN
      MP_TAC(ISPECL [`r:A ring`; `q:(V->num)->A`; `m2:V->num`]
        RING_POWERSERIES_MONOMIAL) THEN
      ASM_REWRITE_TAC[ring_powerseries] THEN REPEAT DISCH_TAC THEN
      ASM_CASES_TAC `m1:V->num = m0` THENL
       [UNDISCH_TAC `monomial_mul m1 m2 = monomial_mul m0 (n0:V->num)` THEN
        ASM_REWRITE_TAC[MONOMIAL_MUL_LCANCEL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`lo:V->V->bool`; `monomial_mul m0 n0:V->num`;
                     `monomial_mul m1 n0:V->num`; `monomial_mul m1 m2:V->num`]
                    MONOMIAL_LTE_TRANS) THEN
      REWRITE_TAC[MONOMIAL_LT_RMUL; MONOMIAL_LE_LMUL] THEN
      ASM_SIMP_TAC[WOSET_IMP_POSET; MONOMIAL_LT_REFL; monomial_lt];
      ALL_TAC] THEN
    ABBREV_TAC `mm = monomial_mul (m0:V->num) n0` THEN
    SUBGOAL_THEN `FINITE {(m1,m2) | monomial_mul m1 m2 = (mm:V->num)}`
    ASSUME_TAC THENL
     [REWRITE_TAC[MONOMIAL_FINITE_DIVISORPAIRS] THEN EXPAND_TAC "mm" THEN
      ASM_MESON_TAC[MONOMIAL_MUL; monomial];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(poly_mul r p q (mm:V->num) = ring_0 r) /\
      (v:A->num)(poly_mul r p q mm) =
      v((p:(V->num)->A) m0) + v((q:(V->num)->A) n0)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[poly_mul] THEN
      SUBGOAL_THEN
       `{(m1,m2) | monomial_mul m1 m2 = mm} =
        (m0,n0) INSERT ({(m1,m2) | monomial_mul m1 m2 = mm} DELETE
                        (m0:V->num,n0:V->num))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `(x:(V->num)#(V->num)) IN t ==> t = x INSERT (t DELETE x)`) THEN
        REWRITE_TAC[IN_ELIM_PAIR_THM] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_DELETE; IN_DELETE; RING_MUL] THEN
      CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
      SUBGOAL_THEN
       `(v:A->num)((p:(V->num)->A) m0) + v((q:(V->num)->A) n0) =
        v(ring_mul r (p m0) (q n0))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC VRING_ADD_STRICT THEN ASM_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_SIMP_TAC[RING_IDEAL_VFILT] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_DELETE; IN_ELIM_PAIR_THM; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(p:(V->num)->A) m1 = ring_0 r` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; vfilt; IN_ELIM_THM; RING_0] THEN
      ASM_CASES_TAC `(q:(V->num)->A) m2 = ring_0 r` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_0; RING_MUL] THEN
      MATCH_MP_TAC(ARITH_RULE `(a:num) < b ==> a + 1 <= b`) THEN
      USE_THEN "uniq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [EXISTS_TAC `mm:V->num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `s:V->bool`; `wt:V->num`;
                   `poly_mul r p q:(V->num)->A`; `mm:V->num`] vpowser_min) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m':V->num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `mm:V->num`) THEN
    USE_THEN "F2" (MP_TAC o REWRITE_RULE[vfilt; IN_ELIM_THM] o
                   SPEC `m':V->num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    EXPAND_TAC "mm" THEN USE_THEN "add" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pa" MP_TAC THEN USE_THEN "qa" MP_TAC THEN ARITH_TAC) in
  let powser_coeff_outside = prove
   (`!(r:A ring) (s:V->bool) p m.
          p IN ring_carrier(powser_ring r s) /\ ~(monomial s m)
          ==> p m = ring_0 r`,
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; monomial;
                poly_vars; INFINITE; SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
    MESON_TAC[]) in
  let vfilt_powser = prove
   (`!(r:A ring) v (s:V->bool) wt p n.
          p IN vfilt (powser_ring r s) (vpowser r v s wt) n <=>
          p IN ring_carrier(powser_ring r s) /\
          !m. p m IN vfilt r v (n - nsum s (\i. wt i * m i))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[vfilt; IN_ELIM_THM] THEN
    ASM_CASES_TAC `p IN ring_carrier(powser_ring (r:A ring) (s:V->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ring_powerseries] o CONJUNCT1 o
      REWRITE_RULE[POWSER_RING; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES; POLY_0; FUN_EQ_THM] THEN
    ASM_CASES_TAC `!m. (p:(V->num)->A) m = ring_0 r` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `m1:V->num` o REWRITE_RULE[NOT_FORALL_THM]) THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `s:V->bool`; `wt:V->num`;
                   `p:(V->num)->A`; `m1:V->num`] vpowser_min) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m0:V->num` STRIP_ASSUME_TAC) THEN
    EQ_TAC THEN DISCH_TAC THENL
     [X_GEN_TAC `m:V->num` THEN
      ASM_CASES_TAC `(p:(V->num)->A) m = ring_0 r` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:V->num`) THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `m0:V->num`) THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VRING_ALT) THEN
  REWRITE_TAC[vring] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM TRIVIAL_RING_10; TRIVIAL_POWSER_RING] THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10];
    MAP_EVERY X_GEN_TAC [`p:(V->num)->A`; `q:(V->num)->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `s:V->bool`; `wt:V->num`;
                   `p:(V->num)->A`; `q:(V->num)->A`] vpowser_mul) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING_CLAUSES]) THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES];
    MAP_EVERY X_GEN_TAC [`p:(V->num)->A`; `q:(V->num)->A`] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; POLY_0; FUN_EQ_THM; NOT_FORALL_THM] THEN
    REWRITE_TAC[poly_add] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_TAC `mp:V->num`) (CONJUNCTS_THEN2
        (X_CHOOSE_TAC `mq:V->num`) (X_CHOOSE_TAC `ms:V->num`))))) THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `s:V->bool`; `wt:V->num`;
      `\m. ring_add r ((p:(V->num)->A) m) ((q:(V->num)->A) m)`; `ms:V->num`]
      vpowser_min) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:V->num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(p:(V->num)->A) m IN ring_carrier r /\
                  (q:(V->num)->A) m IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM; ring_powerseries]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(p:(V->num)->A) m = ring_0 r` THENL
     [SUBGOAL_THEN `~((q:(V->num)->A) m = ring_0 r)` ASSUME_TAC THENL
       [UNDISCH_TAC `~(ring_add r ((p:(V->num)->A) m) ((q:(V->num)->A) m) =
                       ring_0 r)` THEN ASM_SIMP_TAC[RING_ADD_LZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `s:V->bool`; `wt:V->num`;
                     `q:(V->num)->A`; `m:V->num`] vpowser_min) THEN
      ASM_SIMP_TAC[RING_ADD_LZERO] THEN
      DISCH_THEN(X_CHOOSE_THEN `m':V->num` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:V->num`) THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(q:(V->num)->A) m = ring_0 r` THENL
     [SUBGOAL_THEN `~((p:(V->num)->A) m = ring_0 r)` ASSUME_TAC THENL
       [UNDISCH_TAC `~(ring_add r ((p:(V->num)->A) m) ((q:(V->num)->A) m) =
                       ring_0 r)` THEN ASM_SIMP_TAC[RING_ADD_RZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `s:V->bool`; `wt:V->num`;
                     `p:(V->num)->A`; `m:V->num`] vpowser_min) THEN
      ASM_SIMP_TAC[RING_ADD_RZERO] THEN
      DISCH_THEN(X_CHOOSE_THEN `m':V->num` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:V->num`) THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `s:V->bool`; `wt:V->num`;
                   `q:(V->num)->A`; `m:V->num`] vpowser_min) THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `s:V->bool`; `wt:V->num`;
                   `p:(V->num)->A`; `m:V->num`] vpowser_min) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:V->num` (MP_TAC o SPEC `m:V->num` o
      CONJUNCT2 o CONJUNCT2)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `m2:V->num` (MP_TAC o SPEC `m:V->num` o
      CONJUNCT2 o CONJUNCT2)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`(p:(V->num)->A) m`; `(q:(V->num)->A) m`] o
     check (fun th -> can (find_term ((=) `MIN`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `u:num->(V->num)->A` THEN
  REWRITE_TAC[vfilt_powser; POWSER_RING_CLAUSES; poly_sub] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uc") (LABEL_TAC "ud")) THEN
  SUBGOAL_THEN
   `!m. ?c. c IN ring_carrier r /\
            !k. ring_sub r c ((u:num->(V->num)->A)
                  (k + nsum s (\i. (wt:V->num) i * m i)) m) IN vfilt r v k`
  MP_TAC THENL
   [X_GEN_TAC `m:V->num` THEN
    MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(REWRITE_RULE[vring]
      (ASSUME `vring (r:A ring) (v:A->num)`))))) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN
      USE_THEN "uc" (MP_TAC o SPEC `k + nsum s (\i. (wt:V->num) i * m i)`) THEN
      REWRITE_TAC[IN_ELIM_THM; ring_powerseries] THEN SIMP_TAC[];
      X_GEN_TAC `k:num` THEN
      USE_THEN "ud" (MP_TAC o SPEC `m:V->num` o CONJUNCT2 o
        SPEC `k + nsum s (\i. (wt:V->num) i * m i)`) THEN
      REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `((k:num) + w) - w = k`]];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(V->num)->A` (LABEL_TAC "c"))] THEN
  EXISTS_TAC
   `\m:V->num. if monomial s m then (c:(V->num)->A) m else ring_0 r` THEN
  SUBGOAL_THEN
   `(\m:V->num. if monomial s m then (c:(V->num)->A) m else ring_0 r) IN
    {p | ring_powerseries r p /\ poly_vars r p SUBSET s}`
  (LABEL_TAC "a") THENL
   [REWRITE_TAC[IN_ELIM_THM; ring_powerseries; poly_vars; SUBSET;
                IN_UNIONS; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      GEN_TAC THEN REWRITE_TAC[monomial; INFINITE] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:V` THEN
      REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`t:V->bool`; `m:V->num`] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC[monomial; SUBSET] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
      `\m:V->num. if monomial s m then (c:(V->num)->A) m else ring_0 r`;
      `(u:num->(V->num)->A) n`] RING_SUB) THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; poly_sub] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:V->num` THEN COND_CASES_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `(u:num->(V->num)->A) n m = ring_0 r` SUBST1_TAC THENL
     [MATCH_MP_TAC powser_coeff_outside THEN
      EXISTS_TAC `s:V->bool` THEN ASM_REWRITE_TAC[POWSER_RING_CLAUSES];
      ASM_SIMP_TAC[RING_SUB_REFL; RING_0; vfilt; IN_ELIM_THM]]] THEN
  ASM_CASES_TAC `(n:num) <= nsum s (\i. (wt:V->num) i * m i)` THENL
   [ASM_SIMP_TAC[ARITH_RULE `(n:num) <= w ==> n - w = 0`] THEN
    REWRITE_TAC[vfilt; IN_ELIM_THM; LE_0] THEN MATCH_MP_TAC RING_SUB THEN
    USE_THEN "c" (MP_TAC o SPEC `m:V->num`) THEN
    USE_THEN "uc" (MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[IN_ELIM_THM; ring_powerseries] THEN SIMP_TAC[];
    USE_THEN "c" (MP_TAC o SPEC `n - nsum s (\i. (wt:V->num) i * m i)` o
      CONJUNCT2 o SPEC `m:V->num`) THEN
    SUBGOAL_THEN `(n - nsum s (\i. (wt:V->num) i * m i)) +
                  nsum s (\i. wt i * m i) = n`
     (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `~(n <= nsum s (\i. (wt:V->num) i * m i))` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Sums of null families in a V-ring: vnull r v f says that f has values in  *)
(* the carrier and only finitely many terms outside each vfilt r v N;        *)
(* vrsum r v f is the limit of the finite partial sums over these sets.      *)
(* ------------------------------------------------------------------------- *)

let vnull = new_definition
 `vnull (r:A ring) (v:A->num) (f:K->A) <=>
        (!i. f i IN ring_carrier r) /\
        !N. FINITE {i | ~(f i IN vfilt r v N)}`;;

let vrsum = new_definition
 `vrsum (r:A ring) (v:A->num) (f:K->A) =
        @a. a IN ring_carrier r /\
            !N. ring_sub r a (ring_sum r {i | ~(f i IN vfilt r v N)} f) IN
                vfilt r v N`;;

let VRSUM_WORKS = prove
 (`!(r:A ring) v (f:K->A).
        vring r v /\ vnull r v f
        ==> vrsum r v f IN ring_carrier r /\
            !N. ring_sub r (vrsum r v f)
                  (ring_sum r {i | ~(f i IN vfilt r v N)} f) IN vfilt r v N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vnull] THEN STRIP_TAC THEN
  REWRITE_TAC[vrsum] THEN CONV_TAC SELECT_CONV THEN
  MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(REWRITE_RULE[vring]
    (ASSUME `vring (r:A ring) (v:A->num)`))))) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [SIMP_TAC[RING_SUM];
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `{i | ~((f:K->A) i IN vfilt r v n)} SUBSET
                  {i | ~(f i IN vfilt r (v:A->num) (SUC n))}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `n:num`; `SUC n`] VFILT_MONO) THEN
      REWRITE_TAC[ARITH_RULE `(n:num) <= SUC n`; SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_DIFF] THEN MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
    ASM_SIMP_TAC[RING_IDEAL_VFILT; IN_DIFF; IN_ELIM_THM]]);;

let VRSUM_UNIQUE = prove
 (`!(r:A ring) v (f:K->A) a.
        vring r v /\ vnull r v f /\ a IN ring_carrier r /\
        (!N. ring_sub r a (ring_sum r {i | ~(f i IN vfilt r v N)} f) IN
             vfilt r v N)
        ==> vrsum r v f = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `f:K->A`] VRSUM_WORKS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!N. ring_sub r (vrsum r v (f:K->A)) a IN vfilt r v N`
  MP_TAC THENL
   [X_GEN_TAC `N:num` THEN
    SUBGOAL_THEN
     `ring_sub r (vrsum r v (f:K->A)) a =
      ring_sub r
       (ring_sub r (vrsum r v f) (ring_sum r {i | ~(f i IN vfilt r v N)} f))
       (ring_sub r a (ring_sum r {i | ~(f i IN vfilt r v N)} f))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUM; RING_RULE
       `ring_sub r (ring_sub r x z) (ring_sub r y z) = ring_sub r x y:A`];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[RING_IDEAL_VFILT]];
    DISCH_THEN(MP_TAC o
      SPEC `(v:A->num)(ring_sub r (vrsum r v (f:K->A)) a) + 1`) THEN
    REWRITE_TAC[vfilt; IN_ELIM_THM; ARITH_RULE `~((n:num) + 1 <= n)`] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0]]);;

let VRSUM_FINITE_SUPPORT = prove
 (`!(r:A ring) (v:A->num) (f:K->A) s.
        vring r v /\ (!i. f i IN ring_carrier r) /\ FINITE s /\
        (!i. ~(i IN s) ==> f i = ring_0 r)
        ==> vnull r v f /\ vrsum r v f = ring_sum r s f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!N. {i | ~((f:K->A) i IN vfilt r (v:A->num) N)} SUBSET s`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `i:K` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[vfilt; IN_ELIM_THM; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `vnull r (v:A->num) (f:K->A)` ASSUME_TAC THENL
   [REWRITE_TAC[vnull] THEN ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VRSUM_UNIQUE THEN
  ASM_SIMP_TAC[RING_SUM; GSYM RING_SUM_DIFF] THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
  ASM_SIMP_TAC[RING_IDEAL_VFILT; IN_DIFF; IN_ELIM_THM]);;

let VRSUM_IN_VFILT = prove
 (`!(r:A ring) (v:A->num) (f:K->A) (N:num).
        vring r v /\ vnull r v f /\ (!i. f i IN vfilt r v N)
        ==> vrsum r v f IN vfilt r v N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `f:K->A`] VRSUM_WORKS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `N:num`)) THEN
  ASM_REWRITE_TAC[EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO]);;

let VRSUM_APPROX = prove
 (`!(r:A ring) (v:A->num) (f:K->A) s (N:num).
        vring r v /\ vnull r v f /\ FINITE s /\
        {i | ~(f i IN vfilt r v N)} SUBSET s
        ==> ring_sub r (vrsum r v f) (ring_sum r s f) IN vfilt r v N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `f:K->A`] VRSUM_WORKS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `N:num`)) THEN
  ABBREV_TAC `t = {i | ~((f:K->A) i IN vfilt r (v:A->num) N)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub r (vrsum r v (f:K->A)) (ring_sum r s f) =
    ring_sub r (ring_sub r (vrsum r v f) (ring_sum r t f))
               (ring_sum r (s DIFF t) f)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DIFF; RING_SUM; RING_RULE
     `ring_sub r (ring_sub r a c) (ring_sub r b c) = ring_sub r a b:A`];
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[RING_IDEAL_VFILT] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[RING_IDEAL_VFILT; IN_DIFF; IN_ELIM_THM]]);;

let VRSUM_UNIQUE_APPROX = prove
 (`!(r:A ring) (v:A->num) (f:K->A) a.
        vring r v /\ vnull r v f /\ a IN ring_carrier r /\
        (!N. ?s. FINITE s /\ {i | ~(f i IN vfilt r v N)} SUBSET s /\
                 ring_sub r a (ring_sum r s f) IN vfilt r v N)
        ==> vrsum r v f = a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VRSUM_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:K->bool` STRIP_ASSUME_TAC o SPEC `N:num`) THEN
  ABBREV_TAC `t = {i | ~((f:K->A) i IN vfilt r (v:A->num) N)}` THEN
  SUBGOAL_THEN
   `ring_sub r a (ring_sum r t (f:K->A)) =
    ring_add r (ring_sub r a (ring_sum r s f)) (ring_sum r (s DIFF t) f)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DIFF; RING_SUM; RING_RULE
     `ring_add r (ring_sub r a b) (ring_sub r b c) = ring_sub r a c:A`];
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[RING_IDEAL_VFILT] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[RING_IDEAL_VFILT; IN_DIFF; IN_ELIM_THM]]);;

let VRSUM_ADD = prove
 (`!(r:A ring) (v:A->num) (f:K->A) g.
        vring r v /\ vnull r v f /\ vnull r v g
        ==> vnull r v (\i. ring_add r (f i) (g i)) /\
            vrsum r v (\i. ring_add r (f i) (g i)) =
            ring_add r (vrsum r v f) (vrsum r v g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[vnull] (ASSUME `vnull r (v:A->num) (f:K->A)`)) THEN
  MP_TAC(REWRITE_RULE[vnull] (ASSUME `vnull r (v:A->num) (g:K->A)`)) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!N. {i | ~(ring_add r ((f:K->A) i) (g i) IN vfilt r (v:A->num) N)} SUBSET
        {i | ~(f i IN vfilt r v N)} UNION {i | ~(g i IN vfilt r v N)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[IN_RING_IDEAL_ADD; RING_IDEAL_VFILT];
    ALL_TAC] THEN
  SUBGOAL_THEN `vnull r (v:A->num) (\i. ring_add r ((f:K->A) i) (g i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[vnull] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    X_GEN_TAC `N:num` THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i | ~((f:K->A) i IN vfilt r (v:A->num) N)} UNION
                {i | ~(g i IN vfilt r v N)}` THEN
    ASM_SIMP_TAC[FINITE_UNION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VRSUM_UNIQUE_APPROX THEN
  ASM_SIMP_TAC[RING_ADD; VRSUM_WORKS] THEN X_GEN_TAC `N:num` THEN
  EXISTS_TAC `{i | ~((f:K->A) i IN vfilt r (v:A->num) N)} UNION
              {i | ~(g i IN vfilt r v N)}` THEN
  ASM_SIMP_TAC[FINITE_UNION; RING_SUM_ADD] THEN
  ASM_SIMP_TAC[VRSUM_WORKS; RING_SUM; RING_RULE
   `ring_sub r (ring_add r a b) (ring_add r c d) =
    ring_add r (ring_sub r a c) (ring_sub r b d):A`] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[RING_IDEAL_VFILT] THEN
  CONJ_TAC THEN MATCH_MP_TAC VRSUM_APPROX THEN
  ASM_SIMP_TAC[FINITE_UNION; SUBSET_UNION]);;

let VRSUM_LMUL = prove
 (`!(r:A ring) (v:A->num) (f:K->A) c.
        vring r v /\ c IN ring_carrier r /\ vnull r v f
        ==> vnull r v (\i. ring_mul r c (f i)) /\
            vrsum r v (\i. ring_mul r c (f i)) = ring_mul r c (vrsum r v f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[vnull] (ASSUME `vnull r (v:A->num) (f:K->A)`)) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!N. {i | ~(ring_mul r c ((f:K->A) i) IN vfilt r (v:A->num) N)} SUBSET
        {i | ~(f i IN vfilt r v N)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[IN_RING_IDEAL_LMUL; RING_IDEAL_VFILT];
    ALL_TAC] THEN
  SUBGOAL_THEN `vnull r (v:A->num) (\i. ring_mul r c ((f:K->A) i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[vnull] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ASM_MESON_TAC[FINITE_SUBSET]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VRSUM_UNIQUE_APPROX THEN
  ASM_SIMP_TAC[RING_MUL; VRSUM_WORKS] THEN X_GEN_TAC `N:num` THEN
  EXISTS_TAC `{i | ~((f:K->A) i IN vfilt r (v:A->num) N)}` THEN
  ASM_SIMP_TAC[RING_SUM_LMUL] THEN
  ASM_SIMP_TAC[VRSUM_WORKS; RING_SUM; RING_RULE
   `ring_sub r (ring_mul r c a) (ring_mul r c b) =
    ring_mul r c (ring_sub r a b):A`] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_SIMP_TAC[RING_IDEAL_VFILT; VRSUM_WORKS]);;

let VRSUM_REINDEX = prove
 (`!(r:A ring) (v:A->num) (f:L->A) (g:K->L) (h:L->K).
        vring r v /\ vnull r v f /\
        (!x. h (g x) = x) /\ (!y. g (h y) = y)
        ==> vnull r v (\x. f (g x)) /\ vrsum r v (\x. f (g x)) = vrsum r v f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[vnull] (ASSUME `vnull r (v:A->num) (f:L->A)`)) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!N. {x | ~((f:L->A) ((g:K->L) x) IN vfilt r (v:A->num) N)} =
        IMAGE (h:L->K) {y | ~(f y IN vfilt r v N)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `vnull r (v:A->num) (\x. (f:L->A) ((g:K->L) x))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[vnull; FINITE_IMAGE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VRSUM_UNIQUE THEN
  ASM_SIMP_TAC[VRSUM_WORKS] THEN X_GEN_TAC `N:num` THEN
  SUBGOAL_THEN
   `!s. ring_sum r (IMAGE (h:L->K) s) (\x. (f:L->A) ((g:K->L) x)) =
        ring_sum r s f`
   (fun th -> ASM_SIMP_TAC[th; VRSUM_WORKS]) THEN
  GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[o_DEF; ETA_AX]);;

let VRSUM_FUBINI = prove
 (`!(r:A ring) (v:A->num) (f:K#L->A).
        vring r v /\ vnull r v f
        ==> (!i. vnull r v (\j. f(i,j))) /\
            vnull r v (\i. vrsum r v (\j. f(i,j))) /\
            vrsum r v (\i. vrsum r v (\j. f(i,j))) = vrsum r v f`,
  let vrsum_fubini_approx = prove
   (`!(r:A ring) (v:A->num) (f:K#L->A) s1 s2 (N:num).
          vring r v /\ vnull r v f /\ (!i. vnull r v (\j. f(i,j))) /\
          FINITE s1 /\ FINITE s2 /\
          {p | ~(f p IN vfilt r v N)} SUBSET s1 CROSS s2
          ==> ring_sub r (vrsum r v f)
                (ring_sum r s1 (\i. vrsum r v (\j. f(i,j)))) IN vfilt r v N`,
    REPEAT STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[vnull] (ASSUME `vnull r (v:A->num) (f:K#L->A)`)) THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!i. {j | ~((f:K#L->A)(i,j) IN vfilt r (v:A->num) N)} SUBSET s2`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `{p | ~((f:K#L->A) p IN vfilt r (v:A->num) N)} SUBSET s1 CROSS s2` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum r (s1 CROSS s2) (f:K#L->A) =
      ring_sum r s1 (\i. ring_sum r s2 (\j. f(i,j)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s1:K->bool`; `\i:K. (s2:L->bool)`;
                     `\(i:K) (j:L). (f:K#L->A)(i,j)`] RING_SUM_SUM_PRODUCT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o BETA_RULE)] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CROSS; GSYM LAMBDA_PAIR_THM; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (vrsum r v (f:K#L->A))
        (ring_sum r s1 (\i. vrsum r v (\j. f(i,j)))) =
      ring_sub r (ring_sub r (vrsum r v f) (ring_sum r (s1 CROSS s2) f))
       (ring_sum r s1 (\i. ring_sub r (vrsum r v (\j. f(i,j)))
                                      (ring_sum r s2 (\j. f(i,j)))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_SUB; VRSUM_WORKS; RING_SUM] THEN
      ASM_SIMP_TAC[VRSUM_WORKS; RING_SUM; RING_RULE
       `ring_sub r (ring_sub r a q) (ring_sub r g q) = ring_sub r a g:A`];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_sum r (s1 CROSS s2) (f:K#L->A) =
      ring_sum r s1 (\i. ring_sum r s2 (\j. f(i,j)))` THEN
    DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[RING_IDEAL_VFILT] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VRSUM_APPROX THEN ASM_SIMP_TAC[FINITE_CROSS];
      MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_SIMP_TAC[RING_IDEAL_VFILT] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC VRSUM_APPROX THEN ASM_SIMP_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[vnull] (ASSUME `vnull r (v:A->num) (f:K#L->A)`)) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!N. {p | ~((f:K#L->A) p IN vfilt r (v:A->num) N)} SUBSET
        IMAGE FST {p | ~(f p IN vfilt r v N)} CROSS
        IMAGE SND {p | ~(f p IN vfilt r v N)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_IMAGE] THEN
    SMT_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. vnull r (v:A->num) (\j. (f:K#L->A)(i,j))` ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN REWRITE_TAC[vnull] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `N:num` THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE SND {p | ~((f:K#L->A) p IN vfilt r (v:A->num) N)}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM] THEN
    MESON_TAC[SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. {i | ~(vrsum r v (\j. (f:K#L->A)(i,j)) IN vfilt r (v:A->num) N)}
        SUBSET IMAGE FST {p | ~(f p IN vfilt r v N)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `i:K` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM; FST] THEN
    DISCH_TAC THEN MATCH_MP_TAC VRSUM_IN_VFILT THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `vnull r (v:A->num) (\i. vrsum r v (\j. (f:K#L->A)(i,j)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[vnull] THEN ASM_SIMP_TAC[VRSUM_WORKS] THEN
    ASM_SMT_TAC[FINITE_SUBSET; FINITE_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VRSUM_UNIQUE_APPROX THEN
  ASM_SIMP_TAC[VRSUM_WORKS] THEN X_GEN_TAC `N:num` THEN
  EXISTS_TAC `IMAGE FST {p | ~((f:K#L->A) p IN vfilt r (v:A->num) N)}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC vrsum_fubini_approx THEN
  EXISTS_TAC `IMAGE SND {p | ~((f:K#L->A) p IN vfilt r (v:A->num) N)}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE]);;

let VRSUM_DOMINANT = prove
 (`!(r:A ring) (v:A->num) (f:K->A) i0.
        vring r v /\ vnull r v f /\ ~(f i0 = ring_0 r) /\
        (!i. ~(i = i0) ==> f i IN vfilt r v (v (f i0) + 1))
        ==> ~(vrsum r v f = ring_0 r) /\ v (vrsum r v f) = v (f i0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[vnull] (ASSUME `vnull r (v:A->num) (f:K->A)`)) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `s = {i | ~((f:K->A) i IN vfilt r (v:A->num) (v (f i0) + 1))}` THEN
  SUBGOAL_THEN `FINITE (s:K->bool) /\ (i0:K) IN s` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_REWRITE_TAC[IN_ELIM_THM; vfilt] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `f:K->A`] VRSUM_WORKS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `(v:A->num) ((f:K->A) i0) + 1`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `vrsum r v (f:K->A) =
    ring_add r (f i0)
     (ring_add r (ring_sub r (vrsum r v f) (ring_sum r s f))
                 (ring_sum r (s DIFF {i0}) f))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DIFF; SING_SUBSET; RING_SUM_SING; RING_SUM] THEN
    ASM_SIMP_TAC[RING_SUM; RING_RULE
     `ring_add r a (ring_add r (ring_sub r x t) (ring_sub r t a)) = x:A`];
    ALL_TAC] THEN
  MATCH_MP_TAC VRING_ADD_STRICT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[RING_IDEAL_VFILT] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
  ASM_SIMP_TAC[RING_IDEAL_VFILT; IN_DIFF; IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* Two-sided Laurent tails over a V-ring: families a:int->A whose terms      *)
(* tend to 0 as the index tends to -infinity, with the convolution product   *)
(* (a sum of a null family); with the order vlaurent (least order of a       *)
(* coefficient) they form a V-ring.                                          *)
(* ------------------------------------------------------------------------- *)

let LTAIL_MUL_NULL = prove
 (`!(r:A ring) (v:A->num) (a:int->A) (b:int->A) (k:int).
        vring r v /\
        (!n. a n IN ring_carrier r) /\
        (!N. ?n0. !n. n < n0 ==> a n IN vfilt r v N) /\
        (!n. b n IN ring_carrier r) /\
        (!N. ?n0. !n. n < n0 ==> b n IN vfilt r v N)
        ==> vnull r v (\i. ring_mul r (a i) (b (k - i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[vnull] THEN ASM_SIMP_TAC[RING_MUL] THEN
  X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `nb:int` o SPEC `N:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `na:int` o SPEC `N:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{i:int | na <= i /\ i <= k - nb}` THEN
  REWRITE_TAC[FINITE_INT_SEG; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `i:int` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[INT_ARITH
   `~((na:int) <= i /\ i <= k - nb) <=> i < na \/ k - i < nb`] THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[IN_RING_IDEAL_LMUL; IN_RING_IDEAL_RMUL; RING_IDEAL_VFILT]);;

let laurent_tail_ring = new_definition
 `laurent_tail_ring (r:A ring) (v:A->num) =
        ring({a:int->A | (!n. a n IN ring_carrier r) /\
                         !N. ?n0. !n. n < n0 ==> a n IN vfilt r v N},
             (\n:int. ring_0 r),
             (\n:int. if n = &0 then ring_1 r else ring_0 r),
             (\(a:int->A) n. ring_neg r (a n)),
             (\(a:int->A) b n. ring_add r (a n) (b n)),
             (\(a:int->A) b k. vrsum r v (\i. ring_mul r (a i) (b (k - i)))))`;;

let LAURENT_TAIL_RING = prove
 (`!(r:A ring) (v:A->num).
        vring r v
        ==> ring_carrier(laurent_tail_ring r v) =
            {a:int->A | (!n. a n IN ring_carrier r) /\
                        !N. ?n0. !n. n < n0 ==> a n IN vfilt r v N} /\
            ring_0(laurent_tail_ring r v) = (\n:int. ring_0 r) /\
            ring_1(laurent_tail_ring r v) =
            (\n:int. if n = &0 then ring_1 r else ring_0 r) /\
            ring_neg(laurent_tail_ring r v) =
            (\(a:int->A) n. ring_neg r (a n)) /\
            ring_add(laurent_tail_ring r v) =
            (\(a:int->A) b n. ring_add r (a n) (b n)) /\
            ring_mul(laurent_tail_ring r v) =
            (\(a:int->A) b k. vrsum r v (\i. ring_mul r (a i) (b (k - i))))`,
  let ltail_mul_closed = prove
   (`!(r:A ring) (v:A->num) (a:int->A) (b:int->A).
          vring r v /\
          (!n. a n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> a n IN vfilt r v N) /\
          (!n. b n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> b n IN vfilt r v N)
          ==> (!k. vrsum r v (\i. ring_mul r (a i) (b (k - i))) IN
                   ring_carrier r) /\
              (!N. ?n0. !k. k < n0
                            ==> vrsum r v (\i. ring_mul r (a i) (b (k - i))) IN
                                vfilt r v N)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `a:int->A`; `b:int->A`]
      LTAIL_MUL_NULL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[VRSUM_WORKS] THEN
    X_GEN_TAC `N:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `nb:int` o SPEC `N:num`) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `na:int` o SPEC `N:num`) THEN
    EXISTS_TAC `na + nb:int` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VRSUM_IN_VFILT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:int` THEN
    SUBGOAL_THEN `i < na \/ k - i < (nb:int)` ASSUME_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[IN_RING_IDEAL_LMUL; IN_RING_IDEAL_RMUL; RING_IDEAL_VFILT]) in
  let ltail_mul_sym = prove
   (`!(r:A ring) (v:A->num) (a:int->A) (b:int->A) (k:int).
          vring r v /\
          (!n. a n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> a n IN vfilt r v N) /\
          (!n. b n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> b n IN vfilt r v N)
          ==> vrsum r v (\i. ring_mul r (a i) (b (k - i))) =
              vrsum r v (\i. ring_mul r (b i) (a (k - i)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
                   `\i:int. ring_mul r ((a:int->A) i) (b (k - i))`;
                   `\i:int. k - i`; `\i:int. k - i`] VRSUM_REINDEX) THEN
    ASM_SIMP_TAC[LTAIL_MUL_NULL; INT_ARITH `(k:int) - (k - i) = i`] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    ASM_MESON_TAC[RING_MUL_SYM]) in
  let ltail_mul_lid = prove
   (`!(r:A ring) (v:A->num) (a:int->A) (k:int).
          vring r v /\ (!n. a n IN ring_carrier r)
          ==> vrsum r v (\i. ring_mul r (if i = &0 then ring_1 r else ring_0 r)
                                       (a (k - i))) = a k`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
       `\i:int. ring_mul r (if i = &0 then ring_1 r else ring_0 r)
                           ((a:int->A) (k - i))`;
       `{&0:int}`] VRSUM_FINITE_SUPPORT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN CONJ_TAC THEN GEN_TAC THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_1; RING_0; RING_MUL_LZERO];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_SUM_SING; RING_MUL; RING_1; RING_MUL_LID;
                   INT_SUB_RZERO]]) in
  let ltail_mul_ldistrib = prove
   (`!(r:A ring) (v:A->num) (a:int->A) (b:int->A) (c:int->A) (k:int).
          vring r v /\
          (!n. a n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> a n IN vfilt r v N) /\
          (!n. b n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> b n IN vfilt r v N) /\
          (!n. c n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> c n IN vfilt r v N)
          ==> vrsum r v (\i. ring_mul r (a i)
                                       (ring_add r (b (k - i)) (c (k - i)))) =
              ring_add r (vrsum r v (\i. ring_mul r (a i) (b (k - i))))
                         (vrsum r v (\i. ring_mul r (a i) (c (k - i))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
                   `\i:int. ring_mul r ((a:int->A) i) (b (k - i))`;
                   `\i:int. ring_mul r ((a:int->A) i) (c (k - i))`]
       VRSUM_ADD) THEN
    ASM_SIMP_TAC[LTAIL_MUL_NULL] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    ASM_SIMP_TAC[RING_ADD_LDISTRIB]) in
  let ltail_triple_null = prove
   (`!(r:A ring) (v:A->num) (a:int->A) (b:int->A) (c:int->A) (k:int).
          vring r v /\
          (!n. a n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> a n IN vfilt r v N) /\
          (!n. b n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> b n IN vfilt r v N) /\
          (!n. c n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> c n IN vfilt r v N)
          ==> vnull r v (\p. ring_mul r (a (FST p))
                           (ring_mul r (b (SND p)) (c (k - FST p - SND p))))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[vnull] THEN ASM_SIMP_TAC[RING_MUL] THEN
    X_GEN_TAC `N:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `nc:int` o SPEC `N:num`) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `nb:int` o SPEC `N:num`) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `na:int` o SPEC `N:num`) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i:int | na <= i /\ i <= k - nb - nc} CROSS
                {j:int | nb <= j /\ j <= k - na - nc}` THEN
    SIMP_TAC[FINITE_CROSS; FINITE_INT_SEG] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `i < na \/ j < nb \/ k - i - j < (nc:int)` MP_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SMT_TAC[IN_RING_IDEAL_LMUL; IN_RING_IDEAL_RMUL; RING_IDEAL_VFILT;
                  RING_MUL]) in
  let ltail_mul_triple = prove
   (`!(r:A ring) (v:A->num) (a:int->A) (b:int->A) (c:int->A) (k:int).
          vring r v /\
          (!n. a n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> a n IN vfilt r v N) /\
          (!n. b n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> b n IN vfilt r v N) /\
          (!n. c n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> c n IN vfilt r v N)
          ==> vrsum r v (\i. ring_mul r (a i)
                       (vrsum r v (\j. ring_mul r (b j) (c (k - i - j))))) =
              vrsum r v (\p. ring_mul r (a (FST p))
                           (ring_mul r (b (SND p)) (c (k - FST p - SND p))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
       `\p:int#int. ring_mul r ((a:int->A) (FST p))
          (ring_mul r ((b:int->A) (SND p)) ((c:int->A) (k - FST p - SND p)))`]
       VRSUM_FUBINI) THEN
    ASM_SIMP_TAC[ltail_triple_null; FST; SND] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:int` THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
       `\j:int. ring_mul r ((b:int->A) j) ((c:int->A) (k - i - j))`;
       `(a:int->A) i`] VRSUM_LMUL) THEN
    ASM_SIMP_TAC[LTAIL_MUL_NULL]) in
  let ltail_mul_assoc = prove
   (`!(r:A ring) (v:A->num) (a:int->A) (b:int->A) (c:int->A) (k:int).
          vring r v /\
          (!n. a n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> a n IN vfilt r v N) /\
          (!n. b n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> b n IN vfilt r v N) /\
          (!n. c n IN ring_carrier r) /\
          (!N. ?n0. !n. n < n0 ==> c n IN vfilt r v N)
          ==> vrsum r v (\i. ring_mul r (a i)
                       (vrsum r v (\j. ring_mul r (b j) (c (k - i - j))))) =
              vrsum r v (\i. ring_mul r
                       (vrsum r v (\j. ring_mul r (a j) (b (i - j))))
                       (c (k - i)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `a:int->A`; `b:int->A`]
      ltail_mul_closed) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
      `\n:int. vrsum r v (\j. ring_mul r ((a:int->A) j) ((b:int->A) (n - j)))`;
      `c:int->A`; `k:int`] ltail_mul_sym) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[ltail_mul_triple] THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
       `\p:int#int. ring_mul r ((a:int->A) (FST p))
          (ring_mul r ((b:int->A) (SND p)) ((c:int->A) (k - FST p - SND p)))`;
       `\p:int#int. (SND p,k - FST p - SND p)`;
       `\p:int#int. (k - FST p - SND p,FST p)`] VRSUM_REINDEX) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ltail_triple_null; FORALL_PAIR_THM; PAIR_EQ] THEN
      INT_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`i:int`; `j:int`] THEN
    REWRITE_TAC[INT_ARITH `(k:int) - j - (k - i - j) = i`] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r x (ring_mul r y z) = ring_mul r z (ring_mul r x y):A`) THEN
    ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  PURE_REWRITE_TAC[laurent_tail_ring] THEN
  PURE_REWRITE_TAC
   [GSYM PAIR_EQ; ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul;
    BETA_THM; PAIR] THEN
  PURE_REWRITE_TAC[GSYM(CONJUNCT2 ring_tybij)] THEN
  REWRITE_TAC(map (fun th -> GSYM(BETA_RULE(AP_THM th `r:A ring`)))
     [ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_0; vfilt; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      GEN_TAC THEN EXISTS_TAC `&0:int` THEN
      SIMP_TAC[INT_LT_IMP_NE; vfilt; IN_ELIM_THM; RING_0]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
    X_GEN_TAC `N:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `n1:int` o SPEC `N:num`) THEN
    EXISTS_TAC `n1:int` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_SIMP_TAC[RING_IDEAL_VFILT];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
    X_GEN_TAC `N:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `n2:int` o SPEC `N:num`) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `n1:int` o SPEC `N:num`) THEN
    EXISTS_TAC `min n1 n2:int` THEN REWRITE_TAC[INT_LT_MIN] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_SIMP_TAC[RING_IDEAL_VFILT];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ltail_mul_closed THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN MATCH_MP_TAC RING_ADD_ASSOC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN MATCH_MP_TAC RING_ADD_LZERO THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN MATCH_MP_TAC RING_ADD_LNEG THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `k:int` THEN MATCH_MP_TAC ltail_mul_sym THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `k:int` THEN MATCH_MP_TAC ltail_mul_assoc THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `k:int` THEN MATCH_MP_TAC ltail_mul_lid THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `k:int` THEN MATCH_MP_TAC ltail_mul_ldistrib THEN
    ASM_REWRITE_TAC[]]);;

let vlaurent = new_definition
 `vlaurent (r:A ring) (v:A->num) (a:int->A) =
        minimal m. ?n. ~(a n = ring_0 r) /\ v (a n) = m`;;

let VLAURENT_WORKS = prove
 (`!(r:A ring) (v:A->num) (a:int->A).
        (?n. ~(a n = ring_0 r))
        ==> (?n. ~(a n = ring_0 r) /\ v (a n) = vlaurent r v a) /\
            (!n. ~(a n = ring_0 r) ==> vlaurent r v a <= v (a n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[vlaurent] THEN
  MP_TAC(fst(EQ_IMP_RULE(ISPEC
   `\m:num. ?n:int. ~((a:int->A) n = ring_0 r) /\ (v:A->num) (a n) = m`
   MINIMAL))) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `k:int` THEN DISCH_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(v:A->num) ((a:int->A) k)`) THEN
  ASM_MESON_TAC[]);;

let VFILT_LAURENT = prove
 (`!(r:A ring) (v:A->num) (a:int->A) (N:num).
        vring r v /\ a IN ring_carrier(laurent_tail_ring r v)
        ==> (a IN vfilt (laurent_tail_ring r v) (vlaurent r v) N <=>
             !n. a n IN vfilt r v N)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[LAURENT_TAIL_RING; IN_ELIM_THM; vfilt] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `?n:int. ~((a:int->A) n = ring_0 r)` THENL
   [MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `a:int->A`] VLAURENT_WORKS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((a:int->A) = (\n. ring_0 r))` (fun th -> REWRITE_TAC[th])
    THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[LE_TRANS];
    SUBGOAL_THEN `(a:int->A) = (\n. ring_0 r)` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]]);;

let VRING_LAURENT_TAIL = prove
 (`!(r:A ring) (v:A->num).
        vring r v ==> vring (laurent_tail_ring r v) (vlaurent r v)`,
  let ltail_least_index = prove
   (`!(r:A ring) (v:A->num) (a:int->A) (M:num).
          vring r v /\ a IN ring_carrier(laurent_tail_ring r v) /\
          (?n. ~(a n IN vfilt r v M))
          ==> ?i0. ~(a i0 IN vfilt r v M) /\
                   !i. i < i0 ==> a i IN vfilt r v M`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_TAC `n:int`))) THEN
    ASM_SIMP_TAC[LAURENT_TAIL_RING; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `M:num`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `n0:int`) THEN
    MP_TAC(fst(EQ_IMP_RULE(ISPEC
     `\m:num. ~((a:int->A) (n0 + &m) IN vfilt r (v:A->num) M)` num_WOP))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [EXISTS_TAC `num_of_int(n - n0)` THEN
      SUBGOAL_THEN `n0 + &(num_of_int(n - n0)) = n:int`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `&0 <= n - n0:int` MP_TAC THENL
       [REWRITE_TAC[INT_SUB_LE] THEN ASM_MESON_TAC[INT_NOT_LT];
        SIMP_TAC[INT_OF_NUM_OF_INT] THEN INT_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `m0:num` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `n0 + &m0:int` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i < n0:int` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(i - n0)`) THEN
    SUBGOAL_THEN `&(num_of_int(i - n0)) = i - n0:int` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT; INT_ARITH `n0 + (i - n0):int = i`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_INT_ARITH_TAC) in
  let ltail_vlaurent = prove
   (`!(r:A ring) (v:A->num) (a:int->A).
          vring r v /\ a IN ring_carrier(laurent_tail_ring r v) /\
          ~(a = ring_0(laurent_tail_ring r v))
          ==> (?n. ~(a n = ring_0 r)) /\
              (!n. a n IN vfilt r v (vlaurent r v a)) /\
              (?n. ~(a n IN vfilt r v (vlaurent r v a + 1)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `?n:int. ~((a:int->A) n = ring_0 r)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(a = ring_0(laurent_tail_ring r (v:A->num)))` THEN
      ASM_SIMP_TAC[LAURENT_TAIL_RING; FUN_EQ_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `a:int->A`] VLAURENT_WORKS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `a IN ring_carrier(laurent_tail_ring r (v:A->num))` THEN
    ASM_SIMP_TAC[LAURENT_TAIL_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[vfilt; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[];
      EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]) in
  let ltail_mul_coeff = prove
   (`!(r:A ring) (v:A->num) (a:int->A) (b:int->A).
          vring r v /\
          a IN ring_carrier(laurent_tail_ring r v) /\
          b IN ring_carrier(laurent_tail_ring r v) /\
          ~(a = ring_0(laurent_tail_ring r v)) /\
          ~(b = ring_0(laurent_tail_ring r v))
          ==> ?k. ~(vrsum r v (\i. ring_mul r (a i) (b (k - i))) = ring_0 r) /\
                  v (vrsum r v (\i. ring_mul r (a i) (b (k - i)))) =
                  vlaurent r v a + vlaurent r v b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `a:int->A`] ltail_vlaurent) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `b:int->A`] ltail_vlaurent) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `a:int->A`;
                   `vlaurent r (v:A->num) (a:int->A) + 1`]
                   ltail_least_index) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_THEN `i0:int` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `b:int->A`;
                   `vlaurent r (v:A->num) (b:int->A) + 1`]
                   ltail_least_index) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_THEN `j0:int` STRIP_ASSUME_TAC)] THEN
    UNDISCH_TAC `a IN ring_carrier(laurent_tail_ring r (v:A->num))` THEN
    UNDISCH_TAC `b IN ring_carrier(laurent_tail_ring r (v:A->num))` THEN
    ASM_SIMP_TAC[LAURENT_TAIL_RING; IN_ELIM_THM] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `~((a:int->A) i0 = ring_0 r) /\ (v:A->num) (a i0) = vlaurent r v a /\
      ~((b:int->A) j0 = ring_0 r) /\ v (b j0) = vlaurent r v b`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`~((a:int->A) i0 IN vfilt r (v:A->num) (vlaurent r v a + 1))`;
        `~((b:int->A) j0 IN vfilt r (v:A->num) (vlaurent r v b + 1))`] THEN
      MP_TAC(SPEC `i0:int`
       (ASSUME `!n. (a:int->A) n IN vfilt r (v:A->num) (vlaurent r v a)`)) THEN
      MP_TAC(SPEC `j0:int`
       (ASSUME `!n. (b:int->A) n IN vfilt r (v:A->num) (vlaurent r v b)`)) THEN
      REWRITE_TAC[vfilt; IN_ELIM_THM] THEN
      ASM_CASES_TAC `(a:int->A) i0 = ring_0 r` THEN
      ASM_CASES_TAC `(b:int->A) j0 = ring_0 r` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[vring]
      (ASSUME `vring (r:A ring) (v:A->num)`)))) THEN
    DISCH_THEN(MP_TAC o SPECL [`(a:int->A) i0`; `(b:int->A) j0`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `i0 + j0:int` THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
      `\i:int. ring_mul r ((a:int->A) i) ((b:int->A) ((i0 + j0) - i))`;
      `i0:int`] VRSUM_DOMINANT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LTAIL_MUL_NULL; INT_ARITH `((i0:int) + j0) - i0 = j0`] THEN
      X_GEN_TAC `i:int` THEN DISCH_TAC THEN ASM_CASES_TAC `i < i0:int` THENL
       [SUBST1_TAC(ARITH_RULE
         `(vlaurent r v (a:int->A) + vlaurent r (v:A->num) (b:int->A)) + 1 =
          (vlaurent r v a + 1) + vlaurent r v b`) THEN
        MATCH_MP_TAC VFILT_MUL THEN ASM_SIMP_TAC[];
        SUBGOAL_THEN `(i0 + j0) - i < j0:int` ASSUME_TAC THENL
         [ASM_INT_ARITH_TAC; ALL_TAC] THEN
        SUBST1_TAC(ARITH_RULE
         `(vlaurent r v (a:int->A) + vlaurent r (v:A->num) (b:int->A)) + 1 =
          vlaurent r v a + (vlaurent r v b + 1)`) THEN
        MATCH_MP_TAC VFILT_MUL THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[INT_ARITH `((i0:int) + j0) - i0 = j0`]]) in
  let ltail_vlaurent_mul = prove
   (`!(r:A ring) (v:A->num) (a:int->A) (b:int->A).
          vring r v /\
          a IN ring_carrier(laurent_tail_ring r v) /\
          b IN ring_carrier(laurent_tail_ring r v) /\
          ~(a = ring_0(laurent_tail_ring r v)) /\
          ~(b = ring_0(laurent_tail_ring r v))
          ==> ~(ring_mul (laurent_tail_ring r v) a b =
                ring_0(laurent_tail_ring r v)) /\
              vlaurent r v (ring_mul (laurent_tail_ring r v) a b) =
              vlaurent r v a + vlaurent r v b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `a:int->A`] ltail_vlaurent) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `b:int->A`] ltail_vlaurent) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `a:int->A`; `b:int->A`]
      ltail_mul_coeff) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `a IN ring_carrier(laurent_tail_ring r (v:A->num))` THEN
    UNDISCH_TAC `b IN ring_carrier(laurent_tail_ring r (v:A->num))` THEN
    ASM_SIMP_TAC[LAURENT_TAIL_RING; IN_ELIM_THM] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!m:int. vrsum r v (\i. ring_mul r ((a:int->A) i) ((b:int->A) (m - i))) IN
              vfilt r (v:A->num) (vlaurent r v a + vlaurent r v b)`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:int` THEN MATCH_MP_TAC VRSUM_IN_VFILT THEN
      ASM_SIMP_TAC[LTAIL_MUL_NULL] THEN GEN_TAC THEN
      MATCH_MP_TAC VFILT_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
      `\k:int. vrsum r v (\i. ring_mul r ((a:int->A) i) ((b:int->A) (k - i)))`]
      VLAURENT_WORKS) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `n1:int` STRIP_ASSUME_TAC)
      (MP_TAC o SPEC `k:int`)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `n1:int` (ASSUME
     `!m:int. vrsum r v (\i. ring_mul r ((a:int->A) i) ((b:int->A) (m - i))) IN
              vfilt r (v:A->num) (vlaurent r v a + vlaurent r v b)`)) THEN
    REWRITE_TAC[vfilt; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SMT_TAC[LE_ANTISYM]) in
  let ltail_complete = prove
   (`!(r:A ring) (v:A->num) (u:num->int->A).
          vring r v /\
          (!n. u n IN ring_carrier(laurent_tail_ring r v)) /\
          (!n. ring_sub (laurent_tail_ring r v) (u(SUC n)) (u n) IN
               vfilt (laurent_tail_ring r v) (vlaurent r v) n)
          ==> ?a. a IN ring_carrier(laurent_tail_ring r v) /\
                  !n. ring_sub (laurent_tail_ring r v) a (u n) IN
                      vfilt (laurent_tail_ring r v) (vlaurent r v) n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x y. x IN ring_carrier(laurent_tail_ring r (v:A->num)) /\
            y IN ring_carrier(laurent_tail_ring r v)
            ==> ring_sub (laurent_tail_ring r v) x y =
                (\n:int. ring_sub r ((x:int->A) n) (y n))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[LAURENT_TAIL_RING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (!k. (u:num->int->A) n k IN ring_carrier r) /\
          (!N. ?n0. !k. k < n0 ==> u n k IN vfilt r (v:A->num) N)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(SPEC `n:num` (ASSUME
       `!n. (u:num->int->A) n IN ring_carrier(laurent_tail_ring r v)`)) THEN
      SIMP_TAC[LAURENT_TAIL_RING; IN_ELIM_THM;
               ASSUME `vring (r:A ring) (v:A->num)`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k n. ring_sub r ((u:num->int->A) (SUC n) k) (u n k) IN
            vfilt r (v:A->num) n`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      MP_TAC(SPEC `n:num` (ASSUME
       `!n. ring_sub (laurent_tail_ring r v) ((u:num->int->A) (SUC n)) (u n) IN
            vfilt (laurent_tail_ring r v) (vlaurent r v) n`)) THEN
      MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
        `ring_sub (laurent_tail_ring r v) ((u:num->int->A) (SUC n)) (u n)`;
        `n:num`] VFILT_LAURENT) THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?c. !k. (c:int->A) k IN ring_carrier r /\
          !n. ring_sub r (c k) ((u:num->int->A) n k) IN vfilt r (v:A->num) n`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `k:int` THEN
      MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(REWRITE_RULE[vring]
        (ASSUME `vring (r:A ring) (v:A->num)`))))) THEN
      DISCH_THEN(MP_TAC o SPEC `\n:num. (u:num->int->A) n k`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:int->A) IN ring_carrier(laurent_tail_ring r (v:A->num))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_TAIL_RING; IN_ELIM_THM] THEN X_GEN_TAC `N:num` THEN
      MP_TAC(CONJUNCT2(SPEC `N:num` (ASSUME
       `!n. (!k. (u:num->int->A) n k IN ring_carrier r) /\
            (!N. ?n0. !k. k < n0 ==> u n k IN vfilt r (v:A->num) N)`))) THEN
      DISCH_THEN(X_CHOOSE_TAC `n0:int` o SPEC `N:num`) THEN
      EXISTS_TAC `n0:int` THEN X_GEN_TAC `k:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(c:int->A) k =
        ring_add r (ring_sub r (c k) ((u:num->int->A) N k)) (u N k)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE `ring_add r (ring_sub r x y) y = x:A`];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[RING_IDEAL_VFILT]];
      ALL_TAC] THEN
    EXISTS_TAC `c:int->A` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
      `ring_sub (laurent_tail_ring r v) (c:int->A) ((u:num->int->A) n)`;
      `n:num`] VFILT_LAURENT) THEN
    ASM_SIMP_TAC[RING_SUB]) in
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [vring] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_TAIL_RING] THEN
    REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN EXISTS_TAC `&0:int` THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [vring]);
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ltail_vlaurent_mul THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:int->A`; `y:int->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->num`;
      `ring_add (laurent_tail_ring r v) (x:int->A) y`;
      `MIN (vlaurent r v (x:int->A)) (vlaurent r (v:A->num) y)`]
      VFILT_LAURENT) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (q <=> p) ==> r`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `x:int->A`] ltail_vlaurent) THEN
      MP_TAC(ISPECL [`r:A ring`; `v:A->num`; `y:int->A`] ltail_vlaurent) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LAURENT_TAIL_RING] THEN X_GEN_TAC `k:int` THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[RING_IDEAL_VFILT] THEN
      ASM_MESON_TAC[REWRITE_RULE[SUBSET] VFILT_MONO;
                    ARITH_RULE `MIN a b <= a /\ MIN a b <= b`];
      REWRITE_TAC[vfilt; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    X_GEN_TAC `u:num->int->A` THEN STRIP_TAC THEN
    MATCH_MP_TAC ltail_complete THEN ASM_REWRITE_TAC[]]);;
