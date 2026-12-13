(* ========================================================================= *)
(* Models of a Weierstrass curve: integral variable changes between good     *)
(* models, and equality of two curves with infinitely many common points.    *)
(*                                                                           *)
(* (1) EC_COV_INTEGRAL_OF_UNIT_DISC: over a valuation subring b of a field,  *)
(*     if two models with coefficients in b have discriminants that are      *)
(*     units of b, every variable change (u,r,s,t) over the field between    *)
(*     them has u, 1/u, r, s, t in b.                                        *)
(* (2) EC_EQ_OF_INFINITE_COMMON_POINTS: over a field, two Weierstrass        *)
(*     equations with infinitely many common affine solutions are equal.     *)
(*                                                                           *)
(* A valuation subring is valuation_subring f b (ANT/valuation_ring.ml), a   *)
(* unit discriminant over b is a nonzero discriminant with inverse in b, the *)
(* changed curve is ec_cov (Elliptic/ecmorph.ml), and the equation is        *)
(* ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) (Elliptic/ecgroup.ml). Route: (1)  *)
(* u^12 disc' = disc with both discriminants units of b puts u and 1/u in b  *)
(* (valuation dichotomy); r, s and t follow from the change formulas by the  *)
(* same dichotomy; (2) on the common points y (A x + B) = C x^2 + D x + E (A *)
(* = a1 - b1, ...), so the degree-5 eliminant P^2 + (a1 x + a3) P Q - F Q^2  *)
(* (P = C x^2 + D x + E,                                                     *)
(* Q = A x + B) vanishes at their x; at most two y lie over each x (a monic  *)
(* quadratic), so there are infinitely many such x, the coefficients of the  *)
(* eliminant vanish (POLY_ROOT_BOUND), and A = C = B = D = E = 0 in turn.    *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "Elliptic/ecmorph.ml";;
needs "Elliptic/ecgroup.ml";;
needs "ANT/valuation_ring.ml";;

(* ------------------------------------------------------------------------- *)
(* Integral variable changes between good models.                            *)
(* ------------------------------------------------------------------------- *)

let EC_COV_INTEGRAL_OF_UNIT_DISC = prove
 (`!(f:A ring) b a1 a2 a3 a4 a6 a1' a2' a3' a4' a6' u r s t.
        valuation_subring f b /\
        a1 IN b /\ a2 IN b /\ a3 IN b /\ a4 IN b /\ a6 IN b /\
        a1' IN b /\ a2' IN b /\ a3' IN b /\ a4' IN b /\ a6' IN b /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_inv f (ec_disc(f,a1,a2,a3,a4,a6)) IN b /\
        ~(ec_disc(f,a1',a2',a3',a4',a6') = ring_0 f) /\
        ring_inv f (ec_disc(f,a1',a2',a3',a4',a6')) IN b /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,a1',a2',a3',a4',a6')
        ==> u IN b /\ ring_inv f u IN b /\ r IN b /\ s IN b /\ t IN b`,
  let hasc s c = can (find_term (fun t -> is_const t && fst(dest_const t) = s))
      c in
  let iscar c = match c with
    Comb(Comb(Const("IN",_),_),Comb(Const("ring_carrier",_),_)) -> true
  | _ -> false in
  let RTRIMP_TAC p tms =
    MAP_EVERY UNDISCH_TAC tms THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> iscar(concl th) || p(concl
        th)))) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC in
  let rhsv vs c = is_eq c && is_var(rand c) && mem
      (fst(dest_var(rand c))) vs in
  let rec SUBC_TAC g =
   (REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           MATCH_MP_TAC IN_SUBRING_NUM THEN FIRST_ASSUM ACCEPT_TAC;
           (MATCH_MP_TAC IN_SUBRING_ADD ORELSE MATCH_MP_TAC IN_SUBRING_MUL
               ORELSE
            MATCH_MP_TAC IN_SUBRING_SUB ORELSE MATCH_MP_TAC IN_SUBRING_NEG
                ORELSE
            MATCH_MP_TAC IN_SUBRING_POW) THEN SUBC_TAC]) g in
  let VS_INV_TAC x =
    SUBGOAL_THEN (mk_neg(mk_eq(x,`ring_0 (f:A ring)`))) ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC
         (mk_neg(mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,x),`b:A->bool`)))
         THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,mk_comb(`ring_inv
        (f:A ring)`,x)),
                          `b:A->bool`)) ASSUME_TAC THENL
     [MP_TAC(ASSUME `valuation_subring f (b:A->bool)`) THEN
         REWRITE_TAC[valuation_subring] THEN
      DISCH_THEN(MP_TAC o SPEC x o last o CONJUNCTS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
    SUBGOAL_THEN (mk_conj(mk_eq(mk_comb(mk_comb(`ring_mul
        (f:A ring)`,x),mk_comb(`ring_inv (f:A ring)`,x)),
                                `ring_1 (f:A ring)`),
                          mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,
                              mk_comb(`ring_inv (f:A ring)`,x)),
                                  `ring_carrier (f:A ring)`)))
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV]; ALL_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `!x:A. x IN b ==> x IN ring_carrier f` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET (ASSUME `b subring_of
       (f:A ring)`)) THEN
    REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 f IN (b:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `b subring_of (f:A ring)`) THEN SIMP_TAC[subring_of];
       ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_b2(f,a1,a2,a3,a4,a6) IN b /\ ec_b4(f,a1,a2,a3,a4,a6) IN b /\
    ec_b6(f,a1,a2,a3,a4,a6) IN b /\ ec_b8(f,a1,a2,a3,a4,a6) IN b /\
    ec_b6(f,a1',a2',a3',a4',a6') IN b /\ ec_b8(f,a1',a2',a3',a4',a6') IN b /\
    ec_disc(f,a1,a2,a3,a4,a6) IN b /\ ec_disc(f,a1',a2',a3',a4',a6') IN
        (b:A->bool)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN SUBC_TAC; ALL_TAC]
       THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ a1' IN ring_carrier f /\
    a2' IN ring_carrier f /\ a3' IN ring_carrier f /\ a4' IN ring_carrier f /\
    a6' IN ring_carrier f /\ ec_b2(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_b4(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_b6(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_b8(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_b6(f,a1',a2',a3',a4',a6') IN ring_carrier f /\
    ec_b8(f,a1',a2',a3',a4',a6') IN ring_carrier f /\
    ec_disc(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_disc(f,a1',a2',a3',a4',a6') IN ring_carrier f /\
    ring_inv f (ec_disc(f,a1,a2,a3,a4,a6)) IN ring_carrier f /\
    ring_inv f (ec_disc(f,a1',a2',a3',a4',a6')) IN ring_carrier f /\
    ring_inv f u IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ec_disc(f,a1,a2,a3,a4,a6))
      (ring_inv f (ec_disc(f,a1,a2,a3,a4,a6))) = ring_1 f /\
    ring_mul f (ec_disc(f,a1',a2',a3',a4',a6'))
      (ring_inv f (ec_disc(f,a1',a2',a3',a4',a6'))) = ring_1 f /\
    ring_mul f u (ring_inv f u) = ring_1 (f:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_INV_POW] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_pow f u 12 IN (b:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow (f:A ring) u 12 = ring_mul f (ec_disc(f,a1,a2,a3,a4,a6))
        (ring_inv f (ec_disc(f,a1',a2',a3',a4',a6')))` SUBST1_TAC THENL
     [RTRIMP_TAC (fun c -> is_eq c && hasc "ec_disc" c)
        [`ring_mul f u (ring_inv f u) = ring_1 (f:A ring)`]; SUBC_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow f (ring_inv f u) 12 IN (b:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow (f:A ring) (ring_inv f u) 12 = ring_mul f
         (ec_disc(f,a1',a2',a3',a4',a6'))
        (ring_inv f (ec_disc(f,a1,a2,a3,a4,a6)))` SUBST1_TAC THENL
     [RTRIMP_TAC (fun c -> is_eq c && hasc "ec_disc" c) []; SUBC_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `u IN b /\ ring_inv f u IN (b:A->bool)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `valuation_subring f (b:A->bool)`) THEN
       REWRITE_TAC[valuation_subring] THEN
    DISCH_THEN(MP_TAC o SPEC `u:A` o last o CONJUNCTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `ring_inv (f:A ring) u = ring_mul f (ring_pow f u 11)
         (ring_pow f (ring_inv f u) 12)`
      SUBST1_TAC THENL
       [RTRIMP_TAC (K false) [`ring_mul f u (ring_inv f u) = ring_1
           (f:A ring)`]; SUBC_TAC];
      SUBGOAL_THEN `u = ring_mul (f:A ring) (ring_pow f (ring_inv f u) 11)
          (ring_pow f u 12)`
      SUBST1_TAC THENL
       [RTRIMP_TAC (K false) [`ring_mul f u (ring_inv f u) = ring_1
           (f:A ring)`]; SUBC_TAC]];
    ALL_TAC] THEN
  UNDISCH_TAC `ec_cov(f:A ring,a1,a2,a3,a4,a6) (u,r,s,t) =
      (f,a1',a2',a3',a4',a6')` THEN
  REWRITE_TAC[ec_cov; PAIR_EQ; ring_div] THEN ASM_SIMP_TAC[RING_INV_POW] THEN
      STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (f:A ring) (ring_pow f u 6) (ec_b6(f,a1',a2',a3',a4',a6')) =
    ring_add f (ec_b6(f,a1,a2,a3,a4,a6))
     (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f r
         (ec_b4(f,a1,a2,a3,a4,a6))))
       (ring_add f (ring_mul f (ring_pow f r 2) (ec_b2(f,a1,a2,a3,a4,a6)))
         (ring_mul f (ring_of_num f 4) (ring_pow f r 3)))) /\
    ring_mul f (ring_pow f u 8) (ec_b8(f,a1',a2',a3',a4',a6')) =
    ring_add f (ec_b8(f,a1,a2,a3,a4,a6))
     (ring_add f (ring_mul f (ring_of_num f 3) (ring_mul f r
         (ec_b6(f,a1,a2,a3,a4,a6))))
       (ring_add f
         (ring_mul f (ring_of_num f 3) (ring_mul f (ring_pow f r 2)
             (ec_b4(f,a1,a2,a3,a4,a6))))
         (ring_add f (ring_mul f (ring_pow f r 3) (ec_b2(f,a1,a2,a3,a4,a6)))
           (ring_mul f (ring_of_num f 3) (ring_pow f r 4)))))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN
    MAP_EVERY (fun v -> FIRST_ASSUM(SUBST1_TAC o SYM o check
        (rhsv [v] o concl)))
      ["a1'"; "a2'"; "a3'"; "a4'"; "a6'"] THEN
    CONJ_TAC THEN RTRIMP_TAC (K false) [`ring_mul f u (ring_inv f u) = ring_1
        (f:A ring)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:A) IN b` ASSUME_TAC THENL
   [ASM_CASES_TAC `(r:A) IN b` THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    VS_INV_TAC `r:A` THEN
    SUBGOAL_THEN
     `r = ring_add (f:A ring) (ring_mul f (ec_b4(f,a1,a2,a3,a4,a6))
         (ring_inv f r))
           (ring_add f
             (ring_mul f
               (ring_add f (ring_mul f (ring_of_num f 2)
                   (ec_b6(f,a1,a2,a3,a4,a6)))
                 (ring_mul f (ring_pow f u 6) (ec_b6(f,a1',a2',a3',a4',a6'))))
               (ring_pow f (ring_inv f r) 2))
             (ring_mul f
               (ring_sub f (ec_b8(f,a1,a2,a3,a4,a6))
                 (ring_mul f (ring_pow f u 8) (ec_b8(f,a1',a2',a3',a4',a6'))))
               (ring_pow f (ring_inv f r) 3)))` SUBST1_TAC THENL
     [MAP_EVERY (fun k -> FIRST_ASSUM(fun th -> let c = concl th in
        if is_eq c && hasc k (lhs c) && not(hasc "ring_inv" c) then
            REWRITE_TAC[th] else NO_TAC))
        ["ec_b6"; "ec_b8"] THEN
      RTRIMP_TAC (K false)
        [`ring_mul f r (ring_inv f r) = ring_1 (f:A ring)`]; SUBC_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A) IN b` ASSUME_TAC THENL
   [ASM_CASES_TAC `(s:A) IN b` THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    VS_INV_TAC `s:A` THEN
    SUBGOAL_THEN
     `s = ring_neg (f:A ring) (ring_add f a1 (ring_mul f
            (ring_sub f (ring_sub f (ring_mul f (ring_pow f u 2) a2') a2)
              (ring_mul f (ring_of_num f 3) r)) (ring_inv f s)))` SUBST1_TAC
                  THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (rhsv ["a2'"] o concl)) THEN
      RTRIMP_TAC (K false)
        [`ring_mul f u (ring_inv f u) = ring_1 (f:A ring)`;
         `ring_mul f s (ring_inv f s) = ring_1 (f:A ring)`]; SUBC_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN b` ASSUME_TAC THENL
   [ASM_CASES_TAC `(t:A) IN b` THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    VS_INV_TAC `t:A` THEN
    SUBGOAL_THEN
     `t = ring_neg (f:A ring) (ring_add f (ring_add f a3 (ring_mul f r a1))
         (ring_mul f
            (ring_sub f (ring_sub f (ring_sub f (ring_sub f
              (ring_mul f (ring_pow f u 6) a6') a6) (ring_mul f r a4))
              (ring_mul f (ring_pow f r 2) a2)) (ring_pow f r 3))
                  (ring_inv f t)))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (rhsv ["a6'"] o concl)) THEN
      RTRIMP_TAC (K false)
        [`ring_mul f u (ring_inv f u) = ring_1 (f:A ring)`;
         `ring_mul f t (ring_inv f t) = ring_1 (f:A ring)`]; SUBC_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
