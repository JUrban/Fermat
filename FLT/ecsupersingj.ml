(* ========================================================================= *)
(* Supersingular j-invariant: if E (char q, algebraically closed field) has  *)
(* no nonzero q-torsion then j(E)^(q^2) = j(E).                              *)
(*                                                                           *)
(* Helpers UCG_* (local lets of EC_SUPERSINGULAR_J_POW_QSQ).                 *)
(*                                                                           *)
(* Route: q = 2 gives j = 0 (UCG_CHAR2_J). For odd q, psi_q^2 is a nonzero   *)
(* constant c and Phi_q(x) = x^(q^2) - s; each root e of psi_2^2 then has    *)
(* e^(q^2) = c e + s, and j^(q^2) = j follows from c4 = 16 A and             *)
(* Delta = 16 D in the three roots (Frobenius is a ring endomorphism).       *)
(* ========================================================================= *)

needs "FLT/ecdivdeg.ml";;
needs "Library/fieldtheory.ml";;
needs "Elliptic/ecjinv.ml";;

let EC_SUPERSINGULAR_J_POW_QSQ =

  (* UCG_CURVE_Y:
     every x has a y on the curve (algebraically closed field, any
         characteristic). *)
  let UCG_CURVE_Y = prove
   (`!(f:A ring) a1 a2 a3 a4 a6 x.
       algebraically_closed_field f /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f
       ==> ?y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
    (* Elliptic/ecweil.ml *)
    ACCEPT_TAC EC_CURVE_ABOVE) in

  (* UCG_CHAR2_J: characteristic 2 and no 2-torsion: the j-invariant is 0. *)
  let UCG_CHAR2_J = prove
   (`!(f:A ring) a1 a2 a3 a4 a6.
       algebraically_closed_field f /\ ring_char f = 2 /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       (!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
            group_zpow (ec_group(f,a1,a2,a3,a4,a6)) P (&2) =
            group_id(ec_group(f,a1,a2,a3,a4,a6))
            ==> P = group_id(ec_group(f,a1,a2,a3,a4,a6)))
       ==> ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
        THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
         ec_curve(f,a1,a2,a3,a4,a6)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN ASM_REWRITE_TAC[ec_nonsingular];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num f 2:A = ring_0 f` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `a1:A = ring_0 f` ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `?x0:A. x0 IN ring_carrier f /\ ring_add f (ring_mul f a1 x0) a3 =
           ring_0 f`
      STRIP_ASSUME_TAC THENL
       [EXISTS_TAC `ring_mul f (ring_neg f a3) (ring_inv f a1):A` THEN
        ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_INV] THEN
        MP_TAC(ISPECL [`f:A ring`; `a1:A`] FIELD_MUL_RINV) THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`f:A ring`; `a1:A`] RING_INV) THEN ASM_REWRITE_TAC[]
            THEN
        SPEC_TAC(`ring_inv f a1:A`,`r:A`) THEN GEN_TAC THEN REPEAT DISCH_TAC
            THEN
        MP_TAC(RING_RULE
         `ring_mul f a1 r = ring_1 f
          ==> ring_add f (ring_mul f a1 (ring_mul f (ring_neg f a3) r)) a3 =
              ring_0 (f:A ring)`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
          `x0:A`]
        UCG_CURVE_Y) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y0:A`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x0:A,y0:A)`) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_GROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
      ASM_REWRITE_TAC[GROUP_ZPOW_POW; distinctness "option"; IN] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x0:A`; `y0:A`] EC_DOUBLE_EQ_NONE_PSI2SQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `poly_eval f (ec_psisq (f,a1,a2,a3,a4,a6) (&2)) x0 =
        ring_add f (ring_pow f (ring_add f (ring_mul f a1 x0) a3) 2)
         (ring_mul f (ring_of_num f 2)
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_pow f x0 3))
            (ring_add f (ring_mul f (ring_of_num f 2)
                           (ring_mul f a2 (ring_pow f x0 2)))
             (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a4 x0))
                         (ring_mul f (ring_of_num f 2) (a6:A))))))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                       `x0:A`] EC_PSISQ_EVAL_2) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN
        W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_LZERO; RING_ADD_LZERO;
                   RING_0; RING_ADD; RING_MUL; RING_POW; RING_OF_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[ec_jinv; ring_div] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ec_c4(f:A ring,ring_0 f,a2,a3,a4,a6) =
      ring_mul f (ring_of_num f 2)
         (ring_sub f (ring_mul f (ring_of_num f 8) (ring_pow f a2 2))
                     (ring_mul f (ring_of_num f 24) (a4:A)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
      W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(ring_sub f (ring_mul f (ring_of_num f 8) (ring_pow f a2 2))
        (ring_mul f (ring_of_num f 24) (a4:A))) IN ring_carrier f /\
      ring_inv f (ec_disc(f:A ring,ring_0 f,a2,a3,a4,a6)) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_INV THEN
        REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
        RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW_ZERO; ARITH_EQ; RING_0]) in

  (* UCG_PSISQ_CONST:
     no n-torsion: the division polynomial ec_psisq n is a nonzero constant. *)
  let UCG_PSISQ_CONST = prove
   (`!(f:A ring) a1 a2 a3 a4 a6 (n:int).
       algebraically_closed_field f /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       (!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
            group_zpow (ec_group(f,a1,a2,a3,a4,a6)) P n =
            group_id(ec_group(f,a1,a2,a3,a4,a6))
            ==> P = group_id(ec_group(f,a1,a2,a3,a4,a6)))
       ==> ?c. c IN ring_carrier f /\ ~(c = ring_0 f) /\
               ec_psisq(f,a1,a2,a3,a4,a6) n = poly_const f c`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
        THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
         ec_curve(f,a1,a2,a3,a4,a6)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN ASM_REWRITE_TAC[ec_nonsingular];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier f
            ==> ~(poly_eval f (ec_psisq(f,a1,a2,a3,a4,a6) n) x = ring_0 f)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
        UCG_CURVE_Y) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y:A`) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x:A`; `y:A`] EC_PSI_AT_EDS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SPEC `n:int` o CONJUNCT1)
          THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x:A,y:A)`) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_GROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
      ASM_REWRITE_TAC[distinctness "option"; IN] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x:A`; `y:A`; `n:int`] EC_ZPOW_EQ_NONE_PSI) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x:A`; `y:A`; `n:int`] EC_PSI_AT_SQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[FIELD_POW_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_psisq(f:A ring,a1,a2,a3,a4,a6) n`]
      POLY_DEG_EQ_0) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_POLYNOMIAL; EC_PSISQ_IN_POLY]; ALL_TAC]
        THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `ec_psisq(f:A ring,a1,a2,a3,a4,a6) n` o
        CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
      ASM_SIMP_TAC[EC_PSISQ_IN_POLY] THEN ASM_MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 f:A`) THEN
      ASM_REWRITE_TAC[RING_0] THEN ASM_SIMP_TAC[POLY_EVAL_CONST]]) in

  (* UCG_BIGPHI_ONE_ROOT:
     no n-torsion: any two roots of ec_bigphi n are equal. *)
  let UCG_BIGPHI_ONE_ROOT = prove
   (`!(f:A ring) a1 a2 a3 a4 a6 (n:int) x1 x2.
       algebraically_closed_field f /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       (!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
            group_zpow (ec_group(f,a1,a2,a3,a4,a6)) P n =
            group_id(ec_group(f,a1,a2,a3,a4,a6))
            ==> P = group_id(ec_group(f,a1,a2,a3,a4,a6))) /\
       x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
       poly_eval f (ec_bigphi(f,a1,a2,a3,a4,a6) n) x1 = ring_0 f /\
       poly_eval f (ec_bigphi(f,a1,a2,a3,a4,a6) n) x2 = ring_0 f
       ==> x1 = x2`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
        THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:int`]
      UCG_PSISQ_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)
        THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      ABELIAN_EC_GROUP) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
         ec_curve(f,a1,a2,a3,a4,a6)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN ASM_REWRITE_TAC[ec_nonsingular];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GROUP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `!x y. ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))
            ==> ~(ec_psi_at(f,a1,a2,a3,a4,a6) n (x,y) = ring_0 f)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x:A`; `y:A`; `n:int`] EC_PSI_AT_SQ) THEN
      ASM_SIMP_TAC[POLY_EVAL_CONST; RING_POW_ZERO; ARITH_EQ] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x1:A`]
      UCG_CURVE_Y) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y1:A`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x2:A`]
      UCG_CURVE_Y) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y2:A`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y1:A`; `n:int`] EC_ZPOW_DIVPOLY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ring_div] THEN
      REWRITE_TAC[MATCH_MP POLY_EVAL_CONST (ASSUME `(c:A) IN ring_carrier f`);
        MATCH_MP RING_MUL_LZERO
         (MATCH_MP RING_INV (ASSUME `(c:A) IN ring_carrier f`))]] THEN
    DISCH_THEN(X_CHOOSE_TAC `u1:A`) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x2:A`; `y2:A`; `n:int`] EC_ZPOW_DIVPOLY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ring_div] THEN
      REWRITE_TAC[MATCH_MP POLY_EVAL_CONST (ASSUME `(c:A) IN ring_carrier f`);
        MATCH_MP RING_MUL_LZERO
         (MATCH_MP RING_INV (ASSUME `(c:A) IN ring_carrier f`))]] THEN
    DISCH_THEN(X_CHOOSE_TAC `u2:A`) THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `SOME(x1:A,y1:A)`;
                   `n:int`] GROUP_ZPOW) THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `SOME(x2:A,y2:A)`;
                   `n:int`] GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[ISPEC `ec_curve(f:A ring,a1,a2,a3,a4,a6)` IN; ec_curve;
        RING_0] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `u1:A = u2 \/ ring_add f u1 (ring_add f u2 a3) = ring_0 f`
    MP_TAC THENL
     [MP_TAC(RING_RULE
       `ring_add f (ring_pow f u1 2)
         (ring_add f (ring_mul f a1 (ring_mul f (ring_0 f) u1))
                     (ring_mul f a3 u1)) =
        ring_add f (ring_pow f (ring_0 f) 3)
         (ring_add f (ring_mul f a2 (ring_pow f (ring_0 f) 2))
                     (ring_add f (ring_mul f a4 (ring_0 f)) a6)) /\
        ring_add f (ring_pow f u2 2)
         (ring_add f (ring_mul f a1 (ring_mul f (ring_0 f) u2))
                     (ring_mul f a3 u2)) =
        ring_add f (ring_pow f (ring_0 f) 3)
         (ring_add f (ring_mul f a2 (ring_pow f (ring_0 f) 2))
                     (ring_add f (ring_mul f a4 (ring_0 f)) (a6:A)))
        ==> ring_mul f (ring_sub f u1 u2) (ring_add f u1 (ring_add f u2 a3)) =
            ring_0 f`) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0;
                   RING_SUB; RING_ADD; RING_SUB_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P Q. ec_curve(f:A ring,a1,a2,a3,a4,a6) P /\ ec_curve(f,a1,a2,a3,a4,a6) Q
         /\
            group_zpow (ec_group(f,a1,a2,a3,a4,a6)) P n =
            group_zpow (ec_group(f,a1,a2,a3,a4,a6)) Q n ==> P = Q`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC
        `group_div (ec_group(f:A ring,a1,a2,a3,a4,a6)) P Q`) THEN
      ASM_SIMP_TAC[GROUP_DIV; ABELIAN_GROUP_DIV_ZPOW; GROUP_DIV_EQ_ID;
                   GROUP_ZPOW; GROUP_DIV_REFL; IN];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`]) THEN
      ASM_REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`SOME(x2:A,y2:A)`;
        `group_inv (ec_group(f:A ring,a1,a2,a3,a4,a6)) (SOME(x1,y1))`]) THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `SOME(x1:A,y1:A)`]
        GROUP_INV) THEN
      ASM_SIMP_TAC[GROUP_ZPOW_INV; GROUP_ZPOW_NEG; ISPEC `ec_curve(f:A
          ring,a1,a2,a3,a4,a6)` IN; ec_curve] THEN
      REWRITE_TAC[ec_neg; injectivity "option"; PAIR_EQ] THEN
      MP_TAC(RING_RULE
       `ring_add f u1 (ring_add f u2 a3) = ring_0 f
        ==> u2 = ring_neg f (ring_add f u1
                  (ring_add f (ring_mul f a1 (ring_0 f)) (a3:A)))`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
          MESON_TAC[]]) in

  (* UCG_BIGPHI_FROB: no q-torsion, q = char: ec_bigphi q is x^(q^2) - s. *)
  let UCG_BIGPHI_FROB = prove
   (`!(f:A ring) a1 a2 a3 a4 a6 q.
       algebraically_closed_field f /\ prime q /\ ring_char f = q /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       (!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
            group_zpow (ec_group(f,a1,a2,a3,a4,a6)) P (&q) =
            group_id(ec_group(f,a1,a2,a3,a4,a6))
            ==> P = group_id(ec_group(f,a1,a2,a3,a4,a6)))
       ==> ?s. s IN ring_carrier f /\
               !x. x IN ring_carrier f
                   ==> poly_eval f (ec_bigphi(f,a1,a2,a3,a4,a6) (&q)) x =
                       ring_sub f (ring_pow f x (q EXP 2)) s`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
        THEN
    ABBREV_TAC `p = ec_bigphi(f:A ring,a1,a2,a3,a4,a6) (&q)` THEN
    SUBGOAL_THEN `(p:(1->num)->A) IN ring_carrier(poly_ring f (:1))`
    ASSUME_TAC THENL
     [EXPAND_TAC "p" THEN MATCH_MP_TAC EC_BIGPHI_IN_POLY THEN
         ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_deg f (p:(1->num)->A) = q EXP 2 /\ coeff (q EXP 2) p = ring_1 f`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `&q:int`] EC_BIGPHI_DEG) THEN
      ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `p:(1->num)->A`;
                     `poly_deg f (p:(1->num)->A)`] POLY_DEG_LE_COEFF_EQ) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
      REWRITE_TAC[LE_REFL] THEN DISCH_THEN(MP_TAC o SPEC `q EXP 2`) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `?b:A. b IN ring_carrier f /\ poly_eval f p b = ring_0 f`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
      ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN ASM_MESON_TAC[PRIME_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `p:(1->num)->A`; `b:A`]
      ALGEBRAICALLY_CLOSED_FIELD_SINGLE_ROOT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[monic] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `&q:int`; `y:A`; `b:A`] UCG_BIGPHI_ONE_ROOT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_pow f (b:A) (q EXP 2)` THEN ASM_SIMP_TAC[RING_POW] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_POW; POLY_EVAL_SUB; POLY_EVAL_VAR; POLY_EVAL_CONST;
                 RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST] THEN
    MP_TAC(ISPECL [`f:A ring`; `2`] RING_ENDOMORPHISM_FROBENIUS_ITERATE) THEN
    ASM_REWRITE_TAC[ring_endomorphism] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    DISCH_THEN(MP_TAC o BETA_RULE o SPECL [`x:A`; `b:A`]) THEN
    ASM_REWRITE_TAC[]) in

  (* UCG_TORS2_FROB: a root e of ec_psisq 2 satisfies e^(q^2) = c e + s. *)
  let UCG_TORS2_FROB = prove
   (`!(f:A ring) a1 a2 a3 a4 a6 q c s e.
       algebraically_closed_field f /\ prime q /\ ring_char f = q /\ ~(q = 2)
           /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       c IN ring_carrier f /\ ~(c = ring_0 f) /\
       ec_psisq(f,a1,a2,a3,a4,a6) (&q) = poly_const f c /\
       s IN ring_carrier f /\
       (!x. x IN ring_carrier f
            ==> poly_eval f (ec_bigphi(f,a1,a2,a3,a4,a6) (&q)) x =
                ring_sub f (ring_pow f x (q EXP 2)) s) /\
       e IN ring_carrier f /\
       poly_eval f (ec_psisq(f,a1,a2,a3,a4,a6) (&2)) e = ring_0 f
       ==> ring_pow f e (q EXP 2) = ring_add f (ring_mul f c e) s`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
        THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `e:A`]
        UCG_CURVE_Y) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `y:A`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
    SUBGOAL_THEN
     `SOME(e:A,y) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))` ASSUME_TAC
         THENL
     [SUBGOAL_THEN
       `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
        ec_curve(f,a1,a2,a3,a4,a6)` SUBST1_TAC THENL
       [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN ASM_REWRITE_TAC[ec_nonsingular];
        ASM_REWRITE_TAC[IN]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) (SOME(e,y)) 2 = NONE`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `e:A`;
         `y:A`] EC_DOUBLE_EQ_NONE_PSI2SQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_zpow (ec_group(f:A ring,a1,a2,a3,a4,a6)) (SOME(e,y)) (&q) =
         SOME(e,y)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_ZPOW_POW] THEN
      MP_TAC(SPEC `q:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[group_pow] THEN
          ASM_SIMP_TAC[GROUP_POW_MUL] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
          EC_GROUP) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 th))]) THEN
      REWRITE_TAC[GROUP_POW_ID] THEN ASM_SIMP_TAC[GROUP_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `e:A`;
        `y:A`; `&q:int`] EC_ZPOW_DIVPOLY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `e:A`;
          `y:A`; `&q:int`] EC_PSI_AT_SQ) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MATCH_MP POLY_EVAL_CONST (ASSUME `(c:A) IN ring_carrier f`)]
          THEN
      SPEC_TAC(`ec_psi_at (f:A ring,a1,a2,a3,a4,a6) (&q) (e,y)`,`z:A`) THEN
      GEN_TAC THEN ASM_CASES_TAC `z:A = ring_0 f` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      UNDISCH_TAC `~(c:A = ring_0 f)` THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[injectivity "option"; PAIR_EQ] THEN
    REWRITE_TAC[MATCH_MP POLY_EVAL_CONST (ASSUME `(c:A) IN ring_carrier f`);
                ring_div] THEN
    DISCH_THEN(X_CHOOSE_THEN `y':A` (MP_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`f:A ring`; `c:A`] FIELD_MUL_RINV) THEN ASM_REWRITE_TAC[]
        THEN
    MP_TAC(ISPECL [`f:A ring`; `c:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `e:A`; `q EXP 2`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow f (e:A) (q EXP 2)`,`E:A`) THEN
    SPEC_TAC(`ring_inv f (c:A)`,`r:A`) THEN
    REPEAT GEN_TAC THEN
    MP_TAC(RING_RULE
     `ring_mul f c r = ring_1 f /\ e = ring_mul f (ring_sub f E s) r
      ==> E = ring_add f (ring_mul f c e) (s:A)`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT) in

  (* UCG_JINV_FROB:
     the 2-torsion abscissae move by x -> c x + s, so j^(q^2) = j. *)
  let UCG_JINV_FROB = prove
   (`!(f:A ring) a1 a2 a3 a4 a6 q c s e1 e2 e3.
       field f /\ prime q /\ ring_char f = q /\ ~(q = 2) /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       c IN ring_carrier f /\ ~(c = ring_0 f) /\ s IN ring_carrier f /\
       e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
       ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
         (ring_mul f (ring_of_num f 4) (ring_add f e1 (ring_add f e2 e3))) =
       ring_0 f /\
       ring_mul f (ring_of_num f 2) (ec_b4(f,a1,a2,a3,a4,a6)) =
       ring_mul f (ring_of_num f 4)
         (ring_add f (ring_mul f e1 e2)
            (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3))) /\
       ring_add f (ec_b6(f,a1,a2,a3,a4,a6))
         (ring_mul f (ring_of_num f 4) (ring_mul f e1 (ring_mul f e2 e3))) =
       ring_0 f /\
       ring_pow f e1 (q EXP 2) = ring_add f (ring_mul f c e1) s /\
       ring_pow f e2 (q EXP 2) = ring_add f (ring_mul f c e2) s /\
       ring_pow f e3 (q EXP 2) = ring_add f (ring_mul f c e3) s
       ==> ring_pow f (ec_jinv(f,a1,a2,a3,a4,a6)) (q EXP 2) =
           ec_jinv(f,a1,a2,a3,a4,a6)`,
    let HOM_TAC = FIRST_ASSUM(fun hth ->
      match concl hth with
        Comb(Comb(Const("ring_homomorphism",_),_),_) ->
          ASM_SIMP_TAC
           (map (fun t -> BETA_RULE(MATCH_MP t hth))
             [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB;
              RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
              RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_1] @
            [RING_ADD; RING_SUB; RING_MUL; RING_POW; RING_OF_NUM; RING_INV;
             RING_NEG; RING_1; RING_0])
      | _ -> failwith "HOM_TAC") in
    REPEAT STRIP_TAC THEN
    MAP_EVERY (fun tm -> SUBGOAL_THEN tm ASSUME_TAC THENL
     [REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8; ec_c4; ec_disc] THEN
      RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC])
     [`ec_b2(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`; `ec_b4(f:A
         ring,a1,a2,a3,a4,a6) IN ring_carrier f`; `ec_b6(f:A
             ring,a1,a2,a3,a4,a6) IN ring_carrier f`;
      `ec_b8(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`; `ec_c4(f:A
          ring,a1,a2,a3,a4,a6) IN ring_carrier f`;
      `ec_disc(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`] THEN
    SUBGOAL_THEN
     `ring_mul f (ring_of_num f 4) (ec_b8(f:A ring,a1,a2,a3,a4,a6)) =
      ring_sub f (ring_mul f (ec_b2(f:A ring,a1,a2,a3,a4,a6)) (ec_b6(f:A
          ring,a1,a2,a3,a4,a6))) (ring_pow f (ec_b4(f:A ring,a1,a2,a3,a4,a6))
              2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN
      W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 (f:A ring))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_b2(f:A ring,a1,a2,a3,a4,a6) = ring_neg f (ring_mul f
        (ring_of_num f 4) (ring_add f e1 (ring_add f e2 e3)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_add f (ec_b2(f:A ring,a1,a2,a3,a4,a6)) (ring_mul f
         (ring_of_num f 4) (ring_add f e1 (ring_add f e2 e3))) = ring_0 f` THEN
      W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_b6(f:A ring,a1,a2,a3,a4,a6) = ring_neg f (ring_mul f
        (ring_of_num f 4) (ring_mul f e1 (ring_mul f e2 e3)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_add f (ec_b6(f:A ring,a1,a2,a3,a4,a6)) (ring_mul f
         (ring_of_num f 4) (ring_mul f e1 (ring_mul f e2 e3))) = ring_0 f` THEN
      W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_b4(f:A ring,a1,a2,a3,a4,a6) = ring_mul f (ring_of_num f 2)
        (ring_add f (ring_mul f e1 e2) (ring_add f (ring_mul f e1 e3) (ring_mul
            f e2 e3)))` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`f:A ring`; `ring_of_num f 2:A`; `ec_b4(f:A
         ring,a1,a2,a3,a4,a6)`;
                     `ring_mul (f:A ring) (ring_of_num f 2) (ring_add f
                         (ring_mul f e1 e2) (ring_add f (ring_mul f e1 e3)
                             (ring_mul f e2 e3)))`]
                    INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM] THEN
      REPEAT CONJ_TAC THEN
      FIRST [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
             ASM_REWRITE_TAC[] THEN
             W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(f,f) (\x:A. ring_pow f x (q EXP 2))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `2`] RING_ENDOMORPHISM_FROBENIUS_ITERATE) THEN
      ASM_REWRITE_TAC[ring_endomorphism];
      ALL_TAC] THEN
    MAP_EVERY (fun (x,y) ->
      SUBGOAL_THEN
       (subst [x,`x:A`; y,`y:A`]
         `ring_pow (f:A ring) (ring_sub f (x:A) y) (q EXP 2) =
          ring_mul f c (ring_sub f x y)`)
      ASSUME_TAC THENL
       [HOM_TAC THEN W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN
           ASM_REWRITE_TAC[];
        ALL_TAC])
     [`e1:A`,`e2:A`; `e1:A`,`e3:A`; `e2:A`,`e3:A`] THEN
    SUBGOAL_THEN
     `!d1 d2 d3:A.
        d1 IN ring_carrier f /\ d2 IN ring_carrier f /\ d3 IN ring_carrier f /\
        ring_pow f d1 (q EXP 2) = ring_mul f c d1 /\
        ring_pow f d2 (q EXP 2) = ring_mul f c d2 /\
        ring_pow f d3 (q EXP 2) = ring_mul f c d3
        ==> ring_pow f (ring_mul f (ring_of_num f 16) (ring_add f (ring_sub f
            (ring_pow f d1 2) (ring_mul f d1 d2)) (ring_pow f d2 2))) (q EXP 2)
                =
            ring_mul f (ring_pow f c 2) (ring_mul f (ring_of_num f 16)
                (ring_add f (ring_sub f (ring_pow f d1 2) (ring_mul f d1 d2))
                    (ring_pow f d2 2))) /\
            ring_pow f (ring_mul f (ring_of_num f 16) (ring_mul f (ring_pow f
                d1 2) (ring_mul f (ring_pow f d2 2) (ring_pow f d3 2)))) (q EXP
                    2) =
            ring_mul f (ring_pow f c 6) (ring_mul f (ring_of_num f 16)
                (ring_mul f (ring_pow f d1 2) (ring_mul f (ring_pow f d2 2)
                    (ring_pow f d3 2))))`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MAP_EVERY (fun tm -> SUBGOAL_THEN tm ASSUME_TAC THENL
        [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC])
       [`ring_pow (f:A ring) d1 2 IN ring_carrier f`;
        `ring_pow (f:A ring) d2 2 IN ring_carrier f`;
        `ring_pow (f:A ring) d3 2 IN ring_carrier f`;
        `ring_mul (f:A ring) d1 d2 IN ring_carrier f`;
        `ring_sub (f:A ring) (ring_pow f d1 2) (ring_mul f d1 d2) IN
         ring_carrier f`;
        `ring_add (f:A ring) (ring_sub f (ring_pow f d1 2) (ring_mul f d1 d2))
            (ring_pow f d2 2) IN ring_carrier f`;
        `ring_mul (f:A ring) (ring_pow f d2 2) (ring_pow f d3 2) IN
         ring_carrier f`;
        `ring_mul (f:A ring) (ring_pow f d1 2) (ring_mul f (ring_pow f d2 2)
            (ring_pow f d3 2)) IN ring_carrier f`] THEN
      HOM_TAC THEN CONJ_TAC THEN
      W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_sub f e1 (e2:A)`; `ring_sub f e1 (e3:A)`; `ring_sub f e2 (e3:A)`])
         THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_pow f (ec_c4(f:A ring,a1,a2,a3,a4,a6)) (q EXP 2) =
      ring_mul f (ring_pow f c 2) (ec_c4(f:A ring,a1,a2,a3,a4,a6))` ASSUME_TAC
          THENL
     [SUBGOAL_THEN `ec_c4(f:A ring,a1,a2,a3,a4,a6) = ring_mul f (ring_of_num f
         16) (ring_add f (ring_sub f (ring_pow f (ring_sub f e1 e2) 2)
             (ring_mul f (ring_sub f e1 e2) (ring_sub f e1 e3))) (ring_pow f
                 (ring_sub f e1 e3) 2))`
      SUBST1_TAC THENL
       [REWRITE_TAC[ec_c4] THEN ASM_REWRITE_TAC[] THEN
        W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow f (ec_disc(f:A ring,a1,a2,a3,a4,a6)) (q EXP 2) =
      ring_mul f (ring_pow f c 6) (ec_disc(f:A ring,a1,a2,a3,a4,a6))`
          ASSUME_TAC THENL
     [SUBGOAL_THEN `ec_disc(f:A ring,a1,a2,a3,a4,a6) = ring_mul f (ring_of_num
         f 16) (ring_mul f (ring_pow f (ring_sub f e1 e2) 2) (ring_mul f
             (ring_pow f (ring_sub f e1 e3) 2) (ring_pow f (ring_sub f e2 e3)
                 2)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[ec_disc] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `ring_mul f (ring_of_num f 4) (ec_b8(f:A ring,a1,a2,a3,a4,a6)) =
          ring_sub f (ring_mul f (ec_b2(f:A ring,a1,a2,a3,a4,a6)) (ec_b6(f:A
              ring,a1,a2,a3,a4,a6))) (ring_pow f (ec_b4(f:A
                  ring,a1,a2,a3,a4,a6)) 2)` THEN
        ASM_REWRITE_TAC[] THEN
        W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul f (ring_pow f (ec_disc(f:A ring,a1,a2,a3,a4,a6)) (q EXP 2))
        (ring_pow f (ring_inv f (ec_disc(f:A ring,a1,a2,a3,a4,a6))) (q EXP 2))
            = ring_1 f`
    MP_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_pow f (ring_mul f (ec_disc(f:A ring,a1,a2,a3,a4,a6))
                    (ring_inv f (ec_disc(f:A ring,a1,a2,a3,a4,a6)))) (q EXP 2)`
                        THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN HOM_TAC;
        ASM_SIMP_TAC[FIELD_MUL_RINV; RING_POW_ONE]];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_disc(f:A ring,a1,a2,a3,a4,a6)`]
        FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ec_jinv; ring_div] THEN HOM_TAC THEN
    SUBGOAL_THEN
     `ring_inv f (ec_disc(f:A ring,a1,a2,a3,a4,a6)) IN ring_carrier f /\
      ring_pow f (ring_inv f (ec_disc(f:A ring,a1,a2,a3,a4,a6))) (q EXP 2) IN
          ring_carrier f`
    MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_POW]; ALL_TAC] THEN
    SPEC_TAC(`ring_pow f (ring_inv f (ec_disc(f:A ring,a1,a2,a3,a4,a6))) (q EXP
        2)`,`u:A`) THEN
    SPEC_TAC(`ring_inv f (ec_disc(f:A ring,a1,a2,a3,a4,a6))`,`v:A`) THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[]) in

  prove
   (`!(f:A ring) a1 a2 a3 a4 a6 q.
      algebraically_closed_field f /\ prime q /\ ring_char f = q /\
      a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
      (!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
           group_zpow (ec_group(f,a1,a2,a3,a4,a6)) P (&q) =
           group_id(ec_group(f,a1,a2,a3,a4,a6))
           ==> P = group_id(ec_group(f,a1,a2,a3,a4,a6)))
      ==> ring_pow f (ec_jinv(f,a1,a2,a3,a4,a6)) (q EXP 2) =
          ec_jinv(f,a1,a2,a3,a4,a6)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
        THEN
    ASM_CASES_TAC `q = 2` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
          UCG_CHAR2_J) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[RING_POW_ZERO; EXP_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `&q:int`] UCG_PSISQ_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `q:num`]
        UCG_BIGPHI_FROB) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY (fun (k,n) ->
      SUBGOAL_THEN (subst [n,`n:num`] `~(q divides n)`) ASSUME_TAC THENL
       [MP_TAC(SPECL [k; `q:num`; `2`] PRIME_DIVEXP) THEN
        CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
        ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
        ALL_TAC])
     [`1`,`2`; `2`,`4`; `3`,`8`; `4`,`16`; `5`,`32`; `6`,`64`; `7`,`128`;
      `8`,`256`; `9`,`512`; `10`,`1024`] THEN
    SUBGOAL_THEN `~(ring_of_num f 4 = ring_0 (f:A ring))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
    MAP_EVERY (fun tm -> SUBGOAL_THEN tm ASSUME_TAC THENL
     [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN
      RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC])
     [`ec_b2(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`; `ec_b4(f:A
         ring,a1,a2,a3,a4,a6) IN ring_carrier f`;
      `ec_b6(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`] THEN
    SUBGOAL_THEN
     `?e1. e1 IN ring_carrier f /\
           poly_eval f (ec_psisq(f:A ring,a1,a2,a3,a4,a6) (&2)) e1 = ring_0 f`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        REWRITE_RULE[algebraically_closed_field]) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
          `&2:int`] EC_PSISQ_LEAD) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
      REWRITE_TAC[NUM_OF_INT_OF_NUM; RING_OF_INT_OF_NUM] THEN
      CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP POLY_LEAD_DEG
        (CONJ th (ASSUME `~(ring_of_num f 4 = ring_0 (f:A ring))`)))) THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH_EQ] THEN
      MATCH_MP_TAC EC_PSISQ_IN_POLY THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`;
      `ring_sub f (ring_pow f (ring_add f (ec_b2(f:A ring,a1,a2,a3,a4,a6))
          (ring_mul f (ring_of_num f 4) e1)) 2) (ring_mul f (ring_of_num f 16)
              (ring_add f (ring_add f (ring_mul f (ring_of_num f 2) (ec_b4(f:A
                  ring,a1,a2,a3,a4,a6))) (ring_mul f (ec_b2(f:A
                      ring,a1,a2,a3,a4,a6)) e1)) (ring_mul f (ring_of_num f 4)
                          (ring_pow f e1 2))))`; `2`]
      ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_EQ] THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `ring_add (f:A ring) (ring_add f (ring_add f (ring_mul f
        (ring_of_num f 4) (ring_pow f (e1) 3)) (ring_mul f (ec_b2(f:A
            ring,a1,a2,a3,a4,a6)) (ring_pow f (e1) 2))) (ring_mul f (ring_mul f
                (ring_of_num f 2) (ec_b4(f:A ring,a1,a2,a3,a4,a6))) (e1)))
                    (ec_b6(f:A ring,a1,a2,a3,a4,a6)) = ring_0 f` ASSUME_TAC
                        THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
         `e1:A`] EC_PSISQ_EVAL_2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN `!b2 b4 b6 e1 w:A.
    field (f:A ring) /\
    ~(ring_char f divides 2) /\ ~(ring_char f divides 4) /\ ~(ring_char f
        divides 8) /\
    ~(ring_char f divides 16) /\ ~(ring_char f divides 32) /\
    ~(ring_char f divides 64) /\ ~(ring_char f divides 128) /\
    ~(ring_char f divides 256) /\ ~(ring_char f divides 512) /\
    ~(ring_char f divides 1024) /\
    b2 IN ring_carrier f /\ b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
    e1 IN ring_carrier f /\ w IN ring_carrier f /\
    ring_add f (ring_add f (ring_add f (ring_mul f (ring_of_num f 4) (ring_pow
        f (e1) 3)) (ring_mul f b2 (ring_pow f (e1) 2))) (ring_mul f (ring_mul f
            (ring_of_num f 2) b4) (e1))) b6 = ring_0 f /\
    ring_pow f w 2 = ring_sub f (ring_pow f (ring_add f b2 (ring_mul f
        (ring_of_num f 4) e1)) 2) (ring_mul f (ring_of_num f 16) (ring_add f
            (ring_add f (ring_mul f (ring_of_num f 2) b4) (ring_mul f b2 e1))
                (ring_mul f (ring_of_num f 4) (ring_pow f e1 2))))
    ==> ring_add f (ring_add f (ring_add f (ring_mul f (ring_of_num f 4)
        (ring_pow f (ring_div f (ring_sub f w (ring_add f b2 (ring_mul f
            (ring_of_num f 4) e1))) (ring_of_num f 8)) 3)) (ring_mul f b2
                (ring_pow f (ring_div f (ring_sub f w (ring_add f b2 (ring_mul
                    f (ring_of_num f 4) e1))) (ring_of_num f 8)) 2))) (ring_mul
                        f (ring_mul f (ring_of_num f 2) b4) (ring_div f
                            (ring_sub f w (ring_add f b2 (ring_mul f
                                (ring_of_num f 4) e1))) (ring_of_num f 8)))) b6
                                    = ring_0 f /\
        ring_add f (ring_add f (ring_add f (ring_mul f (ring_of_num f 4)
            (ring_pow f (ring_neg f (ring_add f (ring_div f (ring_add f b2
                (ring_mul f (ring_of_num f 4) e1)) (ring_of_num f 4)) (ring_div
                    f (ring_sub f w (ring_add f b2 (ring_mul f (ring_of_num f
                        4) e1))) (ring_of_num f 8)))) 3)) (ring_mul f b2
                            (ring_pow f (ring_neg f (ring_add f (ring_div f
                                (ring_add f b2 (ring_mul f (ring_of_num f 4)
                                    e1)) (ring_of_num f 4)) (ring_div f
                                        (ring_sub f w (ring_add f b2 (ring_mul
                                            f (ring_of_num f 4) e1)))
                                            (ring_of_num f 8)))) 2))) (ring_mul
                                            f (ring_mul f (ring_of_num f 2) b4)
                                            (ring_neg f (ring_add f (ring_div f
                                            (ring_add f b2 (ring_mul f
                                            (ring_of_num f 4) e1)) (ring_of_num
                                            f 4)) (ring_div f (ring_sub f w
                                            (ring_add f b2 (ring_mul f
                                            (ring_of_num f 4) e1)))
                                            (ring_of_num f 8)))))) b6 = ring_0
                                            f /\
        ring_add f b2 (ring_mul f (ring_of_num f 4) (ring_add f e1 (ring_add f
            (ring_div f (ring_sub f w (ring_add f b2 (ring_mul f (ring_of_num f
                4) e1))) (ring_of_num f 8)) (ring_neg f (ring_add f (ring_div f
                    (ring_add f b2 (ring_mul f (ring_of_num f 4) e1))
                        (ring_of_num f 4)) (ring_div f (ring_sub f w (ring_add
                            f b2 (ring_mul f (ring_of_num f 4) e1)))
                                (ring_of_num f 8))))))) = ring_0 f /\
        ring_mul f (ring_of_num f 2) b4 = ring_mul f (ring_of_num f 4)
            (ring_add f (ring_mul f e1 (ring_div f (ring_sub f w (ring_add f b2
                (ring_mul f (ring_of_num f 4) e1))) (ring_of_num f 8)))
                    (ring_add f (ring_mul f e1 (ring_neg f (ring_add f
                        (ring_div f (ring_add f b2 (ring_mul f (ring_of_num f
                            4) e1)) (ring_of_num f 4)) (ring_div f (ring_sub f
                                w (ring_add f b2 (ring_mul f (ring_of_num f 4)
                                    e1))) (ring_of_num f 8))))) (ring_mul f
                                        (ring_div f (ring_sub f w (ring_add f
                                            b2 (ring_mul f (ring_of_num f 4)
                                            e1))) (ring_of_num f 8)) (ring_neg
                                            f (ring_add f (ring_div f (ring_add
                                            f b2 (ring_mul f (ring_of_num f 4)
                                            e1)) (ring_of_num f 4)) (ring_div f
                                            (ring_sub f w (ring_add f b2
                                            (ring_mul f (ring_of_num f 4) e1)))
                                            (ring_of_num f 8))))))) /\
        ring_add f b6 (ring_mul f (ring_of_num f 4) (ring_mul f e1 (ring_mul f
            (ring_div f (ring_sub f w (ring_add f b2 (ring_mul f (ring_of_num f
                4) e1))) (ring_of_num f 8)) (ring_neg f (ring_add f (ring_div f
                    (ring_add f b2 (ring_mul f (ring_of_num f 4) e1))
                        (ring_of_num f 4)) (ring_div f (ring_sub f w (ring_add
                            f b2 (ring_mul f (ring_of_num f 4) e1)))
                                (ring_of_num f 8))))))) = ring_0 f` MP_TAC
                                    THENL
     [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> true))) THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN FIELD_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ec_b2(f:A ring,a1,a2,a3,a4,a6)`; `ec_b4(f:A ring,a1,a2,a3,a4,a6)`;
         `ec_b6(f:A ring,a1,a2,a3,a4,a6)`; `e1:A`; `w:A`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_div f (ring_sub f w (ring_add f (ec_b2(f:A
        ring,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 4) e1))) (ring_of_num
            f 8) IN ring_carrier f /\ ring_neg f (ring_add f (ring_div f
                (ring_add f (ec_b2(f:A ring,a1,a2,a3,a4,a6)) (ring_mul f
                    (ring_of_num f 4) e1)) (ring_of_num f 4)) (ring_div f
                        (ring_sub f w (ring_add f (ec_b2(f:A
                            ring,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 4)
                                e1))) (ring_of_num f 8))) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY (fun x ->
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
          `q:num`; `c:A`; `s:A`; x] UCG_TORS2_FROB) THEN
      ASM_SIMP_TAC[EC_PSISQ_EVAL_2] THEN DISCH_TAC)
     [`e1:A`; `ring_div f (ring_sub f w (ring_add f (ec_b2(f:A
         ring,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 4) e1))) (ring_of_num
             f 8)`; `ring_neg f (ring_add f (ring_div f (ring_add f (ec_b2(f:A
                 ring,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 4) e1))
                     (ring_of_num f 4)) (ring_div f (ring_sub f w (ring_add f
                         (ec_b2(f:A ring,a1,a2,a3,a4,a6)) (ring_mul f
                             (ring_of_num f 4) e1))) (ring_of_num f 8)))`] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `q:num`;
        `c:A`; `s:A`; `e1:A`; `ring_div f (ring_sub f w (ring_add f (ec_b2(f:A
            ring,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 4) e1)))
                (ring_of_num f 8)`; `ring_neg f (ring_add f (ring_div f
                    (ring_add f (ec_b2(f:A ring,a1,a2,a3,a4,a6)) (ring_mul f
                        (ring_of_num f 4) e1)) (ring_of_num f 4)) (ring_div f
                            (ring_sub f w (ring_add f (ec_b2(f:A
                                ring,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num
                                    f 4) e1))) (ring_of_num f 8)))`]
      UCG_JINV_FROB) THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Supersingular j-invariants: ec_ssjset q f (the j of every elliptic curve  *)
(* with that j has no nonzero q-torsion point) and its membership iff.       *)
(* ------------------------------------------------------------------------- *)

let ec_ssjset = new_definition
 `ec_ssjset p (f:A ring) =
    {j | j IN ring_carrier f /\
         !a1 a2 a3 a4 a6.
           a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
           a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
           a6 IN ring_carrier f /\
           ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
           ec_jinv(f,a1,a2,a3,a4,a6) = j
           ==> !P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                   group_pow (ec_group(f,a1,a2,a3,a4,a6)) P p =
                   group_id(ec_group(f,a1,a2,a3,a4,a6))
                   ==> P = group_id(ec_group(f,a1,a2,a3,a4,a6))}`;;

let IN_EC_SSJSET = prove
 (`!p (f:A ring) j.
        j IN ec_ssjset p f <=>
        j IN ring_carrier f /\
        !a1 a2 a3 a4 a6.
          a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
          a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
          a6 IN ring_carrier f /\
          ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
          ec_jinv(f,a1,a2,a3,a4,a6) = j
          ==> !P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                  group_pow (ec_group(f,a1,a2,a3,a4,a6)) P p =
                  group_id(ec_group(f,a1,a2,a3,a4,a6))
                  ==> P = group_id(ec_group(f,a1,a2,a3,a4,a6))`,
  REWRITE_TAC[ec_ssjset; IN_ELIM_THM]);;

let EC_SSJSET_POW_QSQ = prove
 (`!(f:A ring) q a.
    algebraically_closed_field f /\ prime q /\ ring_char f = q /\
    a IN ec_ssjset q f
    ==> ring_pow f a (q EXP 2) = a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_SSJSET] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`] EC_JINV_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXPAND_TAC "a" THEN
  MATCH_MP_TAC EC_SUPERSINGULAR_J_POW_QSQ THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW]);;

let FINITE_EC_SSJSET = prove
 (`!(f:A ring) q.
    algebraically_closed_field f /\ prime q /\ ring_char f = q
    ==> FINITE(ec_ssjset q f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `?m. q EXP 2 = m + 1 /\ 1 <= m` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `q EXP 2 - 1` THEN
    MATCH_MP_TAC(ARITH_RULE `2 <= n ==> n = (n - 1) + 1 /\ 1 <= n - 1`) THEN
    TRANS_TAC LE_TRANS `q:num` THEN
    ASM_SIMP_TAC[PRIME_GE_2; EXP_2; LE_SQUARE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `ring_0 f INSERT
              {x | x IN ring_carrier f /\
                   ring_pow f x m = ring_1 (f:A ring)}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_INSERT] THEN
    MP_TAC(ISPECL [`f:A ring`; `m:num`] ROOTS_OF_UNITY_BOUND) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_EC_SSJSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `q:num`; `x:A`] EC_SSJSET_POW_QSQ) THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
  ASM_CASES_TAC `x = ring_0 (f:A ring)` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `x:A`] THEN
  ASM_SIMP_TAC[RING_POW; RING_1; RING_MUL_LID]);;
