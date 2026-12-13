(* ========================================================================= *)
(* Elliptic curves E over an algebraically closed field with no nonzero      *)
(* n-torsion: psi_n^2 is a nonzero constant (EC_PSISQ_CONST_OF_NO_TORSION);  *)
(* Phi_n has at most one root (EC_BIGPHI_ROOT_UNIQUE_OF_NO_TORSION); for     *)
(* n = q the characteristic, Phi_q(x) = x^(q^2) - s                          *)
(* (EC_BIGPHI_EQ_POW_QSQ_SUB_OF_NO_TORSION). General lemmas for Frobenius    *)
(* squared on supersingular moduli points. Statements and proofs are the     *)
(* local lets UCG_PSISQ_CONST, UCG_BIGPHI_ONE_ROOT and UCG_BIGPHI_FROB (with *)
(* UCG_CURVE_Y) of EC_SUPERSINGULAR_J_POW_QSQ in FLT/ecsupersingj.ml,        *)
(* copied as top-level theorems.                                             *)
(* ========================================================================= *)

let ecnotorsionpsi_saved_interface = !the_interface;;
type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Library/fieldtheory.ml";;
needs "Elliptic/ecjinv.ml";;
needs "FLT/ecdivdeg.ml";;
type_invention_error := true;;
prioritize_num();;

let EC_PSISQ_CONST_OF_NO_TORSION =
  (* UCG_CURVE_Y:
     every x has a y on the curve (algebraically closed field, any
         characteristic). *)
  let UCG_CURVE_Y = prove
   (`!(f:A ring) a1 a2 a3 a4 a6 x.
       algebraically_closed_field f /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f
       ==> ?y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
        THEN
    SUBGOAL_THEN
     `!b c:A. b IN ring_carrier f /\ c IN ring_carrier f
              ==> ?y. y IN ring_carrier f /\
                      ring_add f (ring_pow f y 2)
                        (ring_add f (ring_mul f b y) c) = ring_0 f`
    (MP_TAC o SPECL
      [`ring_add f (ring_mul f a1 x) a3:A`;
       `ring_neg f (ring_add f (ring_pow f x 3)
          (ring_add f (ring_mul f a2 (ring_pow f x 2))
                      (ring_add f (ring_mul f a4 x) a6))):A`]) THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_polynomial f (poly_pow f (poly_var f one) 2:(1->num)->A) /\
        ring_polynomial f (poly_add f (poly_mul f (poly_const f b)
                                                   (poly_var f one))
                                      (poly_const f c):(1->num)->A)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_ADD;
                     RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_VAR;
                     RING_POLYNOMIAL_CONST];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `poly_deg f (poly_add f (poly_mul f (poly_const f b) (poly_var f one))
                               (poly_const f c):(1->num)->A) <= 1`
      ASSUME_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC
         `MAX (poly_deg f (poly_mul f (poly_const f b)
                                      (poly_var f one):(1->num)->A))
              (poly_deg f (poly_const f c:(1->num)->A))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC POLY_DEG_ADD_LE THEN
          ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST;
                       RING_POLYNOMIAL_VAR];
          REWRITE_TAC[POLY_DEG_CONST; ARITH_RULE `MAX n 0 = n`] THEN
          MATCH_MP_TAC LE_TRANS THEN
          EXISTS_TAC `poly_deg f (poly_const f b:(1->num)->A) +
                      poly_deg f (poly_var f one:(1->num)->A)` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC POLY_DEG_MUL_LE THEN
            ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];
            REWRITE_TAC[POLY_DEG_CONST; POLY_DEG_VAR] THEN ARITH_TAC]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `poly_add f (poly_pow f (poly_var f one) 2)
          (poly_add f (poly_mul f (poly_const f b) (poly_var f one))
                      (poly_const f c)):(1->num)->A` o
        CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
        ASM_SIMP_TAC[RING_POLYNOMIAL_ADD] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_ADD o
          lhand o rand o snd) THEN
        ASM_SIMP_TAC[POLY_DEG_VAR_POW; FIELD_NONTRIVIAL] THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
        ARITH_TAC;
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[POLY_EVAL_ADD; POLY_EVAL_POW; POLY_EVAL_MUL;
                     POLY_EVAL_VAR; POLY_EVAL_CONST; RING_POLYNOMIAL_POW;
                     RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_MUL;
                     RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST]];
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL ORELSE
                MATCH_MP_TAC RING_NEG ORELSE MATCH_MP_TAC RING_POW) THEN
               REPEAT CONJ_TAC) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ec_curve] THEN
      MP_TAC(RING_RULE
       `ring_add f (ring_pow f y 2)
         (ring_add f (ring_mul f (ring_add f (ring_mul f a1 x) a3) y)
           (ring_neg f (ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a2 (ring_pow f x 2))
                         (ring_add f (ring_mul f a4 x) a6))))) = ring_0 f
        ==> ring_add f (ring_pow f y 2)
             (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
            ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a2 (ring_pow f x 2))
                         (ring_add f (ring_mul f a4 x) (a6:A)))`) THEN
      ASM_REWRITE_TAC[]]) in
  (* UCG_PSISQ_CONST:
     no n-torsion: the division polynomial ec_psisq n is a nonzero constant. *)
  prove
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
      ASM_REWRITE_TAC[RING_0] THEN ASM_SIMP_TAC[POLY_EVAL_CONST]]);;

let EC_BIGPHI_ROOT_UNIQUE_OF_NO_TORSION =
  (* UCG_CURVE_Y:
     every x has a y on the curve (algebraically closed field, any
         characteristic). *)
  let UCG_CURVE_Y = prove
   (`!(f:A ring) a1 a2 a3 a4 a6 x.
       algebraically_closed_field f /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f
       ==> ?y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
        THEN
    SUBGOAL_THEN
     `!b c:A. b IN ring_carrier f /\ c IN ring_carrier f
              ==> ?y. y IN ring_carrier f /\
                      ring_add f (ring_pow f y 2)
                        (ring_add f (ring_mul f b y) c) = ring_0 f`
    (MP_TAC o SPECL
      [`ring_add f (ring_mul f a1 x) a3:A`;
       `ring_neg f (ring_add f (ring_pow f x 3)
          (ring_add f (ring_mul f a2 (ring_pow f x 2))
                      (ring_add f (ring_mul f a4 x) a6))):A`]) THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_polynomial f (poly_pow f (poly_var f one) 2:(1->num)->A) /\
        ring_polynomial f (poly_add f (poly_mul f (poly_const f b)
                                                   (poly_var f one))
                                      (poly_const f c):(1->num)->A)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_ADD;
                     RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_VAR;
                     RING_POLYNOMIAL_CONST];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `poly_deg f (poly_add f (poly_mul f (poly_const f b) (poly_var f one))
                               (poly_const f c):(1->num)->A) <= 1`
      ASSUME_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC
         `MAX (poly_deg f (poly_mul f (poly_const f b)
                                      (poly_var f one):(1->num)->A))
              (poly_deg f (poly_const f c:(1->num)->A))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC POLY_DEG_ADD_LE THEN
          ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST;
                       RING_POLYNOMIAL_VAR];
          REWRITE_TAC[POLY_DEG_CONST; ARITH_RULE `MAX n 0 = n`] THEN
          MATCH_MP_TAC LE_TRANS THEN
          EXISTS_TAC `poly_deg f (poly_const f b:(1->num)->A) +
                      poly_deg f (poly_var f one:(1->num)->A)` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC POLY_DEG_MUL_LE THEN
            ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];
            REWRITE_TAC[POLY_DEG_CONST; POLY_DEG_VAR] THEN ARITH_TAC]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `poly_add f (poly_pow f (poly_var f one) 2)
          (poly_add f (poly_mul f (poly_const f b) (poly_var f one))
                      (poly_const f c)):(1->num)->A` o
        CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
        ASM_SIMP_TAC[RING_POLYNOMIAL_ADD] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_ADD o
          lhand o rand o snd) THEN
        ASM_SIMP_TAC[POLY_DEG_VAR_POW; FIELD_NONTRIVIAL] THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
        ARITH_TAC;
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[POLY_EVAL_ADD; POLY_EVAL_POW; POLY_EVAL_MUL;
                     POLY_EVAL_VAR; POLY_EVAL_CONST; RING_POLYNOMIAL_POW;
                     RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_MUL;
                     RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST]];
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL ORELSE
                MATCH_MP_TAC RING_NEG ORELSE MATCH_MP_TAC RING_POW) THEN
               REPEAT CONJ_TAC) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ec_curve] THEN
      MP_TAC(RING_RULE
       `ring_add f (ring_pow f y 2)
         (ring_add f (ring_mul f (ring_add f (ring_mul f a1 x) a3) y)
           (ring_neg f (ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a2 (ring_pow f x 2))
                         (ring_add f (ring_mul f a4 x) a6))))) = ring_0 f
        ==> ring_add f (ring_pow f y 2)
             (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
            ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a2 (ring_pow f x 2))
                         (ring_add f (ring_mul f a4 x) (a6:A)))`) THEN
      ASM_REWRITE_TAC[]]) in
  (* UCG_BIGPHI_ONE_ROOT:
     no n-torsion: any two roots of ec_bigphi n are equal. *)
  prove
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
      EC_PSISQ_CONST_OF_NO_TORSION) THEN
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
          MESON_TAC[]]);;

let EC_BIGPHI_EQ_POW_QSQ_SUB_OF_NO_TORSION =
  (* UCG_BIGPHI_FROB: no q-torsion, q = char: ec_bigphi q is x^(q^2) - s. *)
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
                     `&q:int`; `y:A`; `b:A`]
       EC_BIGPHI_ROOT_UNIQUE_OF_NO_TORSION) THEN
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
    ASM_REWRITE_TAC[]);;

prioritize_real();;

the_interface := ecnotorsionpsi_saved_interface;;
