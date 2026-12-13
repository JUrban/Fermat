(* ========================================================================= *)
(* The scalar slice ring: a quotient of a power series ring carrying a pair   *)
(* of commuting 2x2 matrices (Sigma, Phi) with prescribed trace and           *)
(* determinant, Sigma of finite order.                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 16 theorems of this file are kept.   *)

needs "Library/matrix_groups.ml";;
needs "Algebra/powseries.ml";;
needs "Algebra/completelocal.ml";;

let slice_sigma = new_definition
 `slice_sigma (r:A ring) (xi:A) (s1:A) (s2:A) (s3:A) =
        ring_mat2
         (ring_add r (ring_div r (ring_add r (ring_1 r) xi) (ring_of_num r 2))
          s1)
         s2 s3
         (ring_sub r (ring_div r (ring_add r (ring_1 r) xi) (ring_of_num r 2))
          s1)`;;

let slice_phi = new_definition
 `slice_phi (r:A ring) (t:A) (f1:A) (f2:A) (f3:A) =
        ring_mat2 (ring_add r (ring_div r t (ring_of_num r 2)) f1) f2 f3
                  (ring_sub r (ring_div r t (ring_of_num r 2)) f1)`;;

let RING_SUM_GEOM_LT_SUC = prove
 (`!(r:A ring) (x:A) n.
        x IN ring_carrier r
        ==> ring_sum r {i | i < SUC n} (\i. ring_pow r x i) =
            ring_add r (ring_1 r)
              (ring_mul r x (ring_sum r {i | i < n} (\i. ring_pow r x i)))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. ring_sum r {i | i < SUC n} (\i. ring_pow r x i) =
        ring_add r (ring_pow r (x:A) n)
                   (ring_sum r {i | i < n} (\i. ring_pow r x i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `{i | i < SUC n} = n INSERT {i:num | i < n}` SUBST1_TAC
    THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ARITH_TAC;
      ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
                   RING_POW]];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_REWRITE_TAC[ring_pow] THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:num | i < n}`; `\i. ring_pow r (x:A) i`]
    RING_SUM) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `n:num`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_sum r {i | i < n} (\i. ring_pow r (x:A) i)`, `c:A`) THEN
  SPEC_TAC(`ring_pow r (x:A) n`, `y:A`) THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let POWSER_SQRT_ONE_PLUS = prove
 (`!r:A ring.
        ring_unit r (ring_of_num r 2)
        ==> ?u. u IN ring_carrier(powser_ring r (:1)) /\
                ring_pow (powser_ring r (:1)) u 2 =
                ring_add (powser_ring r (:1)) (ring_1 (powser_ring r (:1)))
                         (poly_var r one) /\
                u monomial_1 = ring_1 r`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_of_num r 2:A`] RING_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_inv r (ring_of_num r 2):A IN ring_carrier r` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv r (ring_of_num r 2):A`, `h:A`) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\(f:num->A) n.
      if n = 0 then ring_1 r
      else ring_mul r h
             (ring_sub r (if n = 1 then ring_1 r else ring_0 r)
                (ring_sum r (1..n-1) (\i. ring_mul r (f i) (f (n - i)))))`
    (MATCH_MP WF_REC WF_num)) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    BINOP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `f:num->A` (ASSUME_TAC o BETA_RULE))] THEN
  FIRST_X_ASSUM(fun rc ->
  SUBGOAL_THEN `!n. (f:num->A) n IN ring_carrier r` ASSUME_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[rc] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_1; RING_MUL; RING_SUB; RING_0; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:num->A) 0 = ring_1 r` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[rc] THEN REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `\m:1->num. (f:num->A) (m one)` THEN
  SUBGOAL_THEN `(\m:1->num. (f:num->A) (m one)) IN
                ring_carrier(powser_ring r (:1))` ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV;
                RING_POWERSERIES_COEFF; coeff] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_2] THEN ASM_REWRITE_TAC[POWSER_RING; monomial_1] THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_MUL; COEFF_POLY_ADD;
              COEFF_POLY_1; COEFF_POLY_VAR] THEN
  REWRITE_TAC[coeff] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; SUB_REFL; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_LEFT; LE_0; RING_MUL; RING_1; ADD_CLAUSES;
               SUB_0] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_RIGHT; LE_1; RING_MUL; RING_1; ARITH_RULE
   `~(n = 0) ==> 0 < n`; SUB_REFL] THEN
  MP_TAC(SPEC `n:num` rc) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `1..n-1`;
                 `\i. ring_mul r ((f:num->A) i) (f (n - i))`] RING_SUM) THEN
  SPEC_TAC(`ring_sum r (1..n-1) (\i. ring_mul r ((f:num->A) i) (f (n - i)))`,
           `s:A`) THEN
  MP_TAC(SPEC `n:num` (ASSUME `!n. (f:num->A) n IN ring_carrier r`)) THEN
  SPEC_TAC(`(f:num->A) n`, `y:A`) THEN
  ASM_CASES_TAC `n = 1` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC));;

let slice_relations = new_definition
 `slice_relations (r:A ring) (xi:A) (y:num->V) =
    {poly_sub r
      (poly_add r (poly_mul r (poly_var r (y 1)) (poly_var r (y 1)))
                  (poly_mul r (poly_var r (y 2)) (poly_var r (y 3))))
      (poly_const r
        (ring_pow r (ring_div r (ring_sub r (ring_1 r) xi)
                                (ring_of_num r 2)) 2)),
     poly_sub r (poly_mul r (poly_var r (y 1)) (poly_var r (y 5)))
                (poly_mul r (poly_var r (y 2)) (poly_var r (y 4))),
     poly_sub r (poly_mul r (poly_var r (y 1)) (poly_var r (y 6)))
                (poly_mul r (poly_var r (y 3)) (poly_var r (y 4))),
     poly_sub r (poly_mul r (poly_var r (y 2)) (poly_var r (y 6)))
                (poly_mul r (poly_var r (y 3)) (poly_var r (y 5)))}`;;

let slice_trace = new_definition
 `slice_trace (r:A ring) (d:A) (a:A) (y:num->V) =
    poly_mul r (poly_const r (ring_mul r (ring_of_num r 2) a))
     (powser_compose r
       (@u. u IN ring_carrier(powser_ring r (:1)) /\
            ring_pow (powser_ring r (:1)) u 2 =
            ring_add (powser_ring r (:1)) (ring_1 (powser_ring r (:1)))
                     (poly_var r one) /\
            u monomial_1 = ring_1 r)
       (poly_mul r (poly_const r (ring_inv r d))
          (poly_add r (poly_mul r (poly_var r (y 4)) (poly_var r (y 4)))
                      (poly_mul r (poly_var r (y 5)) (poly_var r (y 6))))))`;;

let POWSER_SQRT_COMPOSE = prove
 (`!(r:A ring) (s:V->bool) u g.
        u IN ring_carrier(powser_ring r (:1)) /\
        ring_pow (powser_ring r (:1)) u 2 =
        ring_add (powser_ring r (:1)) (ring_1 (powser_ring r (:1)))
                 (poly_var r one) /\
        u monomial_1 = ring_1 r /\
        g IN ring_carrier(powser_ring r s) /\ g monomial_1 = ring_0 r
        ==> powser_compose r u g IN ring_carrier(powser_ring r s) /\
            powser_compose r u g monomial_1 = ring_1 r /\
            ring_pow (powser_ring r s) (powser_compose r u g) 2 =
            ring_add (powser_ring r s) (ring_1 (powser_ring r s)) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `u:(1->num)->A`; `g:(V->num)->A`; `s:V->bool`]
    POWSER_COMPOSE_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(u:(1->num)->A) monomial_1 = ring_1 r` THEN
    REWRITE_TAC[coeff; monomial_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `g:(V->num)->A`; `s:V->bool`]
    POWSER_COMPOSE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (:1)`;
                 `powser_ring (r:A ring) (s:V->bool)`;
                 `\f. powser_compose (r:A ring) f (g:(V->num)->A)`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`u:(1->num)->A`; `2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (:1)`;
                 `powser_ring (r:A ring) (s:V->bool)`;
                 `\f. powser_compose (r:A ring) f (g:(V->num)->A)`]
    RING_HOMOMORPHISM_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_1(powser_ring (r:A ring) (:1))`;
                             `poly_var (r:A ring) one`]) THEN
  REWRITE_TAC[RING_1; POWSER_VAR; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (:1)`;
                 `powser_ring (r:A ring) (s:V->bool)`;
                 `\f. powser_compose (r:A ring) f (g:(V->num)->A)`]
    RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC POWSER_COMPOSE_VAR THEN
  ASM_MESON_TAC[POWSER_RING_MONO; SUBSET_UNIV]);;

let SLICE_TRACE =
  let SLICE_TRACE_RING = prove
   (`!(R:A ring) i2 ca ci w g f1 f2 f3.
          i2 IN ring_carrier R /\ ca IN ring_carrier R /\
          ci IN ring_carrier R /\ w IN ring_carrier R /\
          g IN ring_carrier R /\ f1 IN ring_carrier R /\
          f2 IN ring_carrier R /\ f3 IN ring_carrier R /\
          ring_mul R ci
            (ring_add R (ring_mul R f1 f1) (ring_mul R f2 f3)) = g /\
          ring_pow R w 2 = ring_add R (ring_1 R) g /\
          ring_mul R (ring_of_num R 2) i2 = ring_1 R /\
          ring_mul R ci (ring_pow R ca 2) = ring_1 R
          ==> ring_pow R
               (ring_mul R (ring_mul R (ring_mul R (ring_of_num R 2) ca) w) i2)
               2 =
              ring_add R (ring_pow R ca 2)
                (ring_add R (ring_pow R f1 2) (ring_mul R f2 f3))`,
    RING_TAC) in
  prove
   (`!(r:A ring) (s:V->bool) d a (y:num->V).
          ring_unit r (ring_of_num r 2) /\ ring_unit r a /\
          d = ring_pow r a 2 /\ y 4 IN s /\ y 5 IN s /\ y 6 IN s
          ==> slice_trace r d a y IN ring_carrier(powser_ring r s) /\
              ring_pow (powser_ring r s)
                (ring_div (powser_ring r s) (slice_trace r d a y)
                          (ring_of_num (powser_ring r s) 2)) 2 =
              ring_add (powser_ring r s) (poly_const r d)
                (ring_add (powser_ring r s)
                   (ring_pow (powser_ring r s) (poly_var r (y 4)) 2)
                   (ring_mul (powser_ring r s) (poly_var r (y 5))
                                               (poly_var r (y 6)))) /\
              slice_trace r d a y monomial_1 = ring_mul r (ring_of_num r 2) a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN `!v:V. poly_var r v monomial_1 = ring_0(r:A ring)` ASSUME_TAC
    THENL
     [GEN_TAC THEN REWRITE_TAC[poly_var] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN POP_ASSUM(MP_TAC o C AP_THM `v:V`) THEN
      REWRITE_TAC[monomial_var; monomial_1] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[slice_trace] THEN
    MP_TAC(ISPEC `r:A ring` POWSER_SQRT_ONE_PLUS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    SPEC_TAC(`@u. u IN ring_carrier(powser_ring r (:1)) /\
              ring_pow (powser_ring r (:1)) u 2 =
              ring_add (powser_ring r (:1)) (ring_1 (powser_ring r (:1)))
                       (poly_var r one) /\
              u monomial_1 = ring_1 (r:A ring)`, `u:(1->num)->A`) THEN
    GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC(map (GSYM o ISPECL [`r:A ring`; `s:V->bool`])
                    (tl(CONJUNCTS POWSER_RING))) THEN
    SUBGOAL_THEN `ring_unit r (ring_pow r (a:A) 2)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_POW]; ALL_TAC] THEN
    ABBREV_TAC
     `G = ring_mul (powser_ring r s)
           (poly_const r (ring_inv r (ring_pow r (a:A) 2)))
           (ring_add (powser_ring r s)
             (ring_mul (powser_ring r s) (poly_var r ((y:num->V) 4))
                                         (poly_var r (y 4)))
             (ring_mul (powser_ring r s) (poly_var r (y 5))
                                         (poly_var r (y 6))))` THEN
    SUBGOAL_THEN
     `(G:(V->num)->A) IN ring_carrier(powser_ring r s) /\
      G monomial_1 = ring_0 r`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN
      SUBGOAL_THEN
       `!p q:(V->num)->A.
            p IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
              q IN ring_carrier(powser_ring r s)
              ==> ring_mul (powser_ring r s) p q monomial_1 =
                  ring_mul r (p monomial_1) (q monomial_1) /\
                  ring_add (powser_ring r s) p q monomial_1 =
                  ring_add r (p monomial_1) (q monomial_1)`
      ASSUME_TAC THENL
       [REWRITE_TAC[POWSER_RING; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[POWSER_MUL_MONOMIAL_1] THEN REWRITE_TAC[poly_add];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `poly_const r (ring_inv r (ring_pow r (a:A) 2)) IN
        ring_carrier(powser_ring r (s:V->bool)) /\
        poly_var r ((y:num->V) 4) IN ring_carrier(powser_ring r s) /\
        poly_var r (y 5) IN ring_carrier(powser_ring r s) /\
        poly_var r (y 6) IN ring_carrier(powser_ring r s)`
      STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR] THEN
        ASM_SIMP_TAC[RING_INV; RING_POW];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN
      REWRITE_TAC[poly_const] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0; RING_MUL_RZERO;
                   RING_INV; RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `u:(1->num)->A`;
                   `G:(V->num)->A`] POWSER_SQRT_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`powser_compose r (u:(1->num)->A) (G:(V->num)->A)`,
             `w:(V->num)->A`) THEN
    GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[]) THEN
    ASM_SIMP_TAC[RING_MUL; POWSER_CONST; RING_OF_NUM] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC(tl(CONJUNCTS POWSER_RING)) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) POWSER_MUL_MONOMIAL_1 o lhand o snd)
      THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_POWERSERIES_CONST; RING_MUL; RING_OF_NUM] THEN
        UNDISCH_TAC `(w:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
        SIMP_TAC[POWSER_RING; IN_ELIM_THM];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[poly_const] THEN
        ASM_SIMP_TAC[RING_MUL_RID; RING_MUL; RING_OF_NUM]]] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`] RING_HOMOMORPHISM_POWSER_CONST) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul (powser_ring r s) (ring_of_num (powser_ring r s) 2)
        (ring_inv (powser_ring r s) (ring_of_num (powser_ring r s) 2)) =
      ring_1 (powser_ring (r:A ring) (s:V->bool)) /\
      ring_mul (powser_ring r s) (poly_const r (ring_inv r (ring_pow r a 2)))
        (ring_pow (powser_ring r s) (poly_const r a) 2) =
      ring_1 (powser_ring r s)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL_RINV THEN
        MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[
        GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
        GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_INV; RING_POW]) THEN
      ASM_SIMP_TAC[RING_MUL_LINV] THEN
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_OF_NUM]) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    REWRITE_TAC[ring_div] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`; t]
      RING_INV))
     [`ring_of_num (powser_ring (r:A ring) (s:V->bool)) 2`] THEN
    REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_const r (ring_inv r (ring_pow r (a:A) 2)) IN
      ring_carrier(powser_ring r (s:V->bool)) /\
      poly_const r a IN ring_carrier(powser_ring r s) /\
      poly_var r ((y:num->V) 4) IN ring_carrier(powser_ring r s) /\
      poly_var r (y 5) IN ring_carrier(powser_ring r s) /\
      poly_var r (y 6) IN ring_carrier(powser_ring r s)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR] THEN
      ASM_SIMP_TAC[RING_INV; RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`powser_ring (r:A ring) (s:V->bool)`;
      `ring_inv (powser_ring r s)
         (ring_of_num (powser_ring (r:A ring) (s:V->bool)) 2)`;
      `poly_const (r:A ring) a:(V->num)->A`;
      `poly_const (r:A ring) (ring_inv r (ring_pow r a 2)):(V->num)->A`;
      `w:(V->num)->A`; `G:(V->num)->A`;
      `poly_var (r:A ring) ((y:num->V) 4):(V->num)->A`;
      `poly_var (r:A ring) ((y:num->V) 5):(V->num)->A`;
      `poly_var (r:A ring) ((y:num->V) 6):(V->num)->A`] SLICE_TRACE_RING) THEN
    ASM_REWRITE_TAC[]);;

let SLICE_RELATIONS_SUBSET = prove
 (`!(r:A ring) (s:V->bool) xi (y:num->V).
        xi IN ring_carrier r /\
        y 1 IN s /\ y 2 IN s /\ y 3 IN s /\ y 4 IN s /\ y 5 IN s /\ y 6 IN s
        ==> slice_relations r xi y SUBSET ring_carrier(powser_ring r s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[slice_relations; INSERT_SUBSET; EMPTY_SUBSET; POLY_SUB] THEN
  REWRITE_TAC(map (GSYM o ISPECL [`r:A ring`; `s:V->bool`])
                  (tl(CONJUNCTS POWSER_RING))) THEN
  REWRITE_TAC[GSYM ring_sub] THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; POWSER_VAR; POWSER_CONST;
               RING_POW; RING_DIV; RING_1; RING_OF_NUM] THEN
  MATCH_MP_TAC RING_SUB THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; POWSER_VAR; POWSER_CONST] THEN
  ASM_MESON_TAC[RING_POW; RING_DIV; RING_SUB; RING_1; RING_OF_NUM]);;

let SLICE_HOM_RULES th =
  REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; o_THM]
    (CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] th)) ::
  map (fun f -> REWRITE_RULE[o_THM] (MATCH_MP f th))
   [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB;
    RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0;
    RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_INV;
    RING_HOMOMORPHISM_NEG];;

let SLICE_HOM_SIMP_TAC ths =
  ASSUM_LIST(fun asl ->
    let hs = filter (fun th -> try fst(dest_const(fst(strip_comb(concl th))))
                                   = "ring_homomorphism"
                               with Failure _ -> false) asl in
    ASM_SIMP_TAC(flat(map SLICE_HOM_RULES hs) @ ths));;

let SLICE_HOM_MESON_TAC ths =
  ASSUM_LIST(fun asl ->
    let hs = filter (fun th -> try fst(dest_const(fst(strip_comb(concl th))))
                                   = "ring_homomorphism"
                               with Failure _ -> false) asl in
    ASM_MESON_TAC(flat(map SLICE_HOM_RULES hs) @ ths));;

(* ------------------------------------------------------------------------- *)
(* The universal property of the scalar slice ring: over an adically         *)
(* complete (B,j), two commuting 2x2 matrices congruent to 1 and to h a      *)
(* mod j, the first of trace 1 + xi and determinant xi, the second of        *)
(* determinant d, are the images of Sigma and Phi under a unique map of      *)
(* r-algebras out of scalar_slice_ring r s xi y (s = {y 1, ..., y 6}).       *)
(* ------------------------------------------------------------------------- *)

(* The relation step of the universal property, for any finite set s of      *)
(* variables containing y 1, ..., y 6 and any x on s with values in j taking *)
(* the six prescribed values: powser_extend kills the slice relations and    *)
(* maps slice_trace to b11 + b22; through any ring map q out of the power    *)
(* series ring (with 2 a unit in the target) it gives the prescribed images  *)
(* of Sigma and Phi, and these images determine the six variable values.     *)
(* Shared by SCALAR_SLICE_UNIVERSAL and its multi-slice version in           *)
(* FLT/slicedomain.ml.                                                       *)

let POWSER_EXTEND_SLICE_RELATIONS =
  let SLICE_SQRT_RING1 = prove
   (`!(R:B ring) x y z w.
          x IN ring_carrier R /\ y IN ring_carrier R /\ z IN ring_carrier R /\
          w IN ring_carrier R /\
          ring_mul R (ring_mul R (ring_of_num R 2) z) w = ring_1 R
          ==> ring_add R x y =
              ring_mul R (ring_mul R (ring_of_num R 2) z)
                (ring_sub R (ring_1 R)
                   (ring_mul R (ring_add R (ring_sub R x z) (ring_sub R y z))
                               (ring_neg R w)))`,
    RING_TAC) in
  let SLICE_SQRT_RING2 = prove
   (`!(R:B ring) x y w.
          x IN ring_carrier R /\ y IN ring_carrier R /\ w IN ring_carrier R /\
          ring_pow R x 2 = ring_pow R y 2 /\
          ring_mul R (ring_add R x y) w = ring_1 R
          ==> x = y`,
    RING_TAC) in
  let SLICE_SQRT_UNIQUE = prove
   (`!(B:B ring) (j:B->bool) (x:B) (y:B) (z:B).
          ring_ideal B j /\ j SUBSET jacobson_radical B /\
          ring_unit B (ring_of_num B 2) /\ ring_unit B z /\
          x IN ring_carrier B /\ y IN ring_carrier B /\
          ring_pow B x 2 = ring_pow B y 2 /\
          ring_sub B x z IN j /\ ring_sub B y z IN j
          ==> x = y`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(z:B) IN ring_carrier B /\
                  ring_unit B (ring_mul B (ring_of_num B 2) (z:B))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv B (ring_mul B (ring_of_num B 2) (z:B)) IN ring_carrier B /\
      ring_mul B (ring_mul B (ring_of_num B 2) z)
        (ring_inv B (ring_mul B (ring_of_num B 2) z)) = ring_1 B`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit B (ring_sub B (ring_1 B)
        (ring_mul B (ring_add B (ring_sub B x z) (ring_sub B (y:B) z))
           (ring_neg B (ring_inv B (ring_mul B (ring_of_num B 2) z)))))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_add B (ring_sub B x z) (ring_sub B (y:B) z) IN jacobson_radical B`
      MP_TAC THENL
       [MATCH_MP_TAC(SET_RULE `!s t
           (x:B). s SUBSET t /\ x IN s ==> x IN t`) THEN
        EXISTS_TAC `j:B->bool` THEN ASM_SIMP_TAC[IN_RING_IDEAL_ADD];
        ALL_TAC] THEN
      REWRITE_TAC[IN_JACOBSON_RADICAL] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[RING_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit B (ring_add B (x:B) y)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`B:B ring`; `x:B`; `y:B`; `z:B`;
                     `ring_inv B (ring_mul B (ring_of_num B 2) (z:B))`]
              SLICE_SQRT_RING1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_MUL];
      ALL_TAC] THEN
    MATCH_MP_TAC SLICE_SQRT_RING2 THEN
    EXISTS_TAC `B:B ring` THEN
    EXISTS_TAC `ring_inv B (ring_add B (x:B) y)` THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; RING_ADD; RING_UNIT_IN_CARRIER]) in
  let SLICE_DISTINCT = prove
   (`!(y:num->V).
          (!i k. 1 <= i /\ i <= 6 /\ 1 <= k /\ k <= 6 /\ y i = y k ==> i = k)
          ==> ~(y 2 = y 1) /\ ~(y 3 = y 1) /\ ~(y 3 = y 2) /\
              ~(y 4 = y 1) /\ ~(y 4 = y 2) /\ ~(y 4 = y 3) /\
              ~(y 5 = y 1) /\ ~(y 5 = y 2) /\ ~(y 5 = y 3) /\ ~(y 5 = y 4) /\
              ~(y 6 = y 1) /\ ~(y 6 = y 2) /\ ~(y 6 = y 3) /\ ~(y 6 = y 4) /\
              ~(y 6 = y 5)`,
    GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    DISCH_THEN(fun th ->
      let l,r = dest_eq(concl th) in
      FIRST_X_ASSUM(MP_TAC o SPECL [rand l; rand r]) THEN
      REWRITE_TAC[th]) THEN
    CONV_TAC NUM_REDUCE_CONV) in
  let SLICE_TRACE_EXTEND = prove
   (`!(r:A ring) (B:B ring) (j:B->bool) (h:A->B) (s:V->bool) d a (y:num->V) x.
          ring_homomorphism(r,B) h /\ ring_ideal B j /\ adically_complete B j /\
          ring_unit r
              (ring_of_num r 2) /\ ring_unit r a /\ d = ring_pow r a 2 /\
          FINITE s /\ y 4 IN s /\ y 5 IN s /\ y 6 IN s /\
          (!v. v IN s ==> x v IN j)
          ==> ring_sub B (powser_extend (r,B) j h x (slice_trace r d a y))
                         (ring_mul B (ring_of_num B 2) (h a)) IN j /\
              ring_pow B (ring_div B (powser_extend (r,B) j h x
                                        (slice_trace r d a y))
                                     (ring_of_num B 2)) 2 =
              ring_add B (h d)
                (ring_add B (ring_pow B (x(y 4)) 2)
                            (ring_mul B (x(y 5)) (x(y 6))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `d:A`; `a:A`; `y:num->V`]
      SLICE_TRACE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `B:B ring`; `j:B->bool`; `h:A->B`;
                     `s:V->bool`; `x:V->B`;
                     `slice_trace (r:A ring) (ring_pow r a 2) a (y:num->V)`]
        POWSER_EXTEND_SUB_CONSTANT) THEN
      ASM_REWRITE_TAC[] THEN SLICE_HOM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(powser_ring r s,B)
        (powser_extend (r,B) j (h:A->B) (x:V->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!c. c IN ring_carrier r
           ==> powser_extend (r,B) j (h:A->B) (x:V->B)
               (poly_const r c) = h c) /\
      (!v. v IN s ==> powser_extend (r,B) j h x (poly_var r v) = x v)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `B:B ring`; `j:B->bool`; `h:A->B`;
                       `s:V->bool`; `x:V->B`; `c:A`] POWSER_EXTEND_CONST);
        MP_TAC(ISPECL [`r:A ring`; `B:B ring`; `j:B->bool`; `h:A->B`;
                       `s:V->bool`; `x:V->B`; `v:V`] POWSER_EXTEND_VAR)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (powser_ring (r:A ring) (s:V->bool))
        (ring_of_num (powser_ring r s) 2)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `powser_ring (r:A ring) (s:V->bool)`;
                     `poly_const (r:A ring):A->(V->num)->A`;
                     `ring_of_num
                         (r:A ring) 2`] RING_UNIT_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        (ISPECL [`r:A ring`; `s:V->bool`] RING_HOMOMORPHISM_POWSER_CONST)];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `powser_extend (r,B) j (h:A->B) (x:V->B)` o
      check (is_eq o concl)) THEN
    REWRITE_TAC[ring_div] THEN
    SLICE_HOM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_NUM; POWSER_CONST;
        POWSER_VAR;
                       RING_POW; RING_ADD]) in
  let SLICE_UNIV_RING1 = prove
   (`!(R:B ring) x y z.
          x IN ring_carrier R /\ y IN ring_carrier R /\ z IN ring_carrier R
          ==> ring_sub R x y = ring_sub R (ring_sub R x z) (ring_sub R y z)`,
    RING_TAC) in
  let SLICE_UNIV_RING2 = prove
   (`!(R:B ring) u z i2.
          u IN ring_carrier R /\ z IN ring_carrier R /\ i2 IN ring_carrier R /\
          ring_mul R (ring_of_num R 2) i2 = ring_1 R
          ==> ring_sub R (ring_mul R u i2) z =
              ring_mul R (ring_sub R u (ring_mul R (ring_of_num R 2) z)) i2 /\
              ring_sub R (ring_mul R (ring_add R u z) i2) z =
              ring_mul R (ring_add R (ring_sub R u z) (ring_sub R z z)) i2`,
    RING_TAC) in
  let SLICE_UNIV_RING3 = prove
   (`!(R:B ring) b11 b12 b21 b22 e i2.
          b11 IN ring_carrier R /\ b12 IN ring_carrier R /\
          b21 IN ring_carrier R /\ b22 IN ring_carrier R /\
          e IN ring_carrier R /\ i2 IN ring_carrier R /\
          ring_mul R (ring_of_num R 2) i2 = ring_1 R /\
          ring_sub R (ring_mul R b11 b22) (ring_mul R b12 b21) = e
          ==> ring_pow R (ring_mul R (ring_add R b11 b22) i2) 2 =
              ring_add R e
               (ring_add R (ring_pow R (ring_mul R (ring_sub R b11 b22) i2) 2)
                           (ring_mul R b12 b21))`,
    RING_TAC) in
  let SLICE_UNIV_RING4 = prove
   (`!(R:B ring) a11 a12 a21 a22 b11 b12 b21 b22 c i2.
          a11 IN ring_carrier R /\ a12 IN ring_carrier R /\
          a21 IN ring_carrier R /\ a22 IN ring_carrier R /\
          b11 IN ring_carrier R /\ b12 IN ring_carrier R /\
          b21 IN ring_carrier R /\ b22 IN ring_carrier R /\
          c IN ring_carrier R /\ i2 IN ring_carrier R /\
          ring_mul R (ring_of_num R 2) i2 = ring_1 R /\
          ring_add R a11 a22 = ring_add R (ring_1 R) c /\
          ring_sub R (ring_mul R a11 a22) (ring_mul R a12 a21) = c /\
          ring_add R (ring_mul R a11 b11) (ring_mul R a12 b21) =
          ring_add R (ring_mul R b11 a11) (ring_mul R b12 a21) /\
          ring_add R (ring_mul R a11 b12) (ring_mul R a12 b22) =
          ring_add R (ring_mul R b11 a12) (ring_mul R b12 a22) /\
          ring_add R (ring_mul R a21 b11) (ring_mul R a22 b21) =
          ring_add R (ring_mul R b21 a11) (ring_mul R b22 a21)
          ==> ring_add R (ring_mul R (ring_mul R (ring_sub R a11 a22) i2)
                                     (ring_mul R (ring_sub R a11 a22) i2))
                         (ring_mul R a12 a21) =
              ring_mul R (ring_mul R (ring_sub R (ring_1 R) c) i2)
                         (ring_mul R (ring_sub R (ring_1 R) c) i2) /\
              ring_mul R (ring_mul R (ring_sub R a11 a22) i2) b12 =
              ring_mul R a12 (ring_mul R (ring_sub R b11 b22) i2) /\
              ring_mul R (ring_mul R (ring_sub R a11 a22) i2) b21 =
              ring_mul R a21 (ring_mul R (ring_sub R b11 b22) i2) /\
              ring_mul R a12 b21 = ring_mul R a21 b12`,
    RING_TAC) in
  let SLICE_UNIV_RING5 = prove
   (`!(R:B ring) a11 a22 w i2.
          a11 IN ring_carrier R /\ a22 IN ring_carrier R /\
          w IN ring_carrier R /\ i2 IN ring_carrier R /\
          ring_mul R (ring_of_num R 2) i2 = ring_1 R /\
          ring_add R a11 a22 = w
          ==> ring_add R (ring_mul R w i2) (ring_mul R
              (ring_sub R a11 a22) i2) =
              a11 /\
              ring_sub R (ring_mul R w i2) (ring_mul R
                  (ring_sub R a11 a22) i2) =
              a22`,
    RING_TAC) in
  let SLICE_UNIV_RING6 = prove
   (`!(R:B ring) a11 a22 w i2 z.
          a11 IN ring_carrier R /\ a22 IN ring_carrier R /\
          w IN ring_carrier R /\ i2 IN ring_carrier R /\ z IN ring_carrier R /\
          ring_mul R (ring_of_num R 2) i2 = ring_1 R /\
          ring_add R a11 a22 = w /\ ring_add R (ring_mul R w i2) z = a11
          ==> z = ring_mul R (ring_sub R a11 a22) i2`,
    RING_TAC) in
  let SLICE_UNIV_RING8 = prove
   (`!(R:B ring) b11 b22 t i2 z.
          b11 IN ring_carrier R /\ b22 IN ring_carrier R /\
          t IN ring_carrier R /\ i2 IN ring_carrier R /\ z IN ring_carrier R /\
          ring_mul R (ring_of_num R 2) i2 = ring_1 R /\
          ring_add R (ring_mul R t i2) z = b11 /\
          ring_sub R (ring_mul R t i2) z = b22
          ==> t = ring_add R b11 b22`,
    RING_TAC) in
  let SLICE_UNIV_RING9 = prove
   (`!(R:B ring) u w z i2.
          u IN ring_carrier R /\ w IN ring_carrier R /\ z IN ring_carrier R /\
          i2 IN ring_carrier R /\ ring_mul R (ring_of_num R 2) i2 = ring_1 R
          ==> ring_sub R (ring_mul R (ring_add R u w) i2) z =
              ring_mul R (ring_add R (ring_sub R u z) (ring_sub R w z)) i2`,
    RING_TAC) in
  let SLICE_UNIV_RING10 = prove
   (`!(R:B ring) u w i2.
          u IN ring_carrier R /\ w IN ring_carrier R /\ i2 IN ring_carrier R /\
          ring_mul R (ring_of_num R 2) i2 = ring_1 R /\
          ring_mul R u i2 = ring_mul R w i2
          ==> u = w`,
    RING_TAC) in
  let SLICE_MAT2_MAP = prove
   (`!(k:A->B) (a:A) b c d.
          (lambda i l. k((ring_mat2 a b c d)$i$l)):B^2^2 =
          ring_mat2 (k a) (k b) (k c) (k d)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_mat2] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
    REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH]) in
  let SLICE_UNIV_HOM_HALF = prove
   (`!(R:A ring) (S:B ring) (k:A->B) (u:A) (v:A).
          ring_homomorphism(R,S) k /\ u IN ring_carrier R /\
          v IN ring_carrier R /\ ring_unit R (ring_of_num R 2)
          ==> k(ring_add R (ring_mul R (ring_add R (ring_1 R) u)
                                       (ring_inv R (ring_of_num R 2))) v) =
              ring_add S (ring_mul S (ring_add S (ring_1 S) (k u))
                                     (ring_inv S (ring_of_num S 2))) (k v) /\
              k(ring_sub R (ring_mul R (ring_add R (ring_1 R) u)
                                       (ring_inv R (ring_of_num R 2))) v) =
              ring_sub S (ring_mul S (ring_add S (ring_1 S) (k u))
                                     (ring_inv S (ring_of_num S 2))) (k v)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv (R:A ring) (ring_of_num R 2) IN ring_carrier R`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_add (R:A ring) (ring_1 R) (u:A) IN ring_carrier R`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (R:A ring) (ring_add R (ring_1 R) (u:A))
        (ring_inv R (ring_of_num R 2)) IN ring_carrier R`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SLICE_HOM_SIMP_TAC[RING_1; RING_OF_NUM]) in
  let SLICE_UNIV_HOM_HALF2 = prove
   (`!(R:A ring) (S:B ring) (k:A->B) (t:A) (v:A).
          ring_homomorphism(R,S) k /\ t IN ring_carrier R /\
          v IN ring_carrier R /\ ring_unit R (ring_of_num R 2)
          ==> k(ring_add R (ring_mul R t (ring_inv R (ring_of_num R 2))) v) =
              ring_add S (ring_mul S (k t) (ring_inv S (ring_of_num S 2)))
                         (k v) /\
              k(ring_sub R (ring_mul R t (ring_inv R (ring_of_num R 2))) v) =
              ring_sub S (ring_mul S (k t) (ring_inv S (ring_of_num S 2)))
                  (k v)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv (R:A ring) (ring_of_num R 2) IN ring_carrier R`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (R:A ring) (t:A) (ring_inv R
         (ring_of_num R 2)) IN ring_carrier R`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SLICE_HOM_SIMP_TAC[RING_1; RING_OF_NUM]) in
  prove
   (`!(r:A ring) (B:B ring) (j:B->bool) (h:A->B) (s:V->bool) xi d a (y:num->V)
     (x:V->B) (a11:B) (a12:B) (a21:B) (a22:B) (b11:B) (b12:B) (b21:B) (b22:B).
          ring_homomorphism(r,B) h /\ ring_ideal B j /\ adically_complete B j /\
          ring_unit r (ring_of_num r 2) /\ xi IN ring_carrier r /\
          ring_unit r a /\ d = ring_pow r a 2 /\
          FINITE s /\ y 1 IN s /\ y 2 IN s /\ y 3 IN s /\
          y 4 IN s /\ y 5 IN s /\ y 6 IN s /\
          (!i k. 1 <= i /\ i <= 6 /\ 1 <= k /\ k <= 6 /\ y i = y k ==> i = k) /\
          (!v. v IN s ==> x v IN j) /\
          x (y 1) =
          ring_mul B (ring_sub B a11 a22) (ring_inv B (ring_of_num B 2)) /\
          x (y 2) = a12 /\ x (y 3) = a21 /\
          x (y 4) =
          ring_mul B (ring_sub B b11 b22) (ring_inv B (ring_of_num B 2)) /\
          x (y 5) = b12 /\ x (y 6) = b21 /\
          a11 IN ring_carrier B /\ a12 IN ring_carrier B /\
          a21 IN ring_carrier B /\ a22 IN ring_carrier B /\
          b11 IN ring_carrier B /\ b12 IN ring_carrier B /\
          b21 IN ring_carrier B /\ b22 IN ring_carrier B /\
          ring_sub B a11 (ring_1 B) IN j /\ ring_sub B a22 (ring_1 B) IN j /\
          a12 IN j /\ a21 IN j /\
          ring_sub B b11 (h a) IN j /\ ring_sub B b22 (h a) IN j /\
          b12 IN j /\ b21 IN j /\
          ring_matrix_trace B (ring_mat2 a11 a12 a21 a22) =
          ring_add B (ring_1 B) (h xi) /\
          ring_matrix_det B (ring_mat2 a11 a12 a21 a22) = h xi /\
          ring_matrix_det B (ring_mat2 b11 b12 b21 b22) = h d /\
          ring_matrix_mul B (ring_mat2 a11 a12 a21 a22)
                            (ring_mat2 b11 b12 b21 b22) =
          ring_matrix_mul B (ring_mat2 b11 b12 b21 b22)
                            (ring_mat2 a11 a12 a21 a22)
          ==> (!p. p IN slice_relations r xi y
                   ==> powser_extend (r,B) j h x p = ring_0 B) /\
              powser_extend (r,B) j h x (slice_trace r d a y) =
              ring_add B b11 b22 /\
              (!(Q:C ring) q kk.
                 ring_homomorphism(powser_ring r s,Q) q /\
                 ring_unit Q (ring_of_num Q 2) /\
                 ring_homomorphism(Q,B) kk /\
                 (!p. p IN ring_carrier(powser_ring r s)
                      ==> kk (q p) = powser_extend (r,B) j h x p)
                 ==> (lambda i l. kk
                       (slice_sigma Q (q (poly_const r xi))
                          (q (poly_var r (y 1))) (q (poly_var r (y 2)))
                          (q (poly_var r (y 3)))$i$l)):B^2^2 =
                     ring_mat2 a11 a12 a21 a22 /\
                     (lambda i l. kk
                       (slice_phi Q (q (slice_trace r d a y))
                          (q (poly_var r (y 4))) (q (poly_var r (y 5)))
                          (q (poly_var r (y 6)))$i$l)):B^2^2 =
                     ring_mat2 b11 b12 b21 b22) /\
              (!(Q:C ring) q k'.
                 ring_homomorphism(powser_ring r s,Q) q /\
                 ring_unit Q (ring_of_num Q 2) /\
                 ring_homomorphism(Q,B) k' /\
                 (!c. c IN ring_carrier r ==> k' (q (poly_const r c)) = h c) /\
                 (lambda i l. k'
                       (slice_sigma Q (q (poly_const r xi))
                          (q (poly_var r (y 1))) (q (poly_var r (y 2)))
                          (q (poly_var r (y 3)))$i$l)):B^2^2 =
                     ring_mat2 a11 a12 a21 a22 /\
                     (lambda i l. k'
                       (slice_phi Q (q (slice_trace r d a y))
                          (q (poly_var r (y 4))) (q (poly_var r (y 5)))
                          (q (poly_var r (y 6)))$i$l)):B^2^2 =
                     ring_mat2 b11 b12 b21 b22
                 ==> k' (q (poly_var r (y 1))) = x (y 1) /\
                     k' (q (poly_var r (y 2))) = x (y 2) /\
                     k' (q (poly_var r (y 3))) = x (y 3) /\
                     k' (q (poly_var r (y 4))) = x (y 4) /\
                     k' (q (poly_var r (y 5))) = x (y 5) /\
                     k' (q (poly_var r (y 6))) = x (y 6))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      let l = lhs(concl th) in is_var l && fst(dest_var l) = "d")) THEN
    UNDISCH_THEN
     `!i k. 1 <= i /\ i <= 6 /\ 1 <= k /\ k <= 6 /\ (y:num->V) i = y k
            ==> i = k`
     (STRIP_ASSUME_TAC o MATCH_MP SLICE_DISTINCT) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit B (ring_of_num B 2) /\ ring_unit B ((h:A->B) a) /\
      h xi IN ring_carrier B /\ h a IN ring_carrier B /\
      h (ring_pow r a 2) IN ring_carrier B /\
      ring_inv B (ring_of_num B 2) IN ring_carrier B /\
      ring_mul B (ring_of_num B 2) (ring_inv B (ring_of_num B 2)) = ring_1 B /\
      j SUBSET jacobson_radical B`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `B:B ring`; `h:A->B`; `ring_of_num
         (r:A ring) 2`]
        RING_UNIT_HOMOMORPHIC_IMAGE) THEN
      MP_TAC(ISPECL [`r:A ring`; `B:B ring`; `h:A->B`; `a:A`]
        RING_UNIT_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN SLICE_HOM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      SLICE_HOM_SIMP_TAC[RING_INV; RING_OF_NUM; RING_MUL_RINV; RING_POW;
                         ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add B a11 a22 = ring_add B (ring_1 B) ((h:A->B) xi) /\
      ring_sub B (ring_mul B a11 a22) (ring_mul B a12 a21) = h xi /\
      ring_sub B (ring_mul B b11 b22) (ring_mul B b12 b21) =
      h (ring_pow r a 2) /\
      ring_add B (ring_mul B a11 b11) (ring_mul B a12 b21) =
      ring_add B (ring_mul B b11 a11) (ring_mul B b12 a21) /\
      ring_add B (ring_mul B a11 b12) (ring_mul B a12 b22) =
      ring_add B (ring_mul B b11 a12) (ring_mul B b12 a22) /\
      ring_add B (ring_mul B a21 b11) (ring_mul B a22 b21) =
      ring_add B (ring_mul B b21 a11) (ring_mul B b22 a21)`
    STRIP_ASSUME_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun t -> try fst(dest_const t) = "ring_mat2"
                                 with Failure _ -> false)) (concl th)))) THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2;
                   RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "ring_mat2"
                               with Failure _ -> false)) (concl th)))) THEN
    SUBGOAL_THEN `ring_sub (B:B ring) a11 a22 IN
        (j:B->bool) /\ ring_sub B b11 b22 IN j`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`B:B ring`; `a11:B`; `a22:B`; `ring_1 B:B`]
          SLICE_UNIV_RING1);
        MP_TAC(ISPECL [`B:B ring`; `b11:B`; `b22:B`; `(h:A->B) a`]
          SLICE_UNIV_RING1)] THEN
      ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(powser_ring r s,B)
        (powser_extend (r,B) j (h:A->B) (x:V->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!c. c IN ring_carrier r
           ==> powser_extend (r,B) j (h:A->B) (x:V->B)
               (poly_const r c) = h c) /\
      (!v. v IN s ==> powser_extend (r,B) j h x (poly_var r v) = x v)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `B:B ring`; `j:B->bool`; `h:A->B`;
                       `s:V->bool`; `x:V->B`; `c:A`] POWSER_EXTEND_CONST);
        MP_TAC(ISPECL [`r:A ring`; `B:B ring`; `j:B->bool`; `h:A->B`;
                       `s:V->bool`; `x:V->B`; `v:V`] POWSER_EXTEND_VAR)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `B:B ring`; `j:B->bool`; `h:A->B`; `s:V->bool`;
                   `ring_pow r (a:A) 2`; `a:A`; `y:num->V`; `x:V->B`]
      SLICE_TRACE_EXTEND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `ring_pow r (a:A) 2`; `a:A`;
                   `y:num->V`] SLICE_TRACE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_div (B:B ring)
        (powser_extend (r,B) j (h:A->B) (x:V->B)
          (slice_trace r (ring_pow r a 2) a y)) (ring_of_num B 2) =
      ring_div B (ring_add B b11 b22) (ring_of_num B 2)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SLICE_SQRT_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`B:B ring`; `j:B->bool`; `(h:A->B) a`] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_div] THEN
      MP_TAC(ISPECL [`B:B ring`; `b11:B`; `b12:B`; `b21:B`; `b22:B`;
                     `(h:A->B)(ring_pow (r:A ring) (a:A) 2)`;
                     `ring_inv (B:B ring) (ring_of_num B 2)`]
        SLICE_UNIV_RING3) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SLICE_HOM_SIMP_TAC[RING_MUL; RING_ADD; RING_SUB; RING_INV; RING_OF_NUM;
        SLICE_UNIV_RING2; SLICE_UNIV_RING9; IN_RING_IDEAL_RMUL;
        IN_RING_IDEAL_ADD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `powser_extend (r,B) j (h:A->B) (x:V->B)
        (slice_trace r (ring_pow r a 2) a y) = ring_add B b11 b22`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SLICE_UNIV_RING10 THEN
      MAP_EVERY EXISTS_TAC
       [`B:B ring`; `ring_inv (B:B ring) (ring_of_num B 2)`] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ring_div] THEN
      ASM_REWRITE_TAC[] THEN SLICE_HOM_SIMP_TAC[RING_ADD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN slice_relations r xi y
          ==> powser_extend (r,B) j (h:A->B) (x:V->B) p = ring_0 B`
    ASSUME_TAC THENL
     [REWRITE_TAC[slice_relations; FORALL_IN_INSERT; NOT_IN_EMPTY;
         POLY_SUB] THEN
      REWRITE_TAC(map (GSYM o ISPECL [`r:A ring`; `s:V->bool`])
                      (tl(CONJUNCTS POWSER_RING))) THEN
      REWRITE_TAC[GSYM ring_sub; ring_div; RING_POW_2] THEN
      SLICE_HOM_SIMP_TAC[RING_SUB_EQ_0; RING_POW_2; RING_ADD; RING_MUL;
        RING_SUB; RING_INV; RING_1; RING_OF_NUM; RING_POW; POWSER_VAR;
        POWSER_CONST; RING_DIV] THEN
      SUBGOAL_THEN
       `ring_sub r (ring_1 r) xi IN ring_carrier r /\
        ring_inv r (ring_of_num r 2) IN ring_carrier r /\
        ring_mul r (ring_sub r (ring_1 r) xi)
          (ring_inv r (ring_of_num (r:A ring) 2)) IN ring_carrier r /\
        ring_sub (B:B ring) a11 a22 IN ring_carrier B /\
        ring_sub B b11 b22 IN ring_carrier B /\
        ring_mul B (ring_sub B a11 a22) (ring_inv B (ring_of_num B 2)) IN
        ring_carrier B /\
        ring_mul B (ring_sub B b11 b22) (ring_inv B (ring_of_num B 2)) IN
        ring_carrier B`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_MUL; RING_SUB; RING_1; RING_INV; RING_OF_NUM];
        ALL_TAC] THEN
      SLICE_HOM_SIMP_TAC[RING_SUB_EQ_0; RING_ADD; RING_MUL; RING_SUB; RING_INV;
        RING_1; RING_OF_NUM] THEN
      SLICE_HOM_SIMP_TAC[RING_SUB_EQ_0; RING_ADD; RING_MUL; RING_SUB; RING_INV;
        RING_1; RING_OF_NUM; RING_POW; POWSER_VAR; POWSER_CONST] THEN
      MP_TAC(ISPECL [`B:B ring`; `a11:B`; `a12:B`; `a21:B`; `a22:B`; `b11:B`;
                     `b12:B`; `b21:B`; `b22:B`; `(h:A->B) xi`;
                     `ring_inv (B:B ring) (ring_of_num B 2)`]
        SLICE_UNIV_RING4) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC RING_SUB_REFL THEN
      ASM_MESON_TAC[RING_MUL; RING_SUB; RING_1; RING_INV; RING_OF_NUM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`Q:C ring`; `q:((V->num)->A)->C`; `kk:C->B`] THEN
      STRIP_TAC THEN
      REWRITE_TAC[slice_sigma; slice_phi; SLICE_MAT2_MAP; RING_MAT2_EQ;
        ring_div] THEN
      SUBGOAL_THEN
       `!p. p IN ring_carrier(powser_ring r s)
            ==> (q:((V->num)->A)->C) p IN ring_carrier Q`
      ASSUME_TAC THENL [SLICE_HOM_MESON_TAC[]; ALL_TAC] THEN
      SLICE_HOM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_INV; RING_1;
        RING_OF_NUM; POWSER_VAR; POWSER_CONST] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `(q:((V->num)->A)->C) (poly_const r xi) IN ring_carrier Q /\
          q (poly_var r (y 1)) IN ring_carrier Q`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
            ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR]);
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`Q:C ring`; `B:B ring`; `kk:C->B`;
          `(q:((V->num)->A)->C) (poly_const r xi)`;
          `(q:((V->num)->A)->C) (poly_var r (y 1))`] SLICE_UNIV_HOM_HALF) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[];
            DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
        SUBGOAL_THEN
         `(kk:C->B) ((q:((V->num)->A)->C) (poly_const r xi)) = (h:A->B) xi /\
          kk (q (poly_var r (y 1))) =
          ring_mul (B:B ring) (ring_sub B a11 a22)
            (ring_inv B (ring_of_num B 2))`
        (fun th -> REWRITE_TAC[th]) THENL
         [ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR]; ALL_TAC] THEN
        MP_TAC(ISPECL [`B:B ring`; `a11:B`; `a22:B`;
                       `ring_add (B:B ring) (ring_1 B) ((h:A->B) xi)`;
                       `ring_inv (B:B ring)
                           (ring_of_num B 2)`] SLICE_UNIV_RING5) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_1]; REWRITE_TAC[]];
        MP_TAC(ISPECL [`B:B ring`; `b11:B`; `b22:B`; `ring_add
           (B:B ring) b11 b22`;
                       `ring_inv (B:B ring)
                           (ring_of_num B 2)`] SLICE_UNIV_RING5) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; REWRITE_TAC[]]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`Q:C ring`; `q:((V->num)->A)->C`; `k':C->B`] THEN
    REWRITE_TAC[slice_sigma; slice_phi; SLICE_MAT2_MAP; RING_MAT2_EQ;
      ring_div] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(powser_ring r s)
          ==> (q:((V->num)->A)->C) p IN ring_carrier Q`
    ASSUME_TAC THENL [SLICE_HOM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(q:((V->num)->A)->C) (poly_const r xi) IN ring_carrier Q /\
      q (poly_var r (y 1)) IN ring_carrier Q /\
      q (poly_var r (y 4)) IN ring_carrier Q /\
      q (slice_trace r (ring_pow r a 2) a y) IN ring_carrier Q`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
        ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(k':C->B) ((q:((V->num)->A)->C) (poly_const r xi)) = (h:A->B) xi`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(k':C->B) ((q:((V->num)->A)->C) (poly_var r (y 1))) IN
      ring_carrier (B:B ring) /\
      k' (q (poly_var r (y 4))) IN ring_carrier B /\
      k' (q (slice_trace r (ring_pow r a 2) a y)) IN ring_carrier B`
    STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN SLICE_HOM_MESON_TAC[];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`Q:C ring`; `B:B ring`; `k':C->B`;
                   `(q:((V->num)->A)->C) (poly_const r xi)`;
                   `(q:((V->num)->A)->C) (poly_var r (y 1))`]
      SLICE_UNIV_HOM_HALF) THEN
    MP_TAC(ISPECL [`Q:C ring`; `B:B ring`; `k':C->B`;
                   `(q:((V->num)->A)->C) (slice_trace r (ring_pow r a 2) a y)`;
                   `(q:((V->num)->A)->C) (poly_var r (y 4))`]
      SLICE_UNIV_HOM_HALF2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
    DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
    MP_TAC(ISPECL [`B:B ring`; `a11:B`; `a22:B`;
                   `ring_add (B:B ring) (ring_1 B) ((h:A->B) xi)`;
                   `ring_inv (B:B ring) (ring_of_num B 2)`;
                   `(k':C->B) ((q:((V->num)->A)->C) (poly_var r (y 1)))`]
      SLICE_UNIV_RING6) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_1]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`B:B ring`; `b11:B`; `b22:B`;
                   `(k':C->B) ((q:((V->num)->A)->C)
                      (slice_trace r (ring_pow r a 2) a y))`;
                   `ring_inv (B:B ring) (ring_of_num B 2)`;
                   `(k':C->B) ((q:((V->num)->A)->C) (poly_var r (y 4)))`]
      SLICE_UNIV_RING8) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
    MP_TAC(ISPECL [`B:B ring`; `b11:B`; `b22:B`; `ring_add (B:B ring) b11 b22`;
                   `ring_inv (B:B ring) (ring_of_num B 2)`;
                   `(k':C->B) ((q:((V->num)->A)->C) (poly_var r (y 4)))`]
      SLICE_UNIV_RING6) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[]);;
