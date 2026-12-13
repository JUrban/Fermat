(* ========================================================================= *)
(* Complete Noetherian local rings and finite algebras over them.            *)
(*                                                                           *)
(* Complete Noetherian local rings (Matsumura, sections 8 and 29; Eisenbud,  *)
(* chapter 7): the complete form of Nakayama's lemma                         *)
(* (MODULE_NAKAYAMA_COMPLETE), power series rings over complete rings        *)
(* (ADICALLY_COMPLETE_POWSER_RING), evaluation of power series and the       *)
(* surjection theorem (POWSER_EXTEND_SURJECTIVE). These are the setting for  *)
(* deformation theory, whose rings are quotients of O[[x_1,...,x_n]].        *)
(*                                                                           *)
(* Finite algebras over complete local rings: a finite algebra over a        *)
(* j-adically complete Noetherian ring is complete for the extended ideal    *)
(* (ADICALLY_COMPLETE_FINITE_ALGEBRA, Eisenbud 7.2a), idempotents lift, and  *)
(* a finite algebra over a complete local Noetherian ring is the product of  *)
(* its localizations at its maximal ideals                                   *)
(* (FINITE_ALGEBRA_COMPLETE_LOCAL_PRODUCT, Eisenbud 7.6), the step T = prod  *)
(* T_m for Hecke algebras.                                                   *)
(* ========================================================================= *)

needs "Algebra/completion.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/artinian.ml";;

(* ------------------------------------------------------------------------- *)
(* Complete Noetherian local rings: the complete form of Nakayama's lemma,   *)
(* power series rings over complete rings, evaluation of power series and    *)
(* the surjection theorem for complete local rings (Matsumura sections 8 and *)
(* 29, Eisenbud chapter 7). These are the setting for deformation theory,    *)
(* where the rings are quotients of O[[x_1,...,x_n]].                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The complete form of Nakayama's lemma (Matsumura 8.4): if r is j-adically *)
(* complete, M is separated (the j^n M meet in 0) and M = N + jM for the     *)
(* span N of a finite s, then M = N. M need not be finitely generated. Each  *)
(* x in j^n M is a combination of s with coefficients in j^n plus an element *)
(* of j^(n+1) M (MODULE_IDEAL_POW_SPAN_STEP, completion.ml), so the partial  *)
(* sums of the coefficients converge in r, and x minus the limit combination *)
(* lies in every j^n M. A form for kernels: for a ring map th from a         *)
(* Noetherian local ring P with maximal ideal L, an ideal K inside ker th    *)
(* and wc in L, if th(wc q) = 0 only for th q = 0 and ker th SUBSET K + L    *)
(* ker th + (wc), then ker th SUBSET K (NAKAYAMA_KERNEL_TORSION_FREE_LIFT).  *)
(* ------------------------------------------------------------------------- *)

let MODULE_NAKAYAMA_COMPLETE = prove
 (`!r G (e:A->B->B) j s.
        module r (G,e) /\ ring_ideal r j /\ adically_complete r j /\
        INTERS {module_ideal_pow r (G,e) j n | n IN (:num)} = {group_id G} /\
        FINITE s /\ s SUBSET group_carrier G /\
        group_setmul G (module_span r (G,e) s)
                       (module_ideal_product r (G,e) j (group_carrier G)) =
        group_carrier G
        ==> module_span r (G,e) s = group_carrier G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                 `s:B->bool`] MODULE_IDEAL_POW_SPAN_STEP) THEN
  ASM_REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->B->B->A`
   (X_CHOOSE_THEN `y:num->B->B` (LABEL_TAC "step"))) THEN
  SUBGOAL_THEN
   `!n. module_ideal_pow r (G,e) j n SUBSET group_carrier G /\
        submodule r (G,e:A->B->B) (module_ideal_pow r (G,e) j n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`;
                   `n:num`] MODULE_IDEAL_POW_SUBSET) THEN
    ASM_SIMP_TAC[FST; SUBMODULE_MODULE_IDEAL_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`x:B`; `\(w:B) (n:num). (y:num->B->B) n w`]
    num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. (t:num->B) n IN module_ideal_pow r (G,e:A->B->B) j n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[MODULE_IDEAL_POW_0; FST] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:B. ring_0 r:A`;
                 `\(d:B->A) (n:num) (z:B).
                    ring_add r (d z) ((c:num->B->B->A) n (t n) z)`]
    num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->B->A`
   (STRIP_ASSUME_TAC o REWRITE_RULE[FUN_EQ_THM])) THEN
  SUBGOAL_THEN
   `!n z. (c:num->B->B->A) n (t n) z IN ideal_pow r j n /\
          c n (t n) z IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC(MESON[]
     `(p ==> q) /\ p ==> p /\ q`) THEN
    CONJ_TAC THENL
     [MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
      USE_THEN "step" (MP_TAC o SPECL [`n:num`; `(t:num->B) n`]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n z. (d:num->B->A) n z IN ring_carrier r` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[RING_0; RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_mul G (group_sum G s (\z. (e:A->B->B) (d n z) z))
                    ((t:num->B) n) = x`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_sum G s (\z. (e:A->B->B) (ring_0 r) z) =
                    group_id G` SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS `group_sum (G:B group) s (\z:B. group_id G)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SMT_TAC[MODULE_0_SMUL; SUBSET];
          REWRITE_TAC[GROUP_SUM_ID]];
        ASM_SIMP_TAC[GROUP_MUL_LID]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    USE_THEN "step" (MP_TAC o SPECL [`n:num`; `(t:num->B) n`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                   `(d:num->B->A) n`; `(c:num->B->B->A) n (t n)`]
      MODULE_GROUP_SUM_SMUL_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    ASM_SMT_TAC[GROUP_SUM; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a:B->A. !z. a z IN ring_carrier r /\
                 !n. ring_sub r (a z) (d n z) IN ideal_pow r j n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `z:B` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\n. (d:num->B->A) n z`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    ASM_SIMP_TAC[RING_RULE `ring_sub r (ring_add r a b) a = b:A`];
    ALL_TAC] THEN
  ABBREV_TAC `w = group_sum G s (\z. (e:A->B->B) (a z) z)` THEN
  SUBGOAL_THEN
   `(w:B) IN module_span r (G,e:A->B->B) s /\ w IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[] `(p ==> q) /\ p ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `module_span r (G,e:A->B->B) s`] SUBMODULE_CLOSED) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN STRIP_TAC THEN
    EXPAND_TAC "w" THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPEC
     `\x:B. x IN module_span r (G,e:A->B->B) s` GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_MODULE_SPAN_SUPERSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?k. k IN module_ideal_pow r (G,e:A->B->B) j n /\
            group_mul G w k = (x:B)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    EXISTS_TAC
     `group_mul G (group_sum G s
        (\z. (e:A->B->B) (ring_sub r ((d:num->B->A) n z) (a z)) z))
        ((t:num->B) n)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                     `module_ideal_pow r (G,e:A->B->B) j n`]
        SUBMODULE_CLOSED) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[] (ISPEC
       `\x:B. x IN module_ideal_pow r (G,e:A->B->B) j n`
       GROUP_SUM_CLOSED)) THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
      REWRITE_TAC[module_ideal_pow; FST] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[SUBSET]] THEN
      MP_TAC(ISPECL [`r:A ring`; `(a:B->A) z`; `(d:num->B->A) n z`]
        RING_NEG_SUB) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV
      [SYM(SPEC `n:num` th)]) o check (fun th ->
        can (term_match [] `!n:num. group_mul G (a n) (b n) = x:B`)
            (concl th))) THEN
    SUBGOAL_THEN
     `group_sum G s (\z. (e:A->B->B) ((d:num->B->A) n z) z) =
      group_mul G w (group_sum G s (\z. e (ring_sub r (d n z) (a z)) z))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                     `a:B->A`; `\z. ring_sub r ((d:num->B->A) n z) (a z)`]
        MODULE_GROUP_SUM_SMUL_ADD) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN
      ASM_SIMP_TAC[RING_RULE `ring_add r a (ring_sub r d a) = d:A`];
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SMT_TAC[GROUP_SUM; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (group_inv G w) x = group_id (G:B group)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `INTERS {f n | n IN (:num)} = {a:B}
      ==> !y. (!n. y IN f n) ==> y = a`)) THEN
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `k:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM)) o SPEC `n:num`) THEN
    SUBGOAL_THEN `(k:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `x:B = w` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`G:B group`; `group_inv G w:B`; `x:B`]
    GROUP_LINV_UNIQUE) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV]);;

let NAKAYAMA_KERNEL_TORSION_FREE_LIFT = prove
 (`!(P:A ring) (t:B ring) th L K wc.
        local_ring P /\ noetherian_ring P /\ maximal_ideal P L /\
        wc IN L /\ ring_homomorphism(P,t) th /\
        ring_ideal P K /\ K SUBSET ring_kernel(P,t) th /\
        (!q. q IN ring_carrier P /\ th(ring_mul P wc q) = ring_0 t
             ==> th q = ring_0 t) /\
        ring_kernel(P,t) th SUBSET
        ring_setadd P (ring_setadd P K (ideal_prod P L (ring_kernel(P,t) th)))
                      (ideal_generated P {wc})
        ==> ring_kernel(P,t) th SUBSET K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `JT = ring_kernel(P,t) (th:A->B)` THEN
  SUBGOAL_THEN `ring_ideal P (JT:A->bool) /\ ring_ideal P (L:A->bool) /\
                (wc:A) IN ring_carrier P`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "JT" THEN ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ideal_prod P L (JT:A->bool) SUBSET JT` ASSUME_TAC THENL
   [MATCH_MP_TAC IDEAL_PROD_SUBSET_RIGHT THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC NAKAYAMA_LEMMA_LOCAL THEN
  MAP_EVERY EXISTS_TAC [`P:A ring`; `L:A->bool`] THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[noetherian_ring]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier P` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?k y q. (k:A) IN K /\ y IN ideal_prod P L JT /\ q IN ring_carrier P /\
            x = ring_add P (ring_add P k y) (ring_mul P wc q)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o REWRITE_RULE[SUBSET] o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_setadd")) (concl th))) THEN
    ASM_REWRITE_TAC[ring_setadd; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(k:A) IN ring_carrier P /\ (y:A) IN ring_carrier P /\
    ring_mul P wc q IN ring_carrier P`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_PROD; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul P wc (q:A) IN JT` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul P wc (q:A) = ring_sub P x (ring_add P k y)`
    SUBST1_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
      UNDISCH_TAC `(k:A) IN ring_carrier P` THEN
      UNDISCH_TAC `(y:A) IN ring_carrier P` THEN
      UNDISCH_TAC `ring_mul P wc (q:A) IN ring_carrier P` THEN
      SPEC_TAC(`ring_mul P wc (q:A)`,`z:A`) THEN GEN_TAC THEN
      CONV_TAC RING_RULE;
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:A) IN JT` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul P wc (q:A) IN JT` THEN EXPAND_TAC "JT" THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_setadd; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`k:A`; `ring_add P y (ring_mul P wc (q:A))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_PROD] THEN
    MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    UNDISCH_TAC `(k:A) IN ring_carrier P` THEN
    UNDISCH_TAC `(y:A) IN ring_carrier P` THEN
    UNDISCH_TAC `ring_mul P wc (q:A) IN ring_carrier P` THEN
    SPEC_TAC(`ring_mul P wc (q:A)`,`z:A`) THEN GEN_TAC THEN
    CONV_TAC RING_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Power series over a complete ring. For finitely many variables the powers *)
(* of J, the series whose constant term lies in j (so J = (j, x)), are       *)
(* described coefficientwise: p IN J^n iff each coefficient p m is in the    *)
(* power j^(n - deg m) (IDEAL_POW_POWSER_RING), using that each series is    *)
(* its constant term plus a combination of the variables                     *)
(* (POWSER_DECOMPOSITION_VARS). Hence if r is j-adically complete then       *)
(* r[[s]] is J-adically complete (Matsumura Ex. 8.6, there for one           *)
(* variable), and r[[s]] is complete for its maximal ideal when r is a       *)
(* complete local ring.                                                      *)
(* ------------------------------------------------------------------------- *)

let POWSER_MUL_COEFF_IDEAL_POW = prove
 (`!r (s:V->bool) (j:A->bool) a b p q.
        ring_ideal r j /\
        p IN ring_carrier(powser_ring r s) /\
        q IN ring_carrier(powser_ring r s) /\
        (!m. p m IN ideal_pow r j (a - monomial_deg m)) /\
        (!m. q m IN ideal_pow r j (b - monomial_deg m))
        ==> !m. poly_mul r p q m IN ideal_pow r j ((a + b) - monomial_deg m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:V->num. (p:(V->num)->A) m IN ring_carrier r /\
               (q:(V->num)->A) m IN ring_carrier r /\
               (~monomial (:V) m ==> p m = ring_0 r /\ q m = ring_0 r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:V->num` THEN
    UNDISCH_TAC
     `(p:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
    UNDISCH_TAC
     `(q:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
    REWRITE_TAC[monomial; SUBSET_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[poly_mul] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `monomial (:V) (m1:V->num)` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_MUL_LZERO; IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW]] THEN
  ASM_CASES_TAC `monomial (:V) (m2:V->num)` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_MUL_RZERO; IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW]] THEN
  ASM_SIMP_TAC[MONOMIAL_DEG_MUL] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`;
    `(a + b) - (monomial_deg(m1:V->num) + monomial_deg(m2:V->num))`;
    `(a - monomial_deg(m1:V->num)) + (b - monomial_deg(m2:V->num))`]
    IDEAL_POW_ANTIMONO) THEN
  ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET;
               ARITH_RULE `(a + b) - (c + d) <= (a - c) + (b - d:num)`] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IDEAL_POW_ADD; RING_IDEAL_IMP_SUBSET] THEN
  MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_REWRITE_TAC[]);;

let RING_IDEAL_POWSER_COEFF_IDEAL_POW = prove
 (`!r (s:V->bool) (j:A->bool) n.
        ring_ideal r j
        ==> ring_ideal (powser_ring r s)
             {p | p IN ring_carrier(powser_ring r s) /\
                  !m. p m IN ideal_pow r j (n - monomial_deg m)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
  REWRITE_TAC[CONJUNCT2 POWSER_RING; poly_0; poly_const; poly_neg;
              poly_add; COND_ID] THEN
  SIMP_TAC[IN_RING_IDEAL_0; IN_RING_IDEAL_NEG; IN_RING_IDEAL_ADD;
           RING_IDEAL_IDEAL_POW] THEN
  MAP_EVERY X_GEN_TAC [`x:(V->num)->A`; `y:(V->num)->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `j:A->bool`; `0`; `n:num`;
                 `x:(V->num)->A`; `y:(V->num)->A`]
    POWSER_MUL_COEFF_IDEAL_POW) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; SUB_0; IDEAL_POW_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `(x:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
  REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN SIMP_TAC[]);;

let POWSER_COEFF_IDEAL_POW_1 = prove
 (`!r (s:V->bool) (j:A->bool).
        ring_ideal r j
        ==> {p | p IN ring_carrier(powser_ring r s) /\ p monomial_1 IN j} =
            {p | p IN ring_carrier(powser_ring r s) /\
                 !m. p m IN ideal_pow r j (1 - monomial_deg m)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `p:(V->num)->A` THEN
  ASM_CASES_TAC
   `(p:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `m:V->num`;
    DISCH_THEN(MP_TAC o SPEC `monomial_1:V->num`) THEN
    ASM_SIMP_TAC[MONOMIAL_DEG_1; SUB_0; IDEAL_POW_1]] THEN
  ASM_CASES_TAC `m:V->num = monomial_1` THEN
  ASM_SIMP_TAC[MONOMIAL_DEG_1; SUB_0; IDEAL_POW_1] THEN
  UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
  REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_CASES_TAC `monomial (:V) (m:V->num)` THENL
   [SUBGOAL_THEN `1 - monomial_deg (m:V->num) = 0` SUBST1_TAC THENL
     [MP_TAC(ISPEC `m:V->num` MONOMIAL_DEG_EQ_0_ALT) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_REWRITE_TAC[IDEAL_POW_0]];
    SUBGOAL_THEN `(p:(V->num)->A) m = ring_0 r` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `~monomial (:V) (m:V->num)` THEN
      REWRITE_TAC[monomial; SUBSET_UNIV] THEN SIMP_TAC[];
      MESON_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW]]]);;

let POWSER_DECOMPOSITION_VARS = prove
 (`!(r:A ring) (s:V->bool) p.
        FINITE s /\ p IN ring_carrier(powser_ring r s)
        ==> ?q. (!v. q v IN ring_carrier(powser_ring r s)) /\
                (!v m. q v m = ring_0 r \/
                       q v m = p(monomial_mul m (monomial_var v))) /\
                p = ring_add (powser_ring r s) (poly_const r (p monomial_1))
                     (ring_sum (powser_ring r s) s
                       (\v. ring_mul (powser_ring r s) (poly_var r v) (q v)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:V->num. (p:(V->num)->A) m IN ring_carrier r /\
               (~monomial s m ==> p m = ring_0 r)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(p:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `ch = \m:V->num. @w. w IN monomial_vars m` THEN
  SUBGOAL_THEN `!m:V->num. ~(m = monomial_1) ==> ch m IN monomial_vars m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN EXPAND_TAC "ch" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    ASM_REWRITE_TAC[MEMBER_NOT_EMPTY; MONOMIAL_VARS_EQ_EMPTY];
    ALL_TAC] THEN
  ABBREV_TAC `q = \(v:V) (m:V->num).
     if ch(monomial_mul m (monomial_var v)) = v
     then (p:(V->num)->A)(monomial_mul m (monomial_var v)) else ring_0 r` THEN
  SUBGOAL_THEN `!v m. (q:V->(V->num)->A) v m =
     if ch(monomial_mul m (monomial_var v)) = v
     then p(monomial_mul m (monomial_var v)) else ring_0 r` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `q:V->(V->num)->A` THEN
  SUBGOAL_THEN `!v:V. (q:V->(V->num)->A) v IN ring_carrier(powser_ring r s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:V` THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `m:V->num` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
    ASM_SMT_TAC[MONOMIAL_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:V. v IN s ==> ring_mul (powser_ring r s) (poly_var r v)
                       ((q:V->(V->num)->A) v) IN
                     ring_carrier(powser_ring r s)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_REWRITE_TAC[POWSER_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:V. ring_powerseries r ((q:V->(V->num)->A) v)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `!v:V. (q:V->(V->num)->A) v IN ring_carrier(powser_ring r s)` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_SUM] THEN
  REWRITE_TAC[CONJUNCT2 POWSER_RING; poly_add] THEN
  ASM_SIMP_TAC[POWSER_VAR_MUL] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[poly_const] THEN
  SUBGOAL_THEN
   `!v:V. v IN s
          ==> (if monomial_divides (monomial_var v) m
               then if ch (monomial_mul (monomial_div m (monomial_var v))
                                        (monomial_var v)) = v
                    then (p:(V->num)->A)
                          (monomial_mul (monomial_div m (monomial_var v))
                                        (monomial_var v))
                    else ring_0 r
               else ring_0 r) =
              (if v = ch m
               then if monomial_divides (monomial_var(ch m)) m
                    then p m else ring_0 r
               else ring_0 r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    ASM_CASES_TAC `monomial_divides (monomial_var(v:V)) m` THEN
    ASM_SIMP_TAC[MONOMIAL_DIV_RMUL] THEN
    REWRITE_TAC[ISPECL [`(ch:(V->num)->V) m`; `v:V`] EQ_SYM_EQ] THEN
    ASM_CASES_TAC `v:V = ch(m:V->num)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_EQ] THEN REWRITE_TAC[RING_SUM_DELTA] THEN
  ASM_CASES_TAC `m:V->num = monomial_1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[MONOMIAL_VAR_DIVIDES; MONOMIAL_VARS_1; NOT_IN_EMPTY;
                COND_ID] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `monomial (s:V->bool) m` THENL
   [SUBGOAL_THEN `(ch:(V->num)->V) m IN s /\
                  monomial_divides (monomial_var(ch m)) m`
     STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MONOMIAL_VAR_DIVIDES] THEN
      UNDISCH_TAC `monomial (s:V->bool) m` THEN REWRITE_TAC[monomial] THEN
      ASM_SMT_TAC[SUBSET];
      ASM_SIMP_TAC[RING_ADD_LZERO]];
    ASM_SIMP_TAC[COND_ID; RING_ADD_LZERO; RING_0]]);;

let IDEAL_POW_POWSER_RING = prove
 (`!r (s:V->bool) (j:A->bool) n.
        ring_ideal r j /\ FINITE s
        ==> ideal_pow (powser_ring r s)
             {p | p IN ring_carrier(powser_ring r s) /\ p monomial_1 IN j} n =
            {p | p IN ring_carrier(powser_ring r s) /\
                 !m. p m IN ideal_pow r j (n - monomial_deg m)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (powser_ring (r:A ring) (s:V->bool))
     {p | p IN ring_carrier(powser_ring r s) /\ p monomial_1 IN j} /\
    IMAGE (poly_const r) j SUBSET
     {p | p IN ring_carrier(powser_ring r (s:V->bool)) /\
          p monomial_1 IN j}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_COEFF_IDEAL_POW_1;
                 RING_IDEAL_POWSER_COEFF_IDEAL_POW] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; POWSER_CONST] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    X_GEN_TAC `m:V->num` THEN REWRITE_TAC[poly_const] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[MONOMIAL_DEG_1; SUB_0; IDEAL_POW_1] THEN
    ASM_SIMP_TAC[IDEAL_POW_1] THEN
    MESON_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[IDEAL_POW_0; SUB_0] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `p:(V->num)->A` THEN
    EQ_TAC THEN SIMP_TAC[] THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IDEAL_POW_SUC] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_PROD_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_POWSER_COEFF_IDEAL_POW] THEN
    ASM_SIMP_TAC[POWSER_COEFF_IDEAL_POW_1] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:(V->num)->A`; `b:(V->num)->A`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN REWRITE_TAC[CONJUNCT2 POWSER_RING] THEN
    REWRITE_TAC[ARITH_RULE `SUC n = 1 + n`] THEN
    MATCH_MP_TAC POWSER_MUL_COEFF_IDEAL_POW THEN EXISTS_TAC `s:V->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV)
   [IN_ELIM_THM] THEN X_GEN_TAC `p:(V->num)->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:V->num. (p:(V->num)->A) m IN ring_carrier r /\
               (~monomial s m ==> p m = ring_0 r)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(p:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `p:(V->num)->A`]
    POWSER_DECOMPOSITION_VARS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:V->(V->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_PROD] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `powser_ring (r:A ring) (s:V->bool)`;
                   `poly_const r:A->(V->num)->A`; `j:A->bool`;
                   `{p | p IN ring_carrier(powser_ring (r:A ring) (s:V->bool))
                         /\ p monomial_1 IN (j:A->bool)}`; `SUC n`]
      IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN
    REWRITE_TAC[IDEAL_POW_SUC] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM IDEAL_POW_SUC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `monomial_1:V->num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `SUC n`)) (concl th))) THEN
    REWRITE_TAC[MONOMIAL_DEG_1; SUB_0];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN REWRITE_TAC[RING_IDEAL_IDEAL_PROD] THEN
  X_GEN_TAC `v:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
  ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[poly_var] THEN
    SUBGOAL_THEN `~(monomial_1 = monomial_var(v:V))`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[monomial_1; monomial_var; FUN_EQ_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `v:V`) THEN ARITH_TAC;
      ASM_SMT_TAC[IN_RING_IDEAL_0]];
    ALL_TAC] THEN
  X_GEN_TAC `m:V->num` THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o SPECL [`v:V`; `m:V->num`]) THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW] THEN
  ASM_CASES_TAC `monomial (:V) (m:V->num)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `monomial_mul m (monomial_var(v:V))` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `SUC n`)) (concl th))) THEN
    SUBGOAL_THEN `monomial (:V) (monomial_var(v:V))` ASSUME_TAC THENL
     [REWRITE_TAC[monomial; MONOMIAL_VARS_VAR; FINITE_SING; SUBSET_UNIV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MONOMIAL_DEG_MUL; MONOMIAL_DEG_VAR] THEN
    REWRITE_TAC[ARITH_RULE `SUC n - (d + 1) = n - d`];
    SUBGOAL_THEN
     `(p:(V->num)->A) (monomial_mul m (monomial_var v)) = ring_0 r`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o SPEC
        `monomial_mul m (monomial_var(v:V))`) THEN
      REWRITE_TAC[MONOMIAL_MUL] THEN
      UNDISCH_TAC `~monomial (:V) (m:V->num)` THEN
      REWRITE_TAC[monomial; SUBSET_UNIV] THEN SIMP_TAC[];
      ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW]]]);;

let ADICALLY_COMPLETE_POWSER_RING = prove
 (`!r (s:V->bool) (j:A->bool).
        ring_ideal r j /\ adically_complete r j /\ FINITE s
        ==> adically_complete (powser_ring r s)
             {p | p IN ring_carrier(powser_ring r s) /\ p monomial_1 IN j}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep") (LABEL_TAC "cauchy")) THEN
  SUBGOAL_THEN
   `ring_ideal (powser_ring r s)
     {p | p IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
          p monomial_1 IN j}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_COEFF_IDEAL_POW_1;
                 RING_IDEAL_POWSER_COEFF_IDEAL_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADICALLY_COMPLETE; IDEAL_POW_POWSER_RING] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:(V->num)->A` THEN STRIP_TAC THEN
    REWRITE_TAC[CONJUNCT2 POWSER_RING; poly_0; poly_const; COND_ID] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
    REWRITE_TAC[] THEN REMOVE_THEN "sep" MATCH_MP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(a:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
      SIMP_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM];
      X_GEN_TAC `k:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:V->num` o CONJUNCT2 o
        SPEC `k + monomial_deg(m:V->num)`) THEN
      SIMP_TAC[ADD_SUB]];
    ALL_TAC] THEN
  X_GEN_TAC `u:num->(V->num)->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n m. (u:num->(V->num)->A) n m IN ring_carrier r /\
          (~monomial s m ==> u n m = ring_0 r)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `!n. (u:num->(V->num)->A) n IN
                       ring_carrier(powser_ring r (s:V->bool))`) THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n m. ring_sub r ((u:num->(V->num)->A) (SUC n) m) (u n m) IN
          ideal_pow r j (n - monomial_deg m)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:V->num` o CONJUNCT2 o SPEC `n:num` o
      check (can (find_term ((=) `SUC n`)) o concl)) THEN
    REWRITE_TAC[el 5 (CONJUNCTS POWSER_RING_CLAUSES); poly_sub];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a:(V->num)->A. !m. a m IN ring_carrier r /\
       !k. ring_sub r (a m) (u (k + monomial_deg m) m) IN ideal_pow r j k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `m:V->num` THEN
    USE_THEN "cauchy" (MP_TAC o SPEC
     `\k. (u:num->(V->num)->A) (k + monomial_deg m) m`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`k + monomial_deg(m:V->num)`; `m:V->num`]) THEN
    REWRITE_TAC[ADD_SUB; ADD_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `a:(V->num)->A` THEN
  SUBGOAL_THEN `(a:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    USE_THEN "sep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN
    FIRST_ASSUM(MP_TAC o SPEC `k:num` o CONJUNCT2 o SPEC `m:V->num`) THEN
    SUBGOAL_THEN `(u:num->(V->num)->A) (k + monomial_deg m) m = ring_0 r`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[RING_SUB_RZERO]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[el 5 (CONJUNCTS POWSER_RING_CLAUSES); poly_sub] THEN
  X_GEN_TAC `m:V->num` THEN
  ASM_CASES_TAC `monomial_deg(m:V->num) <= n` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n - monomial_deg(m:V->num)` o CONJUNCT2 o
      SPEC `m:V->num`) THEN
    ASM_SIMP_TAC[SUB_ADD];
    SUBGOAL_THEN `n - monomial_deg(m:V->num) = 0` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[IDEAL_POW_0] THEN MATCH_MP_TAC RING_SUB THEN
    ASM_REWRITE_TAC[]]);;

let ADICALLY_COMPLETE_POWSER_RING_LOCAL = prove
 (`!r (s:V->bool).
        local_ring r /\ FINITE s /\
        adically_complete r {a:A | a IN ring_carrier r /\ ~ring_unit r a}
        ==> adically_complete (powser_ring r s)
             {p | p IN ring_carrier(powser_ring r s) /\
                  ~ring_unit (powser_ring r s) p}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{p | p IN ring_carrier(powser_ring r s) /\
         ~ring_unit (powser_ring r s) p} =
    {p | p IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
         p monomial_1 IN {a | a IN ring_carrier r /\ ~ring_unit r a}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; RING_UNIT_POWSER_RING] THEN
    GEN_REWRITE_TAC (BINDER_CONV o BINOP_CONV) [IN_ELIM_THM] THEN
    X_GEN_TAC `p:(V->num)->A` THEN
    ASM_CASES_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
    SIMP_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM];
    MATCH_MP_TAC ADICALLY_COMPLETE_POWSER_RING THEN
    ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS]]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation of power series. Let h: r -> r' be a ring homomorphism, r'     *)
(* complete for an ideal j, and x v IN j for v in a finite set s. Then       *)
(* powser_extend (r,r') j h x p is the limit of the evaluations              *)
(* (poly_extend) of the truncations of p to total degree < n: consecutive    *)
(* truncations differ by terms of degree n, which evaluate into j^n          *)
(* (POLY_EXTEND_IN_IDEAL_POW). It is a ring homomorphism on r[[s]] extending *)
(* h with x_v |-> x v and agreeing with poly_extend on polynomials, and it   *)
(* is the only homomorphism with these values: any such k maps (x)^n into    *)
(* j^n (IDEAL_POW_POWSER_RING for the zero ideal), so k p and the limit      *)
(* agree modulo every j^n. The constant term p |-> p(1) is a ring            *)
(* homomorphism r[[s]] -> r (RING_HOMOMORPHISM_POWSER_CONSTANT_TERM), and    *)
(* for finite s its kernel is the ideal (x) of the variables                 *)
(* (POWSER_RING_IDEAL_GENERATED_VARS); for r complete for m and a v in m,    *)
(* x_v |-> x_v - a v is an automorphism of r[[s]] fixing the constants, with *)
(* inverse x_v |-> x_v + a v (POWSER_RING_TRANSLATION_AUTOMORPHISM); and     *)
(* over a local ring l, a homomorphism l[[s]] -> l fixing the constants      *)
(* takes every variable into the maximal ideal                               *)
(* (POWSER_RING_POINT_VAR_IN_MAXIMAL_IDEAL). Mixed series: for DISJOINT u v, *)
(* a series p over r in the variables u UNION v with finitely many           *)
(* u-monomials m2 having p(m1 m2) <> 0 over each v-monomial m1 becomes,      *)
(* under the backward map of RING_ISOMORPHISMS_POWSER_POWSER_RING, a power   *)
(* series in v with coefficients in poly_ring r u                            *)
(* (POWSER_MIXED_IN_POWSER_POLY), and these series form a subring            *)
(* (POWSER_MIXED_SUBRING). For (R,J) adically complete, h : r -> R, xu i in  *)
(* R for i in u and xv i in J for i in v (v finite), the composite with      *)
(* powser_extend (poly_ring r u,R) J (poly_extend (r,R) h xu) xv is a ring   *)
(* homomorphism on the subring generated by these series                     *)
(* (RING_HOMOMORPHISM_POWSER_EXTEND_MIXED), with values h a, xu i and xv i   *)
(* on constants and variables (POWSER_EXTEND_MIXED_CONST_VAR), and a         *)
(* homomorphism sigma : R -> R2 with sigma(J) SUBSET J2, R2 adically         *)
(* complete at J2, carries it to the evaluation with sigma o h, sigma o xu,  *)
(* sigma o xv (POWSER_EXTEND_MIXED_HOMOMORPHIC_IMAGE, by                     *)
(* POWSER_EXTEND_UNIQUE). A ring homomorphism from the mixed subring that    *)
(* agrees with the mixed evaluation on constants and on the variables is the *)
(* mixed evaluation (POWSER_EXTEND_MIXED_UNIQUE, by POWSER_EXTEND_UNIQUE     *)
(* over poly_ring r u and POLY_EXTEND_UNIQUE), and every polynomial lies in  *)
(* the mixed subring (POWSER_MIXED_POLY). Bounded u-entries over each        *)
(* v-monomial give the finiteness (POWSER_MIXED_BOUNDED_FINITE), in          *)
(* particular the bounds m 0 <= 2 m 1 + c over {0,1}                         *)
(* (POWSER_BOUNDED_MIXED_2) and m 0, m 1 <= 2 m 2 + c over {0,1,2}           *)
(* (POWSER_BOUNDED_MIXED_3) of the Tate curve's q-expansions.                *)
(* ------------------------------------------------------------------------- *)

let POWSER_TRUNCATION_POLY = prove
 (`!(r:A ring) (s:V->bool) p n.
        FINITE s /\ p IN ring_carrier(powser_ring r s)
        ==> (\m. if monomial_deg m < n then p m else ring_0 r) IN
            ring_carrier(poly_ring r s)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
  REWRITE_TAC[RING_CARRIER_POWSER_RING; RING_CARRIER_POLY_RING] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{m:V->num | monomial s m /\ monomial_deg m < n}` THEN
    ASM_SIMP_TAC[FINITE_MONOMIALS_DEG_LT; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `m:V->num` THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let POWSER_TRUNCATION_MUL = prove
 (`!(r:A ring) (s:V->bool) p q n m.
        p IN ring_carrier(powser_ring r s) /\
        q IN ring_carrier(powser_ring r s) /\ monomial_deg m < n
        ==> poly_mul r (\m. if monomial_deg m < n then p m else ring_0 r)
                       (\m. if monomial_deg m < n then q m else ring_0 r) m =
            poly_mul r p q m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:V->num. (p:(V->num)->A) m IN ring_carrier r /\
               (q:(V->num)->A) m IN ring_carrier r /\
               (~monomial (:V) m ==> p m = ring_0 r /\ q m = ring_0 r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:V->num` THEN
    UNDISCH_TAC
     `(p:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
    UNDISCH_TAC
     `(q:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
    REWRITE_TAC[monomial; SUBSET_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[poly_mul] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `monomial (:V) (m1:V->num)` THEN
  ASM_CASES_TAC `monomial (:V) (m2:V->num)` THEN
  TRY(REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0] THEN NO_TAC) THEN
  SUBGOAL_THEN `monomial_deg(m1:V->num) < n /\ monomial_deg(m2:V->num) < n`
   (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `monomial_deg(m:V->num) < n` THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o
    check (fun th -> is_eq(concl th) && is_var(rand(concl th)))) THEN
  ASM_SIMP_TAC[MONOMIAL_DEG_MUL] THEN ARITH_TAC);;

let POLY_EXTEND_IN_IDEAL_POW = prove
 (`!r r' (h:A->B) (x:V->B) s j n p.
        ring_homomorphism(r,r') h /\ ring_ideal r' j /\
        (!v. v IN s ==> x v IN j) /\ p IN ring_carrier(poly_ring r s) /\
        (!m. monomial_deg m < n ==> p m = ring_0 r)
        ==> poly_extend (r,r') h x p IN ideal_pow r' j n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_extend] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(p:(V->num)->A) m IN ring_carrier r /\ monomial s m /\
    n <= monomial_deg m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(p:(V->num)->A) IN ring_carrier(poly_ring r (s:V->bool))` THEN
    REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN
    ASM_SMT_TAC[NOT_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r':B ring`; `j:B->bool`; `x:V->B`; `m:V->num`;
                 `monomial_vars(m:V->num)`] RING_PRODUCT_POW_IN_IDEAL_POW) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `monomial (s:V->bool) m` THEN REWRITE_TAC[monomial] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM monomial_deg] THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
  MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]);;

let powser_extend = new_definition
 `powser_extend (r:A ring,r':B ring) (j:B->bool) (h:A->B) (x:V->B) p =
        @a. a IN ring_carrier r' /\
            !n. ring_sub r' a
                  (poly_extend (r,r') h x
                    (\m. if monomial_deg m < n then p m else ring_0 r))
                IN ideal_pow r' j n`;;

let POWSER_EXTEND = prove
 (`!r r' j (h:A->B) (s:V->bool) x p.
        ring_homomorphism(r,r') h /\ ring_ideal r' j /\
        adically_complete r' j /\ FINITE s /\ (!v. v IN s ==> x v IN j) /\
        p IN ring_carrier(powser_ring r s)
        ==> powser_extend (r,r') j h x p IN ring_carrier r' /\
            !n. ring_sub r' (powser_extend (r,r') j h x p)
                  (poly_extend (r,r') h x
                    (\m. if monomial_deg m < n then p m else ring_0 r))
                IN ideal_pow r' j n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (s:V->bool),r')
                     (poly_extend (r,r') (h:A->B) (x:V->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[powser_extend] THEN CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPECL [`r':B ring`; `j:B->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  CONJ_TAC THENL [REWRITE_TAC[poly_extend; RING_SUM]; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (rand o rand) (MATCH_MP RING_HOMOMORPHISM_SUB th) o
      lhand o snd)) THEN
  ASM_SIMP_TAC[POWSER_TRUNCATION_POLY] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC POLY_EXTEND_IN_IDEAL_POW THEN EXISTS_TAC `s:V->bool` THEN
  ASM_SIMP_TAC[RING_SUB; POWSER_TRUNCATION_POLY] THEN
  REWRITE_TAC[el 5 (CONJUNCTS POLY_RING_CLAUSES); poly_sub] THEN
  SIMP_TAC[ARITH_RULE `d < n ==> d < SUC n`] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
  UNDISCH_TAC
   `(p:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))` THEN
  SIMP_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM]);;

let POWSER_EXTEND_EQ_LIMIT = prove
 (`!r r' j (h:A->B) (s:V->bool) x p a.
        ring_homomorphism(r,r') h /\ ring_ideal r' j /\
        adically_complete r' j /\ FINITE s /\ (!v. v IN s ==> x v IN j) /\
        p IN ring_carrier(powser_ring r s) /\ a IN ring_carrier r' /\
        (!n. ring_sub r' a
               (poly_extend (r,r') h x
                 (\m. if monomial_deg m < n then p m else ring_0 r))
             IN ideal_pow r' j n)
        ==> powser_extend (r,r') j h x p = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`; `p:(V->num)->A`] POWSER_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r':B ring`; `j:B->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_sub r' (powser_extend (r,r') j (h:A->B) (x:V->B) p) (a:B)` o
   CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `n:num` THEN MATCH_MP_TAC RING_IDEAL_SUB_TRANS THEN
  EXISTS_TAC
   `poly_extend (r,r') (h:A->B) (x:V->B)
     (\m. if monomial_deg m < n then (p:(V->num)->A) m else ring_0 r)` THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN REWRITE_TAC[poly_extend; RING_SUM]);;

let POWSER_EXTEND_POLY = prove
 (`!r r' j (h:A->B) (s:V->bool) x q.
        ring_homomorphism(r,r') h /\ ring_ideal r' j /\
        adically_complete r' j /\ FINITE s /\ (!v. v IN s ==> x v IN j) /\
        q IN ring_carrier(poly_ring r s)
        ==> powser_extend (r,r') j h x q = poly_extend (r,r') h x q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POWSER_EXTEND_EQ_LIMIT THEN
  EXISTS_TAC `s:V->bool` THEN ASM_SIMP_TAC[POLY_IN_POWSER_RING] THEN
  CONJ_TAC THENL [REWRITE_TAC[poly_extend; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (s:V->bool),r')
                     (poly_extend (r,r') (h:A->B) (x:V->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (rand o rand) (MATCH_MP RING_HOMOMORPHISM_SUB th) o
      lhand o snd)) THEN
  ASM_SIMP_TAC[POWSER_TRUNCATION_POLY; POLY_IN_POWSER_RING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC POLY_EXTEND_IN_IDEAL_POW THEN EXISTS_TAC `s:V->bool` THEN
  ASM_SIMP_TAC[RING_SUB; POWSER_TRUNCATION_POLY; POLY_IN_POWSER_RING] THEN
  REWRITE_TAC[el 5 (CONJUNCTS POLY_RING_CLAUSES); poly_sub] THEN
  SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
  UNDISCH_TAC
   `(q:(V->num)->A) IN ring_carrier(poly_ring r (s:V->bool))` THEN
  SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM]);;

let RING_HOMOMORPHISM_POWSER_EXTEND = prove
 (`!r r' j (h:A->B) (s:V->bool) x.
        ring_homomorphism(r,r') h /\ ring_ideal r' j /\
        adically_complete r' j /\ FINITE s /\ (!v. v IN s ==> x v IN j)
        ==> ring_homomorphism(powser_ring r s,r') (powser_extend (r,r') j h x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (s:V->bool),r')
                     (poly_extend (r,r') (h:A->B) (x:V->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`] POWSER_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring r s)
        ==> powser_extend (r,r') j h x q =
            poly_extend (r,r') (h:A->B) (x:V->B) q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC POWSER_EXTEND_POLY THEN
    EXISTS_TAC `s:V->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN ring_carrier(powser_ring r s) /\
          q IN ring_carrier(powser_ring r s)
          ==> powser_extend (r,r') j h x (ring_add (powser_ring r s) p q) =
              ring_add r' (powser_extend (r,r') j h x p)
                          (powser_extend (r,r') j (h:A->B) (x:V->B) q)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:(V->num)->A`; `q:(V->num)->A`] THEN
    STRIP_TAC THEN MATCH_MP_TAC POWSER_EXTEND_EQ_LIMIT THEN
    EXISTS_TAC `s:V->bool` THEN
    ASM_SIMP_TAC[RING_ADD] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `(\m. if monomial_deg m < n then ring_add (powser_ring r s) p q m
           else ring_0 r) =
      ring_add (poly_ring r s)
       (\m. if monomial_deg m < n then p m else ring_0 r)
       (\m. if monomial_deg m < n then (q:(V->num)->A) m else ring_0 r)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CONJUNCT2 POWSER_RING; CONJUNCT2 POLY_RING; poly_add] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_LZERO THEN
      REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_ADD th) o rand o lhand o snd)) THEN
    ASM_SIMP_TAC[POWSER_TRUNCATION_POLY] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB_ADD THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[poly_extend; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN ring_carrier(powser_ring r s) /\
          q IN ring_carrier(powser_ring r s)
          ==> powser_extend (r,r') j h x (ring_mul (powser_ring r s) p q) =
              ring_mul r' (powser_extend (r,r') j h x p)
                          (powser_extend (r,r') j (h:A->B) (x:V->B) q)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:(V->num)->A`; `q:(V->num)->A`] THEN
    STRIP_TAC THEN MATCH_MP_TAC POWSER_EXTEND_EQ_LIMIT THEN
    EXISTS_TAC `s:V->bool` THEN
    ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC RING_IDEAL_SUB_TRANS THEN
    EXISTS_TAC
     `ring_mul r'
       (poly_extend (r,r') (h:A->B) (x:V->B)
         (\m. if monomial_deg m < n then (p:(V->num)->A) m else ring_0 r))
       (poly_extend (r,r') h x
         (\m. if monomial_deg m < n then (q:(V->num)->A) m else ring_0 r))`
    THEN ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; RING_SUB] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[poly_extend; RING_SUM];
      REWRITE_TAC[poly_extend; RING_SUM];
      MATCH_MP_TAC IN_RING_IDEAL_SUB_MUL THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
      REWRITE_TAC[poly_extend; RING_SUM];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (rand o rand)
      (MATCH_MP RING_HOMOMORPHISM_MUL th) o rand o lhand o snd)) THEN
    ASM_SIMP_TAC[POWSER_TRUNCATION_POLY] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (rand o rand)
      (MATCH_MP RING_HOMOMORPHISM_SUB th) o lhand o snd)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[POWSER_TRUNCATION_POLY; RING_MUL; ETA_AX] THEN
      MATCH_MP_TAC POWSER_TRUNCATION_POLY THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC POLY_EXTEND_IN_IDEAL_POW THEN EXISTS_TAC `s:V->bool` THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; POWSER_TRUNCATION_POLY; ETA_AX] THEN
    REWRITE_TAC[el 5 (CONJUNCTS POLY_RING_CLAUSES); poly_sub] THEN
    REWRITE_TAC[CONJUNCT2 POWSER_RING; CONJUNCT2 POLY_RING] THEN
    X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `p:(V->num)->A`;
                   `q:(V->num)->A`; `n:num`; `m:V->num`]
      POWSER_TRUNCATION_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    SUBGOAL_THEN
     `poly_mul r p q IN ring_carrier(powser_ring (r:A ring) (s:V->bool))`
    MP_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 POWSER_RING)] THEN ASM_SIMP_TAC[RING_MUL];
      SIMP_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_extend (r,r') j h x (ring_0(powser_ring r s)) = ring_0 r' /\
    powser_extend (r,r') j (h:A->B) (x:V->B) (ring_1(powser_ring r s)) =
    ring_1 r'`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_0(powser_ring (r:A ring) (s:V->bool)) = ring_0(poly_ring r s) /\
      ring_1(powser_ring r s) = ring_1(poly_ring r s)`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[CONJUNCT2 POWSER_RING; CONJUNCT2 POLY_RING]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_0; RING_1] THEN
    MP_TAC(ASSUME `ring_homomorphism(poly_ring r (s:V->bool),r')
                     (poly_extend (r,r') (h:A->B) (x:V->B))`) THEN
    SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `p:(V->num)->A` THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RNEG_UNIQUE THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  SUBGOAL_THEN
   `ring_add r' (powser_extend (r,r') j h x (ring_neg (powser_ring r s) p))
     (powser_extend (r,r') j h x p) =
    powser_extend (r,r') j (h:A->B) (x:V->B)
     (ring_add (powser_ring r s) (ring_neg (powser_ring r s) p) p)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_NEG];
    ASM_SIMP_TAC[RING_ADD_LNEG]]);;

let POWSER_EXTEND_CONST = prove
 (`!r r' j (h:A->B) (s:V->bool) x c.
        ring_homomorphism(r,r') h /\ ring_ideal r' j /\
        adically_complete r' j /\ FINITE s /\ (!v. v IN s ==> x v IN j) /\
        c IN ring_carrier r
        ==> powser_extend (r,r') j h x (poly_const r c) = h c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`; `poly_const r c:(V->num)->A`]
    POWSER_EXTEND_POLY) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_EXTEND_CONST]);;

let POWSER_EXTEND_VAR = prove
 (`!r r' j (h:A->B) (s:V->bool) x v.
        ring_homomorphism(r,r') h /\ ring_ideal r' j /\
        adically_complete r' j /\ FINITE s /\ (!v. v IN s ==> x v IN j) /\
        v IN s
        ==> powser_extend (r,r') j h x (poly_var r v) = x v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`; `poly_var r v:(V->num)->A`]
    POWSER_EXTEND_POLY) THEN
  ASM_SIMP_TAC[POLY_VAR] THEN DISCH_TAC THEN
  MATCH_MP_TAC POLY_EXTEND_VAR THEN
  ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]);;

let POWSER_EXTEND_SUB_CONSTANT = prove
 (`!r r' j (h:A->B) (s:V->bool) x p.
        ring_homomorphism(r,r') h /\ ring_ideal r' j /\
        adically_complete r' j /\ FINITE s /\ (!v. v IN s ==> x v IN j) /\
        p IN ring_carrier(powser_ring r s)
        ==> ring_sub r' (powser_extend (r,r') j h x p) (h(p monomial_1)) IN j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`; `p:(V->num)->A`] POWSER_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT2) THEN
  ASM_SIMP_TAC[IDEAL_POW_1] THEN
  SUBGOAL_THEN
   `(p:(V->num)->A) IN ring_carrier(powser_ring r s) ==>
    (\m. if monomial_deg m < 1 then p m else ring_0 r) =
    poly_const r (p monomial_1)`
  MP_TAC THENL
   [REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    REWRITE_TAC[poly_const; ARITH_RULE `d < 1 <=> d = 0`] THEN
    X_GEN_TAC `m:V->num` THEN
    ASM_CASES_TAC `monomial (:V) (m:V->num)` THENL
     [ASM_SIMP_TAC[MONOMIAL_DEG_EQ_0_ALT] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~(m:V->num = monomial_1) /\ (p:(V->num)->A) m = ring_0 r`
       (fun th -> REWRITE_TAC[th; COND_ID]) THEN
      CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~monomial (:V) (monomial_1:V->num)` THEN
        REWRITE_TAC[monomial; MONOMIAL_VARS_1; FINITE_EMPTY; EMPTY_SUBSET];
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `~monomial (:V) (m:V->num)` THEN
        REWRITE_TAC[monomial; SUBSET_UNIV] THEN SIMP_TAC[]]];
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(p:(V->num)->A) monomial_1 IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
    SIMP_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM];
    ASM_SIMP_TAC[POLY_EXTEND_CONST]]);;

let POWSER_EXTEND_UNIQUE = prove
 (`!r r' j (h:A->B) (s:V->bool) x k p.
        ring_homomorphism(r,r') h /\ ring_ideal r' j /\
        adically_complete r' j /\ FINITE s /\ (!v. v IN s ==> x v IN j) /\
        ring_homomorphism(powser_ring r s,r') k /\
        (!a. a IN ring_carrier r ==> k(poly_const r a) = h a) /\
        (!v. v IN s ==> k(poly_var r v) = x v) /\
        p IN ring_carrier(powser_ring r s)
        ==> k p = powser_extend (r,r') j h x p`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC POWSER_EXTEND_EQ_LIMIT THEN EXISTS_TAC `s:V->bool` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE];
                  ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `poly_extend (r,r') (h:A->B) (x:V->B)
      (\m. if monomial_deg m < n then p m else ring_0 r) =
    (k:((V->num)->A)->B) (\m. if monomial_deg m < n then p m else ring_0 r)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC POLY_EXTEND_UNIQUE THEN EXISTS_TAC `s:V->bool` THEN
    ASM_SIMP_TAC[POWSER_TRUNCATION_POLY] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`] RING_MONOMORPHISM_POLY_POWSER) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(MP_TAC o C CONJ (ASSUME
     `ring_homomorphism(powser_ring r (s:V->bool),r')
                       (k:((V->num)->A)->B)`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[o_DEF; ETA_AX] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (rand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUB th) o lhand o snd)) THEN
  ASM_SIMP_TAC[POWSER_TRUNCATION_POLY; POLY_IN_POWSER_RING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `J0 = {q | q IN ring_carrier(powser_ring r (s:V->bool)) /\
                        q monomial_1 IN {ring_0 (r:A ring)}}` THEN
  SUBGOAL_THEN `ring_ideal (powser_ring (r:A ring) (s:V->bool)) J0`
  ASSUME_TAC THENL
   [EXPAND_TAC "J0" THEN
    SIMP_TAC[POWSER_COEFF_IDEAL_POW_1; RING_IDEAL_0;
             RING_IDEAL_POWSER_COEFF_IDEAL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (k:((V->num)->A)->B) J0 SUBSET j` ASSUME_TAC THENL
   [EXPAND_TAC "J0" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `q:(V->num)->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `q:(V->num)->A`]
      POWSER_DECOMPOSITION_VARS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:V->(V->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC))) THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_ADD th) o lhand o snd)) THEN
    ASM_SIMP_TAC[POWSER_CONST; RING_0; RING_SUM] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_0] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; IN_RING_IDEAL_0]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
      (SPEC_ALL(MATCH_MP RING_HOMOMORPHISM_SUM th)) o lhand o snd)) THEN
    ASM_SIMP_TAC[RING_MUL; POWSER_VAR] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[o_THM] THEN
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_MUL th) o lhand o snd)) THEN
    ASM_SIMP_TAC[POWSER_VAR] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`; `r':B ring`;
                 `k:((V->num)->A)->B`; `J0:((V->num)->A)->bool`;
                 `j:B->bool`; `n:num`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXPAND_TAC "J0" THEN MP_TAC(ASSUME `FINITE(s:V->bool)`) THEN
  SIMP_TAC[IDEAL_POW_POWSER_RING; RING_IDEAL_0] THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN
    ASM_SIMP_TAC[POWSER_TRUNCATION_POLY; POLY_IN_POWSER_RING];
    ALL_TAC] THEN
  REWRITE_TAC[el 5 (CONJUNCTS POWSER_RING_CLAUSES); poly_sub] THEN
  X_GEN_TAC `m:V->num` THEN
  SUBGOAL_THEN `(p:(V->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
    SIMP_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_SUB_REFL; IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW;
               RING_IDEAL_0] THEN
  SUBGOAL_THEN `n - monomial_deg(m:V->num) = 0` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[IDEAL_POW_0; RING_SUB; RING_0]]);;

let RING_HOMOMORPHISM_POWSER_CONSTANT_TERM = prove
 (`!(r:A ring) (s:V->bool).
        ring_homomorphism(powser_ring r s,r) (\p. p monomial_1)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `poly_extend (r:A ring,r) (\x. x) (\i:V. ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND_AT_0 THEN
    REWRITE_TAC[RING_HOMOMORPHISM_ID];
    X_GEN_TAC `p:(V->num)->A` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `\x:A. x`; `p:(V->num)->A`]
      POWSER_EXTEND_AT_0) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let POWSER_RING_IDEAL_GENERATED_VARS = prove
 (`!(r:A ring) (s:V->bool).
        FINITE s
        ==> ideal_generated (powser_ring r s) (IMAGE (poly_var r) s) =
            {p | p IN ring_carrier(powser_ring r s) /\
                 p monomial_1 = ring_0 r}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{p | p IN ring_carrier(powser_ring r s) /\ p monomial_1 = ring_0 r} =
    ring_kernel (powser_ring (r:A ring) (s:V->bool),r) (\p. p monomial_1)`
  SUBST1_TAC THENL [REWRITE_TAC[ring_kernel]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (powser_ring (r:A ring) (s:V->bool))
      (ring_kernel (powser_ring r s,r) (\p. p monomial_1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[POWSER_VAR; POLY_VAR_MONOMIAL_1];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `p:(V->num)->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `p:(V->num)->A`]
    POWSER_DECOMPOSITION_VARS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:V->(V->num)->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_REWRITE_TAC[POLY_CONST_0; GSYM POWSER_RING] THEN
  ABBREV_TAC `I0 = ideal_generated (powser_ring r s)
                     (IMAGE (poly_var (r:A ring)) (s:V->bool))` THEN
  SUBGOAL_THEN `ring_ideal (powser_ring (r:A ring) (s:V->bool)) I0`
  ASSUME_TAC THENL
   [EXPAND_TAC "I0" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[IN_RING_IDEAL_0] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "I0" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[POWSER_VAR; FUN_IN_IMAGE]);;

let POWSER_RING_TRANSLATION_AUTOMORPHISM = prove
 (`!(l:L ring) m (s:V->bool) a.
        ring_ideal l m /\ adically_complete l m /\ FINITE s /\
        (!v. v IN s ==> a v IN m)
        ==> ?tf tb.
              ring_isomorphisms(powser_ring l s,powser_ring l s) (tf,tb) /\
              (!c. c IN ring_carrier l
                   ==> tf(poly_const l c) = poly_const l c /\
                       tb(poly_const l c) = poly_const l c) /\
              (!v. v IN s
                   ==> tf(poly_var l v) =
                       ring_sub (powser_ring l s) (poly_var l v)
                                (poly_const l (a v)) /\
                       tb(poly_var l v) =
                       ring_add (powser_ring l s) (poly_var l v)
                                (poly_const l (a v)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = powser_ring (l:L ring) (s:V->bool)` THEN
  ABBREV_TAC
   `mP = {p | p IN ring_carrier P /\ (p:(V->num)->L) monomial_1 IN m}` THEN
  SUBGOAL_THEN
   `ring_ideal P (mP:((V->num)->L)->bool) /\ adically_complete P mP /\
    ring_homomorphism(l,P) (poly_const (l:L ring):L->(V->num)->L) /\
    ring_homomorphism(P,l) (\p:(V->num)->L. p monomial_1) /\
    (!v. v IN s ==> (poly_var l v:(V->num)->L) IN ring_carrier P) /\
    (!c. c IN ring_carrier l ==> (poly_const l c:(V->num)->L) IN ring_carrier
      P) /\
    (!v. v IN s ==> (a:V->L) v IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "mP" THEN
      MP_TAC(BETA_RULE(ISPECL [`P:((V->num)->L) ring`; `l:L ring`;
                               `\p:(V->num)->L. p monomial_1`; `m:L->bool`]
        RING_IDEAL_HOMOMORPHIC_PREIMAGE)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "P" THEN REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
      EXPAND_TAC "mP" THEN EXPAND_TAC "P" THEN
      MATCH_MP_TAC ADICALLY_COMPLETE_POWSER_RING THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "P" THEN REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
      EXPAND_TAC "P" THEN REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
      EXPAND_TAC "P" THEN SIMP_TAC[POWSER_VAR];
      EXPAND_TAC "P" THEN REWRITE_TAC[POWSER_CONST];
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier P /\ y IN ring_carrier P
          ==> (ring_sub P x y:(V->num)->L) monomial_1 =
              ring_sub l (x monomial_1) (y monomial_1) /\
              (ring_add P x y:(V->num)->L) monomial_1 =
              ring_add l (x monomial_1) (y monomial_1)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`P:((V->num)->L) ring`; `l:L ring`;
                             `\p:(V->num)->L. p monomial_1`]
      RING_HOMOMORPHISM_SUB)) THEN
    MP_TAC(BETA_RULE(ISPECL [`P:((V->num)->L) ring`; `l:L ring`;
                             `\p:(V->num)->L. p monomial_1`]
      RING_HOMOMORPHISM_ADD)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v. v IN s
         ==> ring_sub P (poly_var l v) (poly_const l ((a:V->L) v)) IN
             (mP:((V->num)->L)->bool)) /\
    (!v. v IN s
         ==> ring_add P (poly_var l v) (poly_const l ((a:V->L) v)) IN
             (mP:((V->num)->L)->bool)) /\
    (!v. v IN s ==> (poly_var l v:(V->num)->L) IN mP)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    (EXPAND_TAC "mP" THEN
     REWRITE_TAC[IN_ELIM_THM] THEN
     SUBGOAL_THEN `(a:V->L) v IN m /\ (a:V->L) v IN ring_carrier l`
     STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
     ASM_SIMP_TAC[RING_SUB; RING_ADD; POLY_VAR_MONOMIAL_1] THEN
     REWRITE_TAC[poly_const] THEN
     ASM_SIMP_TAC[RING_SUB_LZERO; RING_ADD_LZERO; IN_RING_IDEAL_NEG;
                  IN_RING_IDEAL_0]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:V->(V->num)->L.
      (!v. v IN s ==> x v IN mP)
      ==> ring_homomorphism(P,P) (powser_extend (l,P) mP (poly_const l) x) /\
          (!c. c IN ring_carrier l
               ==> powser_extend (l,P) mP (poly_const l) x (poly_const l c) =
                   poly_const l c) /\
          (!v. v IN s
               ==> powser_extend (l,P) mP (poly_const l) x (poly_var l v) =
                   x v) /\
          (!k p. ring_homomorphism(P,P) k /\
                 (!c. c IN ring_carrier l ==> k(poly_const l c) = poly_const l
                   c) /\
                 (!v. v IN s ==> k(poly_var l v) = x v) /\
                 p IN ring_carrier P
                 ==> k p = powser_extend (l,P) mP (poly_const l) x p)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `P:((V->num)->L) ring`; `mP:((V->num)->L)->bool`;
                   `poly_const l:L->(V->num)->L`; `s:V->bool`;
                   `x:V->(V->num)->L`] POWSER_EXTEND_UNIQUE) THEN
    MP_TAC(ISPECL [`l:L ring`; `P:((V->num)->L) ring`; `mP:((V->num)->L)->bool`;
                   `poly_const l:L->(V->num)->L`; `s:V->bool`;
                   `x:V->(V->num)->L`] POWSER_EXTEND_VAR) THEN
    MP_TAC(ISPECL [`l:L ring`; `P:((V->num)->L) ring`; `mP:((V->num)->L)->bool`;
                   `poly_const l:L->(V->num)->L`; `s:V->bool`;
                   `x:V->(V->num)->L`] POWSER_EXTEND_CONST) THEN
    MP_TAC(ISPECL [`l:L ring`; `P:((V->num)->L) ring`; `mP:((V->num)->L)->bool`;
                   `poly_const l:L->(V->num)->L`; `s:V->bool`;
                   `x:V->(V->num)->L`] RING_HOMOMORPHISM_POWSER_EXTEND) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `powser_extend (l,P) (mP:((V->num)->L)->bool) (poly_const l)
      (\v. ring_sub P (poly_var l v) (poly_const l ((a:V->L) v)))` THEN
  EXISTS_TAC
   `powser_extend (l,P) (mP:((V->num)->L)->bool) (poly_const l)
      (\v. ring_add P (poly_var l v) (poly_const l ((a:V->L) v)))` THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(BETA_RULE(SPEC
      `\v. ring_sub P (poly_var l v) (poly_const l ((a:V->L) v)):(V->num)->L`
        th)) THEN
    MP_TAC(BETA_RULE(SPEC
      `\v. ring_add P (poly_var l v) (poly_const l ((a:V->L) v)):(V->num)->L`
        th)) THEN
    MP_TAC(SPEC `poly_var l:V->(V->num)->L` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun u3 -> DISCH_THEN(fun u2 -> DISCH_THEN(fun u1 ->
    let h1,r1 = CONJ_PAIR u1 in let c1,r1 = CONJ_PAIR r1 in
    let v1,_ = CONJ_PAIR r1 in
    let h2,r2 = CONJ_PAIR u2 in let c2,r2 = CONJ_PAIR r2 in
    let v2,_ = CONJ_PAIR r2 in
    let _,r3 = CONJ_PAIR u3 in let _,r3 = CONJ_PAIR r3 in
    let _,q3 = CONJ_PAIR r3 in
    REWRITE_TAC[ring_isomorphisms; h1; h2] THEN
    ASM_SIMP_TAC[c1; c2; v1; v2] THEN
    CONJ_TAC THEN X_GEN_TAC `p:(V->num)->L` THEN DISCH_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL [`\y:(V->num)->L. y`; `p:(V->num)->L`] q3)) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun e1 -> GEN_REWRITE_TAC RAND_CONV [e1]) THEN
      MP_TAC(ISPECL [`powser_extend (l,P) (mP:((V->num)->L)->bool) (poly_const
        l)
                        (\v. ring_add P (poly_var l v) (poly_const l ((a:V->L)
                          v))) o
                      powser_extend (l,P) (mP:((V->num)->L)->bool) (poly_const
                        l)
                        (\v. ring_sub P (poly_var l v) (poly_const l ((a:V->L)
                          v)))`;
                     `p:(V->num)->L`] q3) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[c1; c2; v1; v2; MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ h1
        h2)] THEN
      X_GEN_TAC `v:V` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`poly_var l v:(V->num)->L`; `poly_const l ((a:V->L)
        v):(V->num)->L`]
        (MATCH_MP RING_HOMOMORPHISM_SUB h2)) THEN
      ASM_SIMP_TAC[c2; v2] THEN DISCH_THEN(K ALL_TAC) THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) x y. x IN ring_carrier r /\ y IN ring_carrier r
                         ==> ring_sub r (ring_add r x y) y = x`) THEN
      ASM_SIMP_TAC[];
      MP_TAC(BETA_RULE(ISPECL [`\y:(V->num)->L. y`; `p:(V->num)->L`] q3)) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun e1 -> GEN_REWRITE_TAC RAND_CONV [e1]) THEN
      MP_TAC(ISPECL [`powser_extend (l,P) (mP:((V->num)->L)->bool) (poly_const
        l)
                        (\v. ring_sub P (poly_var l v) (poly_const l ((a:V->L)
                          v))) o
                      powser_extend (l,P) (mP:((V->num)->L)->bool) (poly_const
                        l)
                        (\v. ring_add P (poly_var l v) (poly_const l ((a:V->L)
                          v)))`;
                     `p:(V->num)->L`] q3) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[c1; c2; v1; v2; MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ h2
        h1)] THEN
      X_GEN_TAC `v:V` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`poly_var l v:(V->num)->L`; `poly_const l ((a:V->L)
        v):(V->num)->L`]
        (MATCH_MP RING_HOMOMORPHISM_ADD h1)) THEN
      ASM_SIMP_TAC[c1; v1] THEN DISCH_THEN(K ALL_TAC) THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) x y. x IN ring_carrier r /\ y IN ring_carrier r
                         ==> ring_add r (ring_sub r x y) y = x`) THEN
      ASM_SIMP_TAC[]]))));;

let POWSER_RING_POINT_VAR_IN_MAXIMAL_IDEAL = prove
 (`!(l:L ring) (s:V->bool) m pq v.
        local_ring l /\ maximal_ideal l m /\
        ring_homomorphism(powser_ring l s,l) pq /\
        (!c. c IN ring_carrier l ==> pq(poly_const l c) = c) /\ v IN s
        ==> pq(poly_var l v) IN m`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = powser_ring (l:L ring) (s:V->bool)` THEN
  SUBGOAL_THEN
   `(poly_var l v:(V->num)->L) IN ring_carrier P /\
    (!c. c IN ring_carrier l ==> (poly_const l c:(V->num)->L) IN ring_carrier
      P) /\
    ring_homomorphism(P,l) (\p:(V->num)->L. p monomial_1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    ASM_REWRITE_TAC[POWSER_VAR; POWSER_CONST;
                    RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(pq:((V->num)->L)->L) (poly_var l v) IN ring_carrier l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:((V->num)->L) ring`; `l:L ring`;
                   `pq:((V->num)->L)->L`; `poly_var l v:(V->num)->L`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`] LOCAL_RING_MAXIMAL_IDEAL_NONUNITS)
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; ring_unit; NOT_EXISTS_THM] THEN
  X_GEN_TAC `b:L` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`] LOCAL_IMP_NONTRIVIAL_RING) THEN
  ASM_REWRITE_TAC[GSYM RING_UNIT_0] THEN
  SUBGOAL_THEN
   `ring_sub P (ring_1 P)
      (ring_mul P (poly_const l b) (poly_var l v:(V->num)->L)) IN
    ring_carrier P /\
    (pq:((V->num)->L)->L)
      (ring_sub P (ring_1 P) (ring_mul P (poly_const l b) (poly_var l v))) =
    ring_0 l /\
    (ring_sub P (ring_1 P)
      (ring_mul P (poly_const l b) (poly_var l v:(V->num)->L))) monomial_1 =
    ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`P:((V->num)->L) ring`; `l:L ring`; `pq:((V->num)->L)->L`]
        RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`P:((V->num)->L) ring`; `l:L ring`; `pq:((V->num)->L)->L`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`P:((V->num)->L) ring`; `l:L ring`; `pq:((V->num)->L)->L`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_1; RING_MUL] THEN
      MP_TAC(ISPECL [`l:L ring`; `b:L`; `(pq:((V->num)->L)->L) (poly_var l v)`]
        RING_MUL_SYM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_1];
      MP_TAC(BETA_RULE(ISPECL [`P:((V->num)->L) ring`; `l:L ring`;
                               `\p:(V->num)->L. p monomial_1`]
        RING_HOMOMORPHISM_SUB)) THEN
      MP_TAC(BETA_RULE(ISPECL [`P:((V->num)->L) ring`; `l:L ring`;
                               `\p:(V->num)->L. p monomial_1`]
        RING_HOMOMORPHISM_MUL)) THEN
      MP_TAC(BETA_RULE(ISPECL [`P:((V->num)->L) ring`; `l:L ring`;
                               `\p:(V->num)->L. p monomial_1`]
        RING_HOMOMORPHISM_1)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_1; RING_MUL; POLY_VAR_MONOMIAL_1] THEN
      REWRITE_TAC[poly_const] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_1]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `ring_0 l:L`)) THEN
  MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `P:((V->num)->L) ring` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:L ring`; `s:V->bool`;
                 `ring_sub P (ring_1 P)
                    (ring_mul P (poly_const l b) (poly_var l v:(V->num)->L))`]
    RING_UNIT_POWSER_RING) THEN
  ASM_REWRITE_TAC[RING_UNIT_1]);;

let POWSER_MIXED_SUBRING = prove
 (`!(r:A ring) (u:V->bool) v.
        DISJOINT u v
        ==> {p | p IN ring_carrier(powser_ring r (u UNION v)) /\
                 !m1. monomial v m1
                      ==> FINITE {m2 | monomial u m2 /\
                                       ~(p(monomial_mul m1 m2) = ring_0 r)}}
            subring_of powser_ring r (u UNION v)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `Psi = \(p:(V->num)->A) m1 m2. if monomial v m1 /\ monomial u m2
                                  then p(monomial_mul m1 m2) else ring_0 r` THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring r (u UNION v),
                      powser_ring (powser_ring r u) v)
     (Psi:((V->num)->A)->(V->num)->(V->num)->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `u:V->bool`; `v:V->bool`]
      RING_ISOMORPHISMS_POWSER_POWSER_RING) THEN
    ASM_REWRITE_TAC[ring_isomorphisms] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{p | p IN ring_carrier(powser_ring r (u UNION v)) /\
         !m1. monomial v m1
              ==> FINITE {m2 | monomial u m2 /\
                               ~(p(monomial_mul m1 m2) = ring_0 r)}} =
    {p | p IN ring_carrier(powser_ring (r:A ring) (u UNION v)) /\
         (Psi:((V->num)->A)->(V->num)->(V->num)->A) p IN
         ring_carrier(powser_ring (powser_ring r u) (v:V->bool)) INTER
         {q | !m. q m IN ring_carrier(poly_ring r u)}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
    X_GEN_TAC `p:(V->num)->A` THEN
    ASM_CASES_TAC
     `(p:(V->num)->A) IN ring_carrier(powser_ring r ((u:V->bool) UNION v))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(Psi:((V->num)->A)->(V->num)->(V->num)->A) p IN
      ring_carrier(powser_ring (powser_ring r u) (v:V->bool))`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `powser_ring (r:A ring) ((u:V->bool) UNION v)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "Psi" THEN REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `m1:V->num` THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
        UNDISCH_TAC
         `(p:(V->num)->A) IN
          ring_carrier(powser_ring r ((u:V->bool) UNION v))` THEN
        SIMP_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM];
        ASM_CASES_TAC `monomial (v:V->bool) m1` THEN
        ASM_REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY] THEN
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{m2 | monomial (u:V->bool) m2 /\
                          ~((p:(V->num)->A) (monomial_mul m1 m2) =
                            ring_0 r)}` THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      DISCH_TAC THEN X_GEN_TAC `m1:V->num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m1:V->num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `powser_ring (powser_ring (r:A ring) (u:V->bool))
                (v:V->bool)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_POWSER_INTO_SUBRING THEN
    REWRITE_TAC[POLY_CARRIER_SUBRING_OF_POWSER_RING]]);;

let POWSER_MIXED_IN_POWSER_POLY = prove
 (`!(r:A ring) (u:V->bool) v p.
        p IN ring_carrier(powser_ring r (u UNION v)) /\
        (!m1. monomial v m1
              ==> FINITE {m2 | monomial u m2 /\
                               ~(p(monomial_mul m1 m2) = ring_0 r)})
        ==> (\m1 m2. if monomial v m1 /\ monomial u m2
                     then p(monomial_mul m1 m2) else ring_0 r) IN
            ring_carrier(powser_ring (poly_ring r u) v)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_CARRIER_POWSER_RING; RING_CARRIER_POLY_RING;
              IN_ELIM_THM] THEN
  REWRITE_TAC[POLY_RING] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m1:V->num` THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
      UNDISCH_TAC
       `(p:(V->num)->A) IN
        ring_carrier(powser_ring r ((u:V->bool) UNION v))` THEN
      SIMP_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM];
      ASM_CASES_TAC `monomial (v:V->bool) m1` THEN
      ASM_REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{m2 | monomial (u:V->bool) m2 /\
                        ~((p:(V->num)->A) (monomial_mul m1 m2) =
                          ring_0 r)}` THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    X_GEN_TAC `m1:V->num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; poly_0; poly_const; COND_ID]]);;

let RING_HOMOMORPHISM_POWSER_EXTEND_MIXED = prove
 (`!(r:A ring) (R:B ring) J (h:A->B) (u:V->bool) v xu xv.
        ring_homomorphism(r,R) h /\ ring_ideal R J /\ adically_complete R J /\
        DISJOINT u v /\ FINITE v /\
        (!i. i IN u ==> xu i IN ring_carrier R) /\
        (!i. i IN v ==> xv i IN J)
        ==> ring_homomorphism
             (subring_generated (powser_ring r (u UNION v))
               {p | p IN ring_carrier(powser_ring r (u UNION v)) /\
                    !m1. monomial v m1
                         ==> FINITE {m2 | monomial u m2 /\
                                          ~(p(monomial_mul m1 m2) = ring_0 r)}},
              R)
             (\p. powser_extend (poly_ring r u,R) J (poly_extend (r,R) h xu) xv
                    (\m1 m2. if monomial v m1 /\ monomial u m2
                             then p(monomial_mul m1 m2) else ring_0 r))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `Psi = \(p:(V->num)->A) m1 m2. if monomial v m1 /\ monomial u m2
                                  then p(monomial_mul m1 m2) else ring_0 r` THEN
  ABBREV_TAC
   `s = {p:(V->num)->A | ring_polynomial r p /\ poly_vars r p SUBSET u}` THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring r (u UNION v),
                      powser_ring (powser_ring r u) v)
                        (Psi:((V->num)->A)->(V->num)->(V->num)->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `u:V->bool`; `v:V->bool`]
      RING_ISOMORPHISMS_POWSER_POWSER_RING) THEN
    ASM_REWRITE_TAC[ring_isomorphisms] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:((V->num)->A)->bool) subring_of powser_ring r u /\
    subring_generated (powser_ring r u) s = poly_ring r u`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[POLY_RING_SUBRING_OF_POWSER_RING; GSYM POLY_RING_AS_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring (poly_ring (r:A ring) (u:V->bool)) v,R)
     (powser_extend (poly_ring r u,R) J (poly_extend (r,R) (h:A->B) xu)
       (xv:V->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated (powser_ring (powser_ring r u) v)
        {p:(V->num)->(V->num)->A | !m. p m IN s},
      powser_ring (poly_ring r (u:V->bool)) (v:V->bool)) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (r:A ring) (u:V->bool)`;
                   `s:((V->num)->A)->bool`; `v:V->bool`]
      RING_ISOMORPHISMS_POWSER_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[ring_isomorphisms] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p. powser_extend (poly_ring r u,R) J (poly_extend (r,R) (h:A->B) xu)
           (xv:V->B)
           (\m1 m2. if monomial v m1 /\ monomial u m2
                    then p(monomial_mul m1 m2) else ring_0 r)) =
    powser_extend (poly_ring r u,R) J (poly_extend (r,R) h xu) xv o I o
    (Psi:((V->num)->A)->(V->num)->(V->num)->A)`
  SUBST1_TAC THENL
   [EXPAND_TAC "Psi" THEN REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `powser_ring (poly_ring (r:A ring) (u:V->bool)) (v:V->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `subring_generated (powser_ring (powser_ring (r:A ring) (u:V->bool)) v)
      {p:(V->num)->(V->num)->A | !m. p m IN s}` THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED] THEN
  SUBGOAL_THEN `s = ring_carrier(poly_ring (r:A ring) (u:V->bool))`
    ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[POLY_RING]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `ring_carrier(powser_ring (powser_ring (r:A ring) (u:V->bool))
                 (v:V->bool)) INTER
    {p:(V->num)->(V->num)->A | !m. p m IN s}` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ONCE_REWRITE_TAC[SUBRING_GENERATED_RESTRICT] THEN
    MATCH_MP_TAC SUBRING_GENERATED_SUBSET_CARRIER_SUBSET THEN SET_TAC[]] THEN
  SUBGOAL_THEN
   `ring_carrier
     (subring_generated (powser_ring (r:A ring) ((u:V->bool) UNION (v:V->bool)))
       {p | p IN ring_carrier (powser_ring r (u UNION v)) /\
            (!m1. monomial v m1
                  ==> FINITE {m2 | monomial u m2 /\
                                   ~(p (monomial_mul m1 m2) = ring_0 r)})})
    SUBSET
    {p | p IN ring_carrier (powser_ring r (u UNION v)) /\
         (Psi:((V->num)->A)->(V->num)->(V->num)->A) p IN
         ring_carrier(powser_ring (powser_ring r u) (v:V->bool)) INTER
         {p:(V->num)->(V->num)->A | !m. p m IN s}}`
  MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `powser_ring (powser_ring (r:A ring) (u:V->bool))
                (v:V->bool)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_POWSER_INTO_SUBRING THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER] THEN
  X_GEN_TAC `p:(V->num)->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (r:A ring) ((u:V->bool) UNION (v:V->bool))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m1:V->num` THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    concl th = `s = ring_carrier(poly_ring (r:A ring) (u:V->bool))`)) THEN
  EXPAND_TAC "Psi" THEN REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
    UNDISCH_TAC
     `(p:(V->num)->A) IN ring_carrier(powser_ring r ((u:V->bool) UNION v))` THEN
    SIMP_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM];
    ASM_CASES_TAC `monomial (v:V->bool) m1` THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{m2 | monomial (u:V->bool) m2 /\
                      ~((p:(V->num)->A) (monomial_mul m1 m2) = ring_0 r)}` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

let POWSER_EXTEND_MIXED_CONST_VAR = prove
 (`!(r:A ring) (R:B ring) J (h:A->B) (u:V->bool) v xu xv.
        ring_homomorphism(r,R) h /\ ring_ideal R J /\ adically_complete R J /\
        DISJOINT u v /\ FINITE v /\
        (!i. i IN u ==> xu i IN ring_carrier R) /\
        (!i. i IN v ==> xv i IN J)
        ==> (!a. a IN ring_carrier r
                 ==> powser_extend (poly_ring r u,R) J (poly_extend (r,R) h xu)
                       xv (\m1 m2. if monomial v m1 /\ monomial u m2
                                   then poly_const r a (monomial_mul m1 m2)
                                   else ring_0 r) = h a) /\
            (!i. i IN u
                 ==> powser_extend (poly_ring r u,R) J (poly_extend (r,R) h xu)
                       xv (\m1 m2. if monomial v m1 /\ monomial u m2
                                   then poly_var r i (monomial_mul m1 m2)
                                   else ring_0 r) = xu i) /\
            (!i. i IN v
                 ==> powser_extend (poly_ring r u,R) J (poly_extend (r,R) h xu)
                       xv (\m1 m2. if monomial v m1 /\ monomial u m2
                                   then poly_var r i (monomial_mul m1 m2)
                                   else ring_0 r) = xv i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (r:A ring) (u:V->bool),R)
      (poly_extend (r,R) (h:A->B) (xu:V->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m1 m2 i. monomial v m1 /\ monomial u m2 /\
              monomial_mul m1 m2 = monomial_var i
              ==> (i IN u ==> m1 = monomial_1 /\ m2 = monomial_var (i:V)) /\
                  (i IN v ==> m1 = monomial_var i /\ m2 = monomial_1)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FUN_EQ_THM]) THEN
    REWRITE_TAC[monomial_mul; monomial_var; monomial_1; FUN_EQ_THM] THEN
    DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
    X_GEN_TAC `j:V` THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:V`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SET_RULE
      `DISJOINT (u:V->bool) v <=> !x. ~(x IN u /\ x IN v)`]) THEN
    ASM_SMT_TAC[ARITH_RULE `a + b = 0 <=> a = 0 /\ b = 0`;
                  ARITH_RULE `a + b = 1 /\ a = 0 ==> b = 1`;
                  ARITH_RULE `a + b = 1 /\ b = 0 ==> a = 1`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(\m1 m2. if monomial (v:V->bool) m1 /\ monomial (u:V->bool) m2
                 then poly_const (r:A ring) (a:A) (monomial_mul m1 m2)
                 else ring_0 r) =
        poly_const (poly_ring r u) (poly_const r a)`
      SUBST1_TAC THENL
       [REWRITE_TAC[poly_const; MONOMIAL_MUL_EQ_1; POLY_RING; poly_0] THEN
        GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m1:V->num` THEN
        GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m2:V->num` THEN
        REWRITE_TAC[] THEN
        MAP_EVERY ASM_CASES_TAC
         [`m1:V->num = monomial_1`; `m2:V->num = monomial_1`] THEN
        ASM_REWRITE_TAC[MONOMIAL_1; COND_ID];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (u:V->bool)`; `R:B ring`; `J:B->bool`;
        `poly_extend (r,R) (h:A->B) (xu:V->B)`; `v:V->bool`; `xv:V->B`;
        `poly_const (r:A ring) (a:A):(V->num)->A`] POWSER_EXTEND_CONST) THEN
      ASM_REWRITE_TAC[POLY_CONST] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC POLY_EXTEND_CONST THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\m1 m2. if monomial (v:V->bool) m1 /\ monomial (u:V->bool) m2
               then poly_var (r:A ring) (i:V) (monomial_mul m1 m2)
               else ring_0 r) =
      poly_const (poly_ring r u) (poly_var r i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[poly_const; poly_var; POLY_RING; poly_0] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m1:V->num` THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m2:V->num` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `monomial (v:V->bool) m1 /\ monomial (u:V->bool) m2 /\
        monomial_mul m1 m2 = monomial_var (i:V) <=>
        m1 = monomial_1 /\ m2 = monomial_var i`
      MP_TAC THENL
       [EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[MONOMIAL_1; MONOMIAL_VAR;
                                       MONOMIAL_MUL_LID];
        ALL_TAC] THEN
      MAP_EVERY ASM_CASES_TAC
       [`monomial (v:V->bool) m1`; `monomial (u:V->bool) m2`;
        `monomial_mul m1 m2 = monomial_var (i:V)`;
        `m1:V->num = monomial_1`; `m2:V->num = monomial_var (i:V)`] THEN
      ASM_REWRITE_TAC[COND_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (u:V->bool)`; `R:B ring`; `J:B->bool`;
        `poly_extend (r,R) (h:A->B) (xu:V->B)`; `v:V->bool`; `xv:V->B`;
        `poly_var (r:A ring) (i:V):(V->num)->A`] POWSER_EXTEND_CONST) THEN
    ASM_REWRITE_TAC[POLY_VAR] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC POLY_EXTEND_VAR THEN ASM_SIMP_TAC[];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\m1 m2. if monomial (v:V->bool) m1 /\ monomial (u:V->bool) m2
               then poly_var (r:A ring) (i:V) (monomial_mul m1 m2)
               else ring_0 r) =
      poly_var (poly_ring r u) i`
    SUBST1_TAC THENL
     [REWRITE_TAC[poly_const; poly_var; POLY_RING; poly_0; poly_1] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m1:V->num` THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m2:V->num` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `monomial (v:V->bool) m1 /\ monomial (u:V->bool) m2 /\
        monomial_mul m1 m2 = monomial_var (i:V) <=>
        m1 = monomial_var i /\ m2 = monomial_1`
      MP_TAC THENL
       [EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[MONOMIAL_1; MONOMIAL_VAR;
                                       MONOMIAL_MUL_RID];
        ALL_TAC] THEN
      MAP_EVERY ASM_CASES_TAC
       [`monomial (v:V->bool) m1`; `monomial (u:V->bool) m2`;
        `monomial_mul m1 m2 = monomial_var (i:V)`;
        `m1:V->num = monomial_var (i:V)`; `m2:V->num = monomial_1`] THEN
      ASM_REWRITE_TAC[COND_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (u:V->bool)`; `R:B ring`; `J:B->bool`;
        `poly_extend (r,R) (h:A->B) (xu:V->B)`; `v:V->bool`; `xv:V->B`;
        `i:V`] POWSER_EXTEND_VAR) THEN
    ASM_REWRITE_TAC[]]);;

let POWSER_EXTEND_MIXED_HOMOMORPHIC_IMAGE = prove
 (`!(r:A ring) (R:B ring) (R2:C ring) J J2 (h:A->B) (u:V->bool) v xu xv
    (sg:B->C) p.
        ring_homomorphism(r,R) h /\ ring_ideal R J /\ adically_complete R J /\
        ring_ideal R2 J2 /\ adically_complete R2 J2 /\
        DISJOINT u v /\ FINITE v /\
        (!i. i IN u ==> xu i IN ring_carrier R) /\
        (!i. i IN v ==> xv i IN J) /\
        ring_homomorphism(R,R2) sg /\ IMAGE sg J SUBSET J2 /\
        p IN ring_carrier(powser_ring r (u UNION v)) /\
        (!m1. monomial v m1
              ==> FINITE {m2 | monomial u m2 /\
                               ~(p(monomial_mul m1 m2) = ring_0 r)})
        ==> sg(powser_extend (poly_ring r u,R) J (poly_extend (r,R) h xu) xv
                   (\m1 m2. if monomial v m1 /\ monomial u m2
                            then p(monomial_mul m1 m2) else ring_0 r)) =
            powser_extend (poly_ring r u,R2) J2
              (poly_extend (r,R2) (sg o h) (sg o xu)) (sg o xv)
              (\m1 m2. if monomial v m1 /\ monomial u m2
                       then p(monomial_mul m1 m2) else ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (r:A ring) (u:V->bool),R)
      (poly_extend (r,R) (h:A->B) (xu:V->B)) /\
    ring_homomorphism(poly_ring r u,R2)
      (poly_extend (r,R2) ((sg:B->C) o h) (sg o xu)) /\
    (!i. i IN v ==> (sg o (xv:V->B)) i IN J2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_SIMP_TAC[o_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      REWRITE_TAC[o_THM] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM o_THM] THEN
  MATCH_MP_TAC POWSER_EXTEND_UNIQUE THEN EXISTS_TAC `v:V->bool` THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `c:(V->num)->A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (u:V->bool)`; `R:B ring`;
      `J:B->bool`; `poly_extend (r,R) (h:A->B) (xu:V->B)`; `v:V->bool`;
      `xv:V->B`; `c:(V->num)->A`] POWSER_EXTEND_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC POLY_EXTEND_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `u:V->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (u:V->bool)`; `R:B ring`;
      `J:B->bool`; `poly_extend (r,R) (h:A->B) (xu:V->B)`; `v:V->bool`;
      `xv:V->B`; `i:V`] POWSER_EXTEND_VAR) THEN
    ASM_REWRITE_TAC[o_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC POWSER_MIXED_IN_POWSER_POLY THEN ASM_REWRITE_TAC[]]);;

let POWSER_EXTEND_MIXED_UNIQUE = prove
 (`!(r:A ring) (R:B ring) J (h:A->B) (u:V->bool) v xu xv k p.
        ring_homomorphism(r,R) h /\ ring_ideal R J /\ adically_complete R J /\
        DISJOINT u v /\ FINITE v /\
        (!i. i IN u ==> xu i IN ring_carrier R) /\
        (!i. i IN v ==> xv i IN J) /\
        ring_homomorphism
         (subring_generated (powser_ring r (u UNION v))
           {p | p IN ring_carrier(powser_ring r (u UNION v)) /\
                !m1. monomial v m1
                     ==> FINITE {m2 | monomial u m2 /\
                                      ~(p(monomial_mul m1 m2) = ring_0 r)}},
          R) k /\
        (!a. a IN ring_carrier r ==> k(poly_const r a) = h a) /\
        (!i. i IN u ==> k(poly_var r i) = xu i) /\
        (!i. i IN v ==> k(poly_var r i) = xv i) /\
        p IN ring_carrier(powser_ring r (u UNION v)) /\
        (!m1. monomial v m1
              ==> FINITE {m2 | monomial u m2 /\
                               ~(p(monomial_mul m1 m2) = ring_0 r)})
        ==> k p =
            powser_extend (poly_ring r u,R) J (poly_extend (r,R) h xu) xv
              (\m1 m2. if monomial v m1 /\ monomial u m2
                       then p(monomial_mul m1 m2) else ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `Psi = \(p:(V->num)->A) m1 m2. if monomial v m1 /\ monomial u m2
                                  then p(monomial_mul m1 m2) else ring_0 r` THEN
  SUBGOAL_THEN
   `(!a. (Psi:((V->num)->A)->(V->num)->(V->num)->A) (poly_const r a) =
         poly_const (poly_ring r u) (poly_const r a)) /\
    (!i. i IN u
         ==> (Psi:((V->num)->A)->(V->num)->(V->num)->A) (poly_var r i) =
             poly_const (poly_ring r u) (poly_var r i)) /\
    (!i. i IN v
         ==> (Psi:((V->num)->A)->(V->num)->(V->num)->A) (poly_var r i) =
             poly_var (poly_ring r u) i)`
  (CONJUNCTS_THEN2 (LABEL_TAC "psc")
    (CONJUNCTS_THEN2 (LABEL_TAC "psu") (LABEL_TAC "psv"))) THENL
   [EXPAND_TAC "Psi" THEN UNDISCH_TAC `DISJOINT (u:V->bool) v` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!m1 m2 i. monomial v m1 /\ monomial u m2 /\
                monomial_mul m1 m2 = monomial_var i
                ==> (i IN u ==> m1 = monomial_1 /\ m2 = monomial_var (i:V)) /\
                    (i IN v ==> m1 = monomial_var i /\ m2 = monomial_1)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FUN_EQ_THM]) THEN
      REWRITE_TAC[monomial_mul; monomial_var; monomial_1; FUN_EQ_THM] THEN
      DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
      X_GEN_TAC `j:V` THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:V`) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SET_RULE
        `DISJOINT (u:V->bool) v <=> !x. ~(x IN u /\ x IN v)`]) THEN
      ASM_SMT_TAC[ARITH_RULE `a + b = 0 <=> a = 0 /\ b = 0`;
                    ARITH_RULE `a + b = 1 /\ a = 0 ==> b = 1`;
                    ARITH_RULE `a + b = 1 /\ b = 0 ==> a = 1`];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN
      REWRITE_TAC[poly_const; MONOMIAL_MUL_EQ_1; POLY_RING; poly_0] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m1:V->num` THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m2:V->num` THEN
      REWRITE_TAC[] THEN
      MAP_EVERY ASM_CASES_TAC
       [`m1:V->num = monomial_1`; `m2:V->num = monomial_1`] THEN
      ASM_REWRITE_TAC[MONOMIAL_1; COND_ID];
      X_GEN_TAC `i:V` THEN DISCH_TAC THEN
      REWRITE_TAC[poly_const; poly_var; POLY_RING; poly_0] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m1:V->num` THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m2:V->num` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `monomial (v:V->bool) m1 /\ monomial (u:V->bool) m2 /\
        monomial_mul m1 m2 = monomial_var (i:V) <=>
        m1 = monomial_1 /\ m2 = monomial_var i`
      MP_TAC THENL
       [EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[MONOMIAL_1; MONOMIAL_VAR;
                                       MONOMIAL_MUL_LID];
        ALL_TAC] THEN
      MAP_EVERY ASM_CASES_TAC
       [`monomial (v:V->bool) m1`; `monomial (u:V->bool) m2`;
        `monomial_mul m1 m2 = monomial_var (i:V)`;
        `m1:V->num = monomial_1`; `m2:V->num = monomial_var (i:V)`] THEN
      ASM_REWRITE_TAC[COND_ID];
      X_GEN_TAC `i:V` THEN DISCH_TAC THEN
      REWRITE_TAC[poly_const; poly_var; POLY_RING; poly_0; poly_1] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m1:V->num` THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m2:V->num` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `monomial (v:V->bool) m1 /\ monomial (u:V->bool) m2 /\
        monomial_mul m1 m2 = monomial_var (i:V) <=>
        m1 = monomial_var i /\ m2 = monomial_1`
      MP_TAC THENL
       [EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[MONOMIAL_1; MONOMIAL_VAR;
                                       MONOMIAL_MUL_RID];
        ALL_TAC] THEN
      MAP_EVERY ASM_CASES_TAC
       [`monomial (v:V->bool) m1`; `monomial (u:V->bool) m2`;
        `monomial_mul m1 m2 = monomial_var (i:V)`;
        `m1:V->num = monomial_var (i:V)`; `m2:V->num = monomial_1`] THEN
      ASM_REWRITE_TAC[COND_ID]];
    ALL_TAC] THEN
  ABBREV_TAC
   `Phi = \(q:(V->num)->(V->num)->A) m.
            if monomial (u UNION v) m
            then q (monomial_restrict v m) (monomial_restrict u m)
            else ring_0 r` THEN
  ABBREV_TAC
   `MS = {p:(V->num)->A | p IN ring_carrier(powser_ring r (u UNION v)) /\
                !m1. monomial v m1
                     ==> FINITE {m2 | monomial u m2 /\
                                      ~(p(monomial_mul m1 m2) = ring_0 r)
                                          }}` THEN
  SUBGOAL_THEN
   `(\m1 m2. if monomial v m1 /\ monomial u m2
             then (p:(V->num)->A)(monomial_mul m1 m2) else ring_0 r) =
    (Psi:((V->num)->A)->(V->num)->(V->num)->A) p`
  SUBST1_TAC THENL [EXPAND_TAC "Psi" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:V->bool`; `v:V->bool`]
    RING_ISOMORPHISMS_POWSER_POWSER_RING) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_isomorphisms] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hPhi")
          (CONJUNCTS_THEN2 (LABEL_TAC "hPsi")
    (CONJUNCTS_THEN2 (LABEL_TAC "PsiPhi") (LABEL_TAC "PhiPsi")))) THEN
  SUBGOAL_THEN `(MS:((V->num)->A)->bool) subring_of powser_ring r (u UNION v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "MS" THEN MATCH_MP_TAC POWSER_MIXED_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring (poly_ring r u) v,
                      powser_ring (powser_ring (r:A ring) (u:V->bool))
                        (v:V->bool))
                     (I:((V->num)->(V->num)->A)->(V->num)->(V->num)->A)`
  (LABEL_TAC "hI") THENL
   [MP_TAC(ISPECL [`powser_ring (r:A ring) (u:V->bool)`;
                   `{p:(V->num)->A | ring_polynomial r p /\ poly_vars r p
                     SUBSET u}`;
                   `v:V->bool`] RING_ISOMORPHISMS_POWSER_SUBRING_GENERATED) THEN
    REWRITE_TAC[POLY_RING_SUBRING_OF_POWSER_RING; GSYM
            POLY_RING_AS_SUBRING] THEN
    REWRITE_TAC[ring_isomorphisms] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring (poly_ring r u) v,R)
      ((k:((V->num)->A)->B) o (Phi:((V->num)->(V->num)->A)->(V->num)->A))`
  (LABEL_TAC "hK") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated (powser_ring (r:A ring) ((u:V->bool) UNION v))
                  (MS:((V->num)->A)->bool)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(Phi:((V->num)->(V->num)->A)->(V->num)->A) = Phi o I`
      SUBST1_TAC THENL [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `powser_ring (powser_ring (r:A ring) (u:V->bool))
        (v:V->bool)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `q:(V->num)->(V->num)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(q:(V->num)->(V->num)->A) IN
      ring_carrier(powser_ring (powser_ring r u) v)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`powser_ring (poly_ring (r:A ring) (u:V->bool)) (v:V->bool)`;
        `powser_ring (powser_ring (r:A ring) (u:V->bool)) (v:V->bool)`;
        `I:((V->num)->(V->num)->A)->(V->num)->(V->num)->A`;
        `q:(V->num)->(V->num)->A`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[I_THM];
      ALL_TAC] THEN
    EXPAND_TAC "MS" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`powser_ring (powser_ring (r:A ring) (u:V->bool)) (v:V->bool)`;
        `powser_ring (r:A ring) ((u:V->bool) UNION v)`;
        `Phi:((V->num)->(V->num)->A)->(V->num)->A`;
        `q:(V->num)->(V->num)->A`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `m1:V->num` THEN DISCH_TAC THEN
    USE_THEN "PsiPhi" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `(q:(V->num)->(V->num)->A) IN
      ring_carrier(powser_ring (powser_ring r u) v)`))) THEN
    EXPAND_TAC "Psi" THEN REWRITE_TAC[FUN_EQ_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `m1:V->num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
      `{m2:V->num | ~((q:(V->num)->(V->num)->A) m1 m2 = ring_0 r)}` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `(q:(V->num)->(V->num)->A) IN
         ring_carrier(powser_ring (poly_ring r u) v)` THEN
      REWRITE_TAC[RING_CARRIER_POWSER_RING; RING_CARRIER_POLY_RING;
              IN_ELIM_THM] THEN
      SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `m2:V->num` THEN
        STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m2:V->num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (u:V->bool)`; `R:B ring`; `J:B->bool`;
    `poly_extend (r,R) (h:A->B) (xu:V->B)`; `v:V->bool`; `xv:V->B`;
    `(k:((V->num)->A)->B) o (Phi:((V->num)->(V->num)->A)->(V->num)->A)`;
    `(Psi:((V->num)->A)->(V->num)->(V->num)->A) p`] POWSER_EXTEND_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `a:(V->num)->A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`r:A ring`; `R:B ring`; `u:V->bool`; `h:A->B`; `xu:V->B`;
        `(k:((V->num)->A)->B) o (Phi:((V->num)->(V->num)->A)->(V->num)->A) o
         (poly_const (poly_ring (r:A ring) (u:V->bool))
           :((V->num)->A)->(V->num)->(V->num)->A)`;
        `a:(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[o_ASSOC] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `powser_ring (poly_ring (r:A ring) (u:V->bool))
          (v:V->bool)` THEN
        ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
        X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        USE_THEN "psc" (fun th -> REWRITE_TAC[GSYM th]) THEN
        USE_THEN "PhiPsi" (fun th -> ASM_SIMP_TAC[th; POWSER_CONST]);
        X_GEN_TAC `i:V` THEN DISCH_TAC THEN
        USE_THEN "psu" (fun th ->
          REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(i:V) IN u`))]) THEN
        USE_THEN "PhiPsi" (fun th -> ASM_SIMP_TAC[th; POWSER_VAR; IN_UNION])];
      X_GEN_TAC `i:V` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      USE_THEN "psv" (fun th ->
        REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(i:V) IN v`))]) THEN
      USE_THEN "PhiPsi" (fun th -> ASM_SIMP_TAC[th; POWSER_VAR; IN_UNION]);
      EXPAND_TAC "Psi" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC POWSER_MIXED_IN_POWSER_POLY THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "PhiPsi" (fun th -> ASM_SIMP_TAC[th]));;

let POWSER_MIXED_POLY = prove
 (`!(r:A ring) (u:V->bool) v p.
        p IN ring_carrier(poly_ring r (u UNION v))
        ==> p IN ring_carrier(powser_ring r (u UNION v)) /\
            !m1. monomial v m1
                 ==> FINITE {m2 | monomial u m2 /\
                                  ~(p(monomial_mul m1 m2) = ring_0 r)}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[POLY_IN_POWSER_RING] THEN
  X_GEN_TAC `m1:V->num` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{m2:V->num | monomial_mul m1 m2 IN
     {m | ~((p:(V->num)->A) m = ring_0 r)}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE_INJ THEN REWRITE_TAC[MONOMIAL_MUL_LCANCEL] THEN
    UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(poly_ring r (u UNION v))` THEN
    SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);;

let POWSER_MIXED_BOUNDED_FINITE = prove
 (`!(r:A ring) (u:V->bool) v p (b:(V->num)->num).
        FINITE u /\
        (!m1 m2. monomial v m1 /\ monomial u m2 /\
                 ~(p(monomial_mul m1 m2) = ring_0 r)
                 ==> !k. k IN u ==> m2 k <= b m1)
        ==> !m1. monomial v m1
                 ==> FINITE {m2 | monomial u m2 /\
                                  ~(p(monomial_mul m1 m2) = ring_0 r)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{f:V->num | (!k. k IN u ==> f k IN 0..b(m1:V->num)) /\
                          (!k. ~(k IN u) ==> f k = 0)}` THEN
  ASM_SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `m2:V->num` THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];
    UNDISCH_TAC `monomial (u:V->bool) m2` THEN
    REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[]]);;

let POWSER_BOUNDED_MIXED_2 = prove
 (`!(r:A ring) p c.
        p IN ring_carrier(powser_ring r {0,1}) /\
        (!m. ~(p m = ring_0 r) ==> m 0 <= 2 * m 1 + c)
        ==> p IN ring_carrier(powser_ring r ({0} UNION {1})) /\
            !m1. monomial {1} m1
                 ==> FINITE {m2 | monomial {0} m2 /\
                                  ~(p(monomial_mul m1 m2) = ring_0 r)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[SET_RULE `{0} UNION {1} = {0,1}`]; ALL_TAC] THEN
  MATCH_MP_TAC POWSER_MIXED_BOUNDED_FINITE THEN
  EXISTS_TAC `\m1:num->num. 2 * m1 1 + c` THEN
  REWRITE_TAC[FINITE_SING; IN_SING] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `monomial_mul (m1:num->num) m2`) THEN
  ASM_REWRITE_TAC[monomial_mul] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[monomial; monomial_vars; SUBSET; IN_ELIM_THM;
                              IN_SING]) THEN
  SUBGOAL_THEN `(m1:num->num) 0 = 0 /\ (m2:num->num) 1 = 0` MP_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `~(0 = 1)`]; ARITH_TAC]);;

let POWSER_BOUNDED_MIXED_3 = prove
 (`!(r:A ring) p c.
        p IN ring_carrier(powser_ring r {0,1,2}) /\
        (!m. ~(p m = ring_0 r) ==> m 0 <= 2 * m 2 + c /\ m 1 <= 2 * m 2 + c)
        ==> p IN ring_carrier(powser_ring r ({0,1} UNION {2})) /\
            !m1. monomial {2} m1
                 ==> FINITE {m2 | monomial {0,1} m2 /\
                                  ~(p(monomial_mul m1 m2) = ring_0 r)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[SET_RULE `{0,1} UNION {2} = {0,1,2}`]; ALL_TAC] THEN
  MATCH_MP_TAC POWSER_MIXED_BOUNDED_FINITE THEN
  EXISTS_TAC `\m1:num->num. 2 * m1 2 + c` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_SING; FINITE_EMPTY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `monomial_mul (m1:num->num) m2`) THEN
  ASM_REWRITE_TAC[monomial_mul] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[monomial; monomial_vars; SUBSET; IN_ELIM_THM;
                              IN_SING; IN_INSERT; NOT_IN_EMPTY]) THEN
  SUBGOAL_THEN
   `(m1:num->num) 0 = 0 /\ m1 1 = 0 /\ (m2:num->num) 2 = 0` MP_TAC THENL
   [ASM_SMT_TAC[ARITH_RULE `~(0 = 2) /\ ~(1 = 2)`]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  STRIP_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The surjection theorem. Let r be complete for an ideal m, r' a complete   *)
(* Noetherian local ring with maximal ideal m', and h: r -> r' with h(m)     *)
(* SUBSET m' and every element of r' congruent mod m' to some h a. If x v IN *)
(* m' for v in a finite s and m' is generated by h(m) and the x v modulo     *)
(* m'^2, then the evaluation r[[s]] -> r' is onto (compare Eisenbud 7.16,    *)
(* which also gives the evaluation above; Matsumura uses the same argument   *)
(* in section 28, Lemma 1 before 28.7, and in 29.4). By Nakayama in r', m' = *)
(* h(m) r' + (x); as an r[[s]]-module r' is the span of 1 plus J r' for J =  *)
(* (m, x), it is separated since J^n r' SUBSET m'^n, and r[[s]] is           *)
(* J-adically complete, so MODULE_NAKAYAMA_COMPLETE applies. The same holds  *)
(* with r' complete for any ideal j in place of m', if j is generated by     *)
(* h(m) and the x v (POWSER_EXTEND_SURJECTIVE_GEN). For r Noetherian every   *)
(* element of the adic completion r^ of r at j is congruent to one of r      *)
(* modulo every power of j r^ (ADIC_COMPLETION_RING_MAP_APPROX), r^ is       *)
(* Noetherian, as a quotient of a power series ring in finitely many         *)
(* variables (NOETHERIAN_ADIC_COMPLETION_RING), and at a maximal ideal m it  *)
(* is local and complete for its maximal ideal m r^, which contracts to m    *)
(* (NOETHERIAN_LOCAL_ADIC_COMPLETION_RING).                                  *)
(* ------------------------------------------------------------------------- *)

let POWSER_EXTEND_SURJECTIVE = prove
 (`!r r' m m' (h:A->B) (s:V->bool) x.
        ring_ideal r m /\ adically_complete r m /\
        local_ring r' /\ noetherian_ring r' /\ maximal_ideal r' m' /\
        adically_complete r' m' /\
        ring_homomorphism(r,r') h /\ IMAGE h m SUBSET m' /\
        (!y. y IN ring_carrier r'
             ==> ?a. a IN ring_carrier r /\ ring_sub r' y (h a) IN m') /\
        FINITE s /\ (!v. v IN s ==> x v IN m') /\
        m' SUBSET
        ring_setadd r' (ideal_generated r' (IMAGE h m UNION IMAGE x s))
                       (ideal_pow r' m' 2)
        ==> IMAGE (powser_extend (r,r') m' h x)
                  (ring_carrier(powser_ring r s)) =
            ring_carrier r'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `m':B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`] RING_HOMOMORPHISM_POWSER_EXTEND) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `m':B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`] POWSER_EXTEND_SUB_CONSTANT) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `m':B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`] POWSER_EXTEND_CONST) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `m':B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`] POWSER_EXTEND_VAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `E = powser_extend (r,r') m' (h:A->B) (x:V->B)` THEN
  ABBREV_TAC `J = {p | p IN ring_carrier(powser_ring r (s:V->bool)) /\
                       p monomial_1 IN (m:A->bool)}` THEN
  SUBGOAL_THEN
   `ring_ideal (powser_ring (r:A ring) (s:V->bool)) J /\
    adically_complete (powser_ring r s) J`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `m:A->bool`]
        POWSER_COEFF_IDEAL_POW_1) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_IDEAL_POWSER_COEFF_IDEAL_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ADICALLY_COMPLETE_POWSER_RING THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(powser_ring r (s:V->bool))
        ==> (E:((V->num)->A)->B) p IN ring_carrier r'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN J ==> (E:((V->num)->A)->B) p IN m'` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:(V->num)->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B)((p:(V->num)->A) monomial_1) IN m' /\
                  (h:A->B)(p monomial_1) IN ring_carrier r'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; FUN_IN_IMAGE; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(E:((V->num)->A)->B) p =
      ring_add r' (ring_sub r' (E p) ((h:A->B)(p monomial_1)))
                  (h(p monomial_1))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE `ring_add r (ring_sub r a b) b = a:B`];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`; `r':B ring`;
                 `E:((V->num)->A)->B`] MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`; `r':B ring`;
                 `E:((V->num)->A)->B`; `J:((V->num)->A)->bool`]
    RING_IDEAL_MODULE_IDEAL_PRODUCT_ALGEBRA) THEN
  ASM_REWRITE_TAC[algebra_module] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!c. c IN m ==> poly_const r c IN J) /\
    (!v. v IN s ==> poly_var r v IN (J:((V->num)->A)->bool))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM; POWSER_CONST; POWSER_VAR] THEN
    REWRITE_TAC[poly_const; poly_var] THEN
    SUBGOAL_THEN `!v:V. ~(monomial_1 = monomial_var v)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[monomial_1; monomial_var; FUN_EQ_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `v:V`) THEN ARITH_TAC;
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; IN_RING_IDEAL_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `m' SUBSET ideal_generated r' (IMAGE (h:A->B) m UNION IMAGE (x:V->B) s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NAKAYAMA_LEMMA_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`r':B ring`; `m':B->bool`] THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[noetherian_ring]; ALL_TAC] THEN
    UNDISCH_TAC
     `m' SUBSET ring_setadd r'
       (ideal_generated r' (IMAGE (h:A->B) m UNION IMAGE (x:V->B) s))
       (ideal_pow r' m' 2)` THEN
    REWRITE_TAC[num_CONV `2`; IDEAL_POW_SUC] THEN ASM_SIMP_TAC[IDEAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `m' SUBSET module_ideal_product (powser_ring r s)
     (ring_additive_group r',(\a y. ring_mul r' ((E:((V->num)->A)->B) a) y))
     J (ring_carrier r')`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `s SUBSET t ==> t SUBSET u ==> (s:B->bool) SUBSET u`)) THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier r /\ (h:A->B) c IN ring_carrier r'`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; ring_homomorphism;
                      FUN_IN_IMAGE];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                     `ring_additive_group r':B group`;
                     `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                     `J:((V->num)->A)->bool`; `ring_carrier r':B->bool`;
                     `poly_const r (c:A):(V->num)->A`; `ring_1 r':B`]
        MODULE_IDEAL_PRODUCT_INC) THEN
      ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_1; RING_MUL_RID];
      X_GEN_TAC `v:V` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:V->B) v IN ring_carrier r'` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                     `ring_additive_group r':B group`;
                     `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                     `J:((V->num)->A)->bool`; `ring_carrier r':B->bool`;
                     `poly_var r (v:V):(V->num)->A`; `ring_1 r':B`]
        MODULE_IDEAL_PRODUCT_INC) THEN
      ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_1; RING_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN J ==> p IN ring_carrier(powser_ring (r:A ring) (s:V->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. module_ideal_pow (powser_ring r s)
         (ring_additive_group r',(\a y. ring_mul r' ((E:((V->num)->A)->B) a) y))
         J n SUBSET ideal_pow r' m' n`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[MODULE_IDEAL_POW_0; FST; RING_ADDITIVE_GROUP; IDEAL_POW_0;
                   SUBSET_REFL];
      ASM_SIMP_TAC[MODULE_IDEAL_POW_SUC] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_IDEAL_IMP_SUBGROUP THEN
          REWRITE_TAC[RING_IDEAL_IDEAL_POW];
          REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
          MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
          ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]];
        MAP_EVERY X_GEN_TAC [`a:(V->num)->A`; `y:B`] THEN STRIP_TAC THEN
        REWRITE_TAC[IDEAL_POW_SUC] THEN
        MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
        ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[SUBSET; RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `INTERS {module_ideal_pow (powser_ring r s)
             (ring_additive_group r',
              (\a y. ring_mul r' ((E:((V->num)->A)->B) a) y)) J n |
            n IN (:num)} = {group_id (ring_additive_group r')}`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_ADDITIVE_GROUP] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r':B ring`; `m':B->bool`] ADICALLY_COMPLETE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[SUBSET; IDEAL_POW_0]; ASM_SMT_TAC[SUBSET]];
      REWRITE_TAC[SING_SUBSET; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                     `ring_additive_group r':B group`;
                     `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                     `module_ideal_pow (powser_ring r s)
                       (ring_additive_group r',
                        (\a y. ring_mul r' ((E:((V->num)->A)->B) a) y)) J n`]
        SUBMODULE_CLOSED) THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_POW; RING_ADDITIVE_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul (ring_additive_group r')
     (module_span (powser_ring r s)
       (ring_additive_group r',
        (\a y. ring_mul r' ((E:((V->num)->A)->B) a) y)) {ring_1 r'})
     (module_ideal_product (powser_ring r s)
       (ring_additive_group r',(\a y. ring_mul r' (E a) y)) J
       (group_carrier (ring_additive_group r'))) =
    group_carrier (ring_additive_group r')`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                   `ring_additive_group r':B group`;
                   `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                   `ring_1 r':B`] MODULE_SPAN_SING) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXTENSION; IN_GROUP_SETMUL; IN_ELIM_THM;
                RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`u:B`; `w:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:(V->num)->A`
        STRIP_ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[RING_MUL; RING_1] THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_sub:B ring->B->B->B`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(h:A->B) c IN ring_carrier r'` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`(h:A->B) c`; `ring_sub r' y ((h:A->B) c)`] THEN
      REPEAT CONJ_TAC THENL
       [EXISTS_TAC `poly_const r (c:A):(V->num)->A` THEN
        ASM_SIMP_TAC[POWSER_CONST; RING_MUL_RID];
        ASM SET_TAC[];
        ASM_SIMP_TAC[RING_RULE `ring_add r a (ring_sub r y a) = y:B`]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                 `ring_additive_group r':B group`;
                 `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                 `J:((V->num)->A)->bool`; `{ring_1 r':B}`]
    MODULE_NAKAYAMA_COMPLETE) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN
  ANTS_TAC THENL [REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                 `ring_additive_group r':B group`;
                 `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                 `ring_1 r':B`] MODULE_SPAN_SING) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_MUL_RID]);;

let POWSER_EXTEND_SURJECTIVE_GEN = prove
 (`!r r' m j (h:A->B) (s:V->bool) x.
        ring_ideal r m /\ adically_complete r m /\
        ring_ideal r' j /\ adically_complete r' j /\
        ring_homomorphism(r,r') h /\ IMAGE h m SUBSET j /\
        (!y. y IN ring_carrier r'
             ==> ?a. a IN ring_carrier r /\ ring_sub r' y (h a) IN j) /\
        FINITE s /\ (!v. v IN s ==> x v IN j) /\
        j SUBSET ideal_generated r' (IMAGE h m UNION IMAGE x s)
        ==> IMAGE (powser_extend (r,r') j h x)
                  (ring_carrier(powser_ring r s)) =
            ring_carrier r'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`] RING_HOMOMORPHISM_POWSER_EXTEND) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`] POWSER_EXTEND_SUB_CONSTANT) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`] POWSER_EXTEND_CONST) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`;
                 `s:V->bool`; `x:V->B`] POWSER_EXTEND_VAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `E = powser_extend (r,r') j (h:A->B) (x:V->B)` THEN
  ABBREV_TAC `J = {p | p IN ring_carrier(powser_ring r (s:V->bool)) /\
                       p monomial_1 IN (m:A->bool)}` THEN
  SUBGOAL_THEN
   `ring_ideal (powser_ring (r:A ring) (s:V->bool)) J /\
    adically_complete (powser_ring r s) J`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `m:A->bool`]
        POWSER_COEFF_IDEAL_POW_1) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_IDEAL_POWSER_COEFF_IDEAL_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ADICALLY_COMPLETE_POWSER_RING THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(powser_ring r (s:V->bool))
        ==> (E:((V->num)->A)->B) p IN ring_carrier r'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN J ==> (E:((V->num)->A)->B) p IN j` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:(V->num)->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B)((p:(V->num)->A) monomial_1) IN j /\
                  (h:A->B)(p monomial_1) IN ring_carrier r'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; FUN_IN_IMAGE; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(E:((V->num)->A)->B) p =
      ring_add r' (ring_sub r' (E p) ((h:A->B)(p monomial_1)))
                  (h(p monomial_1))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE `ring_add r (ring_sub r a b) b = a:B`];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`; `r':B ring`;
                 `E:((V->num)->A)->B`] MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`; `r':B ring`;
                 `E:((V->num)->A)->B`; `J:((V->num)->A)->bool`]
    RING_IDEAL_MODULE_IDEAL_PRODUCT_ALGEBRA) THEN
  ASM_REWRITE_TAC[algebra_module] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!c. c IN m ==> poly_const r c IN J) /\
    (!v. v IN s ==> poly_var r v IN (J:((V->num)->A)->bool))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM; POWSER_CONST; POWSER_VAR] THEN
    REWRITE_TAC[poly_const; poly_var] THEN
    SUBGOAL_THEN `!v:V. ~(monomial_1 = monomial_var v)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[monomial_1; monomial_var; FUN_EQ_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `v:V`) THEN ARITH_TAC;
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; IN_RING_IDEAL_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `j SUBSET module_ideal_product (powser_ring r s)
     (ring_additive_group r',(\a y. ring_mul r' ((E:((V->num)->A)->B) a) y))
     J (ring_carrier r')`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `s SUBSET t ==> t SUBSET u ==> (s:B->bool) SUBSET u`)) THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier r /\ (h:A->B) c IN ring_carrier r'`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; ring_homomorphism;
                      FUN_IN_IMAGE];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                     `ring_additive_group r':B group`;
                     `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                     `J:((V->num)->A)->bool`; `ring_carrier r':B->bool`;
                     `poly_const r (c:A):(V->num)->A`; `ring_1 r':B`]
        MODULE_IDEAL_PRODUCT_INC) THEN
      ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_1; RING_MUL_RID];
      X_GEN_TAC `v:V` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:V->B) v IN ring_carrier r'` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                     `ring_additive_group r':B group`;
                     `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                     `J:((V->num)->A)->bool`; `ring_carrier r':B->bool`;
                     `poly_var r (v:V):(V->num)->A`; `ring_1 r':B`]
        MODULE_IDEAL_PRODUCT_INC) THEN
      ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_1; RING_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN J ==> p IN ring_carrier(powser_ring (r:A ring) (s:V->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. module_ideal_pow (powser_ring r s)
         (ring_additive_group r',(\a y. ring_mul r' ((E:((V->num)->A)->B) a) y))
         J n SUBSET ideal_pow r' j n`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[MODULE_IDEAL_POW_0; FST; RING_ADDITIVE_GROUP; IDEAL_POW_0;
                   SUBSET_REFL];
      ASM_SIMP_TAC[MODULE_IDEAL_POW_SUC] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_IDEAL_IMP_SUBGROUP THEN
          REWRITE_TAC[RING_IDEAL_IDEAL_POW];
          REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
          MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
          ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]];
        MAP_EVERY X_GEN_TAC [`a:(V->num)->A`; `y:B`] THEN STRIP_TAC THEN
        REWRITE_TAC[IDEAL_POW_SUC] THEN
        MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
        ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[SUBSET; RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `INTERS {module_ideal_pow (powser_ring r s)
             (ring_additive_group r',
              (\a y. ring_mul r' ((E:((V->num)->A)->B) a) y)) J n |
            n IN (:num)} = {group_id (ring_additive_group r')}`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_ADDITIVE_GROUP] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r':B ring`; `j:B->bool`] ADICALLY_COMPLETE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[SUBSET; IDEAL_POW_0]; ASM_SMT_TAC[SUBSET]];
      REWRITE_TAC[SING_SUBSET; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                     `ring_additive_group r':B group`;
                     `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                     `module_ideal_pow (powser_ring r s)
                       (ring_additive_group r',
                        (\a y. ring_mul r' ((E:((V->num)->A)->B) a) y)) J n`]
        SUBMODULE_CLOSED) THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_POW; RING_ADDITIVE_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul (ring_additive_group r')
     (module_span (powser_ring r s)
       (ring_additive_group r',
        (\a y. ring_mul r' ((E:((V->num)->A)->B) a) y)) {ring_1 r'})
     (module_ideal_product (powser_ring r s)
       (ring_additive_group r',(\a y. ring_mul r' (E a) y)) J
       (group_carrier (ring_additive_group r'))) =
    group_carrier (ring_additive_group r')`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                   `ring_additive_group r':B group`;
                   `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                   `ring_1 r':B`] MODULE_SPAN_SING) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXTENSION; IN_GROUP_SETMUL; IN_ELIM_THM;
                RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`u:B`; `w:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:(V->num)->A`
        STRIP_ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[RING_MUL; RING_1] THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_sub:B ring->B->B->B`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(h:A->B) c IN ring_carrier r'` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`(h:A->B) c`; `ring_sub r' y ((h:A->B) c)`] THEN
      REPEAT CONJ_TAC THENL
       [EXISTS_TAC `poly_const r (c:A):(V->num)->A` THEN
        ASM_SIMP_TAC[POWSER_CONST; RING_MUL_RID];
        ASM SET_TAC[];
        ASM_SIMP_TAC[RING_RULE `ring_add r a (ring_sub r y a) = y:B`]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                 `ring_additive_group r':B group`;
                 `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                 `J:((V->num)->A)->bool`; `{ring_1 r':B}`]
    MODULE_NAKAYAMA_COMPLETE) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN
  ANTS_TAC THENL [REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                 `ring_additive_group r':B group`;
                 `\a y. ring_mul r' ((E:((V->num)->A)->B) a) y`;
                 `ring_1 r':B`] MODULE_SPAN_SING) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_MUL_RID]);;

let ADIC_COMPLETION_RING_MAP_APPROX = prove
 (`!r (j:A->bool) y n.
        noetherian_ring r /\ ring_ideal r j /\
        y IN ring_carrier(adic_completion_ring r j)
        ==> ?a. a IN ring_carrier r /\
                ring_sub (adic_completion_ring r j) y
                         (adic_completion_ring_map r j a) IN
                ideal_pow (adic_completion_ring r j)
                 (ideal_generated (adic_completion_ring r j)
                   (IMAGE (adic_completion_ring_map r j) j)) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `y:num->A->bool`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IDEAL_POW_ADIC_COMPLETION_RING; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r j (a:A) IN
    ring_carrier(adic_completion_ring r j)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB (ISPECL
    [`r:A ring`; `j:A->bool`; `n:num`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT))) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_REWRITE_TAC[adic_completion_ring_map] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_0(quotient_ring r (ideal_pow r (j:A->bool) n))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUB_REFL THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_POW]]);;

let NOETHERIAN_ADIC_COMPLETION_RING = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j
        ==> noetherian_ring(adic_completion_ring r j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:A->bool` o
    GEN_REWRITE_RULE I [noetherian_ring]) THEN
  ASM_REWRITE_TAC[finitely_generated_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:A->bool) SUBSET j` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `k = ideal_generated (adic_completion_ring r j)
          (IMAGE (adic_completion_ring_map r j) (j:A->bool))` THEN
  SUBGOAL_THEN
   `ring_ideal (adic_completion_ring r j) (k:(num->A->bool)->bool) /\
    adically_complete (adic_completion_ring r j) k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED;
                 ADICALLY_COMPLETE_ADIC_COMPLETION_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,adic_completion_ring r j)
                     (adic_completion_ring_map r (j:A->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A. v IN t ==> adic_completion_ring_map r j v IN
                     (k:(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "k" THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE;
                    RING_IDEAL_IMP_SUBSET];
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `adically_complete r {ring_0 r:A}` ASSUME_TAC THENL
   [MATCH_MP_TAC ADICALLY_COMPLETE_NILPOTENT THEN EXISTS_TAC `1:num` THEN
    SIMP_TAC[RING_IDEAL_0; IDEAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (adic_completion_ring_map r j) {ring_0 r:A} SUBSET
    (k:(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_CLAUSES; SING_SUBSET] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(adic_completion_ring r j)
        ==> ?a:A. a IN ring_carrier r /\
                  ring_sub (adic_completion_ring r j) y
                   (adic_completion_ring_map r j a) IN k`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:num->A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `y:num->A->bool`; `1:num`]
      ADIC_COMPLETION_RING_MAP_APPROX) THEN
    ASM_SIMP_TAC[IDEAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(k:(num->A->bool)->bool) SUBSET
    ideal_generated (adic_completion_ring r j)
     (IMAGE (adic_completion_ring_map r j) {ring_0 r} UNION
      IMAGE (adic_completion_ring_map r j) (t:A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ideal_generated (adic_completion_ring r j)
       (IMAGE (adic_completion_ring_map r j) (t:A->bool))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "k" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      SUBGOAL_THEN
       `IMAGE (adic_completion_ring_map r j) (j:A->bool) =
        IMAGE (adic_completion_ring_map r j) (ideal_generated r t)`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IDEAL_GENERATED_MONO THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `adic_completion_ring r (j:A->bool)`; `{ring_0 r:A}`;
    `k:(num->A->bool)->bool`; `adic_completion_ring_map r (j:A->bool)`;
    `t:A->bool`; `adic_completion_ring_map r (j:A->bool)`]
   POWSER_EXTEND_SURJECTIVE_GEN) THEN
  ASM_REWRITE_TAC[RING_IDEAL_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`powser_ring (r:A ring) (t:A->bool)`;
    `adic_completion_ring r (j:A->bool)`;
    `powser_extend (r,adic_completion_ring r j) k
      (adic_completion_ring_map r j) (adic_completion_ring_map r (j:A->bool))`]
   NOETHERIAN_RING_EPIMORPHIC_IMAGE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ring_epimorphism; NOETHERIAN_POWSER_RING] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN ASM_REWRITE_TAC[]);;

let NOETHERIAN_LOCAL_ADIC_COMPLETION_RING = prove
 (`!r m:A->bool.
        noetherian_ring r /\ maximal_ideal r m
        ==> noetherian_ring(adic_completion_ring r m) /\
            local_ring(adic_completion_ring r m) /\
            maximal_ideal (adic_completion_ring r m)
             (ideal_generated (adic_completion_ring r m)
               (IMAGE (adic_completion_ring_map r m) m)) /\
            adically_complete (adic_completion_ring r m)
             (ideal_generated (adic_completion_ring r m)
               (IMAGE (adic_completion_ring_map r m) m)) /\
            {a | a IN ring_carrier r /\
                 adic_completion_ring_map r m a IN
                 ideal_generated (adic_completion_ring r m)
                  (IMAGE (adic_completion_ring_map r m) m)} = m /\
            (!y. y IN ring_carrier(adic_completion_ring r m)
                 ==> ?a. a IN ring_carrier r /\
                         ring_sub (adic_completion_ring r m) y
                          (adic_completion_ring_map r m a) IN
                         ideal_generated (adic_completion_ring r m)
                          (IMAGE (adic_completion_ring_map r m) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  ASM_SIMP_TAC[NOETHERIAN_ADIC_COMPLETION_RING; LOCAL_ADIC_COMPLETION_RING] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ADIC_COMPLETION_RING_IDEAL] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `adic_completion_ring_map r m (a:A) IN
        ring_carrier(adic_completion_ring r m)`
      (fun th -> REWRITE_TAC[th]) THENL
       [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
          RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
        ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[adic_completion_ring_map; IDEAL_POW_1;
                   RING_COSET_EQ_IDEAL];
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `y:num->A->bool`; `1:num`]
      ADIC_COMPLETION_RING_MAP_APPROX) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IDEAL_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* Presentations by power series, the form used in deformation theory. Under *)
(* the hypotheses of POWSER_EXTEND_SURJECTIVE, with the n = CARD s elements  *)
(* x v of m' generating m' modulo m'^2 + h(m) r', the evaluation is an       *)
(* epimorphism and r' is isomorphic to r[[s]] / K for K its kernel. For      *)
(* example a complete Noetherian local O-algebra A with the residue field of *)
(* O is a quotient of O[[x_1,...,x_n]] when x_1,...,x_n generate m_A modulo  *)
(* m_A^2 + m_O A.                                                            *)
(* ------------------------------------------------------------------------- *)

let POWSER_EXTEND_PRESENTATION = prove
 (`!r r' m m' (h:A->B) (s:V->bool) x.
        ring_ideal r m /\ adically_complete r m /\
        local_ring r' /\ noetherian_ring r' /\ maximal_ideal r' m' /\
        adically_complete r' m' /\
        ring_homomorphism(r,r') h /\ IMAGE h m SUBSET m' /\
        (!y. y IN ring_carrier r'
             ==> ?a. a IN ring_carrier r /\ ring_sub r' y (h a) IN m') /\
        FINITE s /\ (!v. v IN s ==> x v IN m') /\
        m' SUBSET
        ring_setadd r' (ideal_generated r' (IMAGE h m UNION IMAGE x s))
                       (ideal_pow r' m' 2)
        ==> ring_epimorphism(powser_ring r s,r')
                            (powser_extend (r,r') m' h x) /\
            ring_ideal (powser_ring r s)
             (ring_kernel (powser_ring r s,r') (powser_extend (r,r') m' h x)) /\
            quotient_ring (powser_ring r s)
             (ring_kernel (powser_ring r s,r') (powser_extend (r,r') m' h x))
            isomorphic_ring r'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
  SIMP_TAC[FIRST_RING_EPIMORPHISM_THEOREM; RING_IDEAL_RING_KERNEL;
           RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
  REWRITE_TAC[ring_epimorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN
    ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL];
    MATCH_MP_TAC POWSER_EXTEND_SURJECTIVE THEN EXISTS_TAC `m:A->bool` THEN
    FIRST_X_ASSUM ACCEPT_TAC]);;

let POWSER_PRESENTATION = prove
 (`!r r' m m' (h:A->B) (s:V->bool) x.
        ring_ideal r m /\ adically_complete r m /\
        local_ring r' /\ noetherian_ring r' /\ maximal_ideal r' m' /\
        adically_complete r' m' /\
        ring_homomorphism(r,r') h /\ IMAGE h m SUBSET m' /\
        (!y. y IN ring_carrier r'
             ==> ?a. a IN ring_carrier r /\ ring_sub r' y (h a) IN m') /\
        FINITE s /\ (!v. v IN s ==> x v IN m') /\
        m' SUBSET
        ring_setadd r' (ideal_generated r' (IMAGE h m UNION IMAGE x s))
                       (ideal_pow r' m' 2)
        ==> ?k. ring_ideal (powser_ring r s) k /\
                quotient_ring (powser_ring r s) k isomorphic_ring r'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP POWSER_EXTEND_PRESENTATION) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The least number of variables. With r, r', h as in                        *)
(* POWSER_EXTEND_SURJECTIVE, let n be the embedding dimension of r'/h(m) r', *)
(* the dimension of m'/(m'^2 + h(m) r') over the residue field. Every family *)
(* of elements of m' generating m' modulo m'^2 + h(m) r' has at least n      *)
(* elements, and some family has exactly n, so r' is a quotient of a power   *)
(* series ring over r in n variables (POWSER_PRESENTATION_MINIMAL). The      *)
(* proof applies EMBEDDING_DIMENSION_GENERATORS of regular.ml to the         *)
(* Noetherian local ring r'/h(m) r' and lifts generators of its maximal      *)
(* ideal; the lower bound uses Nakayama in r'.                               *)
(* ------------------------------------------------------------------------- *)

let POWSER_PRESENTATION_MINIMAL = prove
 (`!r r' m m' (h:A->B).
        ring_ideal r m /\ adically_complete r m /\
        local_ring r' /\ noetherian_ring r' /\ maximal_ideal r' m' /\
        adically_complete r' m' /\
        ring_homomorphism(r,r') h /\ IMAGE h m SUBSET m' /\
        (!y. y IN ring_carrier r'
             ==> ?a. a IN ring_carrier r /\ ring_sub r' y (h a) IN m')
        ==> (!(s:V->bool) x.
                FINITE s /\ (!v. v IN s ==> x v IN m') /\
                m' SUBSET
                ring_setadd r' (ideal_generated r' (IMAGE h m UNION IMAGE x s))
                               (ideal_pow r' m' 2)
                ==> embedding_dimension
                     (quotient_ring r' (ideal_generated r' (IMAGE h m)))
                    <= CARD s) /\
            (?s:(B->bool)->bool k.
                FINITE s /\
                CARD s = embedding_dimension
                          (quotient_ring r' (ideal_generated r' (IMAGE h m))) /\
                ring_ideal (powser_ring r s) k /\
                quotient_ring (powser_ring r s) k isomorphic_ring r')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  ABBREV_TAC `i = ideal_generated r' (IMAGE (h:A->B) m)` THEN
  SUBGOAL_THEN `ring_ideal r' (i:B->bool) /\ i SUBSET m'` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r':B ring`; `m':B->bool`; `i:B->bool`]
    NOETHERIAN_LOCAL_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`quotient_ring r' (i:B->bool)`;
                 `IMAGE (ring_coset r' i) (m':B->bool)`]
    EMBEDDING_DIMENSION_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "le") (LABEL_TAC "ex")) THEN
  MP_TAC(ISPECL [`r':B ring`; `i:B->bool`] RING_EPIMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:V->bool`; `x:V->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `m' SUBSET ideal_generated r' (IMAGE (h:A->B) m UNION IMAGE (x:V->B) s)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NAKAYAMA_LEMMA_LOCAL THEN
      MAP_EVERY EXISTS_TAC [`r':B ring`; `m':B->bool`] THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; RING_IDEAL_IDEAL_GENERATED] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[noetherian_ring]; ALL_TAC] THEN
      UNDISCH_TAC
       `m' SUBSET ring_setadd r'
         (ideal_generated r' (IMAGE (h:A->B) m UNION IMAGE (x:V->B) s))
         (ideal_pow r' m' 2)` THEN
      REWRITE_TAC[num_CONV `2`; IDEAL_POW_SUC] THEN ASM_SIMP_TAC[IDEAL_POW_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `!v. v IN s ==> (x:V->B) v IN ring_carrier r'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier r'
                    ==> ring_coset r' (i:B->bool) y IN
                        ring_carrier(quotient_ring r' i)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
    TRANS_TAC LE_TRANS
     `CARD(IMAGE (ring_coset r' i) (IMAGE (x:V->B) s))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[CARD_IMAGE_LE; FINITE_IMAGE; LE_TRANS]] THEN
    USE_THEN "le" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `v:V` THEN
    DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
    TRANS_TAC SUBSET_TRANS
     `IMAGE (ring_coset r' i)
       (ideal_generated r' (IMAGE (h:A->B) m UNION IMAGE (x:V->B) s))` THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!a. a IN m ==> (h:A->B) a IN m' /\ h a IN ring_carrier r'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (h:A->B) m SUBSET m'` THEN
    MP_TAC(ISPECL [`r':B ring`; `m':B->bool`] RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r':B ring`; `quotient_ring r' (i:B->bool)`;
                 `ring_coset r' (i:B->bool)`;
                 `IMAGE (h:A->B) m UNION IMAGE (x:V->B) s`]
    IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IMAGE_UNION]] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; UNION_SUBSET] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_coset r' i ((h:A->B) a) = ring_0(quotient_ring r' i)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN
      EXPAND_TAC "i" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]];
    REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    USE_THEN "ex" (X_CHOOSE_THEN `t:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `x = \z:B->bool. @y. y IN m' /\ ring_coset r' (i:B->bool) y = z` THEN
  SUBGOAL_THEN
   `!z. z IN t ==> (x:(B->bool)->B) z IN m' /\
                   ring_coset r' (i:B->bool) (x z) = z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "x" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:B->bool` o REWRITE_RULE[SUBSET] o
      check (fun th -> is_comb(concl th) &&
             can (find_term ((=) `t:(B->bool)->bool`)) (concl th) &&
             can (find_term
                   ((=) `IMAGE:(B->B->bool)->(B->bool)->(B->bool)->bool`))
                 (concl th) &&
             not(is_eq(concl th)))) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `m:A->bool`; `m':B->bool`;
                 `h:A->B`; `t:(B->bool)->bool`; `x:(B->bool)->B`]
    POWSER_PRESENTATION) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_TAC `k:(((B->bool)->num)->A)->bool`) THEN
    MAP_EVERY EXISTS_TAC [`t:(B->bool)->bool`;
                          `k:(((B->bool)->num)->A)->bool`] THEN
    ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `m' SUBSET ring_carrier(r':B ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier r'` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:B) IN m'` THEN
    UNDISCH_TAC `m' SUBSET ring_carrier(r':B ring)` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (x:(B->bool)->B) t SUBSET ring_carrier r'`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `z:B->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `m' SUBSET ring_carrier(r':B ring)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (ring_coset r' i) (IMAGE (x:(B->bool)->B) t) = t`
  ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
  X_GEN_TAC `z:B->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `v:B` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `w:B->bool` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN EXISTS_TAC `(x:(B->bool)->B) z` THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `z:B->bool` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r':B ring`; `quotient_ring r' (i:B->bool)`;
                 `ring_coset r' (i:B->bool)`;
                 `IMAGE (x:(B->bool)->B) t`]
    IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_coset r' i (y:B) IN
    IMAGE (ring_coset r' i) (ideal_generated r' (IMAGE (x:(B->bool)->B) t))`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(w:B) IN ring_carrier r'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r':B ring`; `IMAGE (x:(B->bool)->B) t`]
      IDEAL_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub r' (y:B) w IN i` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r':B ring`; `i:B->bool`; `y:B`; `w:B`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_setadd; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`y:B`; `ring_0 r':B`] THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW; RING_ADD_RZERO] THEN
    SUBGOAL_THEN `(y:B) = ring_add r' w (ring_sub r' y w)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_RULE `ring_add r w (ring_sub r y w) = y:B`]; ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r':B ring`; `IMAGE (x:(B->bool)->B) t`;
                   `IMAGE (h:A->B) m UNION IMAGE (x:(B->bool)->B) t`]
      IDEAL_GENERATED_MONO) THEN
    REWRITE_TAC[SUBSET_UNION; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `ring_sub r' (y:B) w IN i` THEN EXPAND_TAC "i" THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> x IN s ==> (x:B) IN t`) THEN
    MATCH_MP_TAC IDEAL_GENERATED_MONO THEN REWRITE_TAC[SUBSET_UNION]]]);;

(* ------------------------------------------------------------------------- *)
(* Finite algebras over complete local rings. If r is Noetherian and         *)
(* complete for the j-adic topology, every finite r-algebra s is complete    *)
(* for the extended ideal js (Eisenbud, Theorem 7.2a, p. 183). The aim of    *)
(* the file is the decomposition of a finite algebra over a complete local   *)
(* Noetherian ring as the product of its localizations at its finitely many  *)
(* maximal ideals (Eisenbud, Corollary 7.6, p. 188). That is the step T =    *)
(* prod T_m for Hecke algebras.                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Completeness of finite algebras. For h: r -> s, the powers of the         *)
(* extended ideal js are the powers of j acting on s as an r-module          *)
(* (IDEAL_POW_ALGEBRA_MODULE, from IDEAL_PROD_ALGEBRA_MODULE). The           *)
(* bicommutant of an endomorphism of a finitely generated module over a      *)
(* Noetherian ring is a finite algebra (FINITE_ALGEBRA_MODULE_BICOMMUTANT).  *)
(* If r is Noetherian and j-adically complete and s is finite over r, then s *)
(* is js-adically complete (ADICALLY_COMPLETE_FINITE_ALGEBRA). Separation is *)
(* the Krull intersection theorem over r. For convergence, the steps of a    *)
(* Cauchy sequence are written over a finite set of generators with          *)
(* coefficients in the powers of j (MODULE_IDEAL_POW_SPAN_REPRESENTATION),   *)
(* and the coefficients are summed in r.                                     *)
(* ------------------------------------------------------------------------- *)

let IDEAL_PROD_ALGEBRA_MODULE = prove
 (`!r s (h:A->B) j k.
        ring_homomorphism(r,s) h /\ ring_ideal r j /\ ring_ideal s k
        ==> ideal_prod s (ideal_generated s (IMAGE h j)) k =
            module_ideal_product r (algebra_module (r,s) h) j k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[algebra_module] o
    MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  REWRITE_TAC[ideal_prod; algebra_module; module_ideal_product] THEN
  SUBGOAL_THEN
   `(!a:A. a IN j ==> a IN ring_carrier r) /\
    (!a:A. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s) /\
    (!x:B. x IN k ==> x IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) j SUBSET ring_carrier s` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{ring_mul (s:B ring) ((h:A->B) a) x | a,x | a IN j /\ x IN k}
    SUBSET ring_carrier s` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(ring_additive_group (s:B ring),(\a x. ring_mul s
    ((h:A->B) a) x))`; `{ring_mul (s:B ring) ((h:A->B) a) x | a,x | a IN j /\ x
    IN k}`] SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal s (module_span (r:A ring) (ring_additive_group (s:B
    ring),(\a x. ring_mul s ((h:A->B) a) x)) {ring_mul (s:B ring) ((h:A->B) a)
    x | a,x | a IN j /\ x IN k})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_ideal] THEN
    MAP_EVERY X_GEN_TAC [`c:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(module_span (r:A ring) (ring_additive_group (s:B ring),(\a x. ring_mul s
       ((h:A->B) a) x)) {ring_mul (s:B ring) ((h:A->B) a) x | a,x | a IN j /\ x
       IN k}) SUBSET {z | z IN ring_carrier s /\ ring_mul s c z IN (module_span
       (r:A ring) (ring_additive_group (s:B ring),(\a x. ring_mul s ((h:A->B)
       a) x)) {ring_mul (s:B ring) ((h:A->B) a) x | a,x | a IN j /\ x IN k})}`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER] THEN
      CONJ_TAC THENL [CONJ_TAC; ALL_TAC] THENL
       [ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL_RZERO;
                     RING_MUL_RNEG; RING_ADD_LDISTRIB];
        MAP_EVERY X_GEN_TAC [`a:A`; `z:B`] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RING_MUL] THEN
        SUBGOAL_THEN
         `ring_mul s c (ring_mul s ((h:A->B) a) z) =
          ring_mul s (h a) (ring_mul s c z)`
        SUBST1_TAC THENL [ASM_SIMP_TAC[RING_RULE `ring_mul (r:B ring) c
          (ring_mul r d z) = ring_mul r d (ring_mul r c z)`]; ASM_SIMP_TAC[]];
        X_GEN_TAC `z:B` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
        ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [`a:A`; `ring_mul (s:B ring) c x`] THEN
        ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; RING_RULE `ring_mul (r:B ring) c
          (ring_mul r d z) = ring_mul r d (ring_mul r c z)`]];
      DISCH_THEN(MP_TAC o SPEC `y:B` o REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ideal_generated (s:B ring) (IMAGE (h:A->B) j)) SUBSET {c | c IN
     ring_carrier s /\
                    !y. y IN k ==> ring_mul s c y IN (module_span (r:A ring)
                      (ring_additive_group (s:B ring),(\a x. ring_mul s
                      ((h:A->B) a) x)) {ring_mul (s:B ring) ((h:A->B) a) x |
                      a,x | a IN j /\ x IN k})}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `y:B`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL; RING_MUL_LZERO;
                   RING_MUL_LNEG; RING_ADD_RDISTRIB; GSYM RING_MUL_ASSOC;
                   IN_RING_IDEAL_LMUL]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_setmul; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `z:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(ideal_generated (s:B ring) (IMAGE (h:A->B) j)) SUBSET {c | c
      IN ring_carrier s /\
                    !y. y IN k ==> ring_mul s c y IN (module_span (r:A ring)
                      (ring_additive_group (s:B ring),(\a x. ring_mul s
                      ((h:A->B) a) x)) {ring_mul (s:B ring) ((h:A->B) a) x |
                      a,x | a IN j /\ x IN k})}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `c:B`) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    REWRITE_TAC[submodule; RING_ADDITIVE_GROUP] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_IDEAL_IMP_SUBGROUP THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `z:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`s:B ring`; `ring_setmul s (ideal_generated (s:B ring)
        (IMAGE (h:A->B) j)) k`]
        IDEAL_GENERATED_SUBSET_CARRIER) THEN
      REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`(h:A->B) a`; `x:B`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[]]]);;

let IDEAL_POW_ALGEBRA_MODULE = prove
 (`!r s (h:A->B) j n.
        ring_homomorphism(r,s) h /\ ring_ideal r j
        ==> ideal_pow s (ideal_generated s (IMAGE h j)) n =
            module_ideal_pow r (algebra_module (r,s) h) j n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[IDEAL_POW_0; MODULE_IDEAL_POW_0] THEN
    REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP];
    ASM_SIMP_TAC[IDEAL_POW_SUC; MODULE_IDEAL_POW_SUC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IDEAL_PROD_ALGEBRA_MODULE THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]]);;

let FINITE_ALGEBRA_MODULE_BICOMMUTANT = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (h:B->B).
     noetherian_ring r /\ module r (G,e) /\
     finitely_generated_module r (G,e) /\
     module_homomorphism r ((G,e),(G,e)) h
     ==> finite_algebra (r,module_bicommutant r (G,e) h)
           (\a. RESTRICTION (group_carrier G) (e a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`]
    MODULE_BICOMMUTANT_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[finite_algebra] THEN
  MP_TAC(ASSUME
    `finitely_generated_module (r:A ring) (G:B group,e:A->B->B)`) THEN
  REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`]
    MODULE_BICOMMUTANT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NOETHERIAN_IMP_FINITELY_GENERATED_MODULE THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`;
    `algebra_module (r,module_bicommutant (r:A ring) (G:B group,e:A->B->B)
      (h:B->B)) (\a. RESTRICTION (group_carrier (G:B group)) ((e:A->B->B) a))`;
    `product_module (b:B->bool) (\y:B. (G:B group,e:A->B->B))`;
      `(\f:B->B. RESTRICTION
        (b:B->bool) f)`] NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    MATCH_MP_TAC NOETHERIAN_PRODUCT_MODULE THEN
    ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED]] THEN
  SUBGOAL_THEN
   `!f1:B->B. f1 IN ring_carrier(module_bicommutant (r:A ring)
       (G:B group,e:A->B->B) (h:B->B))
        ==> f1 IN EXTENSIONAL (group_carrier G) /\
            module_homomorphism r ((G,e),(G,e)) f1 /\
            (!x. x IN group_carrier G ==> f1 x IN group_carrier G)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN] THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                     `(G:B group,e:A->B->B)`; `f1:B->B`]
        MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[FST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN b ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[module_monomorphism; algebra_module; product_module] THEN
  REWRITE_TAC[module_homomorphism; group_monomorphism; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; PRODUCT_GROUP] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ring_add"
    with Failure _ -> false)) THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ring_mul"
    with Failure _ -> false)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; cartesian_product] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c /\ d ==> ((a /\ b) /\ c) /\ (a /\ b)
      /\ d`) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f1:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RESTRICTION]];
    MAP_EVERY X_GEN_TAC [`f1:B->B`; `f2:B->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RESTRICTION]];
    MAP_EVERY X_GEN_TAC [`a:A`; `f1:B->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RESTRICTION]];
    MAP_EVERY X_GEN_TAC [`f1:B->B`; `f2:B->B`] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier G:B->bool` THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC
      (BINDER_CONV o LAND_CONV o RAND_CONV) [SYM th]) o check (fun th ->
        try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "module_span"
        with Failure _ -> false)) THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                         `e:A->B->B`] MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
    ASM_SIMP_TAC[]]);;

let ADICALLY_COMPLETE_FINITE_ALGEBRA = prove
 (`!r s (h:A->B) j.
        noetherian_ring r /\ ring_ideal r j /\ adically_complete r j /\
        finite_algebra (r,s) h
        ==> adically_complete s (ideal_generated s (IMAGE h j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_algebra] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[algebra_module] o
    MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ideal_pow s (ideal_generated (s:B ring) (IMAGE (h:A->B) j))
    n = module_ideal_pow r (ring_additive_group (s:B ring),(\a x. ring_mul s
    ((h:A->B) a) x)) j n`
  ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
      `j:A->bool`; `n:num`] IDEAL_POW_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_ideal s (module_ideal_pow r (ring_additive_group (s:B
    ring),(\a x. ring_mul s ((h:A->B) a) x)) j n)` ASSUME_TAC
  THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `(ideal_generated (s:B ring) (IMAGE (h:A->B) j))`]
    ADICALLY_COMPLETE) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(ring_additive_group (s:B ring),(\a x. ring_mul
      s ((h:A->B) a) x))`; `j:A->bool`; `a:B`]
      KRULL_INTERSECTION_JACOBSON) THEN
    ASM_SIMP_TAC[ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL;
                 RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  X_GEN_TAC `u:num->B` THEN STRIP_TAC THEN
  UNDISCH_TAC `finitely_generated_module r (ring_additive_group (s:B ring),(\a
    x. ring_mul s ((h:A->B) a) x))` THEN
  REWRITE_TAC[finitely_generated_module; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!z:B. z IN gs ==> z IN ring_carrier s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?c:num->B->A. !n. (!z. c n z IN ideal_pow r j n) /\
        ring_sub s ((u:num->B) (SUC n)) (u n) =
        ring_sum s gs (\z. ring_mul s ((h:A->B) (c n z)) z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group (s:B ring)`;
      `\a x. ring_mul (s:B ring) ((h:A->B) a) x`; `j:A->bool`;
      `gs:B->bool`; `n:num`; `ring_sub s ((u:num->B) (SUC n)) (u n)`]
      MODULE_IDEAL_POW_SPAN_REPRESENTATION) THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP; GROUP_SUM_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n z. (c:num->B->A) n z IN ring_carrier r` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) n`]
      RING_IDEAL_IMP_SUBSET) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:B. ring_0 (r:A ring)`;
    `\(t:B->A) (n:num) (z:B). ring_add r (t z) ((c:num->B->A) n z)`]
    num_RECURSION) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `sm:num->B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n z. (sm:num->B->A) n z IN ring_carrier r` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[RING_0; RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?al:B->A. !z. al z IN ring_carrier r /\
                  !n. ring_sub r (al z) (sm n z) IN ideal_pow r j n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `z:B` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\n. (sm:num->B->A) n z` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:num->A`)) THEN
    ASM_SIMP_TAC[RING_RULE `ring_sub (r:A ring) (ring_add r x y) x = y`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_sub s ((u:num->B) n) (u 0) =
        ring_sum s gs (\z. ring_mul s ((h:A->B) (sm n z)) z)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_REFL] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_SUM_EQ_0 THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism(r,s) (h:A->B)`); RING_MUL_LZERO];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_add s (ring_sub s ((u:num->B) (SUC n)) (u n))
                           (ring_sub s (u n) (u 0))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE `ring_add (r:B ring) (ring_sub r x y)
                                 (ring_sub r y z) = ring_sub r x z`) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum s gs (\z. ring_add s
       (ring_mul s ((h:A->B) ((sm:num->B->A) n z)) z)
       (ring_mul s (h ((c:num->B->A) n z)) z))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_ADD; RING_MUL; RING_SUM; RING_ADD_SYM];
      MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
        (ASSUME `ring_homomorphism(r,s) (h:A->B)`); RING_ADD_RDISTRIB]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_add s ((u:num->B) 0)
    (ring_sum s gs (\z. ring_mul s ((h:A->B) (al z)) z))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_SUM]; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `ring_sub s (ring_add s ((u:num->B) 0)
      (ring_sum s gs (\z. ring_mul s ((h:A->B) (al z)) z))) (u n) =
    ring_sum s gs (\z. ring_mul s (h (ring_sub r (al z)
      ((sm:num->B->A) n z))) z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sub s (ring_sum s gs (\z. ring_mul s ((h:A->B) (al z)) z))
                           (ring_sub s ((u:num->B) n) (u 0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE `ring_sub (r:B ring) (ring_add r x y) z =
                              ring_sub r y (ring_sub r z x)`) THEN
      ASM_SIMP_TAC[RING_SUM];
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum s gs (\z. ring_sub s
       (ring_mul s ((h:A->B) (al z)) z)
       (ring_mul s (h ((sm:num->B->A) n z)) z))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUB THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
        (ASSUME `ring_homomorphism(r,s) (h:A->B)`); RING_SUB_RDISTRIB]];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(ring_additive_group (s:B ring),(\a x. ring_mul s
    ((h:A->B) a) x))`; `j:A->bool`; `n:num`;
    `ring_sub r ((al:B->A) z) ((sm:num->B->A) n z)`; `z:B`]
    MODULE_IDEAL_POW_INC) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Lifting idempotents. An idempotent in the Jacobson radical is 0           *)
(* (JACOBSON_RADICAL_IDEMPOTENT), and a sum of orthogonal idempotents is     *)
(* idempotent (RING_SUM_ORTHOGONAL_IDEMPOTENTS). If r is j-adically          *)
(* complete, a family of elements forming a complete set of orthogonal       *)
(* idempotents modulo j lifts to such a set in r                             *)
(* (ADICALLY_COMPLETE_ORTHOGONAL_IDEMPOTENTS_LIFT; the commutative case of   *)
(* Eisenbud, Corollary 7.5, p. 187). Each element lifts to an idempotent by  *)
(* ADICALLY_COMPLETE_IDEMPOTENT_LIFT. The products e_i e_l for i <> l, and 1 *)
(* - sum e_i, are then idempotents in j, so they are 0.                      *)
(* ------------------------------------------------------------------------- *)

let JACOBSON_RADICAL_IDEMPOTENT = prove
 (`!r x:A. x IN jacobson_radical r /\ ring_mul r x x = x ==> x = ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_JACOBSON_RADICAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `ring_1 r:A`)) ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul r (ring_sub r (ring_1 r) x) (ring_sub r (ring_1 r) x) =
    ring_sub r (ring_1 r) (x:A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_add r (ring_sub r (ring_1 r) x)
                           (ring_sub r (ring_mul r x x) (x:A))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) (ring_sub r (ring_1 r) x)
                 (ring_sub r (ring_1 r) x) =
        ring_add r (ring_sub r (ring_1 r) x) (ring_sub r (ring_mul r x x) x)`)
      THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB_REFL; RING_ADD_RZERO; RING_SUB; RING_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_sub r (ring_1 r) x:A`]
    RING_UNIT_IDEMPOTENT_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sub r (ring_1 r) (ring_sub r (ring_1 r) x):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `x = ring_sub (r:A ring) (ring_1 r) (ring_sub r (ring_1 r) x)`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1]]);;

let RING_SUM_ORTHOGONAL_IDEMPOTENTS = prove
 (`!r k (e:K->A).
        FINITE k /\ (!i. i IN k ==> e i IN ring_carrier r) /\
        (!i l. i IN k /\ l IN k
               ==> ring_mul r (e i) (e l) = if i = l then e i else ring_0 r)
        ==> ring_mul r (ring_sum r k e) (ring_sum r k e) = ring_sum r k e`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum r k (\i. ring_mul r ((e:K->A) i) (ring_sum r k e))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
    ASM_SIMP_TAC[RING_SUM];
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    BETA_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum r k (\l. ring_mul r ((e:K->A) i) (e l))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum r k (\l. if l = i then (e:K->A) i else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:K` THEN DISCH_TAC THEN
    BETA_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `l:K = i` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let ADICALLY_COMPLETE_ORTHOGONAL_IDEMPOTENTS_LIFT = prove
 (`!r j k (x:K->A).
        ring_ideal r j /\ adically_complete r j /\ FINITE k /\
        (!i. i IN k ==> x i IN ring_carrier r) /\
        (!i l. i IN k /\ l IN k
               ==> ring_sub r (ring_mul r (x i) (x l))
                              (if i = l then x i else ring_0 r) IN j) /\
        ring_sub r (ring_sum r k x) (ring_1 r) IN j
        ==> ?e. (!i. i IN k
                     ==> e i IN ring_carrier r /\ ring_sub r (e i) (x i) IN j)
                       /\
                (!i l. i IN k /\ l IN k
                       ==> ring_mul r (e i) (e l) =
                           if i = l then e i else ring_0 r) /\
                ring_sum r k e = ring_1 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
    ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a:A. a IN j ==> a IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?e:K->A. !i. i IN k
                 ==> e i IN ring_carrier r /\ ring_mul r (e i) (e i) = e i /\
                     ring_sub r (e i) (x i) IN j`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC ADICALLY_COMPLETE_IDEMPOTENT_LIFT THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[] o SPECL [`i:K`; `i:K`] o check (fun th
      ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_mul (r:A ring)`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `e:K->A` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!i l. i IN k /\ l IN k
          ==> ring_mul r ((e:K->A) i) (e l) = if i = l then e i else ring_0 r`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:K`; `l:K`] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC JACOBSON_RADICAL_IDEMPOTENT THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        can (term_match [] `(j:A->bool) SUBSET jacobson_radical r`)
            (concl th))) THEN
      SUBGOAL_THEN
       `ring_mul r ((e:K->A) i) (e l) =
        ring_add r (ring_add r (ring_mul r (ring_sub r (e i) (x i)) (e l))
                               (ring_mul r (x i) (ring_sub r (e l) (x l))))
                   (ring_mul r ((x:K->A) i) (x l))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_mul (r:A ring) a b =
          ring_add r (ring_add r (ring_mul r (ring_sub r a c) b)
                                 (ring_mul r c (ring_sub r b d)))
                     (ring_mul r c d)`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[]];
        FIRST_ASSUM(MP_TAC o REWRITE_RULE[ASSUME `~(i:K = l)`] o
          SPECL [`i:K`; `l:K`] o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `x:K->A`)) (concl th) &&
          can (find_term ((=) `ring_mul (r:A ring)`)) (concl th))) THEN
        ASM_SIMP_TAC[RING_SUB_RZERO; RING_MUL]];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_mul r (ring_mul r ((e:K->A) i) (e i))
                             (ring_mul r (e l) (e l))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_mul (r:A ring) (ring_mul r a b) (ring_mul r a b) =
          ring_mul r (ring_mul r a a) (ring_mul r b b)`) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `ring_sub r (ring_sum r k (e:K->A)) (ring_sum r k x) IN j`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_SUB] THEN MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub r (ring_1 r) (ring_sum r k (e:K->A)) IN j`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub r (ring_1 r) (ring_sum r k (e:K->A)) =
      ring_neg r (ring_add r (ring_sub r (ring_sum r k e) (ring_sum r k x))
                             (ring_sub r (ring_sum r k (x:K->A)) (ring_1 r)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:A ring) (ring_1 r) a =
        ring_neg r (ring_add r (ring_sub r a b) (ring_sub r b (ring_1 r)))`)
          THEN
      REWRITE_TAC[RING_SUM];
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `e:K->A`]
    RING_SUM_ORTHOGONAL_IDEMPOTENTS) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_sub r (ring_1 r) (ring_sum r k (e:K->A))`]
    JACOBSON_RADICAL_IDEMPOTENT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_add r (ring_sub r (ring_1 r) (ring_sum r k e))
       (ring_sub r (ring_mul r (ring_sum r k e) (ring_sum r k e))
                   (ring_sum r k (e:K->A)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) (ring_sub r (ring_1 r) x)
                 (ring_sub r (ring_1 r) x) =
        ring_add r (ring_sub r (ring_1 r) x) (ring_sub r (ring_mul r x x) x)`)
      THEN REWRITE_TAC[RING_SUM];
      ASM_SIMP_TAC[RING_SUB_REFL; RING_ADD_RZERO; RING_SUB; RING_1; RING_SUM]];
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_SUM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Products of localizations. For an idempotent e, the ideal generated by 1  *)
(* - e is the annihilator of e (IDEAL_GENERATED_ONE_SUB_IDEMPOTENT). A       *)
(* complete set of orthogonal idempotents e_i gives s = prod_i s/(1 - e_i),  *)
(* by the Chinese remainder theorem (RING_ISOMORPHISM_IDEMPOTENT_PRODUCT).   *)
(* If n is the only maximal ideal containing 1 - e and e is not in n, then   *)
(* s/(1 - e) is the localization s_n                                         *)
(* (ISOMORPHIC_RING_QUOTIENT_IDEMPOTENT_LOCALIZATION, through                *)
(* RING_LOCALIZATION_UNIQUE). Hence if there are finitely many maximal       *)
(* ideals, and the idempotents f_n are indexed by them with f_n outside n    *)
(* and inside every other maximal ideal, then s is the product of its        *)
(* localizations at its maximal ideals                                       *)
(* (ISOMORPHIC_RING_PRODUCT_LOCALIZATIONS_IDEMPOTENTS).                      *)
(* ------------------------------------------------------------------------- *)

let IDEAL_GENERATED_ONE_SUB_IDEMPOTENT = prove
 (`!s e x:B.
        e IN ring_carrier s /\ ring_mul s e e = e
        ==> (x IN ideal_generated s {ring_sub s (ring_1 s) e} <=>
             x IN ring_carrier s /\ ring_mul s e x = ring_0 s)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_SUB; RING_1] THEN
  REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN
  ASM_SIMP_TAC[RING_SUB; RING_1] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `ring_mul s (ring_sub s e (ring_mul s e e)) (y:B)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul (r:B ring) e (ring_mul r (ring_sub r (ring_1 r) e) y) =
        ring_mul r (ring_sub r e (ring_mul r e e)) y`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `ring_sub s x (ring_mul s e (x:B))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_RZERO];
      MATCH_MP_TAC(RING_RULE
       `ring_sub (r:B ring) x (ring_mul r e x) =
        ring_mul r (ring_sub r (ring_1 r) e) x`) THEN
      ASM_REWRITE_TAC[]]]);;

let ISOMORPHIC_RING_QUOTIENT_IDEMPOTENT_LOCALIZATION = prove
 (`!s e (n:B->bool).
        maximal_ideal s n /\ e IN ring_carrier s /\ ring_mul s e e = e /\
        ~(e IN n) /\
        (!n'. maximal_ideal s n' /\ ring_sub s (ring_1 s) e IN n' ==> n' = n)
        ==> quotient_ring s (ideal_generated s {ring_sub s (ring_1 s) e})
            isomorphic_ring ring_localization s (ring_carrier s DIFF n)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `j = ideal_generated s {ring_sub s (ring_1 s) (e:B)}` THEN
  SUBGOAL_THEN `ring_ideal s (j:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN j <=> x IN ring_carrier s /\ ring_mul s e x = ring_0 s`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "j" THEN
    MATCH_MP_TAC IDEAL_GENERATED_ONE_SUB_IDEMPOTENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET o
    check (fun th -> concl th = `ring_ideal s (j:B->bool)`)) THEN
  SUBGOAL_THEN `ring_sub s (ring_1 s) (e:B) IN j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    TRANS_TAC EQ_TRANS `ring_sub s e (ring_mul s e (e:B))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul (r:B ring) e (ring_sub r (ring_1 r) e) =
        ring_sub r e (ring_mul r e e)`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 s IN (n:B->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `n:B->bool`] MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_SIMP_TAC[PROPER_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier s /\ ~(x IN n)
          ==> ring_unit (quotient_ring s j) (ring_coset s j x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `ring_coset s (j:B->bool) x` (GEN_REWRITE_RULE I [EXTENSION]
     (ISPEC `quotient_ring s (j:B->bool)` UNIONS_MAXIMAL_IDEALS))) THEN
    REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
    ASM_CASES_TAC `ring_unit (quotient_ring s j) (ring_coset s (j:B->bool) x)`
    THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_coset s (j:B->bool) x IN ring_carrier(quotient_ring s j)`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`s:B ring`; `quotient_ring s (j:B->bool)`;
      `ring_coset s (j:B->bool)`; `t:(B->bool)->bool`]
      MAXIMAL_IDEAL_EPIMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{y:B | y IN ring_carrier s /\ ring_coset s j y IN t}` o check (fun th ->
       is_forall(concl th) &&
       can (find_term ((=) `n:B->bool`)) (concl th) &&
       can (find_term ((=) `maximal_ideal (s:B ring)`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_coset s (j:B->bool) (ring_sub s (ring_1 s) e) =
        ring_0 (quotient_ring s j)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_SUB; RING_1];
        MATCH_MP_TAC IN_RING_IDEAL_0 THEN MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL
          THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o AP_TERM `\u:B->bool. (x:B) IN u`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_LOCALIZATION_UNIQUE THEN
  EXISTS_TAC `ring_coset s (j:B->bool)` THEN
  ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; MAXIMAL_IMP_PRIME_IDEAL; IN_DIFF] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B->bool) IN IMAGE (ring_coset s j) (ring_carrier s)`
    MP_TAC THENL
     [UNDISCH_TAC `ring_epimorphism (s,quotient_ring s j)
                     (ring_coset s (j:B->bool))` THEN
      REWRITE_TAC[ring_epimorphism] THEN ASM SET_TAC[];
      REWRITE_TAC[IN_IMAGE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a:B`; `ring_1 s:B`] THEN
    ASM_SIMP_TAC[RING_1; GSYM QUOTIENT_RING_1; RING_MUL_RID];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `e:B` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`quotient_ring s (j:B->bool)`; `ring_coset s (j:B->bool) c`]
      RING_ZERODIVISOR_IMP_NONUNIT) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[ring_zerodivisor] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_coset s (j:B->bool) x` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(s,quotient_ring s j) (ring_coset s
          (j:B->bool))`)); QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_MUL;
        RING_MUL_RZERO; RING_0]]]);;

let RING_ISOMORPHISM_IDEMPOTENT_PRODUCT = prove
 (`!s k (e:K->B).
        FINITE k /\ (!i. i IN k ==> e i IN ring_carrier s) /\
        (!i l. i IN k /\ l IN k
               ==> ring_mul s (e i) (e l) = if i = l then e i else ring_0 s) /\
        ring_sum s k e = ring_1 s
        ==> ring_isomorphism
             (s,product_ring k (\i. quotient_ring s
                  (ideal_generated s {ring_sub s (ring_1 s) (e i)})))
             (\x. RESTRICTION k (\i. ring_coset s
                  (ideal_generated s {ring_sub s (ring_1 s) (e i)}) x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN k ==> ring_mul s ((e:K->B) i) (e i) = e i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[] o SPECL [`i:K`; `i:K`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ring_mul (s:B ring)`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i IN k
          ==> (x IN ideal_generated s {ring_sub s (ring_1 s) ((e:K->B) i)} <=>
               x IN ring_carrier s /\ ring_mul s (e i) x = ring_0 s)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_ONE_SUB_IDEMPOTENT THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CHINESE_REMAINDER_PRODUCT_RING_ISOMORPHISM THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
   [REWRITE_TAC[pairwise] THEN MAP_EVERY X_GEN_TAC [`i:K`; `l:K`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(l:K = i)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`;
      `ideal_generated s {ring_sub s (ring_1 s) ((e:K->B) i)}`;
      `ideal_generated s {ring_sub s (ring_1 s) ((e:K->B) l)}`]
      RING_COMAXIMAL) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_sub s (ring_1 s) ((e:K->B) i)`; `(e:K->B) i`]
      THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_SIMP_TAC[SING_SUBSET; IN_SING; RING_SUB; RING_1];
      ASM_SIMP_TAC[];
      MATCH_MP_TAC(RING_RULE
       `ring_add (r:B ring) (ring_sub r (ring_1 r) x) x = ring_1 r`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[IN_INTER; INTERS_GSPEC; IN_ELIM_THM; IN_SING] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `!i. i IN k ==> ring_mul s ((e:K->B) i) x = ring_0 s`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_mul s (ring_sum s k (e:K->B)) x` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_LID]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_sum s k (\i. ring_mul s ((e:K->B) i) x)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_0; RING_MUL_RZERO]]);;

let ISOMORPHIC_RING_PRODUCT_LOCALIZATIONS_IDEMPOTENTS = prove
 (`!s (f:(B->bool)->B).
        FINITE {n | maximal_ideal s n} /\
        (!n. maximal_ideal s n ==> f n IN ring_carrier s) /\
        (!n n'. maximal_ideal s n /\ maximal_ideal s n'
                ==> ring_mul s (f n) (f n') = if n = n' then f n else ring_0 s)
                  /\
        ring_sum s {n | maximal_ideal s n} f = ring_1 s /\
        (!n n'. maximal_ideal s n /\ maximal_ideal s n'
                ==> (f n IN n' <=> ~(n = n')))
        ==> s isomorphic_ring
            product_ring {n | maximal_ideal s n}
                         (\n. ring_localization s (ring_carrier s DIFF n))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC ISOMORPHIC_RING_TRANS
   `product_ring {n | maximal_ideal s n}
      (\n. quotient_ring s (ideal_generated s
             {ring_sub s (ring_1 s) ((f:(B->bool)->B) n)}))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[isomorphic_ring] THEN
    EXISTS_TAC `\x. RESTRICTION {n | maximal_ideal s n}
      (\n. ring_coset s (ideal_generated s
             {ring_sub s (ring_1 s) ((f:(B->bool)->B) n)}) x)` THEN
    MATCH_MP_TAC RING_ISOMORPHISM_IDEMPOTENT_PRODUCT THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC ISOMORPHIC_RING_PRODUCT_RING THEN
  X_GEN_TAC `n:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC ISOMORPHIC_RING_QUOTIENT_IDEMPOTENT_LOCALIZATION THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `n':B->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:(B->bool)->B) n IN n'` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 s IN (n':B->bool))` MP_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `n':B->bool`] MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_SIMP_TAC[PROPER_IDEAL];
    REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_1 s = ring_add s (ring_sub s (ring_1 s) ((f:(B->bool)->B) n)) (f n)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (r:B ring) (ring_sub r (ring_1 r) x) x = ring_1 r`) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* Idempotents of Artinian rings. A finite algebra over a Noetherian ring    *)
(* that is killed by a maximal ideal is Artinian                             *)
(* (FINITE_ALGEBRA_MAXIMAL_IDEAL_ARTINIAN; the case of a field is            *)
(* FINITE_ALGEBRA_FIELD_ARTINIAN in hopf.ml). An Artinian ring has           *)
(* finitely many maximal ideals M and orthogonal idempotents e_M summing to  *)
(* 1, with e_M in M' exactly when M <> M' (ARTINIAN_RING_IDEMPOTENTS). They  *)
(* are the preimages of the unit vectors under the Chinese remainder         *)
(* isomorphism onto prod_M t/M^k, as in the proof of                         *)
(* ARTINIAN_RING_STRUCTURE.                                                  *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_MAXIMAL_IDEAL_ARTINIAN = prove
 (`!r s (h:A->B) m.
        noetherian_ring r /\ maximal_ideal r m /\ finite_algebra (r,s) h /\
        (!a. a IN m ==> h a = ring_0 s)
        ==> artinian_ring s`,
  REWRITE_TAC[finite_algebra] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `artinian_module r (algebra_module (r:A ring,s:B ring) h)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                   `m:A->bool`] MODULE_MAXIMAL_IDEAL_FINITE_LENGTH) THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`]
      NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
    DISCH_THEN(K ALL_TAC) THEN ANTS_TAC THENL
     [REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      SIMP_TAC[]];
    REWRITE_TAC[ARTINIAN_MODULE_EQ_DCC; ARTINIAN_RING_EQ_DCC;
                CONTRAPOS_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->B->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `ring_ideal s ((c:num->B->bool) n)` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM SUBMODULE_RING_MODULE; ring_module; algebra_module;
                submodule] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[]]);;

let ARTINIAN_RING_IDEMPOTENTS = prove
 (`!t:C ring.
        artinian_ring t
        ==> FINITE {M | maximal_ideal t M} /\
            ?e. (!M. maximal_ideal t M ==> e M IN ring_carrier t) /\
                (!M M'. maximal_ideal t M /\ maximal_ideal t M'
                        ==> ring_mul t (e M) (e M') =
                            if M = M' then e M else ring_0 t) /\
                ring_sum t {M | maximal_ideal t M} e = ring_1 t /\
                (!M M'. maximal_ideal t M /\ maximal_ideal t M'
                        ==> (e M IN M' <=> ~(M = M')))`,
  GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[ARTINIAN_RING_FINITE_MAXIMAL]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o
    MATCH_MP ARTINIAN_RING_NILRADICAL_NILPOTENT) THEN
  ABBREV_TAC `S = {m:C->bool | maximal_ideal t m}` THEN
  SUBGOAL_THEN
   `FINITE(S:(C->bool)->bool) /\ !m:C->bool. m IN S <=> maximal_ideal t m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[ARTINIAN_RING_FINITE_MAXIMAL; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `pairwise (\m m'. ring_setadd t (ideal_pow t m (SUC k))
                                   (ideal_pow t m' (SUC k)) = ring_carrier t)
             (S:(C->bool)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[pairwise] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`m:C->bool`; `m':C->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC COMAXIMAL_IDEAL_POW THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; MAXIMAL_IDEAL_COMAXIMAL] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `maximal_ideal t (m':C->bool)` THEN
    REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `m:C->bool` o CONJUNCT2) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; PSUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier t INTER INTERS {ideal_pow t m (SUC k) | (m:C->bool) IN S} =
    {ring_0 t}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SING_SUBSET; IN_INTER; INTERS_GSPEC; IN_ELIM_THM; RING_0] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW]] THEN
    MP_TAC(ISPECL [`t:C ring`; `S:(C->bool)->bool`;
                   `\m:C->bool. ideal_pow t m (SUC k)`]
      IDEAL_PRODUCT_COMAXIMAL) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`t:C ring`; `S:(C->bool)->bool`; `\m:C->bool. m`; `SUC k`]
      IDEAL_PRODUCT_POW) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ideal_pow t (radical t {ring_0 t}:C->bool) (SUC k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_POW_MONO THEN
      REWRITE_TAC[SUBSET; IN_NILRADICAL] THEN X_GEN_TAC `x:C` THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`t:C ring`; `ideal_product t S (\m:C->bool. m)`]
          RING_IDEAL_IMP_SUBSET) THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT] THEN
        UNDISCH_TAC `(x:C) IN ideal_product t S (\m. m)` THEN SET_TAC[];
        X_GEN_TAC `p:C->bool` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`t:C ring`; `S:(C->bool)->bool`; `\m:C->bool. m`;
                       `p:C->bool`] IDEAL_PRODUCT_SUBSET) THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL;
                     ARTINIAN_RING_PRIME_IMP_MAXIMAL] THEN
        UNDISCH_TAC `(x:C) IN ideal_product t S (\m. m)` THEN SET_TAC[]];
      MP_TAC(ISPECL [`t:C ring`; `radical t {ring_0 t}:C->bool`; `k:num`;
                     `SUC k`]
        IDEAL_POW_ANTIMONO) THEN
      ASM_REWRITE_TAC[NILRADICAL_SUBSET; ARITH_RULE `k <= SUC k`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:C ring`; `S:(C->bool)->bool`;
                 `\m:C->bool. ideal_pow t m (SUC k)`]
    CHINESE_REMAINDER_PRODUCT_RING_ISOMORPHISM) THEN
  BETA_TAC THEN REWRITE_TAC[ASSUME
   `ring_carrier t INTER INTERS {ideal_pow t m (SUC k) | (m:C->bool) IN S} =
    {ring_0 t}`] THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; ring_isomorphism; ring_isomorphisms]
    THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((C->bool)->C->bool)->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!M:C->bool. M IN S ==> ideal_pow t M (SUC k) SUBSET M /\
                           ring_ideal t (ideal_pow t M (SUC k))`
  ASSUME_TAC THENL
   [X_GEN_TAC `M:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_ideal t (M:C->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MP_TAC(ISPECL [`t:C ring`; `M:C->bool`; `1`; `SUC k`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IMP_SUBSET;
                 ARITH_RULE `1 <= SUC k`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!M:C->bool. M IN S ==> (RESTRICTION S (\N. if (M:C->bool) = N
    then ring_1 (quotient_ring (t:C ring) (ideal_pow t N (SUC k))) else ring_0
    (quotient_ring t (ideal_pow t N (SUC k))))) IN ring_carrier (product_ring S
    (\i. quotient_ring (t:C ring) (ideal_pow t i (SUC k))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `N:C->bool` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  EXISTS_TAC `\M:C->bool. (g:((C->bool)->C->bool)->C) (RESTRICTION S (\N. if
    (M:C->bool) = N then ring_1 (quotient_ring (t:C ring) (ideal_pow t N (SUC
    k))) else ring_0 (quotient_ring t (ideal_pow t N (SUC k)))))` THEN
  REWRITE_TAC[GSYM(ASSUME `!m:C->bool. m IN S <=> maximal_ideal t m`)] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `(product_ring S (\i. quotient_ring (t:C ring) (ideal_pow t i
      (SUC k))))` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`M:C->bool`; `M':C->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(product_ring S (\i. quotient_ring (t:C ring) (ideal_pow t
      i (SUC k))))`; `t:C ring`; `(g:((C->bool)->C->bool)->C)`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    SUBGOAL_THEN
     `ring_mul (product_ring S (\i. quotient_ring (t:C ring) (ideal_pow t i
       (SUC k)))) (RESTRICTION S (\N. if (M:C->bool) = N then ring_1
       (quotient_ring (t:C ring) (ideal_pow t N (SUC k))) else ring_0
       (quotient_ring t (ideal_pow t N (SUC k))))) (RESTRICTION S (\N. if
       (M':C->bool) = N then ring_1 (quotient_ring (t:C ring) (ideal_pow t N
       (SUC k))) else ring_0 (quotient_ring t (ideal_pow t N (SUC k))))) = if M
       = M' then (RESTRICTION S (\N. if (M:C->bool) = N then ring_1
       (quotient_ring (t:C ring) (ideal_pow t N (SUC k))) else ring_0
       (quotient_ring t (ideal_pow t N (SUC k))))) else ring_0 (product_ring S
       (\i. quotient_ring (t:C ring) (ideal_pow t i (SUC k))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[PRODUCT_RING] THEN COND_CASES_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `N:C->bool` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RZERO; RING_MUL_LZERO; RING_0;
                   RING_1] THEN
      ASM_SMT_TAC[];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`(product_ring S (\i. quotient_ring (t:C ring) (ideal_pow t
     i (SUC k))))`; `t:C ring`; `(g:((C->bool)->C->bool)->C)`]
      (INST_TYPE [`:C->bool`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`\M:C->bool. (RESTRICTION S (\N. if (M:C->bool)
      = N then ring_1 (quotient_ring (t:C ring) (ideal_pow t N (SUC k))) else
      ring_0 (quotient_ring t (ideal_pow t N (SUC k)))))`;
      `S:(C->bool)->bool`]) THEN
    ASM_SIMP_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_sum (product_ring S (\i. quotient_ring (t:C ring)
      (ideal_pow t i (SUC k)))) S (\M:C->bool. (RESTRICTION S (\N. if
      (M:C->bool) = N then ring_1 (quotient_ring (t:C ring) (ideal_pow t N (SUC
      k))) else ring_0 (quotient_ring t (ideal_pow t N (SUC k)))))) = ring_1
      (product_ring S (\i. quotient_ring (t:C ring) (ideal_pow t i (SUC k))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_PRODUCT_RING] THEN
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `N:C->bool` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_1];
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`M:C->bool`; `M':C->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `maximal_ideal t (M:C->bool) /\ maximal_ideal t (M':C->bool)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `(RESTRICTION S (\N. if (M:C->bool) = N then
      ring_1 (quotient_ring (t:C ring) (ideal_pow t N (SUC k))) else ring_0
      (quotient_ring t (ideal_pow t N (SUC k)))))` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:(C->bool)->C->bool`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `M':C->bool`) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `M:C->bool = M'` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o C MATCH_MP
        (ASSUME `(M:C->bool) IN S`)) THEN
      ASM_SIMP_TAC[QUOTIENT_RING_1] THEN
      SUBGOAL_THEN `(g:((C->bool)->C->bool)->C) (RESTRICTION S (\N. if
        (M:C->bool) = N then ring_1 (quotient_ring (t:C ring) (ideal_pow t N
        (SUC k))) else ring_0 (quotient_ring t (ideal_pow t N (SUC k))))) IN
        ring_carrier t` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `(product_ring S (\i. quotient_ring (t:C ring) (ideal_pow t
          i (SUC k))))` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_COSET_EQ; RING_1] THEN DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(ring_1 t IN (M:C->bool))` MP_TAC THENL
       [MP_TAC(ISPECL [`t:C ring`; `M:C->bool`] MAXIMAL_IMP_PROPER_IDEAL) THEN
        ASM_SIMP_TAC[PROPER_IDEAL];
        REWRITE_TAC[]] THEN
      SUBGOAL_THEN
       `ring_1 t = ring_sub t ((g:((C->bool)->C->bool)->C) (RESTRICTION S (\N.
         if (M:C->bool) = N then ring_1 (quotient_ring (t:C ring) (ideal_pow t
         N (SUC k))) else ring_0 (quotient_ring t (ideal_pow t N (SUC k))))))
         (ring_sub t ((g:((C->bool)->C->bool)->C) (RESTRICTION S (\N. if
         (M:C->bool) = N then ring_1 (quotient_ring (t:C ring) (ideal_pow t N
         (SUC k))) else ring_0 (quotient_ring t (ideal_pow t N (SUC k))))))
         (ring_1 t))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_1 (r:C ring) = ring_sub r x (ring_sub r x (ring_1 r))`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
        ASM SET_TAC[]];
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o C MATCH_MP
        (ASSUME `(M':C->bool) IN S`)) THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
      SUBGOAL_THEN `(g:((C->bool)->C->bool)->C) (RESTRICTION S (\N. if
        (M:C->bool) = N then ring_1 (quotient_ring (t:C ring) (ideal_pow t N
        (SUC k))) else ring_0 (quotient_ring t (ideal_pow t N (SUC k))))) IN
        ring_carrier t` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `(product_ring S (\i. quotient_ring (t:C ring) (ideal_pow t
          i (SUC k))))` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_COSET_EQ_IDEAL] THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finite algebras over complete local rings. If s is complete for an ideal  *)
(* j and s/j is Artinian, the idempotents of s/j indexed by its maximal      *)
(* ideals lift to idempotents of s indexed by the maximal ideals of s, which *)
(* all contain j (ADICALLY_COMPLETE_MAXIMAL_IDEMPOTENTS). Hence a finite     *)
(* algebra s over a Noetherian ring r that is complete for a maximal ideal m *)
(* has finitely many maximal ideals, and s is the product of its             *)
(* localizations at them, which are local                                    *)
(* (FINITE_ALGEBRA_COMPLETE_LOCAL_PRODUCT; Eisenbud, Corollary 7.6, p. 188). *)
(* Here s is complete for ms by ADICALLY_COMPLETE_FINITE_ALGEBRA, and s/ms   *)
(* is Artinian by FINITE_ALGEBRA_MAXIMAL_IDEAL_ARTINIAN.                     *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_MAXIMAL_IDEMPOTENTS = prove
 (`!s j:B->bool.
        ring_ideal s j /\ adically_complete s j /\
        artinian_ring (quotient_ring s j)
        ==> FINITE {n | maximal_ideal s n} /\
            ?f. (!n. maximal_ideal s n ==> f n IN ring_carrier s) /\
                (!n n'. maximal_ideal s n /\ maximal_ideal s n'
                        ==> ring_mul s (f n) (f n') =
                            if n = n' then f n else ring_0 s) /\
                ring_sum s {n | maximal_ideal s n} f = ring_1 s /\
                (!n n'. maximal_ideal s n /\ maximal_ideal s n'
                        ==> (f n IN n' <=> ~(n = n')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN `!n:B->bool. maximal_ideal s n ==> j SUBSET n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `j:B->bool`]
      ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL) THEN
    ASM_REWRITE_TAC[jacobson_radical] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:B->bool. maximal_ideal s n
                ==> {x | x IN ring_carrier s /\ (ring_coset (s:B ring)
                  (j:B->bool)) x IN IMAGE (ring_coset (s:B ring) (j:B->bool))
                  n} = n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:B->bool` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
       [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub s x y IN (n:B->bool)` ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_sub s x y IN (j:B->bool)` MP_TAC THENL
         [MP_TAC(ISPECL [`s:B ring`; `j:B->bool`; `x:B`; `y:B`]
            RING_COSET_EQ) THEN ASM_REWRITE_TAC[];
          ASM SET_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `x:B = ring_add s (ring_sub s x y) y` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x`];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]];
      DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:B->bool. maximal_ideal s n ==> maximal_ideal (quotient_ring (s:B ring)
     (j:B->bool)) (IMAGE (ring_coset (s:B ring) (j:B->bool)) n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `(quotient_ring (s:B ring) (j:B->bool))`;
      `(ring_coset (s:B ring) (j:B->bool))`; `n:B->bool`;
                   `IMAGE (ring_coset (s:B ring) (j:B->bool)) n`]
                     MAXIMAL_IDEAL_CORRESPONDENCE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. maximal_ideal (quotient_ring (s:B ring) (j:B->bool)) M
        ==> maximal_ideal s {x | x IN ring_carrier s /\ (ring_coset (s:B ring)
          (j:B->bool)) x IN M} /\
            IMAGE (ring_coset (s:B ring) (j:B->bool)) {x | x IN ring_carrier s
              /\ (ring_coset (s:B ring) (j:B->bool)) x IN M} = M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHIC_PREIMAGE THEN
      EXISTS_TAC `(quotient_ring (s:B ring) (j:B->bool))` THEN
        REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `M SUBSET ring_carrier (quotient_ring (s:B ring)
        (j:B->bool))` MP_TAC THENL
       [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET];
        UNDISCH_TAC `ring_epimorphism (s,(quotient_ring (s:B ring)
          (j:B->bool))) (ring_coset (s:B ring) (j:B->bool))` THEN
        REWRITE_TAC[ring_epimorphism] THEN SET_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n n':B->bool. maximal_ideal s n /\ maximal_ideal s n' /\
                   IMAGE (ring_coset (s:B ring) (j:B->bool)) n = IMAGE
                     (ring_coset (s:B ring) (j:B->bool)) n' ==> n = n'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MAP_EVERY (fun v -> FIRST_ASSUM(MP_TAC o C MATCH_MP
      (ASSUME (mk_comb(`maximal_ideal (s:B ring)`,v))) o check (fun th ->
        can (term_match [] `!n:B->bool. maximal_ideal s n ==> P n = n`)
            (concl th)))) [`n:B->bool`; `n':B->bool`] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ARTINIAN_RING_IDEMPOTENTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ep:((B->bool)->bool)->B->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `FINITE {n:B->bool | maximal_ideal s n}` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{n:B->bool | maximal_ideal s n} =
      IMAGE (\M. {x | x IN ring_carrier s /\ (ring_coset (s:B ring)
        (j:B->bool)) x IN M})
            {M | maximal_ideal (quotient_ring (s:B ring) (j:B->bool)) M}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `n:B->bool` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `IMAGE (ring_coset (s:B ring) (j:B->bool)) n`
         THEN ASM_SIMP_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `M:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
        ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\n:B->bool. IMAGE (ring_coset (s:B ring) (j:B->bool)) n) {n |
     maximal_ideal s n} =
    {M | maximal_ideal (quotient_ring (s:B ring) (j:B->bool)) M}`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `M:(B->bool)->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `n:B->bool` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN
      EXISTS_TAC `{x | x IN ring_carrier s /\ (ring_coset (s:B ring)
        (j:B->bool)) x IN M}` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x:(B->bool)->B.
        !n. maximal_ideal s n
            ==> x n IN ring_carrier s /\ (ring_coset (s:B ring) (j:B->bool)) (x
              n) = (ep:((B->bool)->bool)->B->bool) (IMAGE (ring_coset (s:B
              ring) (j:B->bool)) n)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `n:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ep:((B->bool)->bool)->B->bool) (IMAGE (ring_coset (s:B ring)
       (j:B->bool)) n) IN IMAGE (ring_coset (s:B ring) (j:B->bool))
       (ring_carrier s)`
    MP_TAC THENL
     [UNDISCH_TAC `ring_epimorphism (s,(quotient_ring (s:B ring) (j:B->bool)))
       (ring_coset (s:B ring) (j:B->bool))` THEN
      REWRITE_TAC[ring_epimorphism] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN ring_carrier s /\ (ring_coset (s:B ring) (j:B->bool)) z = ring_0
     (quotient_ring (s:B ring) (j:B->bool)) ==> z IN j`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(ring_coset (s:B ring) (j:B->bool)) z = j` MP_TAC THENL
     [ASM_SMT_TAC[QUOTIENT_RING_0]; ASM_SIMP_TAC[RING_COSET_EQ_IDEAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `j:B->bool`; `{n:B->bool | maximal_ideal s n}`;
                 `x:(B->bool)->B`]
                   ADICALLY_COMPLETE_ORTHOGONAL_IDEMPOTENTS_LIFT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`n:B->bool`; `n':B->bool`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `n:B->bool = n'` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (term_match [] `!z:B. z IN ring_carrier s /\ P z ==> z IN j`)
            (concl th))) THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_0] THENL
       [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_SUB_REFL;
          MATCH_MP RING_HOMOMORPHISM_SUB
            (ASSUME `ring_homomorphism (s,(quotient_ring (s:B ring)
              (j:B->bool))) (ring_coset (s:B ring) (j:B->bool))`);
          MATCH_MP RING_HOMOMORPHISM_MUL
            (ASSUME `ring_homomorphism (s,(quotient_ring (s:B ring)
              (j:B->bool))) (ring_coset (s:B ring) (j:B->bool))`)];
        SUBGOAL_THEN `~(IMAGE (ring_coset (s:B ring) (j:B->bool)) n = IMAGE
          (ring_coset (s:B ring) (j:B->bool)) n')` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `~(n:B->bool = n')` THEN REWRITE_TAC[] THEN
          FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (term_match [] `!n n':B->bool. P n n' ==> n = n'`)
                (concl th))) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_0; RING_SUB_REFL;
          MATCH_MP RING_HOMOMORPHISM_SUB
            (ASSUME `ring_homomorphism (s,(quotient_ring (s:B ring)
              (j:B->bool))) (ring_coset (s:B ring) (j:B->bool))`);
          MATCH_MP RING_HOMOMORPHISM_MUL
            (ASSUME `ring_homomorphism (s,(quotient_ring (s:B ring)
              (j:B->bool))) (ring_coset (s:B ring) (j:B->bool))`);
          MATCH_MP RING_HOMOMORPHISM_0
            (ASSUME `ring_homomorphism (s,(quotient_ring (s:B ring)
              (j:B->bool))) (ring_coset (s:B ring) (j:B->bool))`)]];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (term_match [] `!z:B. z IN ring_carrier s /\ P z ==> z IN j`)
            (concl th))) THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUM; RING_1] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
        (ASSUME `ring_homomorphism (s,(quotient_ring (s:B ring) (j:B->bool)))
          (ring_coset (s:B ring) (j:B->bool))`); RING_SUM; RING_1;
        MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism (s,(quotient_ring (s:B ring) (j:B->bool)))
          (ring_coset (s:B ring) (j:B->bool))`)] THEN
      MP_TAC(ISPECL [`s:B ring`; `(quotient_ring (s:B ring) (j:B->bool))`;
        `(ring_coset (s:B ring) (j:B->bool))`]
        (INST_TYPE [`:A->bool`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`x:(B->bool)->B`;
        `{n:B->bool | maximal_ideal s n}`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `ring_sum (quotient_ring (s:B ring) (j:B->bool)) {n:B->bool |
         maximal_ideal s n} ((ring_coset (s:B ring) (j:B->bool)) o x) =
        ring_sum (quotient_ring (s:B ring) (j:B->bool)) {n | maximal_ideal s n}
          ((ep:((B->bool)->bool)->B->bool) o (\n. IMAGE (ring_coset (s:B ring)
          (j:B->bool)) n))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; o_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(quotient_ring (s:B ring) (j:B->bool))`; `\n:B->bool.
        IMAGE (ring_coset (s:B ring) (j:B->bool)) n`;
        `(ep:((B->bool)->bool)->B->bool)`;
                     `{n:B->bool | maximal_ideal s n}`] RING_SUM_IMAGE) THEN
      ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC]
        THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_1]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(B->bool)->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:(B->bool)->B` THEN ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:B->bool`; `n':B->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ring_coset (s:B ring) (j:B->bool)) ((f:(B->bool)->B) n) =
    (ep:((B->bool)->bool)->B->bool) (IMAGE (ring_coset (s:B ring) (j:B->bool))
    n)` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(ring_coset (s:B ring) (j:B->bool)) ((x:(B->bool)->B)
     n)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_COSET_EQ]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `maximal_ideal s (n':B->bool)`) o
    check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `IMAGE:(B->B->bool)->(B->bool)->(B->bool)->bool`))
      (concl th) &&
    can (term_match [] `!n:B->bool. maximal_ideal s n ==> P n = n`)
      (concl th))) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN
  AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!n n':B->bool. P n n' ==> n = n'`) (concl th))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let FINITE_ALGEBRA_COMPLETE_LOCAL_PRODUCT = prove
 (`!r s (h:A->B) m.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        finite_algebra (r,s) h
        ==> FINITE {n | maximal_ideal s n} /\
            (!n. maximal_ideal s n
                 ==> local_ring(ring_localization s (ring_carrier s DIFF n))) /\
            s isomorphic_ring
            product_ring {n | maximal_ideal s n}
                         (\n. ring_localization s (ring_carrier s DIFF n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra]) THEN
  MP_TAC(ISPECL [`s:B ring`; `ideal_generated s (IMAGE (h:A->B) m)`]
    ADICALLY_COMPLETE_MAXIMAL_IDEMPOTENTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`]
        ADICALLY_COMPLETE_FINITE_ALGEBRA) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
      MATCH_MP_TAC(ISPECL [`r:A ring`;
        `quotient_ring s (ideal_generated s (IMAGE (h:A->B) m))`;
        `ring_coset s (ideal_generated s (IMAGE (h:A->B) m)) o h`;
        `m:A->bool`] FINITE_ALGEBRA_MAXIMAL_IDEAL_ARTINIAN) THEN
      ASM_SIMP_TAC[FINITE_ALGEBRA_QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED;
                   o_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `!x:A. x IN m ==> (h:A->B) x IN ring_carrier s`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED;
                   RING_COSET_EQ_IDEAL] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `f:(B->bool)->B` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[LOCAL_RING_LOCALIZATION; MAXIMAL_IMP_PRIME_IDEAL] THEN
  MATCH_MP_TAC ISOMORPHIC_RING_PRODUCT_LOCALIZATIONS_IDEMPOTENTS THEN
  EXISTS_TAC `f:(B->bool)->B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local factors and the maximal ideals.                                 *)
(* FINITE_ALGEBRA_COMPLETE_LOCAL_IDEMPOTENTS packages the idempotents. For u *)
(* outside n, u f_n + 1 - f_n is a unit, and its inverse gives a preimage of *)
(* x/u, so s_n is an epimorphic image of s                                   *)
(* (RING_EPIMORPHISM_FRACTIONATE_IDEMPOTENT) and is finite over r            *)
(* (FINITE_ALGEBRA_COMPLETE_LOCAL_LOCALIZATION). The maximal ideals of s are *)
(* exactly the primes lying over m                                           *)
(* (MAXIMAL_IDEAL_FINITE_ALGEBRA_COMPLETE_LOCAL), since s/ms is Artinian;    *)
(* RING_COSET_PREIMAGE_IMAGE is the ideal correspondence used for it.        *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_COMPLETE_LOCAL_IDEMPOTENTS = prove
 (`!r s (h:A->B) m.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        finite_algebra (r,s) h
        ==> FINITE {n | maximal_ideal s n} /\
            ?f. (!n. maximal_ideal s n ==> f n IN ring_carrier s) /\
                (!n n'. maximal_ideal s n /\ maximal_ideal s n'
                        ==> ring_mul s (f n) (f n') =
                            if n = n' then f n else ring_0 s) /\
                ring_sum s {n | maximal_ideal s n} f = ring_1 s /\
                (!n n'. maximal_ideal s n /\ maximal_ideal s n'
                        ==> (f n IN n' <=> ~(n = n')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra]) THEN
  MATCH_MP_TAC ADICALLY_COMPLETE_MAXIMAL_IDEMPOTENTS THEN
  EXISTS_TAC `ideal_generated s (IMAGE (h:A->B) m)` THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`]
      ADICALLY_COMPLETE_FINITE_ALGEBRA) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
    MATCH_MP_TAC(ISPECL [`r:A ring`;
      `quotient_ring s (ideal_generated s (IMAGE (h:A->B) m))`;
      `ring_coset s (ideal_generated s (IMAGE (h:A->B) m)) o h`;
      `m:A->bool`] FINITE_ALGEBRA_MAXIMAL_IDEAL_ARTINIAN) THEN
    ASM_SIMP_TAC[FINITE_ALGEBRA_QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED;
                 o_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x:A. x IN m ==> (h:A->B) x IN ring_carrier s`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED;
                 RING_COSET_EQ_IDEAL] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[]]);;

let RING_EPIMORPHISM_FRACTIONATE_IDEMPOTENT = prove
 (`!s e (n:B->bool).
        maximal_ideal s n /\ e IN ring_carrier s /\ ring_mul s e e = e /\
        ~(e IN n) /\ (!n'. maximal_ideal s n' /\ ~(n' = n) ==> e IN n')
        ==> ring_epimorphism (s,ring_localization s (ring_carrier s DIFF n))
                             (ring_fractionate s (ring_carrier s DIFF n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_multsys s (ring_carrier s DIFF (n:B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; MAXIMAL_IMP_PRIME_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub s (ring_1 s) (e:B) IN n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `n:B->bool`] MAXIMAL_IMP_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[prime_ideal] THEN
    DISCH_THEN(MP_TAC o SPECL [`e:B`; `ring_sub s (ring_1 s) (e:B)`] o
      CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `ring_mul s (e:B) (ring_sub s (ring_1 s) e) = ring_0 s`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_sub s e (ring_mul s e (e:B))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_mul (r:B ring) e (ring_sub r (ring_1 r) e) =
          ring_sub r e (ring_mul r e e)`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_SUB_REFL]];
      MATCH_MP_TAC IN_RING_IDEAL_0 THEN ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 s IN (n:B->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `n:B->bool`] MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_SIMP_TAC[PROPER_IDEAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_epimorphism; RING_HOMOMORPHISM_FRACTIONATE] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_DIFF] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `u:B`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `w = ring_add s (ring_mul s u e) (ring_sub s (ring_1 s) (e:B))` THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier s` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit s (w:B)` ASSUME_TAC THENL
   [MP_TAC(SPEC `w:B` (GEN_REWRITE_RULE I [EXTENSION]
      (ISPEC `s:B ring` UNIONS_MAXIMAL_IDEALS))) THEN
    REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
    ASM_CASES_TAC `ring_unit s (w:B)` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_ideal s (t:B->bool) /\ ~(ring_1 s IN t)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`s:B ring`; `t:B->bool`] MAXIMAL_IMP_PROPER_IDEAL) THEN
      ASM_SIMP_TAC[PROPER_IDEAL];
      ALL_TAC] THEN
    ASM_CASES_TAC `t:B->bool = n` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `ring_mul s u (e:B) IN n` MP_TAC THENL
       [SUBGOAL_THEN `ring_mul s u (e:B) =
                      ring_sub s w (ring_sub s (ring_1 s) e)` SUBST1_TAC THENL
         [EXPAND_TAC "w" THEN
          MATCH_MP_TAC(RING_RULE
           `ring_mul (r:B ring) u e =
            ring_sub r (ring_add r (ring_mul r u e) (ring_sub r (ring_1 r) e))
                       (ring_sub r (ring_1 r) e)`) THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]];
        MP_TAC(ISPECL [`s:B ring`; `n:B->bool`] MAXIMAL_IMP_PRIME_IDEAL) THEN
        ASM_REWRITE_TAC[prime_ideal] THEN
        DISCH_THEN(MP_TAC o SPECL [`u:B`; `e:B`] o CONJUNCT2) THEN
        ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `(e:B) IN t` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(ring_1 s IN (t:B->bool))` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_1 s = ring_add s (ring_sub s w (ring_mul s u e)) (e:B)`
      SUBST1_TAC THENL
       [EXPAND_TAC "w" THEN
        MATCH_MP_TAC(RING_RULE
         `ring_1 (r:B ring) =
          ring_add r (ring_sub r (ring_add r (ring_mul r u e)
                                             (ring_sub r (ring_1 r) e))
                                 (ring_mul r u e)) e`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `v = ring_inv s (w:B)` THEN
  SUBGOAL_THEN `(v:B) IN ring_carrier s /\ ring_mul s w v = ring_1 s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul s (ring_mul s e v) u = (e:B)` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_add s (ring_mul s e (ring_mul s w v))
       (ring_mul s (ring_sub s e (ring_mul s e e))
                   (ring_mul s (ring_sub s u (ring_1 s)) (v:B)))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "w" THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (r:B ring) (ring_mul r e v) u =
        ring_add r (ring_mul r e (ring_mul r
          (ring_add r (ring_mul r u e) (ring_sub r (ring_1 r) e)) v))
         (ring_mul r (ring_sub r e (ring_mul r e e))
                     (ring_mul r (ring_sub r u (ring_1 r)) v))`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO; RING_MUL_RID; RING_ADD_RZERO;
                   RING_MUL; RING_SUB; RING_1]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; ring_fractionate] THEN
  EXISTS_TAC `ring_mul s (ring_mul s x v) (e:B)` THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ISPECL [`s:B ring`; `ring_carrier s DIFF (n:B->bool)`; `x:B`; `u:B`;
    `ring_mul s (ring_mul s x v) (e:B)`; `ring_1 s:B`] RING_LOCALEQUIV_EQUIV)
      THEN
  ASM_SIMP_TAC[IN_DIFF; RING_MUL; RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV; IN_DIFF; RING_MUL; RING_1] THEN
  EXISTS_TAC `e:B` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sub s (ring_mul s x e)
      (ring_mul s x (ring_mul s (ring_mul s (ring_mul s e e) v) (u:B)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul (r:B ring) e (ring_sub r (ring_mul r x (ring_1 r))
        (ring_mul r (ring_mul r (ring_mul r x v) e) u)) =
      ring_sub r (ring_mul r x e)
        (ring_mul r x (ring_mul r (ring_mul r (ring_mul r e e) v) u))`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL]]);;

let FINITE_ALGEBRA_COMPLETE_LOCAL_LOCALIZATION = prove
 (`!r s (h:A->B) m n.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        finite_algebra (r,s) h /\ maximal_ideal s n
        ==> finite_algebra (r,ring_localization s (ring_carrier s DIFF n))
                           (ring_fractionate s (ring_carrier s DIFF n) o h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`]
    FINITE_ALGEBRA_COMPLETE_LOCAL_IDEMPOTENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(B->bool)->B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC FINITE_ALGEBRA_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`;
                        `ring_fractionate s (ring_carrier s DIFF (n:B->bool))`]
                          THEN
  ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN
  SUBGOAL_THEN
   `ring_epimorphism (s,ring_localization s (ring_carrier s DIFF n))
                     (ring_fractionate s (ring_carrier s DIFF (n:B->bool)))`
  (fun th -> REWRITE_TAC[th; REWRITE_RULE[ring_epimorphism] th]) THEN
  MATCH_MP_TAC RING_EPIMORPHISM_FRACTIONATE_IDEMPOTENT THEN
  EXISTS_TAC `(f:(B->bool)->B) n` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[] o SPECL [`n:B->bool`; `n:B->bool`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ring_mul (s:B ring)`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[]]);;

let RING_COSET_PREIMAGE_IMAGE = prove
 (`!s j n:B->bool.
        ring_ideal s j /\ ring_ideal s n /\ j SUBSET n
        ==> {x | x IN ring_carrier s /\
                 ring_coset s j x IN IMAGE (ring_coset s j) n} = n`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub s x y IN (n:B->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_sub s x y IN (j:B->bool)` MP_TAC THENL
       [MP_TAC(ISPECL [`s:B ring`; `j:B->bool`; `x:B`; `y:B`] RING_COSET_EQ)
         THEN
        ASM_REWRITE_TAC[];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `x:B = ring_add s (ring_sub s x y) y` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x`];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]]]);;

let MAXIMAL_IDEAL_FINITE_ALGEBRA_COMPLETE_LOCAL = prove
 (`!r s (h:A->B) m n.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        finite_algebra (r,s) h
        ==> (maximal_ideal s n <=>
             prime_ideal s n /\ {a | a IN ring_carrier r /\ h a IN n} = m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra]) THEN
  ABBREV_TAC `J = ideal_generated s (IMAGE (h:A->B) m)` THEN
  SUBGOAL_THEN `ring_ideal s (J:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN m
          ==> a IN ring_carrier r /\ (h:A->B) a IN ring_carrier s /\ h a IN J`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
    SUBGOAL_THEN `(J:B->bool) SUBSET n` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`]
        ADICALLY_COMPLETE_FINITE_ALGEBRA) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`s:B ring`; `J:B->bool`]
        ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL) THEN
      ASM_REWRITE_TAC[jacobson_radical] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `n:B->bool`]
      PROPER_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL] THEN DISCH_TAC THEN
    UNDISCH_TAC `maximal_ideal r (m:A->bool)` THEN
    REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `{a:A | a IN ring_carrier r /\ (h:A->B) a IN n}` o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[PSUBSET] THEN
    SUBGOAL_THEN
     `(m:A->bool) SUBSET {a | a IN ring_carrier r /\ (h:A->B) a IN n}`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM SET_TAC[]; MESON_TAC[]];
    STRIP_TAC THEN
    SUBGOAL_THEN `(J:B->bool) SUBSET n` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `artinian_ring (quotient_ring s (J:B->bool))` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`r:A ring`; `quotient_ring s (J:B->bool)`;
        `ring_coset s (J:B->bool) o (h:A->B)`; `m:A->bool`]
        FINITE_ALGEBRA_MAXIMAL_IDEAL_ARTINIAN) THEN
      ASM_SIMP_TAC[FINITE_ALGEBRA_QUOTIENT_RING; o_THM; QUOTIENT_RING_0;
                   RING_COSET_EQ_IDEAL];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET o
      check (fun th -> concl th = `ring_ideal s (J:B->bool)`)) THEN
    SUBGOAL_THEN `ring_ideal (quotient_ring s J) (IMAGE (ring_coset s J) n) /\
                  {x | x IN ring_carrier s /\
                       ring_coset s J x IN IMAGE (ring_coset s J) n} =
                  (n:B->bool)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN EXISTS_TAC `s:B ring` THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
        MATCH_MP_TAC RING_COSET_PREIMAGE_IMAGE THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `quotient_ring s (J:B->bool)`;
      `ring_coset s (J:B->bool)`; `n:B->bool`;
      `IMAGE (ring_coset s (J:B->bool)) n`] MAXIMAL_IDEAL_CORRESPONDENCE) THEN
    MP_TAC(ISPECL [`s:B ring`; `quotient_ring s (J:B->bool)`;
      `ring_coset s (J:B->bool)`; `n:B->bool`;
      `IMAGE (ring_coset s (J:B->bool)) n`] PRIME_IDEAL_CORRESPONDENCE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC ARTINIAN_RING_PRIME_IMP_MAXIMAL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Completeness of the local factors. A ring complete for an ideal i is      *)
(* complete for any ideal k with k^e in i and i in k, e > 0                  *)
(* (ADICALLY_COMPLETE_SUPERIDEAL, after ADICALLY_COMPLETE_FROM_IDEAL_POW).   *)
(* Each s_n is finite over r, so complete for m s_n, and its maximal ideal N *)
(* has N^e in m s_n because s_n/m s_n is Artinian and local. So s_n is a     *)
(* complete local Noetherian ring                                            *)
(* (ADICALLY_COMPLETE_FINITE_ALGEBRA_LOCALIZATION).                          *)
(* FINITE_ALGEBRA_COMPLETE_LOCAL_DECOMPOSITION collects the results: s is    *)
(* the product of its finitely many localizations s_n, each a complete local *)
(* Noetherian ring finite over r (Eisenbud, Corollary 7.6, p. 188).          *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_SUPERIDEAL = prove
 (`!r i k:A->bool e.
        ring_ideal r i /\ ring_ideal r k /\ i SUBSET k /\ ~(e = 0) /\
        ideal_pow r k e SUBSET i /\ adically_complete r i
        ==> adically_complete r k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET o
    check (fun th -> concl th = `ring_ideal r (k:A->bool)`)) THEN
  SUBGOAL_THEN
   `!n. ideal_pow r k (e * n) SUBSET ideal_pow r (i:A->bool) n`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES; IDEAL_POW_0; SUBSET_REFL];
      REWRITE_TAC[MULT_CLAUSES; IDEAL_POW_SUC] THEN
      ASM_SIMP_TAC[IDEAL_POW_ADD] THEN
      MATCH_MP_TAC IDEAL_PROD_MONO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `adically_complete r (i:A->bool)` THEN
  ASM_SIMP_TAC[ADICALLY_COMPLETE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep") (LABEL_TAC "lim")) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "sep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
     THEN
    X_GEN_TAC `n:num` THEN ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `u:num->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p d. ring_sub r ((u:num->A)(p + d)) (u p) IN ideal_pow r k p`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THENL
     [ASM_SIMP_TAC[ADD_CLAUSES; RING_SUB_REFL; IN_RING_IDEAL_0;
                   RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r ((u:num->A)(p + SUC d)) (u p) =
      ring_add r (ring_sub r (u(SUC(p + d))) (u(p + d)))
                 (ring_sub r (u(p + d)) (u p))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub (r:A ring) x z =
        ring_add r (ring_sub r x y) (ring_sub r y z)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MP_TAC(MATCH_MP IDEAL_POW_ANTIMONO (CONJ
     (ASSUME `(k:A->bool) SUBSET ring_carrier r`)
     (SPECL [`p:num`; `d:num`] LE_ADD))) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `e:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num` SUBST_ALL_TAC) THEN
  USE_THEN "lim" (MP_TAC o SPEC `\n. (u:num->A)(SUC f * n)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `SUC f * SUC n = SUC f * n + SUC f` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o SPEC `n:num` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `i:A->bool`)) (concl th) &&
        can (find_term ((=) `k:A->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `ring_sub r x ((u:num->A) n) =
    ring_add r (ring_sub r x (u(SUC f * n))) (ring_sub r (u(n + f * n)) (u n))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `n + f * n = SUC f * n` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (r:A ring) x z =
      ring_add r (ring_sub r x y) (ring_sub r y z)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `k:A->bool`; `n:num`]
    IDEAL_POW_MONO) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let ADICALLY_COMPLETE_FINITE_ALGEBRA_LOCALIZATION = prove
 (`!r s (h:A->B) m n.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        finite_algebra (r,s) h /\ maximal_ideal s n
        ==> noetherian_ring (ring_localization s (ring_carrier s DIFF n)) /\
            adically_complete (ring_localization s (ring_carrier s DIFF n))
             {x | x IN ring_carrier (ring_localization s (ring_carrier s DIFF
               n)) /\
                  ~ring_unit (ring_localization s (ring_carrier s DIFF n)) x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`; `n:B->bool`]
    FINITE_ALGEBRA_COMPLETE_LOCAL_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = ring_localization s (ring_carrier s DIFF (n:B->bool))` THEN
  ABBREV_TAC `k = ring_fractionate s (ring_carrier s DIFF (n:B->bool)) o
                  (h:A->B)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `local_ring(t:(B#B->bool)ring)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC LOCAL_RING_LOCALIZATION THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NOETHERIAN_FINITE_TYPE_ALGEBRA THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `k:A->B#B->bool`] THEN
    ASM_SIMP_TAC[FINITE_IMP_FINITE_TYPE_ALGEBRA];
    ALL_TAC] THEN
  ABBREV_TAC `N = {x | x IN ring_carrier t /\ ~ring_unit t (x:B#B->bool)}` THEN
  SUBGOAL_THEN `maximal_ideal t (N:(B#B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_SMT_TAC[local_ring;
     LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
    ALL_TAC] THEN
  ABBREV_TAC `J = ideal_generated t (IMAGE (k:A->B#B->bool) m)` THEN
  SUBGOAL_THEN `ring_ideal t (J:(B#B->bool)->bool) /\ adically_complete t J /\
                artinian_ring (quotient_ring t J)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      EXPAND_TAC "J" THEN
      MATCH_MP_TAC(ISPECL [`r:A ring`; `t:(B#B->bool)ring`; `k:A->B#B->bool`;
        `m:A->bool`] ADICALLY_COMPLETE_FINITE_ALGEBRA) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
      MATCH_MP_TAC(ISPECL [`r:A ring`; `quotient_ring t (J:(B#B->bool)->bool)`;
        `ring_coset t (J:(B#B->bool)->bool) o (k:A->B#B->bool)`; `m:A->bool`]
        FINITE_ALGEBRA_MAXIMAL_IDEAL_ARTINIAN) THEN
      SUBGOAL_THEN `ring_ideal t (J:(B#B->bool)->bool)` ASSUME_TAC THENL
       [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC]
         THEN
      ASM_SIMP_TAC[FINITE_ALGEBRA_QUOTIENT_RING; o_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(k:A->B#B->bool) a IN ring_carrier t` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring`
         THEN
        CONJ_TAC THENL
         [ASM_MESON_TAC[finite_algebra];
          ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN
      EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN CONJ_TAC THENL
         [ASM_MESON_TAC[finite_algebra];
          ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET]];
        ASM SET_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(J:(B#B->bool)->bool) SUBSET N` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t:(B#B->bool)ring`; `J:(B#B->bool)->bool`]
      ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL) THEN
    ASM_SIMP_TAC[JACOBSON_RADICAL_LOCAL_RING];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `K:num` o MATCH_MP
    ARTINIAN_RING_NILRADICAL_NILPOTENT) THEN
  MATCH_MP_TAC ADICALLY_COMPLETE_SUPERIDEAL THEN
  MAP_EVERY EXISTS_TAC [`J:(B#B->bool)->bool`; `SUC K`] THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; NOT_SUC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET o
    check (fun th -> concl th = `ring_ideal t (J:(B#B->bool)->bool)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET o
    check (fun th -> concl th = `ring_ideal t (J:(B#B->bool)->bool)`)) THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset t J) (N:(B#B->bool)->bool) SUBSET
    radical (quotient_ring t J) {ring_0 (quotient_ring t J)}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM ARTINIAN_RING_JACOBSON_RADICAL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; jacobson_radical; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B#B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
       `t:(B#B->bool)ring` THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL;
        RING_IDEAL_IMP_SUBSET;
                                        SUBSET];
      X_GEN_TAC `M:((B#B->bool)->bool)->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`t:(B#B->bool)ring`; `quotient_ring t
        (J:(B#B->bool)->bool)`;
        `ring_coset t (J:(B#B->bool)->bool)`; `M:((B#B->bool)->bool)->bool`]
        MAXIMAL_IDEAL_EPIMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `{y | y IN ring_carrier t /\ ring_coset t J y IN M} =
        (N:(B#B->bool)->bool)`
      MP_TAC THENL
       [EXPAND_TAC "N" THEN ASM_SMT_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
        GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
        DISCH_THEN(MP_TAC o SPEC `x:B#B->bool`) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B#B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B#B->bool) IN ideal_pow t N K` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t:(B#B->bool)ring`; `N:(B#B->bool)->bool`; `K:num`]
      IDEAL_POW_SUC_SUBSET) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B#B->bool) IN ring_carrier t` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t:(B#B->bool)ring`; `ideal_pow t (N:(B#B->bool)->bool) K`]
      RING_IDEAL_IMP_SUBSET) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:(B#B->bool)ring`; `quotient_ring t (J:(B#B->bool)->bool)`;
    `ring_coset t (J:(B#B->bool)->bool)`; `N:(B#B->bool)->bool`;
    `radical (quotient_ring t (J:(B#B->bool)->bool))
             {ring_0 (quotient_ring t J)}`; `K:num`]
    IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_NILRADICAL] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_SING] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B#B->bool`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

let FINITE_ALGEBRA_COMPLETE_LOCAL_DECOMPOSITION = prove
 (`!r s (h:A->B) m.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        finite_algebra (r,s) h
        ==> FINITE {n | maximal_ideal s n} /\
            s isomorphic_ring
            product_ring {n | maximal_ideal s n}
                         (\n. ring_localization s (ring_carrier s DIFF n)) /\
            !n. maximal_ideal s n
                ==> local_ring(ring_localization s (ring_carrier s DIFF n)) /\
                    noetherian_ring
                     (ring_localization s (ring_carrier s DIFF n)) /\
                    adically_complete
                     (ring_localization s (ring_carrier s DIFF n))
                     {x | x IN ring_carrier
                                 (ring_localization s (ring_carrier s DIFF n))
                                   /\
                          ~ring_unit
                            (ring_localization s (ring_carrier s DIFF n)) x} /\
                    finite_algebra
                     (r,ring_localization s (ring_carrier s DIFF n))
                     (ring_fractionate s (ring_carrier s DIFF n) o h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`]
    FINITE_ALGEBRA_COMPLETE_LOCAL_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`; `n:B->bool`]
    ADICALLY_COMPLETE_FINITE_ALGEBRA_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`; `n:B->bool`]
    FINITE_ALGEBRA_COMPLETE_LOCAL_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The extended maximal ideal. In the localization at a prime p, the ideal   *)
(* generated by the image of p is the ideal of non-units                     *)
(* (RING_LOCALIZATION_AT_PRIME_EXTENDED_IDEAL). So each s_n is also complete *)
(* for the extended ideal n s_n                                              *)
(* (ADICALLY_COMPLETE_FINITE_ALGEBRA_LOCALIZATION_EXTENDED), the form in     *)
(* which the Hecke-algebra work states it.                                   *)
(* ------------------------------------------------------------------------- *)

let RING_LOCALIZATION_AT_PRIME_EXTENDED_IDEAL = prove
 (`!r p:A->bool.
        prime_ideal r p
        ==> ideal_generated (ring_localization r (ring_carrier r DIFF p))
              (IMAGE (ring_fractionate r (ring_carrier r DIFF p)) p) =
            {z | z IN ring_carrier(ring_localization r (ring_carrier r DIFF p))
              /\
                 ~ring_unit (ring_localization r (ring_carrier r DIFF p)) z}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_LOCALIZATION_AT_PRIME_NONUNITS] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (p:A->bool)`; `p:A->bool`]
    IDEAL_GENERATED_RING_LOCALIZATION) THEN
  ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; PRIME_IMP_RING_IDEAL;
               RING_IDEAL_IMP_SUBSET; IDEAL_GENERATED_RING_IDEAL]);;

let ADICALLY_COMPLETE_FINITE_ALGEBRA_LOCALIZATION_EXTENDED = prove
 (`!r s (h:A->B) m n.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        finite_algebra (r,s) h /\ maximal_ideal s n
        ==> adically_complete (ring_localization s (ring_carrier s DIFF n))
             (ideal_generated (ring_localization s (ring_carrier s DIFF n))
                (IMAGE (ring_fractionate s (ring_carrier s DIFF n)) n))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_AT_PRIME_EXTENDED_IDEAL;
               MAXIMAL_IMP_PRIME_IDEAL] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`; `n:B->bool`]
    ADICALLY_COMPLETE_FINITE_ALGEBRA_LOCALIZATION) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Principal units of a complete ring. For a unit u of a local ring and x in *)
(* its maximal ideal, u + x is a unit (LOCAL_RING_UNIT_ADD_MAXIMAL). Let     *)
(* x == 1 modulo an ideal m. Then x^k == 1 for every k                       *)
(* (RING_POW_SUB_1_IN_IDEAL), and if r is complete for m, x^n = 1 with n a   *)
(* unit of r forces x = 1 (RING_PRINCIPAL_UNIT_POW_EQ_1), and x^(d n) = 1    *)
(* gives x^d = 1 (RING_PRINCIPAL_UNIT_POW_COPRIME_PART). Over a complete     *)
(* local ring, if t == x + y and n == x y modulo the maximal ideal with      *)
(* x - y a unit, then t = alpha + beta and n = alpha beta with alpha == x    *)
(* and beta == y (RING_QUADRATIC_HENSEL): X^2 - t X + n factors as           *)
(* (X - alpha)(X - beta), and alpha - beta is a unit.                        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RING_UNIT_ADD_MAXIMAL = prove
 (`!r m u x:A.
        local_ring r /\ maximal_ideal r m /\ ring_unit r u /\ x IN m
        ==> ring_unit r (ring_add r u x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r /\ (u:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
         LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ring_unit r (ring_add r u x:A)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_add r u x IN (m:A->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN m` MP_TAC THENL
   [SUBGOAL_THEN `u = ring_sub r (ring_add r u x) (x:A)` SUBST1_TAC THENL
     [MP_TAC(RING_RULE `u = ring_sub r (ring_add r u x) (x:A)`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let RING_PRINCIPAL_UNIT_POW_EQ_1 = prove
 (`!r m (x:A) n.
        ring_ideal r m /\ adically_complete r m /\
        x IN ring_carrier r /\ ring_sub r x (ring_1 r) IN m /\
        ring_unit r (ring_of_num r n) /\ ring_pow r x n = ring_1 r
        ==> x = ring_1 r`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `y = ring_sub r x (ring_1 r):A` THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `x = ring_add r (ring_1 r) (y:A)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_add r (ring_1 r) (ring_sub r x (ring_1 r)) = x:A`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ?z. z IN ring_carrier r /\
            ring_pow r (ring_add r (ring_1 r) y) k =
            ring_add r
             (ring_add r (ring_1 r) (ring_mul r (ring_of_num r k) (y:A)))
             (ring_mul r (ring_mul r y y) z)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `ring_0 r:A` THEN REWRITE_TAC[ring_pow; ring_of_num] THEN
      ASM_SIMP_TAC[RING_0] THEN
      MP_TAC(RING_RULE
       `ring_1 r =
        ring_add r (ring_add r (ring_1 r) (ring_mul r (ring_0 r) y))
                   (ring_mul r (ring_mul r y y) (ring_0 r)):A`) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `ring_add r (ring_of_num r k) (ring_add r z (ring_mul r y z)):A` THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM] THEN
      ASM_REWRITE_TAC[ring_pow; ring_of_num] THEN
      MP_TAC(INST [`ring_of_num r k:A`,`a:A`] (RING_RULE
       `ring_mul r (ring_add r (ring_1 r) y)
          (ring_add r (ring_add r (ring_1 r) (ring_mul r a y))
                      (ring_mul r (ring_mul r y y) z)) =
        ring_add r
         (ring_add r (ring_1 r) (ring_mul r (ring_add r a (ring_1 r)) y))
         (ring_mul r (ring_mul r y y)
            (ring_add r a (ring_add r z (ring_mul r y z)))):A`)) THEN
      ASM_SIMP_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (y:A) IN ideal_pow r m (SUC j)` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[GSYM ONE; IDEAL_POW_1] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o SPEC `n:num` o
      check (is_forall o concl)) THEN
    SUBGOAL_THEN
     `ring_mul r (ring_of_num r n) y =
      ring_neg r (ring_mul r (ring_mul r y y) (z:A))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_pow r (ring_add r (ring_1 r) y) n =
        ring_add r
         (ring_add r (ring_1 r) (ring_mul r (ring_of_num r n) (y:A)))
         (ring_mul r (ring_mul r y y) z)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(INST [`ring_of_num r n:A`,`a:A`] (RING_RULE
       `ring_1 r =
        ring_add r (ring_add r (ring_1 r) (ring_mul r a y))
                   (ring_mul r (ring_mul r y y) z)
        ==> ring_mul r a y = ring_neg r
          (ring_mul r (ring_mul r y y) z):A`)) THEN
      ASM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r (ring_mul r y y) (z:A) IN ideal_pow r m (SUC(SUC j))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `y:A`; `y:A`; `SUC j`; `SUC j`]
        RING_MUL_IN_IDEAL_POW) THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
      MATCH_MP_TAC(SET_RULE `!s t x:A. s SUBSET t ==> x IN s ==> x IN t`) THEN
      MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r (ring_of_num r n) (y:A) IN ideal_pow r m (SUC(SUC j))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `y = ring_mul r (ring_inv r (ring_of_num r n))
                     (ring_mul r (ring_of_num r n) (y:A))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_OF_NUM;
                   RING_MUL_LID];
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_INV; RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `y = ring_0 r:A` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] ADICALLY_COMPLETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[IDEAL_POW_0];
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_1]]);;

let RING_POW_SUB_1_IN_IDEAL = prove
 (`!r m (x:A) k.
        ring_ideal r m /\ x IN ring_carrier r /\ ring_sub r x (ring_1 r) IN m
        ==> ring_sub r (ring_pow r x k) (ring_1 r) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_SUB_REFL; RING_1; IN_RING_IDEAL_0];
    SUBGOAL_THEN
     `ring_sub r (ring_pow r x (SUC k)) (ring_1 r) =
      ring_add r (ring_mul r x (ring_sub r (ring_pow r x k) (ring_1 r)))
                 (ring_sub r x (ring_1 r)):A`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_pow] THEN
      MP_TAC(INST [`ring_pow r x k:A`,`w:A`] (RING_RULE
       `ring_sub r (ring_mul r x w) (ring_1 r) =
        ring_add r (ring_mul r x (ring_sub r w (ring_1 r)))
                   (ring_sub r x (ring_1 r)):A`)) THEN
      ASM_SIMP_TAC[RING_POW];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]]]);;

let RING_PRINCIPAL_UNIT_POW_COPRIME_PART = prove
 (`!r m (x:A) d n.
        ring_ideal r m /\ adically_complete r m /\
        x IN ring_carrier r /\ ring_sub r x (ring_1 r) IN m /\
        ring_unit r (ring_of_num r n) /\ ring_pow r x (d * n) = ring_1 r
        ==> ring_pow r x d = ring_1 r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_PRINCIPAL_UNIT_POW_EQ_1 THEN
  MAP_EVERY EXISTS_TAC [`m:A->bool`; `n:num`] THEN
  ASM_SIMP_TAC[RING_POW; RING_POW_SUB_1_IN_IDEAL; RING_POW_POW]);;

let RING_QUADRATIC_HENSEL = prove
 (`!r m t n x y:A.
        local_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        t IN ring_carrier r /\ n IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_sub r t (ring_add r x y) IN m /\
        ring_sub r n (ring_mul r x y) IN m /\
        ~(ring_sub r x y IN m)
        ==> ?alpha beta. alpha IN ring_carrier r /\ beta IN ring_carrier r /\
                ring_add r alpha beta = t /\ ring_mul r alpha beta = n /\
                ring_sub r alpha x IN m /\ ring_sub r beta y IN m /\
                ring_unit r (ring_sub r alpha beta)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  ABBREV_TAC `X = poly_var r (one:1):(1->num)->A` THEN
  ABBREV_TAC `C = poly_const r (ring_1 r):(1->num)->A` THEN
  ABBREV_TAC `T0 = poly_const r t:(1->num)->A` THEN
  ABBREV_TAC `N0 = poly_const r n:(1->num)->A` THEN
  ABBREV_TAC
   `f = poly_add (r:A ring)
          (poly_sub r (poly_mul r (X:(1->num)->A) X) (poly_mul r T0 X)) N0` THEN
  SUBGOAL_THEN
   `ring_polynomial (r:A ring) (X:(1->num)->A) /\
    ring_polynomial r (C:(1->num)->A) /\
    ring_polynomial r (T0:(1->num)->A) /\
    ring_polynomial r (N0:(1->num)->A) /\ ring_polynomial r (poly_mul r X X) /\
    ring_polynomial r (poly_mul r T0 X) /\
    ring_polynomial r (poly_sub r (poly_mul r X X) (poly_mul r T0 X)) /\
    ring_polynomial r (f:(1->num)->A) /\
    ring_polynomial r (poly_mul r C X) /\ ring_polynomial r (poly_mul r X C) /\
    ring_polynomial r (poly_add r (poly_mul r C X) (poly_mul r X C)) /\
    ring_polynomial r (poly_mul r T0 C) /\
    ring_polynomial r (poly_mul r (poly_0 r) X) /\
    ring_polynomial r
      (poly_add r (poly_mul r (poly_0 r) X) (poly_mul r T0 C)) /\
    ring_polynomial r
     (poly_sub r (poly_add r (poly_mul r C X) (poly_mul r X C))
                 (poly_add r (poly_mul r (poly_0 r) X) (poly_mul r T0 C))) /\
    ring_polynomial r (poly_0 r:(1->num)->A) /\
    ring_powerseries r X /\ ring_powerseries r T0 /\ ring_powerseries r N0 /\
    ring_powerseries r (poly_mul r X X) /\
    ring_powerseries r (poly_mul r T0 X) /\
    ring_powerseries r (poly_sub r (poly_mul r X X) (poly_mul r T0 X))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["f"; "X"; "C"; "T0"; "N0"] THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_MUL;
                 RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_0;
                 RING_POWERSERIES_ADD; RING_POWERSERIES_SUB;
                 RING_POWERSERIES_MUL; RING_POWERSERIES_VAR;
                 RING_POWERSERIES_CONST; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deriv (r:A ring) (f:(1->num)->A) =
    poly_add r (poly_sub r (poly_add r (poly_mul r (C:(1->num)->A)
                                                 (X:(1->num)->A))
                                       (poly_mul r X C))
                           (poly_add r (poly_mul r (poly_0 r) X)
                                       (poly_mul r (T0:(1->num)->A) C)))
               (poly_0 r)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN
    ASM_SIMP_TAC[POLY_DERIV_ADD; POLY_DERIV_SUB; POLY_DERIV_MUL] THEN
    MAP_EVERY EXPAND_TAC ["X"; "C"; "T0"; "N0"] THEN
    REWRITE_TAC[POLY_DERIV_VAR; POLY_DERIV_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> poly_evaluate r (f:(1->num)->A) (\v:1. a) =
              ring_add r (ring_sub r (ring_mul r a a) (ring_mul r t a)) n /\
              poly_evaluate r (poly_deriv r f) (\v:1. a) =
              ring_sub r (ring_add r a a) t`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "f" THEN
    ASM_SIMP_TAC[POLY_EVALUATE_ADD; POLY_EVALUATE_SUB; POLY_EVALUATE_MUL;
                 POLY_EVALUATE_0] THEN
    MAP_EVERY EXPAND_TAC ["X"; "C"; "T0"; "N0"] THEN
    ASM_SIMP_TAC[POLY_EVALUATE_VAR; POLY_EVALUATE_CONST; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_ADD; RING_SUB; RING_MUL; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:(1->num)->A) IN ring_carrier(poly_ring (r:A ring) (:1))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `f:(1->num)->A`; `x:A`]
    HENSEL_LEMMA_COMPLETE) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_add r (ring_sub r (ring_mul r x x) (ring_mul r t x)) n =
        ring_add r (ring_neg r (ring_mul r (ring_sub r t (ring_add r x y)) x))
                   (ring_sub r n (ring_mul r x y)):A`
      SUBST1_TAC THENL
       [MP_TAC(RING_RULE
         `ring_add r (ring_sub r (ring_mul r x x) (ring_mul r t x)) n =
          ring_add r
           (ring_neg r (ring_mul r (ring_sub r t (ring_add r x y)) x))
           (ring_sub r n (ring_mul r x y)):A`) THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]];
      DISCH_TAC THEN UNDISCH_TAC `~(ring_sub r x y IN (m:A->bool))` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_sub r x y =
        ring_add r (ring_sub r (ring_add r x x) t)
                   (ring_sub r t (ring_add r x y)):A`
      SUBST1_TAC THENL
       [MP_TAC(RING_RULE
         `ring_sub r x y =
          ring_add r (ring_sub r (ring_add r x x) t)
                     (ring_sub r t (ring_add r x y)):A`) THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN(X_CHOOSE_THEN `alpha:A` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`alpha:A`; `ring_sub r t alpha:A`] THEN
  UNDISCH_TAC
   `poly_evaluate r (f:(1->num)->A) (\v:1. alpha) = ring_0 (r:A ring)` THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(RING_RULE `ring_add r alpha (ring_sub r t alpha) = t:A`) THEN
    ASM_SIMP_TAC[];
    UNDISCH_TAC
     `ring_add r (ring_sub r (ring_mul r alpha alpha) (ring_mul r t alpha)) n =
      ring_0 (r:A ring)` THEN
    MP_TAC(RING_RULE
     `ring_add r (ring_sub r (ring_mul r alpha alpha) (ring_mul r t alpha)) n =
      ring_0 r
      ==> ring_mul r alpha (ring_sub r t alpha) = n:A`) THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `ring_sub r (ring_sub r t alpha) y =
      ring_sub r (ring_sub r t (ring_add r x y)) (ring_sub r alpha x):A`
    SUBST1_TAC THENL
     [MP_TAC(RING_RULE
       `ring_sub r (ring_sub r t alpha) y =
        ring_sub r (ring_sub r t (ring_add r x y)) (ring_sub r alpha x):A`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_sub r x y IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_sub r alpha (ring_sub r t alpha) IN (m:A->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r x y =
      ring_add r (ring_sub r alpha (ring_sub r t alpha))
        (ring_sub r (ring_sub r t (ring_add r x y))
          (ring_add r (ring_sub r alpha x) (ring_sub r alpha x))):A`
    SUBST1_TAC THENL
     [MP_TAC(RING_RULE
       `ring_sub r x y =
        ring_add r (ring_sub r alpha (ring_sub r t alpha))
          (ring_sub r (ring_sub r t (ring_add r x y))
            (ring_add r (ring_sub r alpha x) (ring_sub r alpha x))):A`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lengths over a local principal ideal domain (a discrete valuation ring);  *)
(* they need lengths and algebras together with Library/pidmodules.ml, and   *)
(* this is the first such file. A finite free algebra over a domain is       *)
(* finite and torsion-free (FINITE_FREE_ALGEBRA_TORSION_FREE). For a free    *)
(* module M of rank n over a local PID l and c nonzero, M/cM has finite      *)
(* length n len(l/(c)) (MODULE_LENGTH_QUOTIENT_SMUL_BASIS), and for a        *)
(* submodule s of finite colength, len(M/cs) = len(M/s) + n len(l/(c))       *)
(* (MODULE_LENGTH_QUOTIENT_SMUL_SUBMODULE). For l not a field and k a        *)
(* submodule of a finitely generated module M, if for every n the            *)
(* restrictions to k of the maps M -> l/m^(n+1) form a module of length at   *)
(* most b, then k has length at most b                                       *)
(* (LENGTH_SUBMODULE_LE_HOM_RESTRICTION).                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_FREE_ALGEBRA_TORSION_FREE = prove
 (`!(l:L ring) (t:T ring) ht.
        integral_domain l /\ ring_homomorphism(l,t) ht /\
        (?s. FINITE s /\ module_basis l (algebra_module (l,t) ht) s)
        ==> finite_algebra (l,t) ht /\
            !c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\
                  x IN ring_carrier t /\ ring_mul t (ht c) x = ring_0 t
                  ==> x = ring_0 t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s:T->bool` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[finite_algebra] THEN
    REWRITE_TAC[algebra_module; finitely_generated_module] THEN
    EXISTS_TAC `s:T->bool` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `module_basis l (algebra_module (l,t) (ht:L->T)) s` THEN
    REWRITE_TAC[algebra_module; module_basis] THEN
    MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `ring_additive_group(t:T ring)`;
                 `\a (x:T). ring_mul t ((ht:L->T) a) x`; `s:T->bool`]
    MODULE_BASIS_TORSION_FREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`]
        MODULE_ALGEBRA_MODULE) THEN
      ASM_REWRITE_TAC[algebra_module];
      UNDISCH_TAC `module_basis l (algebra_module (l,t) (ht:L->T)) s` THEN
      REWRITE_TAC[algebra_module]];
    ALL_TAC] THEN
  REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING;
              RING_ADDITIVE_GROUP] THEN
  MESON_TAC[]);;

let MODULE_LENGTH_QUOTIENT_SMUL_BASIS = prove
 (`!(l:L ring) G (e:L->B->B) s c.
        PID l /\ local_ring l /\ module l (G,e) /\ FINITE s /\
        module_basis l (G,e) s /\ c IN ring_carrier l /\ ~(c = ring_0 l)
        ==> finite_length_module l
              (quotient_module (G,e) (IMAGE (e c) (group_carrier G))) /\
            module_length l
              (quotient_module (G,e) (IMAGE (e c) (group_carrier G))) =
            CARD s *
            module_length l
              (quotient_module (ring_module l) (ideal_generated l {c}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `jc = ideal_generated l {c:L}` THEN
  SUBGOAL_THEN `ring_ideal l (jc:L->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "jc" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(jc:L->bool) subgroup_of ring_additive_group l /\
    jc normal_subgroup_of ring_additive_group l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBGROUP; ABELIAN_GROUP_NORMAL_SUBGROUP;
                 ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:L. y IN (jc:L->bool) <=> ?d. d IN ring_carrier l /\ y = ring_mul l c d`
  ASSUME_TAC THENL
   [EXPAND_TAC "jc" THEN
    SIMP_TAC[IDEAL_GENERATED_SING; ASSUME `(c:L) IN ring_carrier l`;
             IN_ELIM_THM; ring_divides] THEN
    X_GEN_TAC `y:L` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `x:L` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `x:L` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `d:L` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `d:L` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `Q = quotient_module (ring_module l) (jc:L->bool)` THEN
  SUBGOAL_THEN `module l (Q:(L->bool)group#(L->(L->bool)->(L->bool)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_length_module l (Q:(L->bool)group#(L->(L->bool)->(L->bool)))`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "jc"] THEN
    MATCH_MP_TAC PID_LOCAL_QUOTIENT_RING_FINITE_LENGTH THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(Q:(L->bool)group#(L->(L->bool)->(L->bool))) =
    quotient_group (ring_additive_group l) jc`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[ring_module; quotient_module; FST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `jc:L->bool`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `(G:B group,(e:L->B->B))`; `s:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `free_module (l:L ring) (s:B->bool)`;
                 `(G:B group,(e:L->B->B))`;
                 `\z:B->L. group_sum G s (\x. (e:L->B->B) (z x) x)`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->B->L` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_homomorphism (l:L ring) ((G:B group,(e:L->B->B)),free_module l s)
      (g:B->B->L) /\
    module_homomorphism l (free_module l s,(G,e))
      (\z:B->L. group_sum G s (\x. (e:L->B->B) (z x) x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ABBREV_TAC
   `SQ = sum_module (s:B->bool)
           (\i. (Q:(L->bool)group#(L->(L->bool)->(L->bool))))` THEN
  SUBGOAL_THEN
   `module l (SQ:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool))) /\
    finite_length_module l SQ /\
    module_length l SQ =
    CARD(s:B->bool) *
    module_length l (Q:(L->bool)group#(L->(L->bool)->(L->bool)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "SQ" THEN
    ASM_SIMP_TAC[MODULE_SUM_MODULE; MODULE_LENGTH_SUM_MODULE; NSUM_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(SQ:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool))) =
    sum_group s (\i. FST(Q:(L->bool)group#(L->(L->bool)->(L->bool)))) /\
    (!a y. SND SQ a y = RESTRICTION s (\i. SND Q a (y i)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "SQ" THEN REWRITE_TAC[sum_module];
    ALL_TAC] THEN
  ABBREV_TAC
   `prj = \z:B->L. RESTRICTION s
           (\i. right_coset (ring_additive_group l) (jc:L->bool) (z i))` THEN
  SUBGOAL_THEN
   `module_homomorphism l (free_module l s,SQ)
      (prj:(B->L)->(B->L->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[FREE_MODULE] THEN EXPAND_TAC "prj" THEN
      MP_TAC(ISPECL
       [`\i:B. right_coset (ring_additive_group l) (jc:L->bool)`;
        `s:B->bool`; `\i:B. ring_additive_group (l:L ring)`;
        `\i:B. quotient_group (ring_additive_group l) (jc:L->bool)`]
       GROUP_HOMOMORPHISM_SUM) THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
      ASM_REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN
      MAP_EVERY X_GEN_TAC [`a:L`; `z:B->L`] THEN STRIP_TAC THEN
      EXPAND_TAC "prj" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GSYM o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "SND"))
          (concl th) &&
        can (find_term ((=) `ring_mul (l:L ring)`)) (concl th))) THEN
      ASM_SMT_TAC[FREE_MODULE_COORDINATE]];
    ALL_TAC] THEN
  ABBREV_TAC `Psi = (prj:(B->L)->(B->L->bool)) o (g:B->B->L)` THEN
  SUBGOAL_THEN
   `module_homomorphism (l:L ring) ((G:B group,(e:L->B->B)),SQ)
      (Psi:B->(B->L->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Psi" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (l:L ring) (s:B->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (Psi:B->(B->L->bool)) (group_carrier G) =
    group_carrier(FST(SQ:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> can (find_term ((=) `Psi:B->(B->L->bool)`))
                           (concl th))) THEN
      REWRITE_TAC[FST];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUM_GROUP_CLAUSES; SUBSET; IN_ELIM_THM;
                    IN_CARTESIAN_PRODUCT; IN_IMAGE] THEN
    X_GEN_TAC `w:B->L->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?y:B->L. !i. i IN s
                   ==> y i IN ring_carrier l /\
                       (w:B->L->bool) i =
                       right_coset (ring_additive_group l) jc (y i)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `w:B->L->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `group_sum G s (\x. (e:L->B->B) (RESTRICTION s (y:B->L) x) x)` THEN
    SUBGOAL_THEN
     `RESTRICTION s (y:B->L) IN group_carrier(FST(free_module l s))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "Psi" THEN REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN
       `(g:B->B->L) (group_sum G s (\x. (e:L->B->B) (RESTRICTION s y x) x)) =
        RESTRICTION s y`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `free_module (l:L ring) (s:B->bool)`))
            (concl th) &&
          can (find_term ((=) `g:B->B->L`)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "prj" THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `i:B` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:B` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `y:B->L`)) (concl th) &&
        can (find_term ((=) `w:B->L->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      FIRST_ASSUM(MP_TAC o SPEC `RESTRICTION s (y:B->L)` o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o check (fun th ->
          can (term_match []
            `module_homomorphism (l:L ring) (free_module l (s:B->bool),
               (G:B group,(e:L->B->B))) f`) (concl th))) THEN
      ASM_REWRITE_TAC[FST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (G,FST(SQ:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool))))
      (Psi:B->(B->L->bool)) =
    IMAGE ((e:L->B->B) c) (group_carrier G)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel] THEN
    ASM_REWRITE_TAC[SUM_GROUP_CLAUSES] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN
    EXPAND_TAC "Psi" THEN EXPAND_TAC "prj" THEN
    REWRITE_TAC[o_THM; RESTRICTION_EXTENSION] THEN
    ASM_CASES_TAC `(x:B) IN group_carrier G` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `~((x:B) IN group_carrier G)` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `(g:B->B->L) x IN group_carrier(FST(free_module l s))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o
        REWRITE_RULE[FST] o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> can (find_term ((=) `g:B->B->L`)) (concl th) &&
                         not(is_forall(concl th)) &&
                         not(is_conj(concl th)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i IN s ==> (g:B->B->L) x i IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[FREE_MODULE_COORDINATE]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      DISCH_THEN(X_CHOOSE_TAC `d:B->L`) THEN
      EXISTS_TAC
       `group_sum G s (\x'. (e:L->B->B) (RESTRICTION s (d:B->L) x') x')` THEN
      SUBGOAL_THEN
       `RESTRICTION s (d:B->L) IN group_carrier(FST(free_module l s))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `SND(free_module l s) c (RESTRICTION s (d:B->L)) = (g:B->B->L) x`
      ASSUME_TAC THENL
       [REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION_UNIQUE] THEN
        CONJ_TAC THENL
         [UNDISCH_TAC
           `(g:B->B->L) x IN group_carrier(FST(free_module l s))` THEN
          REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN SIMP_TAC[];
          X_GEN_TAC `i:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPECL [`c:L`; `RESTRICTION s (d:B->L)`] o
          CONJUNCT2 o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN] o
          check (fun th -> can (term_match []
            `module_homomorphism (l:L ring) (free_module l (s:B->bool),
               (G:B group,(e:L->B->B))) f`) (concl th))) THEN
        ASM_REWRITE_TAC[SND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[];
        FIRST_ASSUM(MP_TAC o SPEC `RESTRICTION s (d:B->L)` o
          MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o check (fun th ->
            can (term_match []
              `module_homomorphism (l:L ring) (free_module l (s:B->bool),
                 (G:B group,(e:L->B->B))) f`) (concl th))) THEN
        ASM_REWRITE_TAC[FST]];
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(g:B->B->L) y IN group_carrier(FST(free_module l s))`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o
          REWRITE_RULE[FST] o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (fun th -> can (find_term ((=) `g:B->B->L`)) (concl th) &&
                           not(is_forall(concl th)) &&
                           not(is_conj(concl th)))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(g:B->B->L) x = RESTRICTION s (\i. ring_mul l c (g y i))`
      SUBST1_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPECL [`c:L`; `y:B`] o
          CONJUNCT2 o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN] o
          check (fun th -> can (term_match []
            `module_homomorphism (l:L ring) ((G:B group,(e:L->B->B)),
               free_module l (s:B->bool)) f`) (concl th))) THEN
        ASM_REWRITE_TAC[SND; FREE_MODULE_OPERATIONS];
        ALL_TAC] THEN
      X_GEN_TAC `i:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      EXISTS_TAC `(g:B->B->L) y i` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[FREE_MODULE_COORDINATE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isomorphic_module l
     (quotient_module (G:B group,(e:L->B->B))
        (IMAGE (e c) (group_carrier G)),
      (SQ:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:L ring`; `G:B group`; `e:L->B->B`;
      `FST(SQ:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool)))`;
      `SND(SQ:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool)))`;
      `Psi:B->(B->L->bool)`] FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
    REWRITE_TAC[PAIR] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_image;
      ASSUME `IMAGE (Psi:B->(B->L->bool)) (group_carrier G) =
              group_carrier(FST(SQ:(B->L->bool)group#
                                   (L->(B->L->bool)->(B->L->bool))))`;
      ASSUME `group_kernel (G,FST(SQ:(B->L->bool)group#
                                     (L->(B->L->bool)->(B->L->bool))))
                (Psi:B->(B->L->bool)) =
              IMAGE ((e:L->B->B) c) (group_carrier G)`;
      SUBGROUP_GENERATED_GROUP_CARRIER; PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`;
    `quotient_module (G:B group,(e:L->B->B))
       (IMAGE (e c) (group_carrier G))`;
    `SQ:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool))`]
    MODULE_LENGTH_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; SUBMODULE_IMAGE_SMUL]);;

let MODULE_LENGTH_QUOTIENT_SMUL_SUBMODULE = prove
 (`!(l:L ring) G (e:L->B->B) b s c.
        PID l /\ local_ring l /\ module l (G,e) /\ FINITE b /\
        module_basis l (G,e) b /\ submodule l (G,e) s /\
        c IN ring_carrier l /\ ~(c = ring_0 l) /\
        finite_length_module l (quotient_module (G,e) s)
        ==> finite_length_module l (quotient_module (G,e) (IMAGE (e c) s)) /\
            module_length l (quotient_module (G,e) (IMAGE (e c) s)) =
            module_length l (quotient_module (G,e) s) +
            CARD b *
            module_length l
              (quotient_module (ring_module l) (ideal_generated l {c}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain (l:L ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`; `b:B->bool`]
    MODULE_BASIS_TORSION_FREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`; `b:B->bool`; `c:L`]
    MODULE_LENGTH_QUOTIENT_SMUL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism l ((G:B group,(e:L->B->B)),(G,e)) (e c)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule l (G:B group,(e:L->B->B)) (IMAGE (e c) s) /\
    submodule l (G,e) (IMAGE (e c) (group_carrier G)) /\
    IMAGE (e c) s SUBSET IMAGE (e c) (group_carrier G) /\
    (s:B->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `d /\ a /\ b /\ (d ==> c) ==> a /\ b /\ c /\ d`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET];
      MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(G:B group,(e:L->B->B))` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBMODULE_IMAGE_SMUL THEN ASM_REWRITE_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `cs = IMAGE ((e:L->B->B) c) s` THEN
  ABBREV_TAC `cg = IMAGE ((e:L->B->B) c) (group_carrier G)` THEN
  SUBGOAL_THEN
   `(cs:B->bool) subgroup_of G /\ cs normal_subgroup_of G /\
    (cg:B->bool) subgroup_of G /\ (s:B->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abelian_group (G:B group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  ABBREV_TAC `Qs = quotient_module (G:B group,(e:L->B->B)) cs` THEN
  SUBGOAL_THEN
   `module l (Qs:(B->bool)group#(L->(B->bool)->(B->bool))) /\
    group_id(FST Qs) = cs`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Qs" THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[quotient_module; FST] THEN ASM_SIMP_TAC[QUOTIENT_GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism l ((G:B group,(e:L->B->B)),Qs) (right_coset G cs)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Qs" THEN MATCH_MP_TAC MODULE_EPIMORPHISM_RIGHT_COSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule l (Qs:(B->bool)group#(L->(B->bool)->(B->bool)))
      (IMAGE (right_coset G cs) cg)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(G:B group,(e:L->B->B))` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_epimorphism l ((G:B group,(e:L->B->B)),
        (Qs:(B->bool)group#(L->(B->bool)->(B->bool)))) (right_coset G cs)` THEN
    SIMP_TAC[MODULE_EPIMORPHISM_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism l
      ((G:B group,(e:L->B->B)),
       (Qs:(B->bool)group#(L->(B->bool)->(B->bool))))
      (right_coset G cs o e c)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(G:B group,(e:L->B->B))` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_epimorphism l
        ((G:B group,(e:L->B->B)),
         (Qs:(B->bool)group#(L->(B->bool)->(B->bool))))
        (right_coset G cs)` THEN
    SIMP_TAC[MODULE_EPIMORPHISM_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (G,FST(Qs:(B->bool)group#(L->(B->bool)->(B->bool))))
      (right_coset G cs o (e:L->B->B) c) = s`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_kernel; o_THM] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(x:B) IN group_carrier G` THENL
     [ALL_TAC; ASM SET_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `cs:B->bool`; `(e:L->B->B) c x`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
        `module l (G:B group,(e:L->B->B))`)) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SUBST1_TAC(SYM(ASSUME `IMAGE ((e:L->B->B) c) s = cs`)) THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `x:B = y` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`l:L ring`; `(G:B group,(e:L->B->B))`; `c:L`;
                     `x:B`; `y:B`] MODULE_TORSION_FREE_SMUL_CANCEL) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM SET_TAC[];
      DISCH_TAC THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `G:B group`; `e:L->B->B`;
    `FST(Qs:(B->bool)group#(L->(B->bool)->(B->bool)))`;
    `SND(Qs:(B->bool)group#(L->(B->bool)->(B->bool)))`;
    `right_coset G cs o (e:L->B->B) c`] FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ASSUME
   `group_kernel (G,FST(Qs:(B->bool)group#(L->(B->bool)->(B->bool))))
      (right_coset G cs o (e:L->B->B) c) = s`;
   group_image; IMAGE_o;
   ASSUME `IMAGE ((e:L->B->B) c) (group_carrier G) = cg`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`; `quotient_module (G:B group,(e:L->B->B)) s`;
    `(subgroup_generated
        (FST(Qs:(B->bool)group#(L->(B->bool)->(B->bool))))
        (IMAGE (right_coset (G:B group) cs) cg),SND Qs)`]
    MODULE_LENGTH_ISOMORPHIC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
    MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `Qs:(B->bool)group#(L->(B->bool)->(B->bool))`;
    `IMAGE (right_coset (G:B group) cs) cg`]
    MODULE_LENGTH_SUBMODULE_QUOTIENT) THEN
  MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`; `cg:B->bool`;
                 `cs:B->bool`] THIRD_MODULE_ISOMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`;
    `quotient_module (Qs:(B->bool)group#(L->(B->bool)->(B->bool)))
       (IMAGE (right_coset (G:B group) cs) cg)`;
    `quotient_module (G:B group,(e:L->B->B)) cg`]
    MODULE_LENGTH_ISOMORPHIC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
    MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let LENGTH_SUBMODULE_LE_HOM_RESTRICTION = prove
 (`!(l:L ring) m G (e:L->B->B) k b.
        PID l /\ local_ring l /\ maximal_ideal l m /\ ~field l /\
        module l (G,e) /\ finitely_generated_module l (G,e) /\
        submodule l (G,e) k /\
        (!n. finite_length_module l
                (quotient_module
                  (hom_module l
                    ((G,e),
                     quotient_module (ring_module l) (ideal_pow l m (SUC n))))
                  {f | f IN group_carrier
                             (FST(hom_module l
                               ((G,e),
                                quotient_module (ring_module l)
                                  (ideal_pow l m (SUC n))))) /\
                       !x. x IN k
                           ==> f x =
                               group_id(FST(quotient_module (ring_module l)
                                              (ideal_pow l m (SUC n))))}) /\
             module_length l
                (quotient_module
                  (hom_module l
                    ((G,e),
                     quotient_module (ring_module l) (ideal_pow l m (SUC n))))
                  {f | f IN group_carrier
                             (FST(hom_module l
                               ((G,e),
                                quotient_module (ring_module l)
                                  (ideal_pow l m (SUC n))))) /\
                       !x. x IN k
                           ==> f x =
                               group_id(FST(quotient_module (ring_module l)
                                              (ideal_pow l m (SUC n))))})
             <= b)
        ==> finite_length_module l (subgroup_generated G k,e) /\
            module_length l (subgroup_generated G k,e) <= b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_NOETHERIAN_RING) THEN
  SUBGOAL_THEN `proper_ideal l (m:L->bool) /\ ring_ideal l m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~(ideal_pow l (m:L->bool) (SUC n) = {ring_0 l})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_POW_EQ_ZERO; NOT_SUC] THEN
    ASM_SMT_TAC[MAXIMAL_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c r. submodule_chain l (subgroup_generated G k,(e:L->B->B)) c r ==> r <= b`
  ASSUME_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `finite_length_module l (subgroup_generated G k,(e:L->B->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[finite_length_module] THEN EXISTS_TAC `b:num` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`l:L ring`;
                   `(subgroup_generated (G:B group) (k:B->bool),(e:L->B->B))`]
      MODULE_LENGTH) THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE] THEN ASM_MESON_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`c:num->B->bool`; `r:num`] THEN
  ASM_SIMP_TAC[submodule_chain; SUBMODULE_OF_SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?x. !i. i < r ==> (x:num->B) i IN c(SUC i) /\ ~(x i IN c i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:num) < r`) o SPEC `i:num` o
      check (fun th ->
      can (find_term ((=) `(PSUBSET):(B->bool)->(B->bool)->bool`))
           (concl th))) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < r ==> (x:num->B) i IN group_carrier G` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `SUC i <= r` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:num) < r`) o SPEC `i:num` o
      check (fun th ->
      can (find_term ((=) `x:num->B`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `SUC i <= r`) o SPEC `SUC i` o
      check (fun th ->
        can (find_term ((=) `(SUBSET):(B->bool)->(B->bool)->bool`))
             (concl th) &&
        is_forall(concl th))) THEN
    MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`; `k:B->bool`]
      SUBMODULE_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?nf. !i. i < r
             ==> ~((x:num->B) i IN
                   group_setmul G (c i)
                    (module_ideal_pow l (G,(e:L->B->B)) m (nf i)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC KRULL_INTERSECTION_LOCAL_SUBMODULE THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(i:num) <= r` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (nf:num->num) {i | i < (r:num)}` num_FINITE) THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN
   `!i. i < r
        ==> ~((x:num->B) i IN
              group_setmul G (c i)
               (module_ideal_product l (G,(e:L->B->B)) (ideal_pow l m (SUC N))
                  (group_carrier G)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(i:num) < r`) o SPEC `i:num` o
      check (fun th ->
      can (find_term ((=) `nf:num->num`)) (concl th) &&
      can (find_term
        ((=) `group_setmul:B group->(B->bool)->(B->bool)->B->bool`))
          (concl th))) THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN
    MATCH_MP_TAC(SET_RULE `(s:B->bool) SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
    MATCH_MP_TAC GROUP_SETMUL_MONO THEN REWRITE_TAC[SUBSET_REFL] THEN
    MP_TAC(ISPECL [`l:L ring`; `(G:B group,(e:L->B->B))`; `m:L->bool`;
                   `(nf:num->num) i`; `SUC N`] MODULE_IDEAL_POW_ANTIMONO) THEN
    REWRITE_TAC[module_ideal_pow; FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(i:num) < r`) o SPEC `i:num`) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?fi. !i. i < r
             ==> (fi:num->B->L->bool) i IN
                 group_carrier(FST(hom_module l
                   ((G,(e:L->B->B)),
                    quotient_module (ring_module l)
                      (ideal_pow l m (SUC N))))) /\
                 (!z. z IN c i
                      ==> fi i z =
                          group_id(FST(quotient_module (ring_module l)
                                         (ideal_pow l m (SUC N))))) /\
                 ~(fi i (x i) =
                   group_id(FST(quotient_module (ring_module l)
                                  (ideal_pow l m (SUC N)))))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:num) <= r` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `ideal_pow l (m:L->bool) (SUC N)`; `G:B group`;
                   `e:L->B->B`; `(c:num->B->bool) i`; `(x:num->B) i`]
      QUOTIENT_RING_MODULE_PID_SEPARATION) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(X_CHOOSE_THEN `hg:B->L->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION (group_carrier G) (hg:B->L->bool)` THEN
    MP_TAC(ISPECL [`l:L ring`; `(G:B group,(e:L->B->B))`;
                   `quotient_module (ring_module l)
                                    (ideal_pow l (m:L->bool) (SUC N))`]
      HOM_MODULE_GEN) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    REWRITE_TAC[IN_ELIM_THM; FST; RESTRICTION_IN_EXTENSIONAL] THEN
    SUBGOAL_THEN
     `(c:num->B->bool) i SUBSET group_carrier G /\
      (x:num->B) i IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:num) <= r`) o SPEC `i:num` o
          check (fun th ->
           can (find_term ((=) `(SUBSET):(B->bool)->(B->bool)->bool`))
               (concl th) &&
           is_forall(concl th))) THEN
        MESON_TAC[SUBMODULE_IMP_SUBSET];
        UNDISCH_TAC `!i. i < r ==> (x:num->B) i IN group_carrier G` THEN
        DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `(G:B group,(e:L->B->B))`;
                   `quotient_module (ring_module l)
                                    (ideal_pow l (m:L->bool) (SUC N))`;
                   `hg:B->L->bool`] MODULE_HOMOMORPHISM_RESTRICTION_GEN) THEN
    REWRITE_TAC[FST] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:B) IN group_carrier G` (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY UNDISCH_TAC
       [`(c:num->B->bool) i SUBSET group_carrier G`;
        `(z:B) IN (c:num->B->bool) i`] THEN
      SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module l (quotient_module (ring_module l)
                     (ideal_pow l (m:L->bool) (SUC N)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `b:num`)) (concl th))) THEN
  ABBREV_TAC
   `E = quotient_module (ring_module l) (ideal_pow l (m:L->bool) (SUC N))` THEN
  ABBREV_TAC
   `H = hom_module l ((G,(e:L->B->B)),
                      (E:(L->bool)group#(L->(L->bool)->(L->bool))))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module l (H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `(G:B group,(e:L->B->B))`;
                   `E:(L->bool)group#(L->(L->bool)->(L->bool))`]
      MODULE_HOM_MODULE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET group_carrier G
        ==> submodule l (H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool)))
              {f | f IN group_carrier(FST H) /\
                   !x:B. x IN s
                         ==> f x = group_id(FST(E:(L->bool)group#
                                                  (L->(L->bool)->(L->bool))))}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `(G:B group,(e:L->B->B))`;
                   `E:(L->bool)group#(L->(L->bool)->(L->bool))`; `s:B->bool`]
      SUBMODULE_HOM_MODULE_VANISHING) THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i <= r ==> (c:num->B->bool) i SUBSET group_carrier G`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:num) <= r`) o SPEC `i:num` o
      check (fun th ->
      can (find_term ((=) `(SUBSET):(B->bool)->(B->bool)->bool`))
           (concl th) &&
      is_forall(concl th))) THEN
    UNDISCH_TAC `(k:B->bool) SUBSET group_carrier G` THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(k:B->bool) SUBSET group_carrier G`) o
    SPEC `k:B->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `submodule:L ring->(B->L->bool)group#
                            (L->(B->L->bool)->(B->L->bool))->
                            ((B->L->bool)->bool)->bool`)) (concl th))) THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `ak = {f | f IN group_carrier(FST(H:(B->L->bool)group#
                                       (L->(B->L->bool)->(B->L->bool)))) /\
              !x:B. x IN k
                    ==> f x = group_id(FST(E:(L->bool)group#
                                             (L->(L->bool)->(L->bool))))}` THEN
  MP_TAC(ISPECL [`l:L ring`;
                 `FST(H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool)))`;
                 `SND(H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool)))`;
                 `ak:(B->L->bool)->bool`] MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`;
                 `quotient_module (H:(B->L->bool)group#
                                     (L->(B->L->bool)->(B->L->bool)))
                                  (ak:(B->L->bool)->bool)`] MODULE_LENGTH) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\j. IMAGE (right_coset (FST(H:(B->L->bool)group#
                                    (L->(B->L->bool)->(B->L->bool)))) ak)
              {f | f IN group_carrier(FST H) /\
                   !x:B. x IN (c:num->B->bool)(r - j)
                         ==> f x = group_id(FST(E:(L->bool)group#
                                                  (L->(L->bool)->(L->bool))))}`;
    `r:num`]) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> s) ==> (p ==> q) ==> s`) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  REWRITE_TAC[submodule_chain] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool))` THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `submodule:L ring->(B->L->bool)group#
                            (L->(B->L->bool)->(B->L->bool))->
                            ((B->L->bool)->bool)->bool`)) (concl th))) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_carrier(G:B group)`)) (concl th) &&
      can (find_term ((=) `c:num->B->bool`)) (concl th) &&
      not (can (find_term ((=) `x:num->B`)) (concl th)))) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `r - j = SUC(r - SUC j)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `r - SUC j < r` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`r - SUC j`,`i:num`) THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `SUC i <= r /\ i <= r` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:num->B->bool) i SUBSET c(SUC i) /\ c (SUC i) SUBSET k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:num) < r`) o SPEC `i:num` o
        check (fun th ->
        can (find_term ((=) `(PSUBSET):(B->bool)->(B->bool)->bool`))
             (concl th))) THEN
      SET_TAC[];
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `SUC i <= r`) o SPEC `SUC i` o
        check (fun th ->
         is_forall(concl th) &&
         can (find_term ((=) `k:B->bool`)) (concl th) &&
         can (find_term
           ((=) `submodule:L ring->B group#(L->B->B)->(B->bool)->bool`))
             (concl th))) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[PSUBSET_ALT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_SUBSET THEN
    UNDISCH_TAC `(c:num->B->bool) i SUBSET c(SUC i)` THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(i:num) < r`) o SPEC `i:num` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `fi:num->B->L->bool`))
                          (concl th))) THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:num) < r`) o SPEC `i:num` o
    check (fun th -> aconv (concl th)
      `!i. i < r ==> (x:num->B) i IN c(SUC i) /\ ~(x i IN c i)`)) THEN
  STRIP_TAC THEN
  EXISTS_TAC `right_coset (FST(H:(B->L->bool)group#
                                  (L->(B->L->bool)->(B->L->bool)))) ak
                          ((fi:num->B->L->bool) i)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; NOT_EXISTS_THM] THEN
  X_GEN_TAC `g0:B->L->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ak:(B->L->bool)->bool) subgroup_of
    FST(H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool))) /\
    {f | f IN group_carrier(FST H) /\
         !x:B. x IN (c:num->B->bool)(SUC i)
               ==> f x = group_id(FST(E:(L->bool)group#
                                      (L->(L->bool)->(L->bool))))}
    subgroup_of FST H`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`;
        `FST(H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool)))`;
        `SND(H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool)))`;
        `ak:(B->L->bool)->bool`] SUBMODULE_IMP_SUBGROUP) THEN
      REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:L ring`;
        `FST(H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool)))`;
        `SND(H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool)))`;
        `{f | f IN group_carrier(FST(H:(B->L->bool)group#
                                       (L->(B->L->bool)->(B->L->bool)))) /\
              !x:B. x IN (c:num->B->bool)(SUC i)
                    ==> f x = group_id(FST(E:(L->bool)group#
                                             (L->(L->bool)->(L->bool))))}`]
        SUBMODULE_IMP_SUBGROUP) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `submodule:L ring->(B->L->bool)group#
                              (L->(B->L->bool)->(B->L->bool))->
                              ((B->L->bool)->bool)->bool`)) (concl th))) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (FST(H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool))))
              ((fi:num->B->L->bool) i) g0 IN ak`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`FST(H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool)))`;
      `ak:(B->L->bool)->bool`; `(fi:num->B->L->bool) i`; `g0:B->L->bool`]
     RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fi:num->B->L->bool) i IN
    {f | f IN group_carrier(FST(H:(B->L->bool)group#
                                  (L->(B->L->bool)->(B->L->bool)))) /\
         !x:B. x IN (c:num->B->bool)(SUC i)
               ==> f x = group_id(FST(E:(L->bool)group#
                                      (L->(L->bool)->(L->bool))))}`
  MP_TAC THENL
   [SUBGOAL_THEN
     `(fi:num->B->L->bool) i =
      group_mul (FST(H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool))))
        (group_div (FST H) (fi i) g0) g0`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_RULE
       `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                  ==> group_mul G (group_div G x y) y = x`];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `group_div (FST(H:(B->L->bool)group#(L->(B->L->bool)->(B->L->bool))))
          ((fi:num->B->L->bool) i) g0 IN ak` THEN
      EXPAND_TAC "ak" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      UNDISCH_TAC `(c:num->B->bool)(SUC i) SUBSET k` THEN SET_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(x:num->B) i` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;
