(* ========================================================================= *)
(* Substitution of power series into power series. For a ring r, a family a  *)
(* of power series in the variables W and a power series f in the variables  *)
(* V, powser_subst r a f is f with a v put for each variable v: the          *)
(* coefficient at n is the sum, over the monomials m of the support of f     *)
(* with monomial_deg m <= monomial_deg n, of f m times the coefficient at n  *)
(* of the product of the powers a v^(m v). This is the usual composition     *)
(* when the a v have zero constant terms and f has finitely many variables;  *)
(* the target may have infinitely many.                                      *)
(*                                                                           *)
(* Section 1 has products of powers of series without constant term and      *)
(* their orders (POLY_MUL_ORDER, POWSER_PRODUCT_POW_ORDER), also with        *)
(* respect to a subset of the variables (POWSER_PARTIAL_ORDER_MUL). Section  *)
(* 2 has the definition, the carrier (POWSER_SUBST_IN_CARRIER), the          *)
(* dependence of the coefficients below a degree on the truncation of f      *)
(* (POWSER_SUBST_TRUNC) and of the family (POWSER_SUBST_AGREE), the          *)
(* polynomial case, where powser_subst is poly_extend into powser_ring r t   *)
(* (POWSER_SUBST_POLY), the zero series, congruence in the family and the    *)
(* constant term. Section 3 is the bridge: for finite s and t, powser_subst  *)
(* r a is powser_extend into powser_ring r t for its augmentation ideal,     *)
(* which is complete (POWSER_SUBST_EXTEND, POWSER_AUGMENTATION_IDEAL), so    *)
(* that substitution is a ring homomorphism (POWSER_SUBST_RING_HOMOMORPHISM) *)
(* fixing constants and sending each variable to its series                  *)
(* (POWSER_SUBST_VAR, also without finiteness). Section 4 has associativity  *)
(* (POWSER_SUBST_SUBST) and the evaluation of a substitution in a complete   *)
(* ring (POWSER_EXTEND_SUBST), both by POWSER_EXTEND_UNIQUE, and evaluation  *)
(* at points (POWSER_EXTEND_SUBST_POINT, POWSER_EXTEND_IN_IDEAL). Section 5  *)
(* has coefficient ring maps (POWSER_SUBST_MAP, POWSER_EXTEND_NATURAL) and   *)
(* Section 6 the linear coefficients of a substitution (POWSER_SUBST_LINEAR) *)
(* and a two-point delta sum. Section 7 has inverse substitutions            *)
(* (POWSER_SUBST_INVERSE, POWSER_SUBST_INVERSE_UNIQUE) and Section 8 the     *)
(* truncated polynomial quotients k[X]/(X_v^(N v)) with their monomial bases *)
(* (POLY_QUOTIENT_VAR_POW_BASIS).                                            *)
(*                                                                           *)
(* The file needs Library/ringtheory.ml, Algebra/completelocal.ml and        *)
(* Algebra/powseries.ml (SVC_POW_ORDER and the partial derivatives           *)
(* powser_pderiv).                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 51 theorems of this file are kept.  *)

needs "Library/ringtheory.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/powseries.ml";;


(* ------------------------------------------------------------------------- *)
(* Products of powers of series without constant term, and their orders.     *)
(* ------------------------------------------------------------------------- *)

let RING_PRODUCT_POWSER_RING_UNIV = prove
 (`!(r:A ring) (s:V->bool) (k:K->bool) f.
        FINITE k /\ (!i. i IN k ==> f i IN ring_carrier(powser_ring r s))
        ==> ring_product (powser_ring r s) k f =
            ring_product (powser_ring r (:V)) k f`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; POWSER_RING]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `k:K->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `f:K->(V->num)->A` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:K->(V->num)->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(f:K->(V->num)->A) x IN ring_carrier(powser_ring r (:V))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POWSER_RING_MONO THEN EXISTS_TAC `s:V->bool` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN ASM_REWRITE_TAC[POWSER_RING]);;

let POLY_MUL_ORDER = prove
 (`!(r:A ring) (p:(V->num)->A) q i j n.
        ring_powerseries r p /\ ring_powerseries r q /\
        (!m. monomial_deg m < i ==> p m = ring_0 r) /\
        (!m. monomial_deg m < j ==> q m = ring_0 r) /\
        monomial_deg n < i + j
        ==> poly_mul r p q n = ring_0 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_mul] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_CASES_TAC `INFINITE(monomial_vars(m1:V->num))` THENL
   [ASM_SMT_TAC[ring_powerseries; RING_MUL_LZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `INFINITE(monomial_vars(m2:V->num))` THENL
   [ASM_SMT_TAC[ring_powerseries; RING_MUL_RZERO]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INFINITE]) THEN
  SUBGOAL_THEN `monomial_deg(n:V->num) = monomial_deg(m1:V->num) +
                monomial_deg(m2:V->num)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC MONOMIAL_DEG_MUL THEN
    ASM_REWRITE_TAC[monomial; SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_CASES_TAC `monomial_deg(m1:V->num) < i` THENL
   [ASM_SMT_TAC[ring_powerseries; RING_MUL_LZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `monomial_deg(m2:V->num) < j` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SMT_TAC[ring_powerseries; RING_MUL_RZERO]]);;

let POWSER_PRODUCT_POW_ORDER =
  let lemma = prove
   (`!(r:A ring) (g:(W->num)->A) n m.
          ring_powerseries r g /\ g monomial_1 = ring_0 r /\ monomial_deg m < n
          ==> ring_pow (powser_ring r (:W)) g n m = ring_0 r`,
    (* Algebra/powseries.ml *)
    MATCH_ACCEPT_TAC SVC_POW_ORDER) in
  prove
 (`!(r:A ring) (a:V->(W->num)->A) (k:V->bool) e n.
        FINITE k /\
        (!v. v IN k ==> ring_powerseries r (a v) /\ a v monomial_1 =
         ring_0 r) /\
        monomial_deg n < nsum k e
        ==> ring_product (powser_ring r (:W)) k
              (\v. ring_pow (powser_ring r (:W)) (a v) (e v)) n = ring_0 r`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NSUM_CLAUSES; LT] THEN
  MAP_EVERY X_GEN_TAC [`x:V`; `k:V->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`e:V->num`; `n:W->num`] THEN
  ASM_SIMP_TAC[NSUM_CLAUSES] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!v. v IN x INSERT k
        ==> ring_pow (powser_ring r (:W)) ((a:V->(W->num)->A) v) (e v) IN
            ring_carrier(powser_ring r (:W))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_INSERT] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_POW THEN
    ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; IN_INSERT] THEN
  SUBGOAL_THEN
   `ring_powerseries r
    (ring_pow (powser_ring r (:W)) ((a:V->(W->num)->A) x) (e x)) /\
    ring_powerseries r
     (ring_product (powser_ring r (:W)) k
        (\v. ring_pow (powser_ring r (:W)) ((a:V->(W->num)->A) v) (e v)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `x:V` o
        check (fun th -> is_forall(concl th) &&
                         free_in `x INSERT k:V->bool` (concl th))) THEN
      REWRITE_TAC[IN_INSERT; POWSER_RING; IN_ELIM_THM] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`powser_ring (r:A ring) (:W)`; `k:V->bool`;
         `\v. ring_pow (powser_ring r (:W)) ((a:V->(W->num)->A) v) (e v)`]
        RING_PRODUCT) THEN SIMP_TAC[POWSER_RING; IN_ELIM_THM]];
    ALL_TAC] THEN
  REWRITE_TAC[POWSER_RING] THEN MATCH_MP_TAC POLY_MUL_ORDER THEN
  MAP_EVERY EXISTS_TAC [`(e:V->num) x`; `nsum k (e:V->num)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[]);;

let RING_POW_POWSER = prove
 (`!(r:A ring) (s:V->bool). ring_pow (powser_ring r s) = poly_pow r`,
  REWRITE_TAC[POWSER_RING_CLAUSES]);;

let POWSER_PRODUCT_POW_UNIV = prove
 (`!(r:A ring) (t:W->bool) (a:V->(W->num)->A) (k:V->bool) e.
        FINITE k /\ (!v. v IN k ==> a v IN ring_carrier(powser_ring r t))
        ==> ring_product (powser_ring r (:W)) k
              (\v. ring_pow (powser_ring r (:W)) (a v) (e v)) =
            ring_product (powser_ring r t) k
              (\v. ring_pow (powser_ring r t) (a v) (e v))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_POW_POWSER] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_POWSER_RING_UNIV THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBST1_TAC(SYM(ISPECL [`r:A ring`; `t:W->bool`] RING_POW_POWSER)) THEN
  MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[]);;

let POWSER_ORDER_1 = prove
 (`!(r:A ring) (p:(W->num)->A) m.
        ring_powerseries r p /\ p monomial_1 = ring_0 r /\ monomial_deg m < 1
        ==> p m = ring_0 r`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `FINITE(monomial_vars(m:W->num))` THENL
   [SUBGOAL_THEN `m:W->num = monomial_1` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[MONOMIAL_DEG_EQ_0; monomial; SUBSET_UNIV;
                  ARITH_RULE `d < 1 <=> d = 0`];
    ASM_SMT_TAC[ring_powerseries; INFINITE]]);;

let POWSER_RING_CARRIER_POWERSERIES = prove
 (`!(r:A ring) (s:V->bool) f. f IN ring_carrier(powser_ring r s) ==>
  ring_powerseries r f`,
  SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM]);;



(* ------------------------------------------------------------------------- *)
(* The substitution (C1): carrier, truncation, the polynomial case, the zero *)
(* series, congruence in the family and the constant term.                   *)
(* ------------------------------------------------------------------------- *)

(* C1. Substitution f(a): the coefficient at n is the sum, over the monomials
   m of f's support with monomial_deg m <= monomial_deg n, of f m times the
   coefficient at n of the product of the a v^(m v). It is the usual
   composition when the a v have zero constant terms and f has finitely many
   variables. *)
let powser_subst = new_definition
 `powser_subst (r:A ring) (a:V->(W->num)->A) (f:(V->num)->A) =
        \n:W->num.
          ring_sum r {m:V->num | ~(f m = ring_0 r) /\
                                 monomial_deg m <= monomial_deg n}
                   (\m. ring_mul r (f m)
                          (ring_product (powser_ring r (:W)) (monomial_vars m)
                             (\v. ring_pow (powser_ring r (:W)) (a v)
                              (m v)) n))`;;

let powsubst_find_app c n p w =
  find_term (fun t -> try let f,args = strip_comb t in
                          fst(dest_const f) = c && length args = n && p t
                      with Failure _ -> false) w;;

let POWSER_SUBST_IN_CARRIER = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) (a:V->(W->num)->A) f.
        f IN ring_carrier(powser_ring r s) /\
        (!v. v IN s ==> a v IN ring_carrier(powser_ring r t))
        ==> powser_subst r a f IN ring_carrier(powser_ring r t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; powser_subst;
              RING_SUM] THEN
  X_GEN_TAC `n:W->num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[RING_CARRIER_POWSER_RING; IN_ELIM_THM] o
    check (fun th -> concl th =
           `(f:(V->num)->A) IN ring_carrier(powser_ring r s)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `m:V->num`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) POWSER_PRODUCT_POW_UNIV
                            (powsubst_find_app "ring_product" 3
                             (K true) w))) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (t:W->bool)`;
                 `monomial_vars(m:V->num)`;
                 `\v. ring_pow (powser_ring r t) ((a:V->(W->num)->A) v) (m v)`]
    RING_PRODUCT) THEN
  REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `n:W->num` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_RZERO THEN
  ASM_REWRITE_TAC[]);;

let POWSER_SUBST_TRUNC = prove
 (`!(r:A ring) (a:V->(W->num)->A) f k n.
        monomial_deg n < k
        ==> powser_subst r a
          (\m. if monomial_deg m < k then f m else ring_0 r) n =
            powser_subst r a f n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_subst] THEN
  SUBGOAL_THEN
   `{m:V->num | ~((if monomial_deg m < k then (f:(V->num)->A) m else ring_0 r) =
                  ring_0(r:A ring)) /\
                monomial_deg m <= monomial_deg(n:W->num)} =
    {m | ~(f m = ring_0 r) /\ monomial_deg m <= monomial_deg n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `m:V->num` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~q ==> ~(p /\ q)`) THEN ASM_ARITH_TAC;
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `m:V->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `monomial_deg(m:V->num) < k` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC]);;

let POWSER_SUBST_POLY = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) (a:V->(W->num)->A) p.
        p IN ring_carrier(poly_ring r s) /\
        (!v. v IN s ==> a v IN ring_carrier(powser_ring r t) /\
                        a v monomial_1 = ring_0 r)
        ==> powser_subst r a p = poly_extend (r,powser_ring r t)
          (poly_const r) a p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `(p:(V->num)->A) IN ring_carrier(poly_ring r s)`) THEN
  REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m:V->num. ~((p:(V->num)->A) m = ring_0(r:A ring)) ==>
                monomial s m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `p:(V->num)->A`]
           POLY_IN_POWSER_RING) THEN
    ASM_REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[poly_extend] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) POWSER_SUM (rand w))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_PRODUCT] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:W->bool`] RING_HOMOMORPHISM_POWSER_CONST) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_SMT_TAC[ring_powerseries];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:W->num` THEN
  REWRITE_TAC[powser_subst] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum r {m:V->num | ~((p:(V->num)->A) m = ring_0 r)}
      (\m. ring_mul r (p m)
             (ring_product (powser_ring r (:W)) (monomial_vars m)
                (\v. ring_pow (powser_ring r (:W)) ((a:V->(W->num)->A) v)
                 (m v)) n))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `monomial s (m:V->num)` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[monomial] THEN STRIP_TAC] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) POWSER_PRODUCT_POW_UNIV
                              (powsubst_find_app "ring_product" 3
                               (free_in `(:W)`) w))) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[POWSER_RING] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) POWSER_MUL_CONST
                              (powsubst_find_app "poly_mul" 3 (K true) w))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[ring_powerseries]; ALL_TAC] THEN
      MP_TAC(ISPECL [`powser_ring (r:A ring) (t:W->bool)`;
                     `monomial_vars(m:V->num)`;
                     `\v. ring_pow (powser_ring r t)
                      ((a:V->(W->num)->A) v) (m v)`]
        RING_PRODUCT) THEN SIMP_TAC[POWSER_RING; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    MATCH_MP_TAC RING_SUM_SUPERSET THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `m:V->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `monomial_deg(n:W->num) < monomial_deg(m:V->num)`
      ASSUME_TAC THENL
     [ASM_SMT_TAC[NOT_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `monomial s (m:V->num)` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[monomial] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `a:V->(W->num)->A`; `monomial_vars(m:V->num)`;
                   `m:V->num`; `n:W->num`] POWSER_PRODUCT_POW_ORDER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM monomial_deg] THEN X_GEN_TAC `v:V` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(a:V->(W->num)->A) v IN ring_carrier(powser_ring r t) /\
                    a v monomial_1 = ring_0 r` MP_TAC THENL
       [ASM SET_TAC[]; SIMP_TAC[POWSER_RING; IN_ELIM_THM]];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_RZERO THEN
      ASM_SMT_TAC[ring_powerseries]]]);;

let POWSER_SUBST_EQ = prove
 (`!(r:A ring) (s:V->bool) (a:V->(W->num)->A) a' f.
        f IN ring_carrier(powser_ring r s) /\ (!v. v IN s ==> a v = a' v)
        ==> powser_subst r a f = powser_subst r a' f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_subst; FUN_EQ_THM] THEN
  X_GEN_TAC `n:W->num` THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `v:V` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(f:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
  REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; monomial] THEN
  DISCH_THEN(MP_TAC o SPEC `m:V->num` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  ASM SET_TAC[]);;

let POWSER_SUBST_CONSTANT_TERM = prove
 (`!(r:A ring) (a:V->(W->num)->A) f.
        ring_powerseries r f ==> powser_subst r a f monomial_1 = f monomial_1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_subst; MONOMIAL_DEG_1; LE] THEN
  SUBGOAL_THEN
   `{m:V->num | ~((f:(V->num)->A) m = ring_0 r) /\ monomial_deg m = 0} =
    if f monomial_1 = ring_0 r then {} else {monomial_1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `m:V->num` THEN
    ASM_CASES_TAC `m:V->num = monomial_1` THEN
    ASM_REWRITE_TAC[MONOMIAL_DEG_1; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; IN_SING] THEN
    ASM_CASES_TAC `(f:(V->num)->A) m = ring_0 r` THEN ASM_REWRITE_TAC[] THEN
    (MP_TAC(ISPECL [`(:V)`; `m:V->num`] MONOMIAL_DEG_EQ_0) THEN
     ANTS_TAC THENL
      [REWRITE_TAC[monomial; SUBSET_UNIV] THEN
       ASM_SMT_TAC[ring_powerseries; INFINITE];
       ASM_REWRITE_TAC[]]);
    ALL_TAC] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[RING_SUM_CLAUSES; RING_SUM_SING; MONOMIAL_VARS_1;
                  RING_PRODUCT_CLAUSES] THEN
  REWRITE_TAC[POWSER_RING; poly_1; poly_const] THEN
  SUBGOAL_THEN `(f:(V->num)->A) monomial_1 IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_powerseries];
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL; RING_1]]);;

let MONOMIAL_DEG_EQ_1_VAR = prove
 (`!s m:V->num. monomial s m /\ monomial_deg m = 1 ==> ?v. v IN s /\ m =
   monomial_var v`,
  REWRITE_TAC[monomial; monomial_deg] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `monomial_vars(m:V->num) = {}` THENL
   [UNDISCH_TAC `nsum (monomial_vars m) (m:V->num) = 1` THEN
    ASM_REWRITE_TAC[NSUM_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `v:V` o GEN_REWRITE_RULE I
                [GSYM MEMBER_NOT_EMPTY]) THEN
  EXISTS_TAC `v:V` THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:V->num`; `monomial_vars(m:V->num)`; `v:V`] NSUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((m:V->num) v = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:V) IN monomial_vars m` THEN
    REWRITE_TAC[monomial_vars; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:V->num) v = 1 /\ nsum (monomial_vars m DELETE v) m = 0`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(INST [`m:V->num`,`f:V->num`]
    (ISPEC `monomial_vars(m:V->num) DELETE v` NSUM_EQ_0_IFF)) THEN
  ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
  REWRITE_TAC[monomial_vars; IN_ELIM_THM; FUN_EQ_THM; monomial_var] THEN
  DISCH_TAC THEN X_GEN_TAC `x:V` THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let POLY_MUL_AGREE = prove
 (`!(r:A ring) (p:(W->num)->A) p' q q' i j al be nn.
        ring_powerseries r p /\ ring_powerseries r p' /\
        ring_powerseries r q /\ ring_powerseries r q' /\
        (!m. monomial_deg m < al ==> p m = ring_0 r /\ p' m = ring_0 r) /\
        (!m. monomial_deg m < be ==> q m = ring_0 r /\ q' m = ring_0 r) /\
        (!m. monomial_deg m < i ==> p m = p' m) /\
        (!m. monomial_deg m < j ==> q m = q' m) /\
        nn <= i + be /\ nn <= j + al
        ==> !n. monomial_deg n < nn ==> poly_mul r p q n = poly_mul r p' q' n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:W->num` THEN DISCH_TAC THEN
  REWRITE_TAC[poly_mul] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`m1:W->num`; `m2:W->num`] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:W->num. (p:(W->num)->A) x IN ring_carrier r /\ p' x IN
                ring_carrier r /\
                           (q:(W->num)->A) x IN ring_carrier r /\ q' x IN
                             ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_powerseries]; ALL_TAC] THEN
  ASM_CASES_TAC `INFINITE(monomial_vars(m1:W->num))` THENL
   [SUBGOAL_THEN `(p:(W->num)->A) m1 = ring_0 r /\ p' m1 = ring_0 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_powerseries]; ASM_SIMP_TAC[RING_MUL_LZERO]];
    ALL_TAC] THEN
  ASM_CASES_TAC `INFINITE(monomial_vars(m2:W->num))` THENL
   [SUBGOAL_THEN `(q:(W->num)->A) m2 = ring_0 r /\ q' m2 = ring_0 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_powerseries]; ASM_SIMP_TAC[RING_MUL_RZERO]];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INFINITE]) THEN
  SUBGOAL_THEN `monomial_deg(n:W->num) = monomial_deg(m1:W->num) +
                monomial_deg(m2:W->num)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC MONOMIAL_DEG_MUL THEN ASM_REWRITE_TAC[monomial; SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_CASES_TAC `monomial_deg(m1:W->num) < al` THENL
   [SUBGOAL_THEN `(p:(W->num)->A) m1 = ring_0 r /\ p' m1 = ring_0 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RING_MUL_LZERO]];
    ALL_TAC] THEN
  ASM_CASES_TAC `monomial_deg(m2:W->num) < be` THENL
   [SUBGOAL_THEN `(q:(W->num)->A) m2 = ring_0 r /\ q' m2 = ring_0 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RING_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:(W->num)->A) m1 = p' m1 /\ (q:(W->num)->A) m2 = q' m2`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let POWSER_POW_AGREE = prove
 (`!(r:A ring) (p:(W->num)->A) p' k e.
        1 <= k /\ ring_powerseries r p /\ ring_powerseries r p' /\
        p monomial_1 = ring_0 r /\ p' monomial_1 = ring_0 r /\
        (!m. monomial_deg m < k ==> p m = p' m)
        ==> !n. monomial_deg n < k + e - 1 \/ e = 0
                ==> ring_pow (powser_ring r (:W)) p e n =
                    ring_pow (powser_ring r (:W)) p' e n`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow]; ALL_TAC] THEN
  X_GEN_TAC `n:W->num` THEN REWRITE_TAC[NOT_SUC] THEN DISCH_TAC THEN
  REWRITE_TAC[ring_pow; POWSER_RING] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:(W->num)->A`; `p':(W->num)->A`;
                 `ring_pow (powser_ring r (:W)) (p:(W->num)->A) e`;
                 `ring_pow (powser_ring r (:W)) (p':(W->num)->A) e`;
                 `k:num`; `if e = 0 then k + SUC e else k + e - 1`;
                 `1:num`; `e:num`; `k + SUC e - 1`] POLY_MUL_AGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[POWSER_RING_CLAUSES] THEN MATCH_MP_TAC
      RING_POWERSERIES_POW THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[POWSER_RING_CLAUSES] THEN MATCH_MP_TAC
        RING_POWERSERIES_POW THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[POWSER_ORDER_1];
      ASM_SMT_TAC[SVC_POW_ORDER];
      X_GEN_TAC `m:W->num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ARITH_TAC;
      COND_CASES_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let POWSER_PRODUCT_POW_AGREE = prove
 (`!(r:A ring) (a:V->(W->num)->A) a' k e (vs:V->bool).
        FINITE vs /\ 1 <= k /\
        (!v. v IN vs ==> ring_powerseries r (a v) /\
         ring_powerseries r (a' v) /\
                         a v monomial_1 = ring_0 r /\ a' v
                           monomial_1 = ring_0 r /\
                         !m. monomial_deg m < k ==> a v m = a' v m)
        ==> !n. monomial_deg n < k + nsum vs e - 1 \/ nsum vs e = 0
                ==> ring_product (powser_ring r (:W)) vs
                      (\v. ring_pow (powser_ring r (:W)) (a v) (e v)) n =
                    ring_product (powser_ring r (:W)) vs
                      (\v. ring_pow (powser_ring r (:W)) (a' v) (e v)) n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:V`; `vs:V->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_TAC THEN DISCH_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
  [ASM_MESON_TAC[IN_INSERT]; DISCH_TAC] THEN
  ASM_SIMP_TAC[NSUM_CLAUSES] THEN
  SUBGOAL_THEN
   `!v. v IN x INSERT vs
        ==> ring_pow (powser_ring r (:W)) ((a:V->(W->num)->A) v) (e v) IN
            ring_carrier(powser_ring r (:W)) /\
            ring_pow (powser_ring r (:W)) ((a':V->(W->num)->A) v) (e v) IN
            ring_carrier(powser_ring r (:W))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POW THEN
    ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; IN_INSERT] THEN
  REWRITE_TAC[POWSER_RING] THEN
  X_GEN_TAC `n:W->num` THEN DISCH_TAC THEN
  ABBREV_TAC `big = monomial_deg(n:W->num) + k + (e:V->num) x + nsum
              vs e + 1` THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `ring_pow (powser_ring r (:W)) ((a:V->(W->num)->A) x) (e x)`;
    `ring_pow (powser_ring r (:W)) ((a':V->(W->num)->A) x) (e x)`;
    `ring_product (powser_ring r (:W)) vs
       (\v. ring_pow (powser_ring r (:W)) ((a:V->(W->num)->A) v) (e v))`;
    `ring_product (powser_ring r (:W)) vs
       (\v. ring_pow (powser_ring r (:W)) ((a':V->(W->num)->A) v) (e v))`;
    `if (e:V->num) x = 0 then big else k + e x - 1`;
    `if nsum vs (e:V->num) = 0 then big else k + nsum vs e - 1`;
    `(e:V->num) x`; `nsum vs (e:V->num)`;
    `if (e:V->num) x + nsum vs e = 0 then monomial_deg(n:W->num) + 1
     else k + (e x + nsum vs e) - 1`] POLY_MUL_AGREE) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `x:V` o check (fun th ->
      is_forall(concl th) && free_in
        `ring_powerseries:A ring->((W->num)->A)->bool`
      (concl th))) THEN
    REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[POWSER_RING_CLAUSES] THEN MATCH_MP_TAC
      RING_POWERSERIES_POW THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[POWSER_RING_CLAUSES] THEN MATCH_MP_TAC
        RING_POWERSERIES_POW THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`powser_ring (r:A ring) (:W)`; `vs:V->bool`;
         `\v. ring_pow (powser_ring r (:W)) ((a:V->(W->num)->A) v) (e v)`]
           RING_PRODUCT) THEN
      SIMP_TAC[POWSER_RING; IN_ELIM_THM];
      MP_TAC(ISPECL [`powser_ring (r:A ring) (:W)`; `vs:V->bool`;
         `\v. ring_pow (powser_ring r (:W)) ((a':V->(W->num)->A) v) (e v)`]
           RING_PRODUCT) THEN
      SIMP_TAC[POWSER_RING; IN_ELIM_THM];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SVC_POW_ORDER THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC POWSER_PRODUCT_POW_ORDER THEN
      ASM_SIMP_TAC[IN_INSERT];
      MP_TAC(ISPECL [`r:A ring`; `(a:V->(W->num)->A) x`;
                     `(a':V->(W->num)->A) x`; `k:num`;
                     `(e:V->num) x`] POWSER_POW_AGREE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `m:W->num` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `m:W->num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        free_in `nsum (vs:V->bool) (e:V->num)` (concl th))) THEN
      POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "big" THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      EXPAND_TAC "big" THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(lhand(concl th)) ||
                                            is_disj(concl th))) THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC]);;

let POWSER_SUBST_AGREE = prove
 (`!(r:A ring) (t:V->bool) (a:V->(W->num)->A) a' f k.
        FINITE t /\ 1 <= k /\ f IN ring_carrier(powser_ring r t) /\
        (!v. v IN t ==> ring_powerseries r (a v) /\ ring_powerseries r (a' v) /\
                        a v monomial_1 = ring_0 r /\ a' v
                          monomial_1 = ring_0 r /\
                        !m. monomial_deg m < k ==> a v m = a' v m)
        ==> (!n. monomial_deg n < k ==> powser_subst r a f n = powser_subst
             r a' f n) /\
            (!n. monomial_deg n = k
                 ==> powser_subst r a f n =
                     ring_add r (powser_subst r a' f n)
                       (ring_sum r t (\v. ring_mul r (f(monomial_var v))
                                            (ring_sub r (a v n) (a' v n)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m n. ~((f:(V->num)->A) m = ring_0 r) /\
          (monomial_deg n < k + monomial_deg m - 1 \/ monomial_deg m = 0)
          ==> ring_product (powser_ring r (:W)) (monomial_vars m)
                (\v. ring_pow (powser_ring r (:W))
                 ((a:V->(W->num)->A) v) (m v)) n =
              ring_product (powser_ring r (:W)) (monomial_vars m)
                (\v. ring_pow (powser_ring r (:W))
                 ((a':V->(W->num)->A) v) (m v)) n`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:V->num`; `n:W->num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `monomial (t:V->bool) (m:V->num)` MP_TAC THENL
     [ASM_MESON_TAC[POWSER_MONOMIALS]; ALL_TAC] THEN
    REWRITE_TAC[monomial] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `a:V->(W->num)->A`; `a':V->(W->num)->A`;
                   `k:num`; `m:V->num`;
                   `monomial_vars(m:V->num)`] POWSER_PRODUCT_POW_AGREE) THEN
    ASM_REWRITE_TAC[GSYM monomial_deg] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[SUBSET]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:W->num` THEN DISCH_TAC THEN REWRITE_TAC[powser_subst] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:V->num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM
      MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `n:W->num` THEN DISCH_TAC THEN REWRITE_TAC[powser_subst] THEN
  ABBREV_TAC `S = {m:V->num | ~((f:(V->num)->A) m = ring_0 r) /\
                              monomial_deg m <= monomial_deg(n:W->num)}` THEN
  ABBREV_TAC
   `g = \m:V->num. ring_mul r ((f:(V->num)->A) m)
          (ring_product (powser_ring r (:W)) (monomial_vars m)
             (\v. ring_pow (powser_ring r (:W)) ((a:V->(W->num)->A) v)
              (m v)) n)` THEN
  ABBREV_TAC
   `g' = \m:V->num. ring_mul r ((f:(V->num)->A) m)
          (ring_product (powser_ring r (:W)) (monomial_vars m)
             (\v. ring_pow (powser_ring r (:W)) ((a':V->(W->num)->A) v)
              (m v)) n)` THEN
  SUBGOAL_THEN `FINITE(S:(V->num)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{m:V->num | monomial t m /\ monomial_deg m <
                 monomial_deg(n:W->num) + 1}` THEN
    ASM_SIMP_TAC[FINITE_MONOMIALS_DEG_LT] THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `m:V->num` THEN
    STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[POWSER_MONOMIALS];
                    ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m:V->num. (g:(V->num)->A) m IN ring_carrier r /\
                           (g':(V->num)->A) m IN ring_carrier r`
                             ASSUME_TAC THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["g"; "g'"] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC POWSER_MONOMIAL_IN_CARRIER THENL
     [EXISTS_TAC `t:V->bool` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `(:W)` THEN REWRITE_TAC[RING_PRODUCT];
      EXISTS_TAC `t:V->bool` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `(:W)` THEN REWRITE_TAC[RING_PRODUCT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `g:(V->num)->A`; `g':(V->num)->A`;
                 `S:(V->num)->bool`]
    RING_SUM_SUB) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum r S (\x:V->num. ring_sub r ((g:(V->num)->A) x)
                  ((g':(V->num)->A) x)) =
    ring_sum r t (\v. ring_mul r ((f:(V->num)->A) (monomial_var v))
                       (ring_sub r ((a:V->(W->num)->A) v n)
                        ((a':V->(W->num)->A) v n)))`
   (SUBST1_TAC o SYM) THENL
   [SUBGOAL_THEN
   `!m:V->num. (f:(V->num)->A) m = ring_0 r \/
               (m IN S /\ ~(monomial_deg m = 1))
               ==> (g:(V->num)->A) m = (g':(V->num)->A) m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:V->num` THEN MAP_EVERY EXPAND_TAC ["g"; "g'"; "S"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      W(fun (asl,w) ->
        MP_TAC(ISPECL [`r:A ring`; rand(lhs w)] RING_MUL_LZERO) THEN
                      MP_TAC(ISPECL [`r:A ring`; rand(rhs w)]
                             RING_MUL_LZERO)) THEN
      REPEAT(ANTS_TAC THENL
       [MATCH_MP_TAC POWSER_MONOMIAL_IN_CARRIER THEN EXISTS_TAC `(:W)` THEN
        REWRITE_TAC[RING_PRODUCT];
        DISCH_THEN SUBST1_TAC]) THEN REWRITE_TAC[];
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum r (IMAGE monomial_var (t:V->bool))
                (\x:V->num. ring_sub r ((g:(V->num)->A) x)
                 ((g':(V->num)->A) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum r (S UNION IMAGE monomial_var (t:V->bool))
                  (\x:V->num. ring_sub r ((g:(V->num)->A) x)
                   ((g':(V->num)->A) x))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET_UNION; SET_RULE
       `(x:V->num) IN s UNION t /\ ~(x IN s) <=> x IN t /\ ~(x IN s)`] THEN
      X_GEN_TAC `x:V->num` THEN STRIP_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `(g:(V->num)->A) x = (g':(V->num)->A) x` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN DISJ1_TAC THEN
        UNDISCH_TAC `~((x:V->num) IN S)` THEN EXPAND_TAC "S" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
                      [IN_IMAGE]) THEN
        ASM_REWRITE_TAC[MONOMIAL_DEG_VAR] THEN ASM_ARITH_TAC;
        ASM_SIMP_TAC[RING_SUB_REFL]];
      MATCH_MP_TAC RING_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET_UNION; SET_RULE
       `(x:V->num) IN s UNION t /\ ~(x IN t) <=> x IN s /\ ~(x IN t)`] THEN
      X_GEN_TAC `x:V->num` THEN STRIP_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `(g:(V->num)->A) x = (g':(V->num)->A) x` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN
        UNDISCH_TAC `(x:V->num) IN S` THEN EXPAND_TAC "S" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `monomial (t:V->bool) (x:V->num)` ASSUME_TAC THENL
         [ASM_MESON_TAC[POWSER_MONOMIALS]; ALL_TAC] THEN
        ASM_MESON_TAC[MONOMIAL_DEG_EQ_1_VAR; IN_IMAGE];
        ASM_SIMP_TAC[RING_SUB_REFL]]];
    ALL_TAC] THEN
    SIMP_TAC[RING_SUM_IMAGE; MONOMIAL_VAR_EQ] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `v:V` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  MAP_EVERY EXPAND_TAC ["g"; "g'"] THEN
  REWRITE_TAC[MONOMIAL_VARS_VAR; RING_PRODUCT_SING] THEN
  SUBGOAL_THEN `monomial_var (v:V) v = 1` SUBST1_TAC THENL
   [REWRITE_TAC[monomial_var]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:V` o check (fun th -> is_forall(concl th) &&
    free_in `ring_powerseries:A ring->((W->num)->A)->bool` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:V->(W->num)->A) v IN ring_carrier(powser_ring r (:W)) /\
                (a':V->(W->num)->A) v IN ring_carrier(powser_ring r (:W))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_1] THEN
  MATCH_MP_TAC(GSYM RING_SUB_LDISTRIB) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC POWSER_MONOMIAL_IN_CARRIER THENL
   [EXISTS_TAC `t:V->bool` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `(:W)` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `(:W)` THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUM; RING_RULE `ring_add r y (ring_sub r x y) = x:A`]]);;


(* ------------------------------------------------------------------------- *)
(* The bridge to powser_extend for finite variable sets, the ring            *)
(* homomorphism, constants and variables.                                    *)
(* ------------------------------------------------------------------------- *)

let POWSER_SUBST_EXTEND = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) (a:V->(W->num)->A) f.
        FINITE s /\ FINITE t /\ f IN ring_carrier(powser_ring r s) /\
        (!v. v IN s ==> a v IN ring_carrier(powser_ring r t) /\
                        a v monomial_1 = ring_0 r)
        ==> powser_subst r a f =
            powser_extend (r,powser_ring r t)
              {q | q IN ring_carrier(powser_ring r t) /\ q
               monomial_1 IN {ring_0 r}}
              (poly_const r) a f`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC POWSER_EXTEND_EQ_LIMIT THEN EXISTS_TAC `s:V->bool` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_CONST; IN_ELIM_THM; IN_SING] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (r:A ring) (t:W->bool)`; `r:A ring`;
                   `\p:(W->num)->A. p monomial_1`] RING_IDEAL_RING_KERNEL) THEN
    REWRITE_TAC[ring_kernel; RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
    MP_TAC(ISPECL [`r:A ring`; `t:W->bool`; `{ring_0(r:A ring)}`]
      ADICALLY_COMPLETE_POWSER_RING) THEN
    ASM_REWRITE_TAC[RING_IDEAL_0; IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC ADICALLY_COMPLETE_NILPOTENT THEN EXISTS_TAC `1` THEN
    SIMP_TAC[IDEAL_POW_1; RING_IDEAL_0];
    MATCH_MP_TAC POWSER_SUBST_IN_CARRIER THEN EXISTS_TAC `s:V->bool` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `k:num`] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:W->bool`; `{ring_0(r:A ring)}`; `k:num`]
    IDEAL_POW_POWSER_RING) THEN
  ASM_REWRITE_TAC[RING_IDEAL_0; IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `poly_extend (r,powser_ring r t) (poly_const r) (a:V->(W->num)->A)
      (\m. if monomial_deg m < k then f m else ring_0 r) =
    powser_subst r a (\m. if monomial_deg m < k then f m else ring_0 r)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC POWSER_SUBST_POLY THEN
    EXISTS_TAC `s:V->bool` THEN ASM_SIMP_TAC[POWSER_TRUNCATION_POLY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_subst r (a:V->(W->num)->A) f IN ring_carrier(powser_ring r t) /\
    powser_subst r a (\m. if monomial_deg m < k then f m else ring_0 r) IN
    ring_carrier(powser_ring r t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC POWSER_SUBST_IN_CARRIER THEN
    EXISTS_TAC `s:V->bool` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC POLY_IN_POWSER_RING THEN ASM_SIMP_TAC[POWSER_TRUNCATION_POLY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB] THEN X_GEN_TAC `m:W->num` THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; poly_sub] THEN
  ASM_CASES_TAC `monomial_deg(m:W->num) < k` THENL
   [ASM_SIMP_TAC[POWSER_SUBST_TRUNC] THEN
    MATCH_MP_TAC(MESON[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW]
      `(x:A) = ring_0(r:A ring) ==> x IN ideal_pow r (j:A->bool) n`) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    ASM_MESON_TAC[POWSER_MONOMIAL_IN_CARRIER];
    SUBGOAL_THEN `k - monomial_deg(m:W->num) = 0` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[IDEAL_POW_0]] THEN
    MATCH_MP_TAC RING_SUB THEN
    ASM_MESON_TAC[POWSER_MONOMIAL_IN_CARRIER]]);;

let POWSER_SUBST_RING_HOMOMORPHISM = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) (a:V->(W->num)->A).
        FINITE s /\ FINITE t /\
        (!v. v IN s ==> a v IN ring_carrier(powser_ring r t) /\
                        a v monomial_1 = ring_0 r)
        ==> ring_homomorphism(powser_ring r s,powser_ring r t)
          (powser_subst r a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC
   `powser_extend (r,powser_ring r t)
      {q | q IN ring_carrier(powser_ring r t) /\ q monomial_1 IN {ring_0 r}}
      (poly_const r) (a:V->(W->num)->A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_CONST; IN_ELIM_THM; IN_SING] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`powser_ring (r:A ring) (t:W->bool)`; `r:A ring`;
                     `\p:(W->num)->A. p monomial_1`]
                       RING_IDEAL_RING_KERNEL) THEN
      REWRITE_TAC[ring_kernel; RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
      MP_TAC(ISPECL [`r:A ring`; `t:W->bool`; `{ring_0(r:A ring)}`]
        ADICALLY_COMPLETE_POWSER_RING) THEN
      ASM_REWRITE_TAC[RING_IDEAL_0; IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC ADICALLY_COMPLETE_NILPOTENT THEN EXISTS_TAC `1` THEN
      SIMP_TAC[IDEAL_POW_1; RING_IDEAL_0]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC POWSER_SUBST_EXTEND THEN
    EXISTS_TAC `s:V->bool` THEN ASM_REWRITE_TAC[]]);;

let POWSER_AUGMENTATION_IDEAL = prove
 (`!(r:A ring) (t:W->bool).
        ring_ideal (powser_ring r t)
          {q | q IN ring_carrier(powser_ring r t) /\ q monomial_1 IN
           {ring_0 r}} /\
        (FINITE t
         ==> adically_complete (powser_ring r t)
              {q | q IN ring_carrier(powser_ring r t) /\ q monomial_1 IN
               {ring_0 r}})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SING] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (r:A ring) (t:W->bool)`; `r:A ring`;
                   `\p:(W->num)->A. p monomial_1`] RING_IDEAL_RING_KERNEL) THEN
    REWRITE_TAC[ring_kernel; RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `t:W->bool`; `{ring_0(r:A ring)}`]
      ADICALLY_COMPLETE_POWSER_RING) THEN
    ASM_REWRITE_TAC[RING_IDEAL_0; IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC ADICALLY_COMPLETE_NILPOTENT THEN EXISTS_TAC `1` THEN
    SIMP_TAC[IDEAL_POW_1; RING_IDEAL_0]]);;

let POWSER_SUBST_CONST_FINITE = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) (a:V->(W->num)->A) c.
        FINITE s /\ FINITE t /\
        (!v. v IN s ==> a v IN ring_carrier(powser_ring r t) /\
                        a v monomial_1 = ring_0 r) /\
        c IN ring_carrier r
        ==> powser_subst r a (poly_const r c) = poly_const r c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:W->bool`; `a:V->(W->num)->A`;
                 `poly_const r c:(V->num)->A`] POWSER_SUBST_EXTEND) THEN
  ASM_SIMP_TAC[POWSER_CONST] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC POWSER_EXTEND_CONST THEN EXISTS_TAC `s:V->bool` THEN
  ASM_SIMP_TAC[POWSER_AUGMENTATION_IDEAL; RING_HOMOMORPHISM_POWSER_CONST;
               IN_ELIM_THM; IN_SING]);;

let POWSER_SUBST_VAR_FINITE = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) (a:V->(W->num)->A) v.
        FINITE s /\ FINITE t /\
        (!v. v IN s ==> a v IN ring_carrier(powser_ring r t) /\
                        a v monomial_1 = ring_0 r) /\
        v IN s
        ==> powser_subst r a (poly_var r v) = a v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:W->bool`; `a:V->(W->num)->A`;
                 `poly_var r v:(V->num)->A`] POWSER_SUBST_EXTEND) THEN
  ASM_SIMP_TAC[POWSER_VAR] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC POWSER_EXTEND_VAR THEN EXISTS_TAC `s:V->bool` THEN
  ASM_SIMP_TAC[POWSER_AUGMENTATION_IDEAL; RING_HOMOMORPHISM_POWSER_CONST;
               IN_ELIM_THM; IN_SING]);;

let POWSER_SUBST_VAR = prove
 (`!(r:A ring) (a:V->(W->num)->A) v.
        ring_powerseries r (a v) /\ a v monomial_1 = ring_0 r
        ==> powser_subst r a (poly_var r v) = a v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_subst; FUN_EQ_THM] THEN
  X_GEN_TAC `n:W->num` THEN
  SUBGOAL_THEN `(a:V->(W->num)->A) v IN ring_carrier(powser_ring r (:W))`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:V->(W->num)->A) v n IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_powerseries]; ALL_TAC] THEN
  ASM_CASES_TAC `ring_1 r:A = ring_0 r` THENL
   [SUBGOAL_THEN `{m:V->num | ~(poly_var (r:A ring) (v:V) m = ring_0 r) /\
                              monomial_deg m <= monomial_deg (n:W->num)} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; poly_var] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_CLAUSES] THEN
    MP_TAC(ISPECL [`r:A ring`; `(a:V->(W->num)->A) v n`] RING_MUL_RID) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `1 <= monomial_deg(n:W->num)` THENL
   [SUBGOAL_THEN `{m:V->num | ~(poly_var (r:A ring) (v:V) m = ring_0 r) /\
                              monomial_deg m <= monomial_deg (n:W->num)} =
                                {monomial_var v}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; poly_var] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MONOMIAL_DEG_VAR];
      ALL_TAC] THEN
    SUBGOAL_THEN `monomial_var (v:V) v = 1` ASSUME_TAC THENL
     [REWRITE_TAC[monomial_var]; ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_SING; MONOMIAL_VARS_VAR; RING_PRODUCT_SING] THEN
    ASM_SIMP_TAC[RING_POW_1] THEN REWRITE_TAC[poly_var] THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    SUBGOAL_THEN `{m:V->num | ~(poly_var (r:A ring) (v:V) m = ring_0 r) /\
                              monomial_deg m <= monomial_deg (n:W->num)} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; poly_var] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MONOMIAL_DEG_VAR];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_CLAUSES] THEN
    ASM_CASES_TAC `FINITE(monomial_vars(n:W->num))` THENL
     [SUBGOAL_THEN `n:W->num = monomial_1` SUBST1_TAC THENL
       [ASM_MESON_TAC[MONOMIAL_DEG_EQ_0; monomial; SUBSET_UNIV;
                      ARITH_RULE `~(1 <= n) ==> n = 0`];
        ASM_REWRITE_TAC[]];
      ASM_SMT_TAC[ring_powerseries; INFINITE]]]);;

(* ------------------------------------------------------------------------- *)
(* Associativity of substitution and the evaluation of a substitution.       *)
(* ------------------------------------------------------------------------- *)

let POWSER_SUBST_FAMILY_FINITE = prove
 (`!(r:A ring) (t:W->bool) (u:U->bool) (a:V->(W->num)->A) (b:W->(U->num)->A) v.
        FINITE t /\ FINITE u /\
        a v IN ring_carrier(powser_ring r t) /\ a v monomial_1 = ring_0 r /\
        (!w. w IN t ==> b w IN ring_carrier(powser_ring r u) /\ b w
         monomial_1 = ring_0 r)
        ==> powser_subst r b (a v) IN ring_carrier(powser_ring r u) /\
            powser_subst r b (a v) monomial_1 = ring_0 r`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC POWSER_SUBST_IN_CARRIER THEN EXISTS_TAC `t:W->bool` THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `b:W->(U->num)->A`; `(a:V->(W->num)->A) v`]
      POWSER_SUBST_CONSTANT_TERM) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(a:V->(W->num)->A) v IN ring_carrier(powser_ring r t)` THEN
      SIMP_TAC[POWSER_RING; IN_ELIM_THM];
      ASM_REWRITE_TAC[]]]);;

let POWSER_SUBST_SUBST = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) (u:U->bool) (a:V->(W->num)->A)
    (b:W->(U->num)->A) f.
        FINITE s /\ FINITE t /\ FINITE u /\
        (!v. v IN s ==> a v IN ring_carrier(powser_ring r t) /\
                        a v monomial_1 = ring_0 r) /\
        (!w. w IN t ==> b w IN ring_carrier(powser_ring r u) /\
                        b w monomial_1 = ring_0 r) /\
        f IN ring_carrier(powser_ring r s)
        ==> powser_subst r b (powser_subst r a f) =
            powser_subst r (\v. powser_subst r b (a v)) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. v IN s
        ==> powser_subst r (b:W->(U->num)->A) ((a:V->(W->num)->A) v) IN
            ring_carrier(powser_ring r u) /\
            powser_subst r b (a v) monomial_1 = ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:V` THEN DISCH_TAC THEN MATCH_MP_TAC
    POWSER_SUBST_FAMILY_FINITE THEN
    EXISTS_TAC `t:W->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `u:U->bool`;
                 `\v. powser_subst r (b:W->(U->num)->A) ((a:V->(W->num)->A) v)`;
                 `f:(V->num)->A`] POWSER_SUBST_EXTEND) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `powser_ring (r:A ring) (u:U->bool)`;
    `{q | q IN ring_carrier(powser_ring (r:A ring) (u:U->bool)) /\
          q monomial_1 IN {ring_0 r}}`;
    `poly_const (r:A ring):A->(U->num)->A`; `s:V->bool`;
    `\v. powser_subst r (b:W->(U->num)->A) ((a:V->(W->num)->A) v)`;
    `powser_subst r (b:W->(U->num)->A) o powser_subst r (a:V->(W->num)->A)`;
    `f:(V->num)->A`] POWSER_EXTEND_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[POWSER_AUGMENTATION_IDEAL; RING_HOMOMORPHISM_POWSER_CONST;
               IN_ELIM_THM; IN_SING] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (r:A ring) (t:W->bool)` THEN CONJ_TAC THEN
    MATCH_MP_TAC POWSER_SUBST_RING_HOMOMORPHISM THEN ASM_SIMP_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:W->bool`;
                   `a:V->(W->num)->A`; `c:A`]
      POWSER_SUBST_CONST_FINITE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC POWSER_SUBST_CONST_FINITE THEN
    MAP_EVERY EXISTS_TAC [`t:W->bool`; `u:U->bool`] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:W->bool`;
                   `a:V->(W->num)->A`; `v:V`]
      POWSER_SUBST_VAR_FINITE) THEN
    ASM_SIMP_TAC[]]);;

let POWSER_EXTEND_SUBST = prove
 (`!(r:A ring) (r':B ring) j (h:A->B) (s:V->bool) (t:W->bool)
   (a:V->(W->num)->A) f x.
        ring_homomorphism(r,r') h /\ ring_ideal r' j /\
          adically_complete r' j /\
        FINITE s /\ FINITE t /\
        (!v. v IN s ==> a v IN ring_carrier(powser_ring r t) /\
                        a v monomial_1 = ring_0 r) /\
        f IN ring_carrier(powser_ring r s) /\ (!w. w IN t ==> x w IN j)
        ==> powser_extend (r,r') j h x (powser_subst r a f) =
            powser_extend (r,r') j h (\v. powser_extend (r,r') j h x (a v)) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`; `s:V->bool`;
    `\v. powser_extend (r,r') j h (x:W->B) ((a:V->(W->num)->A) v)`;
    `powser_extend (r,r') j h (x:W->B) o powser_subst r (a:V->(W->num)->A)`;
    `f:(V->num)->A`] POWSER_EXTEND_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`; `t:W->bool`;
                   `x:W->B`; `(a:V->(W->num)->A) v`]
                     POWSER_EXTEND_SUB_CONSTANT) THEN
    MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:B->bool`; `h:A->B`; `t:W->bool`;
                   `x:W->B`; `(a:V->(W->num)->A) v`] POWSER_EXTEND) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (r:A ring) (t:W->bool)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC POWSER_SUBST_RING_HOMOMORPHISM THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:W->bool`;
                   `a:V->(W->num)->A`; `c:A`]
      POWSER_SUBST_CONST_FINITE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC POWSER_EXTEND_CONST THEN EXISTS_TAC `t:W->bool` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:W->bool`;
                   `a:V->(W->num)->A`; `v:V`]
      POWSER_SUBST_VAR_FINITE) THEN
    ASM_SIMP_TAC[]]);;

let POWSER_SUBST_ID = prove
 (`!(r:A ring) (s:V->bool) f.
        FINITE s /\ f IN ring_carrier(powser_ring r s)
        ==> powser_subst r (\v. poly_var r v) f = f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `s:V->bool`;
                 `\v:V. poly_var (r:A ring) v:(V->num)->A`; `f:(V->num)->A`]
    POWSER_SUBST_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[POWSER_VAR] THEN REWRITE_TAC[poly_var; MONOMIAL_VAR_1];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `powser_ring (r:A ring) (s:V->bool)`;
    `{q | q IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
          q monomial_1 IN {ring_0 r}}`;
    `poly_const (r:A ring):A->(V->num)->A`; `s:V->bool`;
    `\v:V. poly_var (r:A ring) v:(V->num)->A`;
    `\x:(V->num)->A. x`; `f:(V->num)->A`] POWSER_EXTEND_UNIQUE) THEN
  ASM_SIMP_TAC[POWSER_AUGMENTATION_IDEAL; RING_HOMOMORPHISM_POWSER_CONST;
               RING_HOMOMORPHISM_ID] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[POWSER_VAR] THEN REWRITE_TAC[poly_var; MONOMIAL_VAR_1];
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let POWSER_EXTEND_EQ_POINT = prove
 (`!(r:A ring) (r':B ring) j (h:A->B) (s:V->bool) x x' p.
        ring_homomorphism(r,r') h /\ ring_ideal r' j /\
          adically_complete r' j /\
        FINITE s /\ (!v. v IN s ==> x v IN j /\ x' v = x v) /\
        p IN ring_carrier(powser_ring r s)
        ==> powser_extend (r,r') j h x' p = powser_extend (r,r') j h x p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POWSER_EXTEND_UNIQUE THEN
  EXISTS_TAC `s:V->bool` THEN REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN ASM_SIMP_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN MATCH_MP_TAC POWSER_EXTEND_CONST THEN
    EXISTS_TAC `s:V->bool` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN TRANS_TAC EQ_TRANS `(x':V->B) v` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POWSER_EXTEND_VAR THEN EXISTS_TAC `s:V->bool` THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;

let POWSER_SUBST_ID_ON = prove
 (`!(r:A ring) (W:K->bool) a f.
        FINITE W /\ f IN ring_carrier(powser_ring r W) /\
        (!w. w IN W ==> a w = poly_var r w)
        ==> powser_subst r a f = f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w:K. w IN W ==> a w IN ring_carrier(powser_ring r W) /\
                    a w monomial_1 = ring_0 (r:A ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[POWSER_VAR] THEN
    SIMP_TAC[poly_var; MONOMIAL_VAR_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `W:K->bool`; `W:K->bool`; `a:K->(K->num)->A`;
                 `f:(K->num)->A`]
    POWSER_SUBST_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`r:A ring`; `powser_ring (r:A ring) (W:K->bool)`;
                 `{q | q IN ring_carrier(powser_ring (r:A ring) (W:K->bool)) /\
                       q monomial_1 IN {ring_0 r}}`;
                 `poly_const (r:A ring):A->(K->num)->A`; `W:K->bool`;
                     `a:K->(K->num)->A`;
                 `I:((K->num)->A)->((K->num)->A)`; `f:(K->num)->A`]
                     POWSER_EXTEND_UNIQUE) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_CONST; RING_HOMOMORPHISM_I;
               POWSER_AUGMENTATION_IDEAL;
               IN_ELIM_THM; IN_SING]);;



(* ------------------------------------------------------------------------- *)
(* Coefficient ring maps.                                                    *)
(* ------------------------------------------------------------------------- *)

let POWSER_SUBST_MAP = prove
 (`!(r:A ring) (r':B ring) (h:A->B) (s:V->bool) (t:W->bool)
   (a:V->(W->num)->A) f.
        ring_homomorphism(r,r') h /\ FINITE s /\ FINITE t /\
        (!v. v IN s ==> a v IN ring_carrier(powser_ring r t) /\
                        a v monomial_1 = ring_0 r) /\
        f IN ring_carrier(powser_ring r s)
        ==> h o powser_subst r a f = powser_subst r' (\v. h o a v) (h o f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. v IN s ==> (h:A->B) o (a:V->(W->num)->A) v IN
    ring_carrier(powser_ring r' t) /\
                   (h o a v) monomial_1 = ring_0 r'`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:V` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `t:W->bool`; `h:A->B`;
                     `(a:V->(W->num)->A) v`]
                       IN_RING_POWERSERIES_CARRIER_COMPOSE) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_homomorphism(powser_ring r s,powser_ring r' t) k /\
        (!c. c IN ring_carrier r ==> k(poly_const r c) = poly_const r'
         ((h:A->B) c)) /\
        (!v. v IN s ==> k(poly_var r v) = h o (a:V->(W->num)->A) v)
        ==> k (f:(V->num)->A) =
            powser_extend (r,powser_ring r' t)
              {q:(W->num)->B | q IN ring_carrier(powser_ring r' t) /\
                               q monomial_1 IN {ring_0 r'}}
              (poly_const r' o h) (\v. h o a v) f`
  (fun th ->
     MP_TAC(ISPEC `(\p:(W->num)->A. (h:A->B) o p) o powser_subst r
                   (a:V->(W->num)->A)` th) THEN
     MP_TAC(ISPEC `powser_subst r' (\v. (h:A->B) o (a:V->(W->num)->A) v) o
                   (\p:(V->num)->A. h o p)` th))
  THENL
   [X_GEN_TAC `k:((V->num)->A)->(W->num)->B` THEN STRIP_TAC THEN
    MATCH_MP_TAC POWSER_EXTEND_UNIQUE THEN EXISTS_TAC `s:V->bool` THEN
    REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[POWSER_AUGMENTATION_IDEAL; IN_ELIM_THM; IN_SING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `r':B ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `powser_ring (r':B ring) (s:V->bool)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_RINGS THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC POWSER_SUBST_RING_HOMOMORPHISM THEN ASM_SIMP_TAC[]];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `c:A`]
             POLY_COMPOSE_HOMOMORPHISM_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC POWSER_SUBST_CONST_FINITE THEN
      MAP_EVERY EXISTS_TAC [`s:V->bool`; `t:W->bool`] THEN
      ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE];
      X_GEN_TAC `v:V` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `v:V`]
             POLY_COMPOSE_HOMOMORPHISM_VAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`r':B ring`; `s:V->bool`; `t:W->bool`;
                     `\v. (h:A->B) o (a:V->(W->num)->A) v`; `v:V`]
        POWSER_SUBST_VAR_FINITE) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `powser_ring (r:A ring) (t:W->bool)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC POWSER_SUBST_RING_HOMOMORPHISM THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_RINGS THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:W->bool`;
                     `a:V->(W->num)->A`; `c:A`]
        POWSER_SUBST_CONST_FINITE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC POLY_COMPOSE_HOMOMORPHISM_CONST THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `v:V` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:W->bool`;
                     `a:V->(W->num)->A`; `v:V`]
        POWSER_SUBST_VAR_FINITE) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Linear coefficients of a substitution, and a two-point delta sum.         *)
(* ------------------------------------------------------------------------- *)

let POWSER_SUBST_LINEAR = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) (a:V->(W->num)->A) f u.
        FINITE s /\ f IN ring_carrier(powser_ring r s) /\
        (!v. v IN s ==> a v IN ring_carrier(powser_ring r t))
        ==> powser_subst r a f (monomial_var u) =
            ring_sum r s (\v. ring_mul r (f(monomial_var v))
                          (a v (monomial_var u)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[powser_subst; MONOMIAL_DEG_VAR] THEN
  ABBREV_TAC
   `g = \m:V->num. ring_mul r ((f:(V->num)->A) m)
          (ring_product (powser_ring r (:W)) (monomial_vars m)
             (\v. ring_pow (powser_ring r (:W)) ((a:V->(W->num)->A) v) (m v))
             (monomial_var (u:W)))` THEN
  SUBGOAL_THEN `!m:V->num. (f:(V->num)->A) m = ring_0 r ==> (g:(V->num)->A)
                m = ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN MATCH_MP_TAC
      POWSER_MONOMIAL_IN_CARRIER THEN
    EXISTS_TAC `(:W)` THEN REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:V->num. ~((f:(V->num)->A) m = ring_0 r) /\ monomial_deg m <= 1 /\
               ~(m IN IMAGE monomial_var (s:V->bool))
               ==> (g:(V->num)->A) m = ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:V->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `monomial (s:V->bool) (m:V->num)` ASSUME_TAC THENL
     [ASM_MESON_TAC[POWSER_MONOMIALS]; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
                  (ARITH_RULE `n <= 1 ==> n = 0 \/ n = 1`)) THENL
     [SUBGOAL_THEN `m:V->num = monomial_1` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[MONOMIAL_DEG_EQ_0]; ALL_TAC] THEN
      EXPAND_TAC "g" THEN
      REWRITE_TAC[MONOMIAL_VARS_1; RING_PRODUCT_CLAUSES; POWSER_RING;
                  poly_1; poly_const;
                  MONOMIAL_VAR_1] THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN
      ASM_MESON_TAC[POWSER_MONOMIAL_IN_CARRIER];
      ASM_MESON_TAC[MONOMIAL_DEG_EQ_1_VAR; IN_IMAGE]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum r (IMAGE monomial_var (s:V->bool)) (g:(V->num)->A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum r
                ({m:V->num | ~(f m = ring_0 r) /\ monomial_deg m <= 1} UNION
                            IMAGE monomial_var (s:V->bool))
                              (g:(V->num)->A)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET_UNION; IN_UNION; IN_ELIM_THM] THEN
      X_GEN_TAC `m:V->num` THEN STRIP_TAC THEN
      ASM_MESON_TAC[IN_IMAGE; MONOMIAL_DEG_VAR; LE_REFL];
      MATCH_MP_TAC RING_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET_UNION; IN_UNION; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    SIMP_TAC[RING_SUM_IMAGE; MONOMIAL_VAR_EQ] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    EXPAND_TAC "g" THEN
    REWRITE_TAC[MONOMIAL_VARS_VAR; RING_PRODUCT_SING] THEN
    SUBGOAL_THEN `monomial_var (v:V) v = 1` SUBST1_TAC THENL
     [REWRITE_TAC[monomial_var]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:V->(W->num)->A) v IN ring_carrier(powser_ring r (:W))`
      ASSUME_TAC THENL
     [MATCH_MP_TAC POWSER_RING_MONO THEN EXISTS_TAC `t:W->bool` THEN
      ASM_SIMP_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_1]]);;

(* ------------------------------------------------------------------------- *)
(* Inverse substitutions: a family with invertible linear part has a         *)
(* two-sided inverse under substitution, unique.                             *)
(* ------------------------------------------------------------------------- *)

let POWSER_FAMILY_FIXPOINT =
  let powerseries_of = prove
   (`!(r:A ring) (s:V->bool) p.
          p IN ring_carrier(powser_ring r s) ==> ring_powerseries r p`,
    SIMP_TAC[POWSER_RING; IN_ELIM_THM]) in
  prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) (tf:(V->(W->num)->A)->V->(W->num)->A).
        (!Y. (!v. ~(v IN s) ==> Y v = poly_0 r) /\
             (!v. v IN s ==> Y v IN ring_carrier(powser_ring r t) /\
                             Y v monomial_1 = ring_0 r)
             ==> (!v. ~(v IN s) ==> tf Y v = poly_0 r) /\
                 (!v. v IN s ==> tf Y v IN ring_carrier(powser_ring r t) /\
                                 tf Y v monomial_1 = ring_0 r)) /\
        (!Y Y' k.
             (!v. ~(v IN s) ==> Y v = poly_0 r) /\
             (!v. v IN s ==> Y v IN ring_carrier(powser_ring r t) /\
                             Y v monomial_1 = ring_0 r) /\
             (!v. ~(v IN s) ==> Y' v = poly_0 r) /\
             (!v. v IN s ==> Y' v IN ring_carrier(powser_ring r t) /\
                             Y' v monomial_1 = ring_0 r) /\
             1 <= k /\ (!v m. monomial_deg m < k ==> Y v m = Y' v m)
             ==> !v m. monomial_deg m < k + 1 ==> tf Y v m = tf Y' v m)
        ==> ?Y. (!v. ~(v IN s) ==> Y v = poly_0 r) /\
                (!v. v IN s ==> Y v IN ring_carrier(powser_ring r t) /\
                                Y v monomial_1 = ring_0 r) /\
                tf Y = Y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pres") (LABEL_TAC "contr0")) THEN
  ABBREV_TAC `fam = \Y:V->(W->num)->A.
                (!v. ~(v IN s) ==> Y v = poly_0 r) /\
                (!v. v IN s ==> Y v IN ring_carrier(powser_ring r t) /\
                                Y v monomial_1 = ring_0 (r:A ring))` THEN
  SUBGOAL_THEN
   `!Y:V->(W->num)->A.
        fam Y <=> (!v. ~(v IN s) ==> Y v = poly_0 r) /\
                  (!v. v IN s ==> Y v IN ring_carrier(powser_ring r t) /\
                                  Y v monomial_1 = ring_0 (r:A ring))`
  (LABEL_TAC "famdef") THENL
   [EXPAND_TAC "fam" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_0 (r:A ring) IN ring_carrier(powser_ring r (t:W->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `powser_ring (r:A ring) (t:W->bool)` RING_0) THEN
    REWRITE_TAC[POWSER_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fam:(V->(W->num)->A)->bool) (\v. poly_0 r)` (LABEL_TAC "fam0")
  THENL
   [USE_THEN "famdef" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[poly_0; poly_const];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y. (fam:(V->(W->num)->A)->bool) Y
        ==> fam ((tf:(V->(W->num)->A)->V->(W->num)->A) Y)`
  (LABEL_TAC "famtf") THENL
   [X_GEN_TAC `Y:V->(W->num)->A` THEN
    USE_THEN "famdef" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pres" (MATCH_ACCEPT_TAC o SPEC `Y:V->(W->num)->A`);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y Y' k. (fam:(V->(W->num)->A)->bool) Y /\ fam Y' /\ 1 <= k /\
             (!v m. monomial_deg m < k ==> Y v m = Y' v m)
             ==> !v m. monomial_deg m < k + 1
                       ==> (tf:(V->(W->num)->A)->V->(W->num)->A) Y v m =
                           tf Y' v m`
  (LABEL_TAC "contr") THENL
   [MAP_EVERY X_GEN_TAC
     [`Y:V->(W->num)->A`; `Y':V->(W->num)->A`; `k:num`] THEN
    USE_THEN "famdef" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    USE_THEN "contr0" (MATCH_ACCEPT_TAC o
      SPECL [`Y:V->(W->num)->A`; `Y':V->(W->num)->A`; `k:num`]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y Y'. (fam:(V->(W->num)->A)->bool) Y /\ fam Y'
           ==> !v m. monomial_deg m < 1 ==> Y v m = Y' v m`
  (LABEL_TAC "agree1") THENL
   [MAP_EVERY X_GEN_TAC [`Y:V->(W->num)->A`; `Y':V->(W->num)->A`] THEN
    USE_THEN "famdef" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`v:V`; `m:W->num`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(v:V) IN s` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    TRANS_TAC EQ_TRANS `ring_0 (r:A ring)` THEN CONJ_TAC THENL
     [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC POWSER_ORDER_1 THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC powerseries_of THEN EXISTS_TAC `t:W->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(prove_recursive_functions_exist num_RECURSION
    `(seq 0 = (\v:V. poly_0 (r:A ring):(W->num)->A)) /\
     (!j. seq (SUC j) = (tf:(V->(W->num)->A)->V->(W->num)->A) (seq j))`) THEN
  DISCH_THEN(X_CHOOSE_THEN `seq:num->V->(W->num)->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "seq0") (LABEL_TAC "seqS"))) THEN
  SUBGOAL_THEN `!j. (fam:(V->(W->num)->A)->bool) ((seq:num->V->(W->num)->A) j)`
  (LABEL_TAC "famseq") THENL
   [INDUCT_TAC THENL
     [USE_THEN "seq0" SUBST1_TAC THEN USE_THEN "fam0" ACCEPT_TAC;
      USE_THEN "seqS" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "famtf" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j (v:V) (m:W->num). monomial_deg m < j + 1
        ==> (seq:num->V->(W->num)->A) (SUC j) v m = seq j v m`
  (LABEL_TAC "step") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN USE_THEN "agree1" MATCH_MP_TAC THEN
      REWRITE_TAC[ETA_AX] THEN USE_THEN "famseq" (fun th -> REWRITE_TAC[th]);
      REWRITE_TAC[ARITH_RULE `SUC j + 1 = (j + 1) + 1`] THEN
      FIRST_X_ASSUM(LABEL_TAC "ih") THEN
      USE_THEN "seqS" (fun th -> ONCE_REWRITE_TAC[th]) THEN
      USE_THEN "contr" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
      USE_THEN "famseq" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[ARITH_RULE `1 <= j + 1`] THEN USE_THEN "ih" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j d (v:V) (m:W->num). monomial_deg m < j + 1
        ==> (seq:num->V->(W->num)->A) (j + d) v m = seq j v m`
  (LABEL_TAC "stab") THENL
   [GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(seq:num->V->(W->num)->A) (j + d) v m` THEN
    CONJ_TAC THENL
     [USE_THEN "step" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k (v:V) (m:W->num). monomial_deg m < k
        ==> (seq:num->V->(W->num)->A) (monomial_deg m) v m = seq k v m`
  (LABEL_TAC "lim") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `k = monomial_deg(m:W->num) + (k - monomial_deg m)`
    SUBST1_TAC THENL
     [ASM_ARITH_TAC;
      CONV_TAC SYM_CONV THEN USE_THEN "stab" MATCH_MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC
   `\(v:V) (m:W->num). (seq:num->V->(W->num)->A) (monomial_deg m) v m` THEN
  ABBREV_TAC
   `i = \(v:V) (m:W->num). (seq:num->V->(W->num)->A) (monomial_deg m) v m` THEN
  SUBGOAL_THEN `(fam:(V->(W->num)->A)->bool) i` (LABEL_TAC "fami") THENL
   [EXPAND_TAC "fam" THEN EXPAND_TAC "i" THEN REWRITE_TAC[] THEN CONJ_TAC THEN
    X_GEN_TAC `v:V` THEN DISCH_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:W->num` THEN
      USE_THEN "famseq" (MP_TAC o SPEC `monomial_deg(m:W->num)`) THEN
      EXPAND_TAC "fam" THEN ASM_SIMP_TAC[];
      CONJ_TAC THENL
       [REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN CONJ_TAC THEN
        X_GEN_TAC `m:W->num` THEN
        USE_THEN "famseq" (MP_TAC o SPEC `monomial_deg(m:W->num)`) THEN
        EXPAND_TAC "fam" THEN
        ASM_SIMP_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM];
        REWRITE_TAC[MONOMIAL_DEG_1] THEN USE_THEN "seq0" SUBST1_TAC THEN
        REWRITE_TAC[poly_0; poly_const]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tf:(V->(W->num)->A)->V->(W->num)->A) i = i` (LABEL_TAC "fix")
  THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MAP_EVERY X_GEN_TAC [`v:V`; `m:W->num`] THEN
    ASM_CASES_TAC `monomial_deg(m:W->num) = 0` THENL
     [USE_THEN "agree1" (MP_TAC o SPECL
        [`(tf:(V->(W->num)->A)->V->(W->num)->A) i`; `i:V->(W->num)->A`]) THEN
      ANTS_TAC THENL
       [USE_THEN "fami" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "famtf" MATCH_MP_TAC THEN USE_THEN "fami" ACCEPT_TAC;
        DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `k = monomial_deg(m:W->num)` THEN
    TRANS_TAC EQ_TRANS
     `(tf:(V->(W->num)->A)->V->(W->num)->A) ((seq:num->V->(W->num)->A) k) v m`
    THEN CONJ_TAC THENL
     [USE_THEN "contr" (MP_TAC o SPECL [`i:V->(W->num)->A`;
        `(seq:num->V->(W->num)->A) k`; `k:num`]) THEN
      ANTS_TAC THENL
       [USE_THEN "fami" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "famseq" (fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        MAP_EVERY X_GEN_TAC [`u:V`; `p:W->num`] THEN DISCH_TAC THEN
        EXPAND_TAC "i" THEN REWRITE_TAC[] THEN
        USE_THEN "lim" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
      USE_THEN "seqS" (fun th -> REWRITE_TAC[GSYM th]) THEN
      EXPAND_TAC "i" THEN REWRITE_TAC[] THEN
      REWRITE_TAC[ASSUME `monomial_deg(m:W->num) = k`] THEN
      USE_THEN "step" MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "fami" MP_TAC THEN USE_THEN "famdef" (fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let POWSER_SUBST_INVERSE =
  let powerseries_of = prove
   (`!(r:A ring) (s:V->bool) p.
          p IN ring_carrier(powser_ring r s) ==> ring_powerseries r p`,
    SIMP_TAC[POWSER_RING; IN_ELIM_THM]) in
  let right_inverse = prove
   (`!(r:A ring) (s:V->bool) (f:V->(V->num)->A).
          FINITE s /\
          (!v. ~(v IN s) ==> f v = poly_0 r) /\
          (!v. v IN s
               ==> f v IN ring_carrier(powser_ring r s) /\
                   f v monomial_1 = ring_0 r /\
                   !u. u IN s
                       ==> f v (monomial_var u) =
                           if u = v then ring_1 r else ring_0 r)
          ==> ?g. (!v. ~(v IN s) ==> g v = poly_0 r) /\
                  (!v. v IN s
                       ==> g v IN ring_carrier(powser_ring r s) /\
                           g v monomial_1 = ring_0 r) /\
                  (!v. v IN s ==> powser_subst r g (f v) = poly_var r v)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!v. v IN s ==> ring_powerseries r ((f:V->(V->num)->A) v)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC powerseries_of THEN
      EXISTS_TAC `s:V->bool` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `s:V->bool`;
                   `\(Y:V->(V->num)->A) (v:V).
                       if v IN s
                       then poly_sub r (poly_add r (poly_var r v) (Y v))
                                       (powser_subst r Y ((f:V->(V->num)->A) v))
                       else poly_0 r`] POWSER_FAMILY_FIXPOINT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `Y:V->(V->num)->A` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[] THEN X_GEN_TAC `v:V` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `powser_subst r (Y:V->(V->num)->A) ((f:V->(V->num)->A) v) IN
          ring_carrier(powser_ring r s)`
        ASSUME_TAC THENL
         [MATCH_MP_TAC POWSER_SUBST_IN_CARRIER THEN EXISTS_TAC `s:V->bool` THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        CONJ_TAC THENL
         [SUBGOAL_THEN
           `poly_sub r (poly_add r (poly_var r v) ((Y:V->(V->num)->A) v))
              (powser_subst r Y ((f:V->(V->num)->A) v)) =
            ring_sub (powser_ring r s)
              (ring_add (powser_ring r s) (poly_var r v) (Y v))
              (powser_subst r Y (f v))`
          SUBST1_TAC THENL
           [REWRITE_TAC[POWSER_RING_CLAUSES];
            MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[RING_ADD; POWSER_VAR]];
          REWRITE_TAC[poly_sub; poly_add] THEN
          ASM_SIMP_TAC[POWSER_SUBST_CONSTANT_TERM] THEN
          REWRITE_TAC[poly_var; MONOMIAL_VAR_1] THEN
          SIMP_TAC[RING_ADD_LZERO; RING_SUB_REFL; RING_0]];
        MAP_EVERY X_GEN_TAC
         [`Y:V->(V->num)->A`; `Y':V->(V->num)->A`; `k:num`] THEN
        STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`v:V`; `m:V->num`] THEN
        DISCH_TAC THEN ASM_CASES_TAC `(v:V) IN s` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[poly_sub; poly_add] THEN
        SUBGOAL_THEN
         `!u n. u IN s ==> (Y:V->(V->num)->A) u n IN ring_carrier r /\
                           (Y':V->(V->num)->A) u n IN ring_carrier r`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC POWSER_MONOMIAL_IN_CARRIER THEN
          EXISTS_TAC `s:V->bool` THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `Y:V->(V->num)->A`;
                       `Y':V->(V->num)->A`; `(f:V->(V->num)->A) v`; `k:num`]
          POWSER_SUBST_AGREE) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[] THEN X_GEN_TAC `u:V` THEN DISCH_TAC THEN
          ASM_SIMP_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC powerseries_of THEN
          EXISTS_TAC `s:V->bool` THEN ASM_SIMP_TAC[];
          STRIP_TAC] THEN
        SUBGOAL_THEN `monomial_deg(m:V->num) < k \/ monomial_deg m = k`
        STRIP_ASSUME_TAC THENL
         [ASM_ARITH_TAC;
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN
         `ring_sum r s
            (\u. ring_mul r ((f:V->(V->num)->A) v (monomial_var u))
                   (ring_sub r ((Y:V->(V->num)->A) u m) (Y' u m))) =
          ring_sub r (Y v m) (Y' v m)`
        SUBST1_TAC THENL
         [TRANS_TAC EQ_TRANS
           `ring_sum r s
              (\u. if u = v then ring_sub r ((Y:V->(V->num)->A) v m) (Y' v m)
                   else ring_0 r)` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:V` THEN DISCH_TAC THEN
            ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
            ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_SUB];
            ASM_SIMP_TAC[RING_SUM_DELTA; RING_SUB]];
          ALL_TAC] THEN
        MATCH_MP_TAC(RING_RULE
         `ring_sub r (ring_add r x y) (ring_add r z (ring_sub r y w)) =
          ring_sub r (ring_add r x w) (z:A)`) THEN
        ASM_SIMP_TAC[] THEN CONJ_TAC THENL
         [REWRITE_TAC[poly_var] THEN COND_CASES_TAC THEN
          REWRITE_TAC[RING_0; RING_1];
          MATCH_MP_TAC POWSER_MONOMIAL_IN_CARRIER THEN
          EXISTS_TAC `s:V->bool` THEN
          MATCH_MP_TAC POWSER_SUBST_IN_CARRIER THEN EXISTS_TAC `s:V->bool` THEN
          ASM_SIMP_TAC[]]];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:V->(V->num)->A` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:V` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `v:V` o check (is_eq o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `m:V->num` THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `m:V->num`) THEN
      REWRITE_TAC[poly_sub; poly_add] THEN
      SUBGOAL_THEN
       `(g:V->(V->num)->A) v m IN ring_carrier r /\
        powser_subst r g ((f:V->(V->num)->A) v) m IN ring_carrier r /\
        poly_var r v m IN ring_carrier (r:A ring)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC POWSER_MONOMIAL_IN_CARRIER THEN
          EXISTS_TAC `s:V->bool` THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC POWSER_MONOMIAL_IN_CARRIER THEN
          EXISTS_TAC `s:V->bool` THEN
          MATCH_MP_TAC POWSER_SUBST_IN_CARRIER THEN EXISTS_TAC `s:V->bool` THEN
          ASM_SIMP_TAC[];
          REWRITE_TAC[poly_var] THEN COND_CASES_TAC THEN
          REWRITE_TAC[RING_0; RING_1]];
        POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
        CONV_TAC(ONCE_DEPTH_CONV SYM_CONV) THEN
        MESON_TAC[RING_RULE
         `x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
          ==> (ring_sub r (ring_add r x y) z = y <=> z = x:A)`]]]) in
  prove
 (`!(r:A ring) (s:V->bool) (f:V->(V->num)->A).
        FINITE s /\
        (!v. ~(v IN s) ==> f v = poly_0 r) /\
        (!v. v IN s
             ==> f v IN ring_carrier(powser_ring r s) /\
                 f v monomial_1 = ring_0 r /\
                 !u. u IN s
                     ==> f v (monomial_var u) =
                         if u = v then ring_1 r else ring_0 r)
        ==> ?g. (!v. ~(v IN s) ==> g v = poly_0 r) /\
                (!v. v IN s
                     ==> g v IN ring_carrier(powser_ring r s) /\
                         g v monomial_1 = ring_0 r /\
                         !u. u IN s
                             ==> g v (monomial_var u) =
                                 if u = v then ring_1 r else ring_0 r) /\
                (!v. v IN s ==> powser_subst r g (f v) = poly_var r v) /\
                (!v. v IN s ==> powser_subst r f (g v) = poly_var r v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP right_inverse) THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `g:V->(V->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fg")))) THEN
  SUBGOAL_THEN
   `!w n. w IN s ==> (g:V->(V->num)->A) w n IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC POWSER_MONOMIAL_IN_CARRIER THEN
    EXISTS_TAC `s:V->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v u. v IN s /\ u IN s
          ==> (g:V->(V->num)->A) v (monomial_var u) =
              if u = v then ring_1 r else ring_0 r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `s:V->bool`;
                   `g:V->(V->num)->A`; `(f:V->(V->num)->A) v`;
                   `u:V`] POWSER_SUBST_LINEAR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "fg"
     (fun th -> REWRITE_TAC[MP (SPEC `v:V` th) (ASSUME `(v:V) IN s`)]) THEN
    REWRITE_TAC[poly_var; MONOMIAL_VAR_EQ] THEN
    SUBGOAL_THEN
     `ring_sum r s (\w. ring_mul r ((f:V->(V->num)->A) v (monomial_var w))
                          ((g:V->(V->num)->A) w (monomial_var u))) =
      ring_sum r s (\w. if w = v then g v (monomial_var u) else ring_0 r)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `g:V->(V->num)->A`]
    right_inverse) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:V->(V->num)->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!v. v IN s ==> (h:V->(V->num)->A) v = f v` ASSUME_TAC THENL
   [X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `s:V->bool`; `s:V->bool`;
                   `g:V->(V->num)->A`; `h:V->(V->num)->A`;
                   `(f:V->(V->num)->A) v`] POWSER_SUBST_SUBST) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `powser_subst r (h:V->(V->num)->A) (poly_var r v) = h v`
    SUBST1_TAC THENL
     [MATCH_MP_TAC POWSER_SUBST_VAR THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC powerseries_of THEN EXISTS_TAC `s:V->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `powser_subst r (\u:V. poly_var (r:A ring) u) ((f:V->(V->num)->A) v)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POWSER_SUBST_EQ THEN EXISTS_TAC `s:V->bool` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC POWSER_SUBST_ID THEN EXISTS_TAC `s:V->bool` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `g:V->(V->num)->A` THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `v:V` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `powser_subst r (h:V->(V->num)->A) ((g:V->(V->num)->A) v)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC POWSER_SUBST_EQ THEN EXISTS_TAC `s:V->bool` THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;
