(* ======================================================================= *)
(* Gauss valuation subring of the Laurent base change of the x1 function   *)
(* field.                                                                  *)
(*                                                                         *)
(* GAUSS_VALUATION_SUBRING_LAURENT_BASE_CHANGE_X1: let k be a field with a *)
(* ring homomorphism h from rational_field, w a valuation subring of k     *)
(* generating a DVR, K the Laurent base change of x1_function_field N      *)
(* along h (laurent_base_change of FLT/modcurve_gausslaurent.ml) and j     *)
(* the image of modular_jq under the coefficient map. Then K has a         *)
(* valuation subring W0 whose members are the f with f * y = x for power   *)
(* series x and y with coefficients in w, some coefficient of y outside    *)
(* the nonunits of w; W0 contains the constants from w; constants that are *)
(* nonunits of w are nonunits of W0; P(j) and its inverse are in W0 for    *)
(* every polynomial P with coefficients in w and one coefficient outside   *)
(* the nonunits; and such an f is a nonunit of W0 iff every coefficient of *)
(* x is a nonunit of w. Nonunit sets are written as {z | z IN w /\ (z = 0  *)
(* \/ ~(inv z IN w))}, the maximal ideal by                                *)
(* VALUATION_SUBRING_MAXIMAL_IDEAL (ANT/valuation_ring.ml).                *)
(*                                                                         *)
(* General lemmas proved here: LAURENT_SERIES_T_POW_PRESENTATION: a        *)
(* Laurent series f with coefficients in a subring w and zero below --(&d) *)
(* times embed(t^d) is the embedding of the shifted coefficient series, a  *)
(* power series over w. VALUATION_SUBRING_NONUNITS_RULES: for a valuation  *)
(* subring w the explicit nonunit set contains 0, is closed under          *)
(* w-multiples and finite ring_sums, and a unit plus a nonunit is not a    *)
(* nonunit (from VALUATION_SUBRING_MAXIMAL_IDEAL and                       *)
(* VALUATION_SUBRING_SUM_IN_MAXIMAL of FLT/valuationext.ml).               *)
(* MODULAR_JQ_POLY_EXTEND_PRIMITIVE: for P with coefficients in w and one  *)
(* outside the nonunits, P(j) has Laurent coefficients in w, zero below    *)
(* --(&deg P), and one at --(&i0), i0 <= deg P, outside the nonunits.      *)
(*                                                                         *)
(* No local lets are copied from other files. The file needs               *)
(* FLT/jonehecke.ml (loaded first: its needs start with the real           *)
(* Multivariate stack) and FLT/modcurve_gausslaurent.ml.                   *)
(* ======================================================================= *)


needs "FLT/jonehecke.ml";;
needs "FLT/modcurve_gausslaurent.ml";;

let modcurve_gaussx1_saved_interface = !the_interface;;
prioritize_int();;

let LAURENT_SERIES_T_POW_PRESENTATION = prove
 (`!(k:A ring) (w:A->bool) f (d:num).
        field k /\ w subring_of k /\
        f IN ring_carrier(laurent_field k) /\
        (!i. laurent_coeff k i f IN w) /\
        (!i. i < --(&d) ==> laurent_coeff k i f = ring_0 k)
        ==> (\m:1->num. if m one = d then ring_1 k else ring_0 k) IN
              ring_carrier(powser_ring k (:1)) /\
            (!n. coeff n (\m:1->num. if m one = d then ring_1 k else ring_0 k)
                 IN w) /\
            coeff d (\m:1->num. if m one = d then ring_1 k else ring_0 k) =
            ring_1 k /\
            (\m:1->num. laurent_coeff k (&(m one) - &d) f) IN
              ring_carrier(powser_ring k (:1)) /\
            (!n. coeff n (\m:1->num. laurent_coeff k (&(m one) - &d) f) IN w) /\
            ring_mul (laurent_field k) f
              (laurent_embed k
                (\m:1->num. if m one = d then ring_1 k else ring_0 k)) =
            laurent_embed k (\m:1->num. laurent_coeff k (&(m one) - &d) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:A. z IN w ==> z IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1];
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\m:1->num. if m one = d then ring_1 k else ring_0 k) IN
    ring_carrier(powser_ring k (:1)) /\
    (\m:1->num. laurent_coeff k (&(m one) - &d) f) IN
    ring_carrier(powser_ring (k:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF] THEN
    CONJ_TAC THEN GEN_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_embed (k:A ring)
      (\m:1->num. if m one = d then ring_1 k else ring_0 k) =
    ring_pow (laurent_field k) (laurent_t k) d`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LRF_EMBED; LRF_T_POW; LAURENT_COEFF_EMBED;
                 LAURENT_COEFF_T_POW; COEFF] THEN
    X_GEN_TAC `i:int` THEN ASM_CASES_TAC `&0:int <= i` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INT_POS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`] LRF_T_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`;
                 `f:((1->num)->A)#((1->num)->A)->bool`;
                 `ring_pow (laurent_field k) (laurent_t (k:A ring)) d`]
         RING_MUL_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LRF_EMBED; RING_MUL; LAURENT_COEFF_MUL_T_POW;
               LAURENT_COEFF_EMBED; COEFF] THEN
  X_GEN_TAC `i:int` THEN ASM_CASES_TAC `&0:int <= i` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC]);;

let VALUATION_SUBRING_NONUNITS_RULES = prove
 (`!(k:A ring) w.
        valuation_subring k w
        ==> ring_0 k IN
              {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))} /\
            (!x y. x IN w /\
                   y IN {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))}
                   ==> ring_mul k x y IN
                       {z | z IN w /\
                            (z = ring_0 k \/ ~(ring_inv k z IN w))}) /\
            (!x y. x IN w /\
                   ~(x IN
                     {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))}) /\
                   y IN {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))}
                   ==> ~(ring_add k x y IN
                         {z | z IN w /\
                              (z = ring_0 k \/ ~(ring_inv k z IN w))})) /\
            (!s (f:K->A).
                (!i. i IN s
                     ==> f i IN
                         {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))})
                ==> ring_sum k s f IN
                    {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `m = {z:A | z IN w /\
                         (z = ring_0 (k:A ring) \/ ~(ring_inv k z IN w))}` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated (k:A ring) w) m`
  ASSUME_TAC THENL [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (k:A ring) w) m` ASSUME_TAC
  THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated (k:A ring) w) = w` ASSUME_TAC
  THENL [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN w ==> z IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN m ==> z IN w` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (k:A ring) w`; `m:A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated (k:A ring) w`; `m:A->bool`; `x:A`;
                   `y:A`] IN_RING_IDEAL_LMUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN m` MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`subring_generated (k:A ring) w`; `m:A->bool`;
                   `ring_add k x (y:A)`; `y:A`] IN_RING_IDEAL_SUB) THEN
    ASM_REWRITE_TAC[ring_sub; CONJUNCT2 SUBRING_GENERATED] THEN
    REWRITE_TAC[GSYM ring_sub] THEN
    ASM_SIMP_TAC[RING_RULE `ring_sub (r:A ring) (ring_add r x y) y = x`];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_SUM_IN_MAXIMAL THEN
    EXISTS_TAC `w:A->bool` THEN ASM_REWRITE_TAC[]]);;

let MODULAR_JQ_POLY_EXTEND_PRIMITIVE = prove
 (`!(k:A ring) w (p:(1->num)->A).
        valuation_subring k w /\ p IN ring_carrier(poly_ring k (:1)) /\
        (!n. coeff n p IN w) /\
        (?n. ~(coeff n p IN
               {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))}))
        ==> (!i. laurent_coeff k i
                   (poly_extend (k,laurent_field k) (laurent_const k)
                                (\v:1. modular_jq k) p) IN w) /\
            (!i. i < --(&(poly_deg k p))
                 ==> laurent_coeff k i
                       (poly_extend (k,laurent_field k) (laurent_const k)
                                    (\v:1. modular_jq k) p) = ring_0 k) /\
            (?i0. i0 <= poly_deg k p /\
                  ~(laurent_coeff k (--(&i0))
                      (poly_extend (k,laurent_field k) (laurent_const k)
                                   (\v:1. modular_jq k) p) IN
                    {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    MP_TAC(INST_TYPE [`:num`,`:K`]
      (MATCH_MP VALUATION_SUBRING_NONUNITS_RULES (CONJUNCT1 th)))) THEN
  ABBREV_TAC `mx = {z:A | z IN w /\
                          (z = ring_0 (k:A ring) \/ ~(ring_inv k z IN w))}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "sum")))) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_polynomial k (p:(1->num)->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. coeff e (p:(1->num)->A) IN ring_carrier k` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
    UNDISCH_TAC `ring_polynomial k (p:(1->num)->A)` THEN
    SIMP_TAC[ring_polynomial];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN w ==> z IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_JQ_POLY_EXTEND_COEFF] THEN
  ABBREV_TAC `d = poly_deg k (p:(1->num)->A)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:int` THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_SUBRING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:int` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `e:num` THEN REWRITE_TAC[IN_NUMSEG] THEN BETA_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `laurent_coeff k (i:int)
       (ring_pow (laurent_field k) (modular_jq (k:A ring)) e) = ring_0 k`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MODULAR_JQ_POW_COEFF_LT THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(i:int) < --(&(d:num))` THEN
      UNDISCH_TAC `(e:num) <= d` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\e. e <= d /\ ~(coeff e (p:(1->num)->A) IN mx)`
    num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `d:num` THEN SIMP_TAC[]] THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(coeff n (p:(1->num)->A) IN mx)` THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`; `n:num`] COEFF_ABOVE_DEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "max"))) THEN
  EXISTS_TAC `i0:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `0..d = i0 INSERT ((0..d) DELETE i0)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_DELETE; IN_NUMSEG] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_DELETE; FINITE_NUMSEG; IN_DELETE;
               MODULAR_JQ_POW_COEFF_SELF; RING_MUL_RID] THEN
  USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "sum" MATCH_MP_TAC THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[IN_DELETE; IN_NUMSEG] THEN BETA_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(e:num) < i0` THENL
   [SUBGOAL_THEN `laurent_coeff k (--(&i0))
       (ring_pow (laurent_field k) (modular_jq (k:A ring)) e) = ring_0 k`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MODULAR_JQ_POW_COEFF_LT THEN
      ASM_REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT];
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `coeff e (p:(1->num)->A) IN mx` ASSUME_TAC THENL
   [ASM_CASES_TAC `coeff e (p:(1->num)->A) IN mx` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e:num) <= i0` MP_TAC THENL
     [USE_THEN "max" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `coeff e (p:(1->num)->A)`;
    `laurent_coeff k (--(&i0))
       (ring_pow (laurent_field k) (modular_jq (k:A ring)) e)`]
    RING_MUL_SYM) THEN
  ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_SUBRING] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "mul" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_SUBRING]);;

let GAUSS_VALUATION_SUBRING_LAURENT_BASE_CHANGE_X1 = prove
 (`!(k:B ring) (h:real->B) (w:B->bool) (N:num) K j.
        field k /\ ring_homomorphism(rational_field,k) h /\
        valuation_subring k w /\ DVR (subring_generated k w) /\
        K = laurent_base_change (rational_field,k) h (x1_function_field N) /\
        j = laurent_coeffmap (rational_field,k) h (modular_jq rational_field)
        ==> ?W0. valuation_subring K W0 /\
                 (!f. f IN ring_carrier K
                      ==> (f IN W0 <=>
                           ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                                 (!n. coeff n x IN w) /\
                                 y IN ring_carrier(powser_ring k (:1)) /\
                                 (!n. coeff n y IN w) /\
                                 (?n. ~(coeff n y IN
                                        {z | z IN w /\
                                             (z = ring_0 k \/
                                              ~(ring_inv k z IN w))})) /\
                                 ring_mul (laurent_field k) f
                                   (laurent_embed k y) =
                                 laurent_embed k x)) /\
                 (!a. a IN w ==> laurent_const k a IN W0) /\
                 (!a. a IN {z | z IN w /\
                                (z = ring_0 k \/ ~(ring_inv k z IN w))}
                      ==> laurent_const k a IN
                          {g | g IN W0 /\
                               (g = ring_0 K \/ ~(ring_inv K g IN W0))}) /\
                 (!p. p IN ring_carrier(poly_ring k (:1)) /\
                      (!n. coeff n p IN w) /\
                      (?n. ~(coeff n p IN
                             {z | z IN w /\
                                  (z = ring_0 k \/ ~(ring_inv k z IN w))}))
                      ==> poly_extend (k,laurent_field k) (laurent_const k)
                            (\v:1. j) p IN W0 /\
                          ring_inv K
                           (poly_extend (k,laurent_field k) (laurent_const k)
                             (\v:1. j) p) IN W0) /\
                 (!f x y. f IN ring_carrier K /\
                          x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          (?n. ~(coeff n y IN
                                 {z | z IN w /\
                                      (z = ring_0 k \/
                                       ~(ring_inv k z IN w))})) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x
                          ==> (f IN {g | g IN W0 /\
                                         (g = ring_0 K \/
                                          ~(ring_inv K g IN W0))} <=>
                               !n. coeff n x IN
                                   {z | z IN w /\
                                        (z = ring_0 k \/
                                         ~(ring_inv k z IN w))}))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[x1_function_field; x1_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               MODULAR_JQ_COEFFEMB] THEN
  ABBREV_TAC `K = qexp_function_field_c (k:B ring) (congruence_subgroup_1 N)`)
  THEN
  (MP_TAC(ISPECL [`k:B ring`; `w:B->bool`;
   `{f | f IN ring_carrier(laurent_field (k:B ring)) /\
          ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                (!n. coeff n x IN (w:B->bool)) /\
                y IN ring_carrier(powser_ring k (:1)) /\
                (!n. coeff n y IN w) /\
                ~(y = ring_0 (powser_ring k (:1))) /\
                ring_mul (laurent_field k) f (laurent_embed k y) =
                laurent_embed k x}`;
   `{f | f IN {f | f IN ring_carrier(laurent_field (k:B ring)) /\
             ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                   (!n. coeff n x IN (w:B->bool)) /\
                   y IN ring_carrier(powser_ring k (:1)) /\
                   (!n. coeff n y IN w) /\
                   ~(y = ring_0 (powser_ring k (:1))) /\
                   ring_mul (laurent_field k) f (laurent_embed k y) =
                   laurent_embed k x} /\
          ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                (!n. coeff n x IN (w:B->bool)) /\
                y IN ring_carrier(powser_ring k (:1)) /\
                (!n. coeff n y IN w) /\
                (?n. ~(coeff n y IN {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv
                    k z IN w))})) /\
                ring_mul (laurent_field k) f (laurent_embed k y) =
                laurent_embed k x}`]
                    LAURENT_GAUSS_SUBFIELD_VALUATION_SUBRING)) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `mx = {z | z IN (w:B->bool) /\
                           (z = ring_0 (k:B ring) \/ ~(ring_inv k z IN w))}`
                               THEN
  ABBREV_TAC
   `L2 = {f | f IN ring_carrier(laurent_field (k:B ring)) /\
          ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                (!n. coeff n x IN (w:B->bool)) /\
                y IN ring_carrier(powser_ring k (:1)) /\
                (!n. coeff n y IN w) /\
                ~(y = ring_0 (powser_ring k (:1))) /\
                ring_mul (laurent_field k) f (laurent_embed k y) =
                laurent_embed k x}` THEN
  ABBREV_TAC
   `W2 = {f | f IN L2 /\
          ?x y. x IN ring_carrier(powser_ring (k:B ring) (:1)) /\
                (!n. coeff n x IN (w:B->bool)) /\
                y IN ring_carrier(powser_ring k (:1)) /\
                (!n. coeff n y IN w) /\
                (?n. ~(coeff n y IN mx)) /\
                ring_mul (laurent_field k) f (laurent_embed k y) =
                laurent_embed k x}` THEN
  STRIP_TAC) THEN
  (SUBGOAL_THEN `(w:B->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN w ==> z IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 (k:B ring) IN mx)` ASSUME_TAC THENL
   [EXPAND_TAC "mx" THEN REWRITE_TAC[IN_ELIM_THM; RING_INV_1] THEN
    ASM_SIMP_TAC[IN_SUBRING_1] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f d. f IN ring_carrier(laurent_field k) /\
          (!i. laurent_coeff k i f IN w) /\
          (!i. i < --(&d) ==> laurent_coeff k i f = ring_0 (k:B ring))
          ==> f IN W2`
  (LABEL_TAC "pres") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `w:B->bool`;
                   `f:((1->num)->B)#((1->num)->B)->bool`; `d:num`]
                       LAURENT_SERIES_T_POW_PRESENTATION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["W2"; "L2"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`\m:1->num. laurent_coeff (k:B ring) (&(m one) - &d) f`;
      `\m:1->num. if m one = d then ring_1 k else ring_0 (k:B ring)`] THEN
    ASM_REWRITE_TAC[] THENL
     [DISCH_THEN(MP_TAC o AP_TERM `coeff (d:num):((1->num)->B)->B`) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; poly_0; poly_const; COEFF; COND_ID] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!f:((1->num)->B)#((1->num)->B)->bool. f IN W2 ==> f IN L2`
  ASSUME_TAC THENL
   [EXPAND_TAC "W2" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!a:B. a IN w ==> laurent_const k a IN W2` ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN USE_THEN "pres" MATCH_MP_TAC THEN
    EXISTS_TAC `0` THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0; INT_ARITH `~(&0:int < -- &0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:B. c IN ring_carrier k ==> laurent_const k c IN L2`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN ASM_CASES_TAC `(c:B) IN w` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~(c:B = ring_0 k) /\ ring_inv k c IN w` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[IN_SUBRING_0; valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const k (c:B) =
      ring_inv (laurent_field k) (laurent_const k (ring_inv k c))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[RING_INV] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1;
                    FIELD_MUL_LINV; RING_INV];
      MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!p:(1->num)->int. int_series_c (k:B ring) p IN W2`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(1->num)->int` THEN REWRITE_TAC[INT_SERIES_C] THEN
    SUBGOAL_THEN
     `(\m:1->num. ring_of_int (k:B ring) (p m)) IN
      ring_carrier(powser_ring k (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]; ALL_TAC] THEN
    USE_THEN "pres" MATCH_MP_TAC THEN EXISTS_TAC `0` THEN
    ASM_SIMP_TAC[LRF_EMBED; LAURENT_COEFF_EMBED; COEFF] THEN
    CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_INT] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN int_form_ratios_c (k:B ring) (congruence_subgroup_1 N)
       ==> g IN L2`
  ASSUME_TAC THENL
   [REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBFIELD_DIV THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring) SUBSET L2`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `field (K:(((1->num)->B)#((1->num)->B)->bool)ring) /\
    ring_carrier K subfield_of laurent_field (k:B ring) /\
    ring_0 K = ring_0 (laurent_field k) /\
    (!x. x IN ring_carrier K /\ ~(x = ring_0 (laurent_field k))
         ==> ring_inv K x = ring_inv (laurent_field k) x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; SUBFIELD_SUBFIELD_GENERATED;
                 RING_INV_SUBFIELD_GENERATED; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `W2 subring_of laurent_field (k:B ring) /\ W2 SUBSET L2 /\
    (!x. x IN L2 /\ ~(x = ring_0 (laurent_field k))
         ==> x IN W2 \/ ring_inv (laurent_field k) x IN W2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `valuation_subring (subring_generated (laurent_field (k:B ring)) L2) W2`
         THEN
    REWRITE_TAC[valuation_subring; SUBRING_OF_SUBRING_GENERATED_EQ] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF;
                 CONJUNCT2 SUBRING_GENERATED; RING_INV_SUBRING_GENERATED] THEN
    MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(!c:B. c IN ring_carrier k
           ==> laurent_const k c IN
               ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring)) /\
    modular_jq (k:B ring) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; IN_IMAGE; MODULAR_JQ;
        MODULAR_JQ_IN_INT_FORM_RATIOS_C;
                 GAMMA1_SUBSET_SL2Z] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring)
        ==> (g IN {g | g IN W2 INTER ring_carrier K /\
                       (g = ring_0 K \/
                        ~(ring_inv K g IN W2 INTER ring_carrier K))} <=>
             g IN {f | f IN W2 /\
                       (f = ring_0 (laurent_field (k:B ring)) \/
                        ~(ring_inv (laurent_field k) f IN W2))})`
  (LABEL_TAC "nu") THENL
   [X_GEN_TAC `g:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `g = ring_0 (laurent_field (k:B ring))` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_inv (laurent_field k) g IN
                  ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring)`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `W2 INTER ring_carrier
                (K:(((1->num)->B)#((1->num)->B)->bool)ring)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[valuation_subring] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring)
                   subfield_of laurent_field (k:B ring)` THEN
      EXPAND_TAC "K" THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBRING_OF_SUBFIELD_GENERATED_EQ;
                  INTER_SUBSET] THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBRING_OF_INTER THEN
      ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
      X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_INTER] THEN
      SUBGOAL_THEN `ring_inv (laurent_field k) x IN
                    ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring)`
       (fun th -> REWRITE_TAC[th]) THENL
       [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[SUBSET]];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[IN_INTER] THEN
    SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN L2` ASSUME_TAC
    THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "W2" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[IN_INTER]; ALL_TAC]) THEN
  (CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:B) IN w /\ ring_0 (k:B ring) IN mx` STRIP_ASSUME_TAC
    THENL
     [UNDISCH_TAC `(a:B) IN mx` THEN EXPAND_TAC "mx" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[IN_SUBRING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "nu" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `w:B->bool`; `laurent_const k (a:B)`; `0`]
      LAURENT_SERIES_T_POW_PRESENTATION) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_0; INT_ARITH `~(&0:int < -- &0)`];
      ALL_TAC] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`\m:1->num. if &(m one) - &0:int = &0 then a else ring_0 (k:B ring)`;
      `\m:1->num. if m one = 0 then ring_1 k else ring_0 (k:B ring)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[COEFF] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `0` THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  CONJ_TAC THENL
  [(X_GEN_TAC `p:(1->num)->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `w:B->bool`; `p:(1->num)->B`]
    MODULAR_JQ_POLY_EXTEND_PRIMITIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Pj = poly_extend (k,laurent_field k) (laurent_const k)
                     (\v:1. modular_jq (k:B ring)) (p:(1->num)->B)` THEN
  ABBREV_TAC `d = poly_deg (k:B ring) (p:(1->num)->B)` THEN
  STRIP_TAC) THEN
   (SUBGOAL_THEN `!m. (p:(1->num)->B) m IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(1->num)->B) IN ring_carrier(poly_ring k (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial;
             ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Pj:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier K`
      ASSUME_TAC THENL
   [EXPAND_TAC "Pj" THEN MATCH_MP_TAC POLY_EXTEND_IN_SUBRING THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Pj:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(laurent_field (k:B ring))`
  ASSUME_TAC THENL [EXPAND_TAC "Pj" THEN REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
  SUBGOAL_THEN `(Pj:((1->num)->B)#((1->num)->B)->bool) IN W2` ASSUME_TAC THENL
   [USE_THEN "pres" MATCH_MP_TAC THEN EXISTS_TAC `d:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((Pj:((1->num)->B)#((1->num)->B)->bool) = ring_0
      (laurent_field (k:B ring)))` ASSUME_TAC
  THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(laurent_coeff (k:B ring) (--(&i0))
        (Pj:((1->num)->B)#((1->num)->B)->bool) IN mx)` THEN
    ASM_SIMP_TAC[LRF_COEFF_0] THEN EXPAND_TAC "mx" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[IN_SUBRING_0];
    ALL_TAC]) THEN
   (MP_TAC(ISPECL [`k:B ring`; `w:B->bool`;
       `Pj:((1->num)->B)#((1->num)->B)->bool`; `d:num`]
           LAURENT_SERIES_T_POW_PRESENTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_inv K (Pj:((1->num)->B)#((1->num)->B)->bool) = ring_inv
      (laurent_field (k:B ring)) Pj`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_inv (laurent_field (k:B ring))
      (Pj:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier K`
  ASSUME_TAC THENL [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
  ASM_REWRITE_TAC[]) THEN
   (EXPAND_TAC "W2" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME `ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring)
        SUBSET L2`) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\m:1->num. if m one = d then ring_1 k else ring_0 (k:B ring)`;
    `\m:1->num. laurent_coeff (k:B ring) (&(m one) - &d)
        (Pj:((1->num)->B)#((1->num)->B)->bool)`] THEN
  ASM_REWRITE_TAC[]) THEN
   (CONJ_TAC THENL
   [EXISTS_TAC `(d:num) - i0` THEN REWRITE_TAC[COEFF] THEN
    SUBGOAL_THEN `(&((d:num) - i0) - &d):int = --(&i0)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN INT_ARITH_TAC; ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `laurent_embed (k:B ring)
        (\m:1->num. laurent_coeff k (&(m one) - &d)
            (Pj:((1->num)->B)#((1->num)->B)->bool)) =
      ring_mul (laurent_field k) Pj
        (laurent_embed k (\m:1->num. if m one = d then ring_1 k else ring_0 k))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; LRF_EMBED; FIELD_MUL_LINV;
                 RING_MUL_LID]]);
   (REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "nu" (MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN L2` ASSUME_TAC
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC) THENL
   [(ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_FORALL_THM; DE_MORGAN_THM; NOT_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN DISJ2_TAC) THEN
    (SUBGOAL_THEN `~((f:((1->num)->B)#((1->num)->B)->bool) =
                  ring_0 (laurent_field (k:B ring)))` ASSUME_TAC THENL
 [DISCH_TAC THEN
  UNDISCH_TAC `ring_mul (laurent_field (k:B ring))
     (f:((1->num)->B)#((1->num)->B)->bool) (laurent_embed k (y:(1->num)->B)) =
     laurent_embed k (x:(1->num)->B)` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; LRF_EMBED] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x = ring_0 (powser_ring (k:B ring) (:1))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism])
       THEN
    DISCH_THEN(MP_TAC o SPECL [`x:(1->num)->B`;
                               `ring_0 (powser_ring (k:B ring) (:1))`]) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[POWSER_RING_CLAUSES] THEN ASM_SIMP_TAC[LRF_EMBED];
    UNDISCH_TAC `~(coeff n0 (x:(1->num)->B) IN mx)` THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES; poly_0; poly_const; COEFF;
                    COND_ID] THEN
    EXPAND_TAC "mx" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[IN_SUBRING_0]];
  ALL_TAC]) THEN
    ((ASM_REWRITE_TAC[] THEN EXPAND_TAC "W2" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC) THENL
     [(MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]);
      (MAP_EVERY EXISTS_TAC [`y:(1->num)->B`; `x:(1->num)->B`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [EXISTS_TAC `n0:num` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      (SUBGOAL_THEN `laurent_embed (k:B ring) (x:(1->num)->B) =
    ring_mul (laurent_field k) (f:((1->num)->B)#((1->num)->B)->bool)
      (laurent_embed k (y:(1->num)->B))` SUBST1_TAC THENL
  [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN
                ring_carrier (laurent_field (k:B ring))` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`laurent_field (k:B ring)`;
                  `L2:(((1->num)->B)#((1->num)->B)->bool)->bool`]
                 SUBFIELD_OF_IMP_SUBSET) THEN
   ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; LRF_EMBED; FIELD_MUL_LINV;
               RING_MUL_LID])]);
    (DISCH_TAC THEN
  SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN
     {g | g IN (W2:(((1->num)->B)#((1->num)->B)->bool)->bool) /\
          (g = ring_0 (laurent_field (k:B ring)) \/
           ~(ring_inv (laurent_field k) g IN W2))}` MP_TAC THENL
  [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`x:(1->num)->B`; `y:(1->num)->B`] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]];
   SIMP_TAC[IN_ELIM_THM]])]]);;

the_interface := modcurve_gaussx1_saved_interface;;
