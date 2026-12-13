(* ========================================================================= *)
(* The trace machinery of the residue theorem, with no new constant.         *)
(*                                                                           *)
(* For l -> l' finite separable and a place v of l:                          *)
(* - the trace at a fibre modulo m_v^N (CURVE_TRACE_FIBRE_CONGRUENCE): if z  *)
(*   is in Q_w^(e_w N) at the places w over v outside a set ps of unramified *)
(*   rational places, and z = j(y w) modulo m_w^N at the places of ps, then  *)
(*   Tr z = sum of the y w modulo m_v^N; through idempotents at the fibre    *)
(*   (CURVE_FIBRE_IDEMPOTENT) and the trace of a rank-one idempotent         *)
(*   (ALGEBRA_TRACE_RANK_ONE_IDEMPOTENT), no completions;                    *)
(* - Euler's lemma (ALGEBRA_TRACE_EULER_LEMMA): for l' = l(y) finite         *)
(*   separable, f the minimal polynomial of y with coefficients in a subring *)
(*   r, the trace of z/f'(y) is in r for z in r[y] (through the embeddings   *)
(*   into an algebraic closure and Lagrange interpolation,                   *)
(*   FIELD_LAGRANGE_SUM, ALGEBRA_TRACE_POW_DIV_DERIV);                       *)
(* - over an algebraically closed k, the integral closure S of a place with  *)
(*   finite residue field is O_v[y] (CURVE_INTEGRAL_CLOSURE_MONOGENIC; the   *)
(*   _GEN form keeps ord_w(y - c_w) = 1 at every w over v);                  *)
(* - the trace of a regular differential is regular, in every                *)
(*   characteristic (CURVE_TRACE_DIFFERENTIAL_REGULAR): with S = O_v[y],     *)
(*   f'(y) dy = -c d(j p) with c in S (derivations extend along separable    *)
(*   extensions, DERIVATION_EXTEND_SEPARABLE; the differential of f(y) = 0,  *)
(*   DERIVATION_POLY_EXTEND_SUBRING), so g d(j p) regular over v gives g     *)
(*   f'(y) in S, and Euler's lemma gives Tr g in O_v.                        *)
(*                                                                           *)
(* As in curvetrace.ml and curvekahler.ml: w over v is !x. x IN              *)
(* ring_carrier l ==> (j x IN w <=> x IN v); e is ANT's ramification_index;  *)
(* g d(j p) is regular at w when its coefficient on d(curve_uniformizer l'   *)
(* w) is in w; the minimal polynomial is minimal_polynomial, with            *)
(* poly_deriv and poly_extend for f' and evaluation.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 27 theorems of this file are kept.  *)

needs "FLT/curvekahler.ml";;
needs "FLT/curvepoles.ml";;
needs "FLT/curvetrace.ml";;

(* ------------------------------------------------------------------------- *)
(* Euler's lemma                                                             *)
(* ------------------------------------------------------------------------- *)

(* Lagrange interpolation at n distinct points a_k of a field: for i < n the *)
(* sum of the a_k^i / prod_(k' <> k) (a_k - a_k') is 1 if i = n - 1 and 0    *)
(* otherwise (the X^(n-1) coefficient of the interpolation of X^i).          *)
let FIELD_LAGRANGE_SUM = prove
 (`!(m:A ring) (a:K->A) s i.
        field m /\ FINITE s /\
        (!k. k IN s ==> a k IN ring_carrier m) /\
        (!k k'. k IN s /\ k' IN s /\ a k = a k' ==> k = k') /\
        i < CARD s
        ==> ring_sum m s
             (\k. ring_div m (ring_pow m (a k) i)
                   (ring_product m (s DELETE k)
                      (\k'. ring_sub m (a k) (a k')))) =
            (if i = CARD s - 1 then ring_1 m else ring_0 m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain (m:A ring) /\ ~trivial_ring m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ABBREV_TAC `n = CARD(s:K->bool)` THEN
  ABBREV_TAC `d = \k:K. ring_product (m:A ring) (s DELETE k)
                          (\k'. ring_sub m ((a:K->A) k) (a k'))` THEN
  SUBGOAL_THEN
   `!k:K. k IN s ==> (d:K->A) k IN ring_carrier m /\ ~(d k = ring_0 m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:K` THEN DISCH_TAC THEN EXPAND_TAC "d" THEN
    REWRITE_TAC[RING_PRODUCT] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FINITE_DELETE; IN_DELETE] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `k':K` THEN
    ASM_CASES_TAC `(k':K) IN s` THEN ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (m:A ring) s
     (\k. ring_div m (ring_pow m (a k) i)
           (ring_product m (s DELETE k)
              (\k'. ring_sub m ((a:K->A) k) (a k')))) =
    ring_sum m s (\k. ring_div m (ring_pow m (a k) i) ((d:K->A) k))`
  SUBST1_TAC THENL [EXPAND_TAC "d" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `b = \k:K. ring_div (m:A ring) (ring_pow m ((a:K->A) k) i)
                          ((d:K->A) k)` THEN
  SUBGOAL_THEN
   `!k:K. k IN s
          ==> (b:K->A) k IN ring_carrier m /\
              ring_mul m (b k) (d k) = ring_pow m (a k) i`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:K` THEN DISCH_TAC THEN EXPAND_TAC "b" THEN
    ASM_SIMP_TAC[RING_DIV; RING_POW; ring_div; GSYM RING_MUL_ASSOC; RING_INV;
                 FIELD_MUL_LINV; RING_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \k:K. ring_product (poly_ring (m:A ring) (:1)) (s DELETE k)
               (\k'. poly_sub m (poly_var m one)
                       (poly_const m ((a:K->A) k')))` THEN
  SUBGOAL_THEN
   `!k:K. k IN s
          ==> (G:K->(1->num)->A) k IN ring_carrier (poly_ring m (:1)) /\
              monic m (G k) /\ poly_deg m (G k) = n - 1`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:K` THEN DISCH_TAC THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[RING_PRODUCT] THEN
    SUBGOAL_THEN
     `!k':K. k' IN s DELETE k
             ==> ring_polynomial (m:A ring)
                  (poly_sub m (poly_var m one) (poly_const m ((a:K->A) k'))) /\
                 monic m (poly_sub m (poly_var m one) (poly_const m (a k'))) /\
                 poly_deg m
                  (poly_sub m (poly_var m one) (poly_const m (a k'))) = 1`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                   RING_POLYNOMIAL_CONST; MONIC_X_MINUS_A; POLY_DEG_X_MINUS_A];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MONIC_POLY_PRODUCT; POLY_DEG_PRODUCT_MONIC; FINITE_DELETE]
        THEN
    ASM_SIMP_TAC[NSUM_CONST; FINITE_DELETE; CARD_DELETE; MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k c:K. k IN s /\ c IN s
            ==> poly_eval m ((G:K->(1->num)->A) k) (a c) =
                if k = c then (d:K->A) k else ring_0 m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN EXPAND_TAC "d" THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[POLY_EVAL_RING_PRODUCT; FINITE_DELETE;
                 POLY_X_MINUS_A_IN_CARRIER; IN_DELETE] THEN
    SUBGOAL_THEN
     `ring_product (m:A ring) (s DELETE k)
       (\k'. poly_eval m (poly_sub m (poly_var m one)
                           (poly_const m ((a:K->A) k'))) (a c)) =
      ring_product m (s DELETE k) (\k'. ring_sub m (a c) (a k'))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_DELETE] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                   POLY_EVAL_VAR; POLY_EVAL_CONST];
      ALL_TAC] THEN
    COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FINITE_DELETE; IN_DELETE] THEN
    EXISTS_TAC `c:K` THEN ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = ring_sum (poly_ring (m:A ring) (:1)) s
         (\k:K. poly_mul m (poly_const m ((b:K->A) k))
                  ((G:K->(1->num)->A) k))` THEN
  SUBGOAL_THEN
   `!k:K. k IN s
          ==> poly_mul (m:A ring) (poly_const m ((b:K->A) k))
                ((G:K->(1->num)->A) k) IN ring_carrier (poly_ring m (:1)) /\
              poly_deg m (poly_mul m (poly_const m (b k)) (G k)) <= n - 1`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:K` THEN DISCH_TAC THEN REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POLYNOMIAL_MUL THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL];
      DISCH_TAC THEN MATCH_MP_TAC POLY_DEG_CMUL_LE THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL; LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:(1->num)->A) IN ring_carrier (poly_ring m (:1)) /\
    poly_deg m P <= n - 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_SUM] THEN
    MATCH_MP_TAC POLY_DEG_RING_SUM_LE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:K. c IN s ==> poly_eval m (P:(1->num)->A) (a c) = ring_pow m (a c) i`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:K` THEN DISCH_TAC THEN EXPAND_TAC "P" THEN
    ASM_SIMP_TAC[POLY_EVAL_RING_SUM] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (m:A ring) s
       (\k:K. if k = c then ring_mul m ((b:K->A) c) ((d:K->A) c)
              else ring_0 m)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[POLY_EVAL_MUL; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL;
                   POLY_EVAL_CONST] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial (m:A ring) (P:(1->num)->A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:(1->num)->A) = poly_pow m (poly_var m one) i`
  ASSUME_TAC THENL
   [ABBREV_TAC
     `Q = ring_sub (poly_ring (m:A ring) (:1)) P
           (poly_pow m (poly_var m one) i)` THEN
    SUBGOAL_THEN `(Q:(1->num)->A) IN ring_carrier (poly_ring m (:1))`
    ASSUME_TAC THENL
     [EXPAND_TAC "Q" THEN MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        SIMP_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_VAR]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(Q:(1->num)->A) = ring_0 (poly_ring m (:1))` MP_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      ABBREV_TAC
       `R = {x | x IN ring_carrier m /\
                 poly_eval m (Q:(1->num)->A) x = ring_0 m}` THEN
      MP_TAC(ISPECL [`m:A ring`; `Q:(1->num)->A`] POLY_ROOT_BOUND) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `IMAGE (a:K->A) s SUBSET R` ASSUME_TAC THENL
       [EXPAND_TAC "R" THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `c:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        EXPAND_TAC "Q" THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
        ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
                     POLY_EVAL_POW; POLY_EVAL_VAR; RING_POW; RING_SUB_REFL];
        ALL_TAC] THEN
      SUBGOAL_THEN `CARD(IMAGE (a:K->A) s) = n` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`a:K->A`; `s:K->bool`] CARD_IMAGE_INJ) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `poly_deg m (Q:(1->num)->A) <= n - 1` ASSUME_TAC THENL
       [EXPAND_TAC "Q" THEN MATCH_MP_TAC POLY_DEG_RING_SUB_LE THEN
        ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL; POLY_DEG_VAR_POW;
                        GSYM TRIVIAL_RING_10] THEN
        SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`IMAGE (a:K->A) s`; `R:A->bool`] CARD_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      EXPAND_TAC "Q" THEN
      SUBGOAL_THEN
       `poly_pow (m:A ring) (poly_var m one) i IN
        ring_carrier (poly_ring m (:1))`
      ASSUME_TAC THENL
       [SIMP_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_VAR];
        ASM_SIMP_TAC[RING_SUB_EQ_0]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `coeff (n - 1) (P:(1->num)->A) = ring_sum m s (b:K->A)`
  MP_TAC THENL
   [EXPAND_TAC "P" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_SUM o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POLYNOMIAL]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COEFF_POLY_LMUL; RING_POLYNOMIAL_IMP_POWERSERIES;
                 RING_POLYNOMIAL] THEN
    SUBGOAL_THEN `coeff (n - 1) ((G:K->(1->num)->A) k) = ring_1 m`
    SUBST1_TAC THENL [ASM_SMT_TAC[monic]; ASM_SIMP_TAC[RING_MUL_RID]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[COEFF_POLY_VARPOW] THEN
    REWRITE_TAC[ARITH_RULE `(n:num) - 1 = i <=> i = n - 1`]]);;

(* An extension s of g along j evaluates poly_extend at y as the image       *)
(* polynomial g o p at s(y).                                                 *)
let RING_HOMOMORPHISM_EXTENSION_POLY_EXTEND = prove
 (`!(l:B ring) (l':C ring) (m:D ring) (j:B->C) (g:B->D) s p y.
        ring_homomorphism (l,l') j /\
        s IN ring_homomorphism_extensions (l,l',m) (j,g) /\
        p IN ring_carrier (poly_ring l (:1)) /\ y IN ring_carrier l'
        ==> s (poly_extend (l,l') j (\u. y) p) = poly_eval m (g o p) (s y)`,
  REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval] THEN
  MP_TAC(ISPECL [`l':C ring`; `m:D ring`; `y:C`; `s:C->D`;
                 `(j:B->C) o (p:(1->num)->B)`] POLY_EVAL_HOMOMORPHIC_IMAGE)
                     THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_RING_POLYNOMIAL_CARRIER_COMPOSE];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  X_GEN_TAC `i:1->num` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC POLY_MONOMIAL_IN_CARRIER THEN EXISTS_TAC `(:1)` THEN
  ASM_REWRITE_TAC[]);;

(* Euler's dual basis: for l' = l(y) finite separable over l, with f the     *)
(* minimal polynomial of y and n = deg f, Tr(y^i / f'(y)) is 1 for i = n - 1 *)
(* and 0 for i < n - 1 (embeddings into an algebraic closure, Lagrange).     *)
let ALGEBRA_TRACE_POW_DIV_DERIV = prove
 (`!(l:B ring) (l':C ring) (j:B->C) y i.
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        y IN ring_carrier l' /\
        (!x. x IN ring_carrier l'
             ==> x IN ring_carrier
                  (subfield_generated l'
                    (y INSERT IMAGE j (ring_carrier l)))) /\
        i < poly_deg l (minimal_polynomial (l,l') j y)
        ==> algebra_trace (l,l') j
             (ring_div l' (ring_pow l' y i)
               (poly_extend (l,l') j (\u. y)
                 (poly_deriv l (minimal_polynomial (l,l') j y)))) =
            (if i = poly_deg l (minimal_polynomial (l,l') j y) - 1
             then ring_1 l else ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `algebraic_over (l,l') (j:B->C) y` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated l' (y INSERT IMAGE (j:B->C) (ring_carrier l)) = l'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l':C ring`; `y INSERT IMAGE (j:B->C) (ring_carrier l)`]
      SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED) THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated l'
        (y INSERT IMAGE (j:B->C) (ring_carrier l))) = ring_carrier l'`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
      ASM_REWRITE_TAC[SUBSET];
      REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `y:C`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `f = minimal_polynomial (l,l') (j:B->C) y` THEN
  ABBREV_TAC `n = poly_deg l (f:(1->num)->B)` THEN
  MP_TAC(ISPEC `l:B ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:(B#num)ring`; `g:B->B#num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (m:(B#num)ring) /\ ring_monomorphism (l,m) (g:B->B#num) /\
    ring_homomorphism (l,m) g`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC
   `E = ring_homomorphism_extensions (l,l',m) ((j:B->C),(g:B->B#num))` THEN
  SUBGOAL_THEN `(E:(C->B#num)->bool) HAS_SIZE n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `g:B->B#num`; `l:B ring`; `l':C ring`;
                   `m:(B#num)ring`] HAS_SIZE_SEPARABLE_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`]
      SEPARABLE_DEGREE_EQ_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `y:C`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s:C->B#num. s IN E ==> ring_homomorphism (l',m) s`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s:C->B#num. s IN E ==> s y IN ring_carrier m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!s t:C->B#num. s IN E /\ t IN E /\ s y = t y ==> s = t`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `g:B->B#num`; `l:B ring`; `l':C ring`;
                   `m:(B#num)ring`; `y:C`]
      RING_HOMOMORPHISM_EXTENSIONS_SIMPLE_EQ) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:B->B#num) o (f:(1->num)->B) =
    ring_product (poly_ring m (:1)) E
     (\s:C->B#num. poly_sub m (poly_var m one) (poly_const m (s y)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `g:B->B#num`; `l:B ring`; `l':C ring`;
                   `m:(B#num)ring`; `y:C`] MINIMAL_POLYNOMIAL_EMBEDDINGS) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`]
      INSEPARABLE_DEGREE_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
    X_GEN_TAC `s:C->B#num` THEN DISCH_TAC THEN REWRITE_TAC[ONE; POLY_POW] THEN
    MATCH_MP_TAC POLY_MUL_RID THEN
    MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:C->B#num.
      s IN E
      ==> s (poly_extend (l,l') (j:B->C) (\u. y) (poly_deriv l f)) =
          ring_product m (E DELETE s) (\t. ring_sub m (s y) (t y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C->B#num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `m:(B#num)ring`; `j:B->C`;
                   `g:B->B#num`; `s:C->B#num`; `poly_deriv l (f:(1->num)->B)`;
                   `y:C`] RING_HOMOMORPHISM_EXTENSION_POLY_EXTEND) THEN
    ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `m:(B#num)ring`; `g:B->B#num`;
                   `f:(1->num)->B`] POLY_DERIV_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(BETA_RULE(ISPECL [`m:(B#num)ring`; `\t:C->B#num. t y`;
                             `E:(C->B#num)->bool`; `s:C->B#num`]
      POLY_EVAL_DERIV_RING_PRODUCT_X_MINUS)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[HAS_SIZE];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  SUBGOAL_THEN
   `poly_extend (l,l') (j:B->C) (\u. y) (poly_deriv l f) IN ring_carrier l'`
  ASSUME_TAC THENL [REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
  ABBREV_TAC `d = poly_extend (l,l') (j:B->C) (\u. y) (poly_deriv l f)` THEN
  SUBGOAL_THEN
   `(g:B->B#num)
      (algebra_trace (l,l') (j:B->C) (ring_div l' (ring_pow l' y i) d)) =
    (if i = n - 1 then ring_1 m else ring_0 m)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum m E
       (\s:C->B#num. ring_div m (ring_pow m (s y) i)
                       (ring_product m (E DELETE s)
                          (\t. ring_sub m (s y) (t y))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`j:B->C`; `g:B->B#num`; `l:B ring`; `l':C ring`;
                     `m:(B#num)ring`; `ring_div l' (ring_pow l' y i) (d:C)`]
        ALGEBRA_TRACE_NORM_EMBEDDINGS_SEPARABLE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV; RING_POW]; ALL_TAC] THEN
      REWRITE_TAC[ASSUME
       `ring_homomorphism_extensions (l,l',m) ((j:B->C),(g:B->B#num)) =
        E`] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:C->B#num` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_homomorphism (l',m) (s:C->B#num)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l':C ring`; `m:(B#num)ring`; `s:C->B#num`]
        FIELD_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`ring_pow l' (y:C) i`; `d:C`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`l':C ring`; `m:(B#num)ring`; `s:C->B#num`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`y:C`; `i:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`m:(B#num)ring`; `\t:C->B#num. t y`;
                     `E:(C->B#num)->bool`; `i:num`] FIELD_LAGRANGE_SUM) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBST1_TAC(ASSUME `CARD(E:(C->B#num)->bool) = n`) THEN
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:B->B#num) (if i = n - 1 then ring_1 l else ring_0 l) =
    (if i = n - 1 then ring_1 m else ring_0 m)`
  ASSUME_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1; MATCH_MP_TAC RING_HOMOMORPHISM_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_monomorphism (l,m) (g:B->B#num)` THEN
  REWRITE_TAC[ring_monomorphism] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

(* Euler's lemma: for l' = l(y) finite separable over l, with the minimal    *)
(* polynomial f of y over l having its coefficients in a subring r, the      *)
(* trace of z/f'(y) lies in r for every z in r[y]                            *)
let ALGEBRA_TRACE_EULER_LEMMA = prove
 (`!(l:B ring) (l':C ring) (j:B->C) r y z.
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        r subring_of l /\ y IN ring_carrier l' /\
        (!x. x IN ring_carrier l'
             ==> x IN ring_carrier
                  (subfield_generated l'
                    (y INSERT IMAGE j (ring_carrier l)))) /\
        (!n. coeff n (minimal_polynomial (l,l') j y) IN r) /\
        z IN ring_carrier(subring_generated l' (y INSERT IMAGE j r))
        ==> algebra_trace (l,l') j
             (ring_div l' z
               (poly_extend (l,l') j (\u. y)
                 (poly_deriv l (minimal_polynomial (l,l') j y)))) IN r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `y:C`]
    ALGEBRA_TRACE_POW_DIV_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `algebraic_over (l,l') (j:B->C) y` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `y:C`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `f = minimal_polynomial (l,l') (j:B->C) y` THEN
  ABBREV_TAC `n = poly_deg l (f:(1->num)->B)` THEN
  SUBGOAL_THEN
   `poly_extend (l,l') (j:B->C) (\u. y) (poly_deriv l f) IN ring_carrier l'`
  ASSUME_TAC THENL [REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
  ABBREV_TAC `d = poly_extend (l,l') (j:B->C) (\u. y) (poly_deriv l f)` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    MP_TAC(ISPECL [`l:B ring`; `(:1)`; `f:(1->num)->B`]
      POLY_DEG_EQ_0_UNIT) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ring_irreducible (poly_ring l (:1)) (f:(1->num)->B)` THEN
    REWRITE_TAC[ring_irreducible] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (subring_generated l r,l') (j:B->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `subring_generated l (r:B->bool)`; `l':C ring`;
                 `y:C`] IMAGE_POLY_EXTEND_1) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               POLY_EXTEND_FROM_SUBRING_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPEC `z:C` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->B`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_polynomial (subring_generated l r) (f:(1->num)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POLYNOMIAL_SUBRING_COEFF THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_POLYNOMIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (r:B->bool)`; `p:(1->num)->B`;
                 `f:(1->num)->B`] POLY_DIVISION_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL; POLY_DEG_SUBRING_GENERATED] THEN
    SUBGOAL_THEN
     `coeff n (f:(1->num)->B) = ring_1 (subring_generated l r)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 SUBRING_GENERATED))] THEN
      ASM_SMT_TAC[monic];
      REWRITE_TAC[RING_UNIT_1]];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_DEG_SUBRING_GENERATED] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->B` (X_CHOOSE_THEN `t:(1->num)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dj") ASSUME_TAC))))) THEN
  SUBGOAL_THEN `poly_deg l (t:(1->num)->B) < n` ASSUME_TAC THENL
   [REMOVE_THEN "dj" STRIP_ASSUME_TAC THEN
    ASM_REWRITE_TAC[POLY_SUBRING_GENERATED_CLAUSES; POLY_RING_CLAUSES;
                    POLY_DEG_0] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(1->num)->B) IN ring_carrier (poly_ring (subring_generated l r) (:1))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (subring_generated l r) (:1),l')
      (poly_extend (l,l') (j:B->C) (\v. y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (r:B->bool)`; `l':C ring`; `(:1)`;
                   `j:B->C`; `\v:1. (y:C)`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (l,l') (j:B->C) (\v:1. y) (p:(1->num)->B) =
    poly_extend (l,l') j (\v:1. y) (t:(1->num)->B)`
  SUBST1_TAC THENL
   [EXPAND_TAC "p" THEN
    (let th = ASSUME
       `ring_homomorphism (poly_ring (subring_generated l r) (:1),l')
          (poly_extend (l,l') (j:B->C) (\v. y))` in
     ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                  MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL;
                  RING_MUL_RZERO; RING_ADD_LZERO; POLY_EXTEND]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:(1->num)->B) IN ring_carrier (poly_ring l (:1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `r:B->bool`; `(:1)`]
      RING_CARRIER_POLY_SUBRING_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (t:(1->num)->B) IN r` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (r:B->bool)`; `t:(1->num)->B`;
                   `i:num`] COEFF_IN_CARRIER_ALT) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `\v:1. (y:C)`;
                 `t:(1->num)->B`] POLY_EXTEND_UNIVARIATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ring_div] THEN RULE_ASSUM_TAC(REWRITE_RULE[ring_div]) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`j:B->C`; `l:B ring`; `l':C ring`; `0..poly_deg l (t:(1->num)->B)`;
    `\i. coeff i (t:(1->num)->B)`; `\i. ring_pow l' (y:C) i`;
    `ring_inv l' (d:C)`] ALGEBRA_TRACE_LINCOMB_MUL)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_POW; RING_INV; COEFF_IN_CARRIER_ALT;
                 RING_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i:num) < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; COEFF_IN_CARRIER_ALT;
               RING_POLYNOMIAL; IN_SUBRING_0]);;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas: divisibility and traces of rank-one idempotents           *)
(* ------------------------------------------------------------------------- *)

(* Divisibility is closed under ring sums (RING_DIVIDES_RING_SUM_GEN of      *)
(* FLT/wittvectors.ml).                                                      *)
let RING_DIVIDES_RING_SUM_FINITE = prove
 (`!r d (f:K->A) s.
        d IN ring_carrier r /\ (!i. i IN s ==> ring_divides r d (f i))
        ==> ring_divides r d (ring_sum r s f)`,
  (* Library/ringtheory.ml *)
  MATCH_ACCEPT_TAC RING_DIVIDES_SUM);;

(* The trace of a rank-one idempotent modulo a principal ideal: if s is free *)
(* over k (any rings), h(b) divides u u - u, each y u is congruent modulo    *)
(* h(b) to some h(c) u, and h(b) dividing h(c) u forces b to divide c, then  *)
(* b divides Tr(u) - 1.                                                      *)
let ALGEBRA_TRACE_RANK_ONE_IDEMPOTENT = prove
 (`!(h:A->B) k s n g b u.
        ring_homomorphism(k,s) h /\ free_basis (k,s) h n g /\
        b IN ring_carrier k /\ u IN ring_carrier s /\
        ring_divides s (h b) (ring_sub s (ring_mul s u u) u) /\
        (!y. y IN ring_carrier s
             ==> ?c. c IN ring_carrier k /\
                     ring_divides s (h b)
                      (ring_sub s (ring_mul s y u) (ring_mul s (h c) u))) /\
        (!c. c IN ring_carrier k /\ ring_divides s (h b) (ring_mul s (h c) u)
             ==> ring_divides k b c)
        ==> ring_divides k b
             (ring_sub k (algebra_trace (k,s) h u) (ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "fa" o check (fun th -> is_forall(concl th) &&
    not(can (find_term is_exists) (concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term is_exists) (concl th))) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `cf:B->A` (LABEL_TAC "cf")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier s`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x i. x IN ring_carrier s /\ ring_divides s ((h:A->B) b) x /\ i < n
          ==> ring_divides k b (basis_coordinates (k,s) h n g x i)`
  (LABEL_TAC "co") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `n:num`; `g:num->B`;
                   `b:A`; `basis_coordinates (k,s) (h:A->B) n g x`]
      FREE_BASIS_RING_DIVIDES) THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER; BASIS_COORDINATES_EXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (cf:B->A)((g:num->B) i) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> (h:A->B)((cf:B->A)((g:num->B) i)) IN ring_carrier s`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_mul s ((h:A->B)((cf:B->A)((g:num->B) i))) u IN
            ring_carrier s /\
            ring_mul s (g i) u IN ring_carrier s /\
            ring_sub s (ring_mul s (g i) u) (ring_mul s (h(cf(g i))) u) IN
            ring_carrier s`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_divides s ((h:A->B) b)
             (ring_sub s (ring_mul s ((g:num->B) i) u)
                         (ring_mul s (h((cf:B->A)(g i))) u))`
  (LABEL_TAC "dd") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c = basis_coordinates (k,s) (h:A->B) n g u` THEN
  SUBGOAL_THEN `!i. (c:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN GEN_TAC THEN
    MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum s {i | i < n} (\i. ring_mul s ((h:A->B)((c:num->A) i)) (g i)) = u`
  (LABEL_TAC "exp") THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC BASIS_COORDINATES_EXPAND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `s:B ring`; `n:num`; `g:num->B`; `u:B`]
    ALGEBRA_TRACE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[mul_matrix] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> basis_coordinates (k,s) (h:A->B) n g (ring_mul s u (g i)) i =
            ring_add k (ring_mul k ((cf:B->A)(g i)) ((c:num->A) i))
             (basis_coordinates (k,s) h n g
               (ring_sub s (ring_mul s (g i) u) (ring_mul s (h(cf(g i))) u))
               i)`
  (LABEL_TAC "tw") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul s u ((g:num->B) i) =
      ring_add s (ring_mul s ((h:A->B)((cf:B->A)(g i))) u)
       (ring_sub s (ring_mul s (g i) u) (ring_mul s (h(cf(g i))) u))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul r u g =
        ring_add r (ring_mul r a u)
         (ring_sub r (ring_mul r g u) (ring_mul r a (u:B)))`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_ADD; BASIS_COORDINATES_LMUL; RING_MUL;
                 RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k {i | i < n}
     (\i. basis_coordinates (k,s) (h:A->B) n g (ring_mul s u (g i)) i) =
    ring_add k
     (ring_sum k {i | i < n}
       (\i. ring_mul k ((cf:B->A)(g i)) ((c:num->A) i)))
     (ring_sum k {i | i < n}
       (\i. basis_coordinates (k,s) h n g
             (ring_sub s (ring_mul s (g i) u) (ring_mul s (h(cf(g i))) u))
             i))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k {i | i < n}
       (\i. ring_add k (ring_mul k ((cf:B->A)(g i)) ((c:num->A) i))
             (basis_coordinates (k,s) (h:A->B) n g
               (ring_sub s (ring_mul s (g i) u) (ring_mul s (h(cf(g i))) u))
               i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "tw" (fun th -> SIMP_TAC[th]);
      MATCH_MP_TAC RING_SUM_ADD THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL;
                   BASIS_COORDINATES_IN_CARRIER]];
    ALL_TAC] THEN
  ABBREV_TAC
   `tt = ring_sum k {i | i < n}
          (\i. ring_mul k ((cf:B->A)((g:num->B) i)) ((c:num->A) i))` THEN
  SUBGOAL_THEN `(tt:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "tt" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides k b
     (ring_sum k {i | i < n}
       (\i. basis_coordinates (k,s) (h:A->B) n g
             (ring_sub s (ring_mul s ((g:num->B) i) u)
                         (ring_mul s (h((cf:B->A)(g i))) u)) i))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_RING_SUM_FINITE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "co" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (h:A->B)((c:num->A) i) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) b IN ring_carrier s /\ (h:A->B) tt IN ring_carrier s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides s ((h:A->B) b)
     (ring_sub s (ring_mul s u u) (ring_mul s (h tt) u))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub s (ring_mul s u u) (ring_mul s ((h:A->B) tt) u) =
      ring_sum s {i | i < n}
       (\i. ring_mul s (h((c:num->A) i))
              (ring_sub s (ring_mul s ((g:num->B) i) u)
                          (ring_mul s (h((cf:B->A)(g i))) u)))`
    SUBST1_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_DIVIDES_RING_SUM_FINITE THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_DIVIDES_LMUL THEN
      ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN
     `ring_mul s u u =
      ring_sum s {i | i < n}
       (\i. ring_mul s (ring_mul s ((h:A->B)((c:num->A) i)) ((g:num->B) i))
                       u)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`s:B ring`;
                     `\i. ring_mul s ((h:A->B)((c:num->A) i)) ((g:num->B) i)`;
                     `u:B`; `{i:num | i < n}`] RING_SUM_RMUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "exp" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul s ((h:A->B) tt) u =
      ring_sum s {i | i < n}
       (\i. ring_mul s (ring_mul s (h((cf:B->A)((g:num->B) i)))
                                   (h((c:num->A) i))) u)`
    SUBST1_TAC THENL
     [EXPAND_TAC "tt" THEN
      MP_TAC(BETA_RULE(ISPECL
       [`k:A ring`; `s:B ring`; `h:A->B`; `{i:num | i < n}`;
        `\i. (cf:B->A)((g:num->B) i)`; `c:num->A`]
       RING_HOMOMORPHISM_SUM_MUL)) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`s:B ring`;
                     `\i. ring_mul s ((h:A->B)((cf:B->A)((g:num->B) i)))
                                     (h((c:num->A) i))`;
                     `u:B`; `{i:num | i < n}`] RING_SUM_RMUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum s {i | i < n}
       (\i. ring_sub s
             (ring_mul s (ring_mul s ((h:A->B)((c:num->A) i)) ((g:num->B) i))
                         u)
             (ring_mul s (ring_mul s (h((cf:B->A)(g i))) (h(c i))) u))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUB THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_mul r (ring_mul r a y) u)
                   (ring_mul r (ring_mul r f a) u) =
        ring_mul r a (ring_sub r (ring_mul r y u) (ring_mul r f (u:B)))`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides (k:A ring) b (ring_sub k tt (ring_1 k))`
  ASSUME_TAC THENL
   [USE_THEN "fa" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    SUBGOAL_THEN
     `ring_mul s ((h:A->B)(ring_sub k tt (ring_1 k))) u =
      ring_sub s (ring_sub s (ring_mul s u u) u)
                 (ring_sub s (ring_mul s u u) (ring_mul s (h tt) u))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                                         RING_1]) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_sub r t (ring_1 r)) u =
        ring_sub r (ring_sub r (ring_mul r u u) u)
                   (ring_sub r (ring_mul r u u) (ring_mul r t (u:B)))`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:A. d IN ring_carrier k
          ==> ring_sub k (ring_add k tt d) (ring_1 k) =
              ring_add k (ring_sub k tt (ring_1 k)) d`
  (fun th -> SIMP_TAC[th; RING_SUM]) THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r (ring_add r t d) (ring_1 r) =
      ring_add r (ring_sub r t (ring_1 r)) (d:A)`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility by orders at a place and at a fibre                          *)
(* ------------------------------------------------------------------------- *)

(* Divisibility by q in the valuation ring of a place, by orders.            *)
let CURVE_PLACE_RING_DIVIDES = prove
 (`!k l (h:A->B) w q c.
        curve_place (k,l) h w /\
        q IN ring_carrier l /\ ~(q = ring_0 l) /\ &0 <= curve_ord l w q /\
        c IN ring_carrier l
        ==> (ring_divides (subring_generated l w) q c <=>
             c = ring_0 l \/ curve_ord l w q <= curve_ord l w c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(q:B) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `q:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_divides; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_CASES_TAC `c:B = ring_0 l` THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `ring_0 l:B` THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ ~(x = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
      DISCH_TAC THEN UNDISCH_TAC `~(c:B = ring_0 l)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `q:B`;
                   `x:B`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_inv l q IN ring_carrier l /\ ~(ring_inv l q:B = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:B`;
                   `ring_inv l q:B`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `q:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul l c (ring_inv l q):B` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_mul l c (ring_inv l q):B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_INT_ARITH_TAC;
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul r q i = ring_1 r ==> c = ring_mul r q (ring_mul r c (i:B))`))
      THEN ASM_SIMP_TAC[FIELD_MUL_RINV]]]);;

(* For q of order N at v, j q divides z in the integral closure S of v iff z *)
(* has order at least e_w N at every place w over v.                         *)
let CURVE_FIBRE_RING_DIVIDES = prove
 (`!k l l' (h:A->B) (j:B->C) v q N z.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v /\
        q IN ring_carrier l /\ ~(q = ring_0 l) /\ curve_ord l v q = &N /\
        z IN ring_carrier l'
        ==> (ring_divides
              (subring_generated l'
                {x | integral_element (subring_generated l v,l') j x})
              (j q) z <=>
             !w. curve_place (k,l') (j o h) w /\
                 (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
                 ==> z = ring_0 l' \/
                     &(ramification_index
                        (subring_generated l v,subring_generated l' w) j
                        {u | u IN w /\
                             (u = ring_0 l' \/ ~(ring_inv l' u IN w))} *
                       N) <= curve_ord l' w z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `field (l':C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q:B) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `q:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) q IN ring_carrier l' /\ ~(j q = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `q:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `Sc = {x | integral_element (subring_generated l v,l') (j:B->C) x}` THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> Sc SUBSET w /\
            curve_ord l' w (j q) =
            &(ramification_index
               (subring_generated l v,subring_generated l' w) j
               {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))} *
              N)`
  (LABEL_TAC "w") THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j:B->C`; `v:B->bool`; `w:C->bool`]
        CURVE_PLACE_CENTRE) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j:B->C`; `v:B->bool`; `w:C->bool`; `q:B`]
        CURVE_ORD_RESTRICT) THEN
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_divides; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_CASES_TAC `z = ring_0 (l':C ring)` THEN ASM_REWRITE_TAC[] THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_0 THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_0 l':C` THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
      MATCH_MP_TAC IN_SUBRING_0 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN Sc ==> x IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)) THEN
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "w" (MP_TAC o SPEC `w:C->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier l' /\ ~(y = ring_0 l') /\ y IN w`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~(z = ring_0 (l':C ring))` THEN
        ASM_SIMP_TAC[RING_MUL_RZERO];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `(j:B->C) q`; `y:C`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `y:C`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(INT_ARITH `!a b:int. &0 <= b ==> a <= a + b`) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_inv l' ((j:B->C) q) IN ring_carrier l' /\
      ~(ring_inv l' (j q) = ring_0 l')`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
          (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
          ==> &0 <= curve_ord l' w (z:C) /\
              &0 <= curve_ord l' w (ring_mul l' z (ring_inv l' (j q)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool`) THEN
      REMOVE_THEN "w" (MP_TAC o SPEC `w:C->bool`) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `z:C`; `ring_inv l' ((j:B->C) q)`]
        CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `(j:B->C) q`] CURVE_ORD_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(INT_ARITH
       `!a c:int. &0 <= a /\ a <= c ==> &0 <= c /\ &0 <= c + --a`) THEN
      ASM_REWRITE_TAC[INT_POS];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `v:B->bool`; `z:C`] CURVE_INTEGRAL_CLOSURE_OF_ORD_GEN)
                         THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul l' z (ring_inv l' ((j:B->C) q))` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                     `v:B->bool`; `ring_mul l' z (ring_inv l' ((j:B->C) q))`]
        CURVE_INTEGRAL_CLOSURE_OF_ORD_GEN) THEN
      ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul r q i = ring_1 r ==> c = ring_mul r q (ring_mul r c (i:C))`))
      THEN ASM_SIMP_TAC[FIELD_MUL_RINV]]]);;

(* Zero or of order at least m at a place means in its valuation ring.       *)
let CURVE_PLACE_MEM_NEAR = prove
 (`!k l (h:A->B) w (m:num) x.
        curve_place (k,l) h w /\ x IN ring_carrier l /\
        (x = ring_0 l \/ &m <= curve_ord l w x)
        ==> x IN w`,
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[CURVE_PLACE_IMP];
    MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INT_POS; INT_LE_TRANS]]);;

(* An element in every place over v is integral over v.                      *)
let CURVE_INTEGRAL_OF_MEM = prove
 (`!k l l' (h:A->B) (j:B->C) v f.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ f IN ring_carrier l' /\
        (!w. curve_place (k,l') (j o h) w /\
             (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
             ==> f IN w)
        ==> f IN {x | integral_element (subring_generated l v,l') j x}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  ASM_CASES_TAC `f:C = ring_0 l'` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC IN_SUBRING_0 THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
      CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`]
      CURVE_INTEGRAL_CLOSURE_OF_ORD_GEN) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `f:C`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Approximation and idempotents at the fibre                                *)
(* ------------------------------------------------------------------------- *)

(* At a rational place w over v where j p has order 1 (p in v), every y in w *)
(* is congruent to some j a with a in v modulo the d-th power of m_w.        *)
let CURVE_UNRAMIFIED_FIBRE_APPROX = prove
 (`!k l l' (h:A->B) (j:B->C) v w p y d.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
        curve_place_degree (k,l') (j o h) w = 1 /\
        p IN v /\ curve_ord l' w (j p) = &1 /\ y IN w
        ==> ?a. a IN v /\
                (ring_sub l' y (j a) = ring_0 l' \/
                 &d <= curve_ord l' w (ring_sub l' y (j a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (l':C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:C->bool) SUBSET ring_carrier l' /\ ring_0 l' IN w`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:B) IN ring_carrier l /\ (j:B->C) p IN ring_carrier l' /\
    (y:C) IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~((j:B->C) p = ring_0 l')` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l' w ((j:B->C) p) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l' w)
     {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`] CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`d:num`,`d:num`) THEN INDUCT_TAC THENL
   [EXISTS_TAC `ring_0 l:B` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `y:C`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_CASES_TAC `ring_sub l' y ((j:B->C) a) = ring_0 l'` THEN
  ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ABBREV_TAC `r = ring_sub l' y ((j:B->C) a)` THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier l /\ (r:C) IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    ASM_SMT_TAC[SUBSET; RING_SUB; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l' ((j:B->C) p) d IN ring_carrier l' /\
    ~(ring_pow l' (j p) d = ring_0 l') /\
    curve_ord l' w (ring_pow l' (j p) d) = &d`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `(j:B->C) p`; `d:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_mul l' r (ring_inv l' (ring_pow l' ((j:B->C) p) d))`
      THEN
  SUBGOAL_THEN
   `(u:C) IN ring_carrier l' /\ u IN w /\
    ring_mul l' u (ring_pow l' ((j:B->C) p) d) = r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV];
      ALL_TAC;
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID]] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`;
                   `ring_mul l' r (ring_inv l' (ring_pow l' ((j:B->C) p) d))`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `r:C`;
                   `ring_inv l' (ring_pow l' ((j:B->C) p) d)`]
      CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `ring_pow l' ((j:B->C) p) d`]
      CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    DISCH_THEN(K ALL_TAC) THEN DISCH_THEN SUBST1_TAC THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`;
                 `{u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}`;
                 `u:C`] CURVE_EVAL_IN_IDEAL) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
  ABBREV_TAC `c0 = curve_eval (k,l') ((j:B->C) o (h:A->B)) w u` THEN
  SUBGOAL_THEN `(c0:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) c0 IN v /\ h c0 IN ring_carrier l /\
    (j:B->C) (h c0) IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' u ((j:B->C) ((h:A->B) c0)) = ring_0 l' \/
    &1 <= curve_ord l' w (ring_sub l' u (j (h c0)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_APPROX_NEAR_SUB_SYM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_APPROX_NEAR_IDEAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_add l a (ring_mul l ((h:A->B) c0) (ring_pow l p d))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' y
     ((j:B->C) (ring_add l a (ring_mul l ((h:A->B) c0) (ring_pow l p d)))) =
    ring_mul l' (ring_sub l' u (j (h c0))) (ring_pow l' (j p) d)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                                       MATCH_MP RING_HOMOMORPHISM_MUL th;
                                       MATCH_MP RING_HOMOMORPHISM_POW th;
                                       RING_MUL; RING_POW]) THEN
    UNDISCH_TAC
     `ring_mul l' u (ring_pow l' ((j:B->C) p) d) = r` THEN
    EXPAND_TAC "r" THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r u t = ring_sub r y a
      ==> ring_sub r y (ring_add r a (ring_mul r c t)) =
          ring_mul r (ring_sub r u c) (t:C)`) THEN
    ASM_SIMP_TAC[RING_POW] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
  EXISTS_TAC `&1 + &d:int` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH `&d + &1:int <= &1 + &d`] THEN
  MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW; INT_LE_REFL]);;

(* An idempotent at w0 modulo the fibre ideal: e is congruent to 1 modulo    *)
(* m_w0^(e_w0 N) and has order at least e_w N at the other places w over v.  *)
let CURVE_FIBRE_IDEMPOTENT = prove
 (`!k l l' (h:A->B) (j:B->C) v w0 N.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w0 /\
        (!x. x IN ring_carrier l ==> (j x IN w0 <=> x IN v))
        ==> ?e. e IN ring_carrier l' /\
                (ring_sub l' e (ring_1 l') = ring_0 l' \/
                 &(ramification_index
                    (subring_generated l v,subring_generated l' w0) j
                    {u | u IN w0 /\
                         (u = ring_0 l' \/ ~(ring_inv l' u IN w0))} *
                   N) <= curve_ord l' w0 (ring_sub l' e (ring_1 l'))) /\
                (!w. curve_place (k,l') (j o h) w /\
                     (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
                     ~(w = w0)
                     ==> e = ring_0 l' \/
                         &(ramification_index
                            (subring_generated l v,subring_generated l' w) j
                            {u | u IN w /\
                                 (u = ring_0 l' \/ ~(ring_inv l' u IN w))} *
                           N) <= curve_ord l' w e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_TRANS; FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
    `{w:C->bool | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
                  !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}`;
    `\w:C->bool. if w = w0 then ring_1 l' else ring_0 (l':C ring)`;
    `\w:C->bool. --(&(ramification_index
                       (subring_generated l v,subring_generated l' w)
                       (j:B->C)
                       {u:C | u IN w /\
                              (u = ring_0 l' \/ ~(ring_inv l' u IN w))} *
                      N):int)`]
   CURVE_PLACES_APPROX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT_FIBER_FINITE THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:C` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ap"))) THEN
  EXISTS_TAC `e:C` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REMOVE_THEN "ap" (MP_TAC o SPEC `w0:C->bool`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; INT_NEG_NEG];
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "ap" (MP_TAC o SPEC `w:C->bool`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; INT_NEG_NEG] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO]]);;

(* The trace of such an idempotent at an unramified rational place w0 over v *)
(* is 1 modulo m_v^N.                                                        *)
let CURVE_TRACE_FIBRE_IDEMPOTENT = prove
 (`!k l l' (h:A->B) (j:B->C) v w0 N e.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v /\
        curve_place (k,l') (j o h) w0 /\
        (!x. x IN ring_carrier l ==> (j x IN w0 <=> x IN v)) /\
        curve_place_degree (k,l') (j o h) w0 = 1 /\
        ramification_index (subring_generated l v,subring_generated l' w0) j
         {u | u IN w0 /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w0))} = 1 /\
        1 <= N /\ e IN ring_carrier l' /\
        (ring_sub l' e (ring_1 l') = ring_0 l' \/
         &N <= curve_ord l' w0 (ring_sub l' e (ring_1 l'))) /\
        (!w. curve_place (k,l') (j o h) w /\
             (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
             ~(w = w0)
             ==> e = ring_0 l' \/
                 &(ramification_index
                    (subring_generated l v,subring_generated l' w) j
                    {u | u IN w /\
                         (u = ring_0 l' \/ ~(ring_inv l' u IN w))} *
                   N) <= curve_ord l' w e)
        ==> ring_sub l (algebra_trace (l,l') j e) (ring_1 l) = ring_0 l \/
            &N <= curve_ord l v
                   (ring_sub l (algebra_trace (l,l') j e) (ring_1 l))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(LABEL_TAC "eo" o check (fun th -> is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:C->bool`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (l':C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(w0:C->bool) SUBSET ring_carrier l' /\ w0 subring_of l' /\
    ring_1 l' IN w0`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  (* a uniformizer p at v and q = p^N *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `&1:int`]
    CURVE_ORD_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(p:B) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `p:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l' w0 ((j:B->C) p) = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w0:C->bool`; `p:B`] CURVE_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[INT_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (p:B) N IN ring_carrier l /\
    ~(ring_pow l p N = ring_0 l) /\
    curve_ord l v (ring_pow l p N) = &N /\ ring_pow l p N IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; IN_SUBRING_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `p:B`;
                   `N:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC `q = ring_pow l (p:B) N` THEN
  (* e is a unit at w0, lies in every place over v and in S *)
  SUBGOAL_THEN `~(e:C = ring_0 l')` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_sub l' e (ring_1 l') = ring_0 l' \/
      &N <= curve_ord l' w0 (ring_sub l' (e:C) (ring_1 l'))` THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; RING_1; RING_NEG_EQ_0; FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w0:C->bool`; `ring_1 l':C`] CURVE_ORD_NEG) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w0:C->bool`] CURVE_ORD_1) THEN
    ASM_SIMP_TAC[RING_1] THEN DISCH_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l' e (ring_1 l') IN (w0:C->bool) /\ e IN w0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_MEM_NEAR THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `N:num`] THEN
      ASM_SIMP_TAC[RING_SUB; RING_1];
      DISCH_TAC THEN
      SUBGOAL_THEN
       `e = ring_add l' (ring_sub l' e (ring_1 l')) (ring_1 l':C)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `x = ring_add r (ring_sub r x (ring_1 r)) (ring_1 r:C)`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
        (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
        ==> (e:C) IN w`
  (LABEL_TAC "ew") THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `w:C->bool = w0` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PLACE_MEM_NEAR THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
      `ramification_index (subring_generated l v,subring_generated l' w)
        (j:B->C)
        {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))} * N`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      REMOVE_THEN "eo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `e:C`] CURVE_INTEGRAL_OF_MEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the integral closure S, free over the valuation ring R of v *)
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `Sc = {x | integral_element (subring_generated l v,l') (j:B->C) x}` THEN
  ABBREV_TAC `S = subring_generated l' (Sc:C->bool)` THEN
  SUBGOAL_THEN `ring_carrier S = (Sc:C->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated l v) = (v:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    VALUATION_SUBRING_INTEGRAL_CLOSURE_FREE_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
      VALUATION_SUBRING_INTEGRAL_CLOSURE_FINITE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = extension_degree (l,l') (j:B->C)` THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism (subring_generated l v,S) (j:B->C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `j:B->C`; `I:B->B`; `I:C->C`;
                 `subring_generated l (v:B->bool)`; `S:C ring`;
                 `l:B ring`; `l':C ring`; `n:num`; `b:num->C`; `e:C`]
    ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[I_THM; I_O_ID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "S"] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tr" o CONJUNCT1) THEN
  (* divisibility by j q in S through orders *)
  SUBGOAL_THEN
   `!z. z IN ring_carrier l'
        ==> (ring_divides S ((j:B->C) q) z <=>
             !w. curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
                 (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
                 ==> z = ring_0 l' \/
                     &(ramification_index
                        (subring_generated l v,subring_generated l' w) j
                        {u | u IN w /\
                             (u = ring_0 l' \/ ~(ring_inv l' u IN w))} *
                       N) <= curve_ord l' w z)`
  (LABEL_TAC "div") THENL
   [X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `q:B`; `N:num`; `z:C`]
      CURVE_FIBRE_RING_DIVIDES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `subring_generated l (v:B->bool)`; `S:C ring`;
                 `n:num`; `b:num->C`; `q:B`; `e:C`]
    ALGEBRA_TRACE_RANK_ONE_IDEMPOTENT) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
    SUBRING_GENERATED_OPERATIONS th]) THEN
  REWRITE_TAC[MATCH_MP SUBRING_GENERATED_OPERATIONS
   (REFL `subring_generated l (v:B->bool)`)] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    REMOVE_THEN "tr" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `q:B`;
                   `ring_sub l (algebra_trace (l,l') (j:B->C) e) (ring_1 l)`]
      CURVE_PLACE_RING_DIVIDES) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; ALGEBRA_TRACE_NORM_IN_CARRIER; INT_POS]]
        THEN
  REPEAT CONJ_TAC THENL
   [(* idempotent modulo j q *)
    USE_THEN "div" (fun th -> SIMP_TAC[th; RING_SUB; RING_MUL;
      ASSUME `(e:C) IN ring_carrier l'`]) THEN
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub l' (ring_mul l' e e) e =
      ring_mul l' e (ring_sub l' e (ring_1 l':C))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_mul r x x) x =
        ring_mul r x (ring_sub r x (ring_1 r:C))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:C) IN w /\ ring_sub l' e (ring_1 l') IN w`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SMT_TAC[CURVE_PLACE_IMP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= curve_ord l' w (e:C) /\
      &0 <= curve_ord l' w (ring_sub l' e (ring_1 l'))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `w:C->bool = w0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w0:C->bool`; `&0:int`; `&N:int`; `e:C`;
                     `ring_sub l' e (ring_1 l'):C`] CURVE_APPROX_NEAR_MUL) THEN
      ASM_SIMP_TAC[RING_SUB; RING_1; INT_ADD_LID];
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`;
                     `&(ramification_index
                         (subring_generated l v,subring_generated l' w)
                         (j:B->C)
                         {u:C | u IN w /\
                                (u = ring_0 l' \/ ~(ring_inv l' u IN w))} *
                        N):int`; `&0:int`; `e:C`;
                     `ring_sub l' e (ring_1 l'):C`] CURVE_APPROX_NEAR_MUL) THEN
      ASM_SIMP_TAC[RING_SUB; RING_1; INT_ADD_RID] THEN
      TRY(DISCH_THEN MATCH_MP_TAC THEN REMOVE_THEN "eo" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[])];
    (* rank one modulo j q *)
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x:C. x IN Sc ==> x IN ring_carrier l'` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
          (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
          ==> Sc SUBSET w`
    (LABEL_TAC "scw") THENL
     [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j:B->C`; `v:B->bool`; `w:C->bool`]
        CURVE_PLACE_CENTRE) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:C) IN w0 /\ y IN ring_carrier l'` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(Sc:C->bool) SUBSET w0` MP_TAC THENL
       [USE_THEN "scw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w0:C->bool`; `p:B`; `y:C`; `N:num`]
      CURVE_UNRAMIFIED_FIBRE_APPROX) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
        THEN
    EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:B->C) c IN ring_carrier l'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l' y ((j:B->C) c) IN ring_carrier l' /\
      ring_mul l' (ring_sub l' y (j c)) e IN ring_carrier l'`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l' (ring_mul l' y e) (ring_mul l' ((j:B->C) c) e) =
      ring_mul l' (ring_sub l' y (j c)) e`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_mul r y e) (ring_mul r c e) =
        ring_mul r (ring_sub r y c) (e:C)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "div" (fun th -> SIMP_TAC[th;
      ASSUME `ring_mul l' (ring_sub l' y ((j:B->C) c)) e IN
              ring_carrier l'`]) THEN
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub l' y ((j:B->C) c) IN w /\ (e:C) IN w`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ALL_TAC; USE_THEN "ew" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                       `w:C->bool`] CURVE_PLACE_IMP) THEN
        ASM_SIMP_TAC[];
        SUBGOAL_THEN `(Sc:C->bool) SUBSET w` MP_TAC THENL
         [USE_THEN "scw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= curve_ord l' w (ring_sub l' y ((j:B->C) c)) /\
      &0 <= curve_ord l' w (e:C)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `w:C->bool = w0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w0:C->bool`; `&N:int`; `&0:int`;
                     `ring_sub l' y ((j:B->C) c)`; `e:C`]
        CURVE_APPROX_NEAR_MUL) THEN
      ASM_SIMP_TAC[INT_ADD_RID];
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `&0:int`;
                     `&(ramification_index
                         (subring_generated l v,subring_generated l' w)
                         (j:B->C)
                         {u:C | u IN w /\
                                (u = ring_0 l' \/ ~(ring_inv l' u IN w))} *
                        N):int`;
                     `ring_sub l' y ((j:B->C) c)`; `e:C`]
        CURVE_APPROX_NEAR_MUL) THEN
      ASM_SIMP_TAC[INT_ADD_LID] THEN
      TRY(DISCH_THEN MATCH_MP_TAC THEN REMOVE_THEN "eo" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[])];
    (* faithful *)
    X_GEN_TAC `c:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:B->C) c IN ring_carrier l' /\ j c IN w0`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l' ((j:B->C) c) e IN ring_carrier l' /\
      ring_sub l' e (ring_1 l') IN ring_carrier l'`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l' ((j:B->C) c) e = ring_0 l' \/
      &N <= curve_ord l' w0 (ring_mul l' (j c) e)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_divides S ((j:B->C) q) (ring_mul l' (j c) e)` THEN
      USE_THEN "div" (fun th -> SIMP_TAC[th;
        ASSUME `ring_mul l' ((j:B->C) c) e IN ring_carrier l'`]) THEN
      DISCH_THEN(MP_TAC o SPEC `w0:C->bool`) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `(j:B->C) c = ring_0 l' \/ &N <= curve_ord l' w0 (j c)`
    MP_TAC THENL
     [SUBGOAL_THEN
       `(j:B->C) c =
        ring_sub l' (ring_mul l' (j c) e)
                    (ring_mul l' (j c) (ring_sub l' e (ring_1 l')))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `c = ring_sub r (ring_mul r c e)
                         (ring_mul r c (ring_sub r e (ring_1 r:C)))`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC CURVE_APPROX_NEAR_SUB THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w0:C->bool`; `&0:int`; `&N:int`; `(j:B->C) c`;
                     `ring_sub l' e (ring_1 l'):C`] CURVE_APPROX_NEAR_MUL) THEN
      ASM_SIMP_TAC[INT_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
      DISJ2_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w0:C->bool`; `c:B`] CURVE_ORD_RESTRICT) THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `c:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM; INT_MUL_LID] THEN
    DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(K ALL_TAC) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `q:B`;
                   `c:B`] CURVE_PLACE_RING_DIVIDES) THEN
    ASM_SIMP_TAC[INT_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The trace at a fibre modulo m_v^N                                         *)
(* ------------------------------------------------------------------------- *)

(* The trace at a fibre modulo m_v^N: if z is in Q_w^(e_w N) at the places w *)
(* over v outside ps, and congruent to j(y w) modulo m_w^N at the            *)
(* unramified rational places w in ps, then Tr z is in v and congruent to    *)
(* the sum of the y w modulo m_v^N (v rational, N >= 1)                      *)
let CURVE_TRACE_FIBRE_CONGRUENCE = prove
 (`!k l l' (h:A->B) (j:B->C) v ps y z N.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place_degree (k,l) h v = 1 /\
        FINITE ps /\ 1 <= N /\
        (!w. w IN ps
             ==> curve_place (k,l') (j o h) w /\
                 (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
                 curve_place_degree (k,l') (j o h) w = 1 /\
                 ramification_index
                  (subring_generated l v,subring_generated l' w) j
                  {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))} =
                 1 /\
                 y w IN v /\
                 (ring_sub l' z (j(y w)) = ring_0 l' \/
                  &N <= curve_ord l' w (ring_sub l' z (j(y w))))) /\
        z IN ring_carrier l' /\
        (!w. curve_place (k,l') (j o h) w /\
             (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
             ~(w IN ps)
             ==> z = ring_0 l' \/
                 &(ramification_index
                    (subring_generated l v,subring_generated l' w) j
                    {u | u IN w /\
                         (u = ring_0 l' \/ ~(ring_inv l' u IN w))} *
                   N) <= curve_ord l' w z)
        ==> algebra_trace (l,l') j z IN v /\
            (ring_sub l (algebra_trace (l,l') j z) (ring_sum l ps y) =
             ring_0 l \/
             &N <= curve_ord l v
                    (ring_sub l (algebra_trace (l,l') j z)
                      (ring_sum l ps y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "out" o check (is_forall o concl)) THEN
  FIRST_X_ASSUM(LABEL_TAC "ps" o check (fun th -> is_forall(concl th) &&
    not(is_conj(lhand(snd(dest_forall(concl th))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (l':C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  (* the facts at the places w in ps *)
  SUBGOAL_THEN
   `!w. w IN ps
        ==> (y:(C->bool)->B) w IN ring_carrier l /\
            (j:B->C) (y w) IN ring_carrier l'`
  (LABEL_TAC "yw") THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:(C->bool)->B) w IN v` ASSUME_TAC THENL
     [REMOVE_THEN "ps" (MP_TAC o SPEC `w:C->bool`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:(C->bool)->B) w IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  (* z lies in every place over v, so Tr z is in v *)
  SUBGOAL_THEN
   `!w. curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
        (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
        ==> (z:C) IN w`
  (LABEL_TAC "zw") THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(w:C->bool) IN ps` THENL
     [REMOVE_THEN "yw" (MP_TAC o SPEC `w:C->bool`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      REMOVE_THEN "ps" (MP_TAC o SPEC `w:C->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
      SUBGOAL_THEN
       `ring_sub l' z ((j:B->C) ((y:(C->bool)->B) w)) IN w /\ j (y w) IN w`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
        MATCH_MP_TAC CURVE_PLACE_MEM_NEAR THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `N:num`] THEN
        ASM_SIMP_TAC[RING_SUB];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `z = ring_add l' (ring_sub l' z ((j:B->C) ((y:(C->bool)->B) w)))
                        (j (y w))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `z = ring_add r (ring_sub r z a) (a:C)`) THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[CURVE_PLACE_IMP]];
      MATCH_MP_TAC CURVE_PLACE_MEM_NEAR THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
        `ramification_index (subring_generated l v,subring_generated l' w)
          (j:B->C)
          {u:C | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))} * N`] THEN
      ASM_REWRITE_TAC[] THEN REMOVE_THEN "out" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebra_trace (l,l') (j:B->C) z IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`]
      CURVE_TRACE_INTEGRAL) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  (* q of order N at v *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `&N:int`]
    CURVE_ORD_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(q:B) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `q:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  (* the idempotents ee w at the places w in ps *)
  SUBGOAL_THEN
   `?ee:(C->bool)->C.
        !w. w IN ps
            ==> ee w IN ring_carrier l' /\
                (ring_sub l' (ee w) (ring_1 l') = ring_0 l' \/
                 &N <= curve_ord l' w (ring_sub l' (ee w) (ring_1 l'))) /\
                (!w'. curve_place (k,l') ((j:B->C) o (h:A->B)) w' /\
                      (!x. x IN ring_carrier l ==> (j x IN w' <=> x IN v)) /\
                      ~(w' = w)
                      ==> ee w = ring_0 l' \/
                          &(ramification_index
                             (subring_generated l v,subring_generated l' w')
                             j
                             {u | u IN w' /\
                                  (u = ring_0 l' \/ ~(ring_inv l' u IN w'))} *
                            N) <= curve_ord l' w' (ee w))`
  (X_CHOOSE_THEN `ee:(C->bool)->C` (LABEL_TAC "E")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "ps" (MP_TAC o SPEC `w:C->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`; `N:num`]
      CURVE_FIBRE_IDEMPOTENT) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  (* the trace of each ee w is 1 modulo m_v^N *)
  SUBGOAL_THEN
   `!w:C->bool.
        w IN ps
        ==> ring_sub l (algebra_trace (l,l') (j:B->C) (ee w)) (ring_1 l) =
            ring_0 l \/
            &N <= curve_ord l v
                   (ring_sub l (algebra_trace (l,l') j (ee w)) (ring_1 l))`
  (LABEL_TAC "tre") THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "ps" (MP_TAC o SPEC `w:C->bool`) THEN
    REMOVE_THEN "E" (MP_TAC o SPEC `w:C->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`; `N:num`;
                   `(ee:(C->bool)->C) w`] CURVE_TRACE_FIBRE_IDEMPOTENT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* zz, the combination of the ee w *)
  SUBGOAL_THEN
   `!w:C->bool.
        w IN ps
        ==> ring_mul l' ((j:B->C) ((y:(C->bool)->B) w)) (ee w) IN
            ring_carrier l' /\
            ee w IN ring_carrier l'`
  (LABEL_TAC "fc") THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    USE_THEN "yw" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(w:C->bool) IN ps`))) THEN
    USE_THEN "E" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(w:C->bool) IN ps`))) THEN
    SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w':C->bool.
        w' IN ps
        ==> ring_sum l' (ps DELETE w')
              (\w. ring_mul l' ((j:B->C) ((y:(C->bool)->B) w)) (ee w)) =
            ring_sub l'
             (ring_sum l' ps (\w. ring_mul l' (j (y w)) (ee w)))
             (ring_mul l' (j (y w')) (ee w'))`
  (LABEL_TAC "del") THENL
   [X_GEN_TAC `w':C->bool` THEN DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l':C ring`;
      `\w. ring_mul l' ((j:B->C) ((y:(C->bool)->B) w)) (ee w)`;
      `ps:(C->bool)->bool`; `w':C->bool`] RING_SUM_DELETE)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `zz = ring_sum l' ps
          (\w. ring_mul l' ((j:B->C) ((y:(C->bool)->B) w)) (ee w))` THEN
  SUBGOAL_THEN `(zz:C) IN ring_carrier l'` ASSUME_TAC THENL
   [EXPAND_TAC "zz" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  (* z - zz has order at least e_w N at every place w over v *)
  SUBGOAL_THEN
   `!w'. curve_place (k,l') ((j:B->C) o (h:A->B)) w' /\
         (!x. x IN ring_carrier l ==> (j x IN w' <=> x IN v))
         ==> ring_sub l' z zz = ring_0 l' \/
             &(ramification_index
                (subring_generated l v,subring_generated l' w') j
                {u | u IN w' /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w'))} *
               N) <= curve_ord l' w' (ring_sub l' z zz)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w':C->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. w IN ps /\ ~(w = w')
          ==> ring_mul l' ((j:B->C) ((y:(C->bool)->B) w)) (ee w) =
              ring_0 l' \/
              &(ramification_index
                 (subring_generated l v,subring_generated l' w') j
                 {u | u IN w' /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w'))} *
                N) <= curve_ord l' w' (ring_mul l' (j (y w)) (ee w))`
    (LABEL_TAC "tw") THENL
     [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      USE_THEN "yw" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(w:C->bool) IN ps`))) THEN
      USE_THEN "ps" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(w:C->bool) IN ps`))) THEN
      USE_THEN "E" (fun th -> MP_TAC(SPEC `w':C->bool` (CONJUNCT2(CONJUNCT2
        (MATCH_MP th (ASSUME `(w:C->bool) IN ps`)))))) THEN
      SUBGOAL_THEN `~(w':C->bool = w)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
      REPEAT(DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w':C->bool`; `&0:int`;
                     `&(ramification_index
                         (subring_generated l v,subring_generated l' w')
                         (j:B->C)
                         {u:C | u IN w' /\
                                (u = ring_0 l' \/ ~(ring_inv l' u IN w'))} *
                        N):int`;
                     `(j:B->C) ((y:(C->bool)->B) w)`; `(ee:(C->bool)->C) w`]
        CURVE_APPROX_NEAR_MUL) THEN
      ASM_SIMP_TAC[INT_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
      DISJ2_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(w':C->bool) IN ps` THENL
     [USE_THEN "ps" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(w':C->bool) IN ps`))) THEN
      USE_THEN "yw" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(w':C->bool) IN ps`))) THEN
      USE_THEN "E" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(w':C->bool) IN ps`))) THEN
      REPEAT(DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w':C->bool`;
                     `&(ramification_index
                         (subring_generated l v,subring_generated l' w')
                         (j:B->C)
                         {u:C | u IN w' /\
                                (u = ring_0 l' \/ ~(ring_inv l' u IN w'))} *
                        N):int`;
                     `(ps:(C->bool)->bool) DELETE w'`;
                     `\w. ring_mul l' ((j:B->C) ((y:(C->bool)->B) w)) (ee w)`]
        CURVE_APPROX_NEAR_SUM) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `w:C->bool` THEN
        STRIP_TAC THEN BETA_TAC THEN USE_THEN "tw" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "del" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(w':C->bool) IN ps`)]) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sub l' z zz =
        ring_sub l'
         (ring_sub l' (ring_sub l' z ((j:B->C) ((y:(C->bool)->B) w')))
           (ring_mul l' (j (y w')) (ring_sub l' (ee w') (ring_1 l'))))
         (ring_sub l' zz (ring_mul l' (j (y w')) (ee w')))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub r z zz =
          ring_sub r (ring_sub r (ring_sub r z a)
                                 (ring_mul r a (ring_sub r e (ring_1 r))))
                     (ring_sub r zz (ring_mul r a (e:C)))`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC CURVE_APPROX_NEAR_SUB THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1] THEN
      MATCH_MP_TAC CURVE_APPROX_NEAR_SUB THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1] THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w':C->bool`; `&0:int`; `&N:int`;
                     `(j:B->C) ((y:(C->bool)->B) w')`;
                     `ring_sub l' ((ee:(C->bool)->C) w') (ring_1 l')`]
        CURVE_APPROX_NEAR_MUL) THEN
      ASM_SIMP_TAC[INT_ADD_LID; RING_SUB; RING_1] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      DISJ2_TAC THEN MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_SUB THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REMOVE_THEN "out" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "zz" THEN MATCH_MP_TAC CURVE_APPROX_NEAR_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(j:B->C) o (h:A->B)`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    USE_THEN "tw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* so z - zz = j(q) t1 with t1 integral, and Tr(z - zz) = q Tr(t1) *)
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?t1:C. t1 IN {x | integral_element (subring_generated l v,l') (j:B->C) x}
       /\
           ring_sub l' z zz = ring_mul l' (j q) t1`
  (X_CHOOSE_THEN `t1:C` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zt"))) THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `q:B`; `N:num`; `ring_sub l' z zz:C`]
      CURVE_FIBRE_RING_DIVIDES) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    ASM_SIMP_TAC[ring_divides; CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t1:C) IN ring_carrier l' /\ algebra_trace (l,l') (j:B->C) t1 IN v`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(t1:C) IN {x | integral_element (subring_generated l v,l') (j:B->C) x}`
      THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
      DISCH_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`]
      CURVE_TRACE_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_trace (l,l') (j:B->C) (ring_sub l' z zz) = ring_0 l \/
    &N <= curve_ord l v (algebra_trace (l,l') j (ring_sub l' z zz))`
  ASSUME_TAC THENL
   [REMOVE_THEN "zt" SUBST1_TAC THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_SCALAR] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `&N:int`;
                   `&0:int`; `q:B`; `algebra_trace (l,l') (j:B->C) t1`]
      CURVE_APPROX_NEAR_MUL) THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; INT_LE_REFL; INT_ADD_RID] THEN
    DISCH_THEN MATCH_MP_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "zt" (K ALL_TAC)] THEN
  (* Tr z - sum y = Tr(z - zz) + sum of y w (Tr(ee w) - 1) *)
  SUBGOAL_THEN
   `ring_sub l (algebra_trace (l,l') (j:B->C) z)
               (ring_sum l ps (y:(C->bool)->B)) =
    ring_add l (algebra_trace (l,l') j (ring_sub l' z zz))
     (ring_sum l ps
       (\w. ring_mul l (y w)
             (ring_sub l (algebra_trace (l,l') j (ee w)) (ring_1 l))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `ps:(C->bool)->bool`;
                   `y:(C->bool)->B`; `ee:(C->bool)->C`]
      ALGEBRA_TRACE_RING_SUM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THENL
       [USE_THEN "yw" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(w:C->bool) IN ps`)]);
        USE_THEN "fc" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(w:C->bool) IN ps`)])];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_SUB] THEN
    SUBGOAL_THEN
     `ring_sum l ps
       (\w. ring_mul l ((y:(C->bool)->B) w)
             (ring_sub l (algebra_trace (l,l') (j:B->C) (ee w)) (ring_1 l))) =
      ring_sub l
       (ring_sum l ps (\w. ring_mul l (y w) (algebra_trace (l,l') j (ee w))))
       (ring_sum l ps y)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum l ps
         (\w. ring_sub l
               (ring_mul l ((y:(C->bool)->B) w)
                           (algebra_trace (l,l') (j:B->C) (ee w)))
               (y w))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        USE_THEN "yw" (fun th -> MP_TAC(MATCH_MP th
          (ASSUME `(w:C->bool) IN ps`))) THEN
        STRIP_TAC THEN
        MATCH_MP_TAC(RING_RULE
         `ring_mul r a (ring_sub r t (ring_1 r)) =
          ring_sub r (ring_mul r a t) (a:B)`) THEN
        ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
        MATCH_MP_TAC RING_SUM_SUB THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
        USE_THEN "yw" (fun th -> MP_TAC(MATCH_MP th
          (ASSUME `(w:C->bool) IN ps`))) THEN
        SIMP_TAC[RING_MUL; ALGEBRA_TRACE_NORM_IN_CARRIER]];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r t y = ring_add r (ring_sub r t a) (ring_sub r a (y:B))`) THEN
    REWRITE_TAC[RING_SUM; ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_APPROX_NEAR_ADD THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_REWRITE_TAC[RING_SUM; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  MATCH_MP_TAC CURVE_APPROX_NEAR_SUM THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "yw" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(w:C->bool) IN ps`))) THEN
  USE_THEN "ps" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(w:C->bool) IN ps`))) THEN
  REPEAT(DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  SUBGOAL_THEN `&0 <= curve_ord l v ((y:(C->bool)->B) w)` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `&0:int`;
                 `&N:int`; `(y:(C->bool)->B) w`;
                 `ring_sub l (algebra_trace (l,l') (j:B->C)
                                ((ee:(C->bool)->C) w)) (ring_1 l)`]
    CURVE_APPROX_NEAR_MUL) THEN
  ASM_SIMP_TAC[INT_ADD_LID; RING_SUB; RING_1;
               ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  TRY(DISCH_THEN MATCH_MP_TAC THEN USE_THEN "tre" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* Monogenic integral closures over an algebraically closed k                *)
(* ------------------------------------------------------------------------- *)

(* Digits at a rational place: modulo the n-th power of the maximal ideal,   *)
(* an element of w is congruent to an element of any subring R that contains *)
(* h(k) and an element u of order 1                                          *)
let CURVE_PLACE_DIGITS = prove
 (`!k l (h:A->B) w u R z n.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        R subring_of l /\ u IN R /\
        (!c. c IN ring_carrier k ==> h c IN R) /\
        curve_ord l w u = &1 /\ z IN w
        ==> ?q. q IN R /\
                (ring_sub l z q = ring_0 l \/
                 &n <= curve_ord l w (ring_sub l z q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(R:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier l /\ (z:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(u:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (u:B) = &1` THEN
    ASM_REWRITE_TAC[curve_ord] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [EXISTS_TAC `ring_0 l:B` THEN
    ASM_SIMP_TAC[IN_SUBRING_0; RING_SUB_RZERO] THEN
    ASM_MESON_TAC[CURVE_PLACE_ORD_NONNEG];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_CASES_TAC `ring_sub l z q:B = ring_0 l` THENL
   [DISCH_TAC THEN EXISTS_TAC `q:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `e = ring_pow l (u:B) n` THEN
  SUBGOAL_THEN `(e:B) IN ring_carrier l /\ ~(e = ring_0 l) /\ e IN R`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; IN_SUBRING_POW];
    ALL_TAC] THEN
  ABBREV_TAC `t = ring_mul l (ring_sub l z q) (ring_inv l (e:B))` THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l /\
                ring_mul l e t = ring_sub l z (q:B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_INV] THEN
    MP_TAC(ISPECL [`l:B ring`; `e:B`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(RING_RULE
     `ring_mul l e (ring_inv l e) = ring_1 l
      ==> ring_mul l e (ring_mul l (ring_sub l z q) (ring_inv l e)) =
          ring_sub l z (q:B)`) THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ring_mul l e t = ring_sub l z (q:B)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `e:B`; `t:B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "e" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `u:B`; `n:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&n <= curve_ord l w (ring_sub l z (q:B))` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) w t` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l w)
     {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (h(c:A)) t:B = ring_0 l \/
    &0 < curve_ord l w (ring_sub l (h c) t)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
      `ring_sub l (h(c:A)) t:B`] CURVE_PLACE_IDEAL_ORD) THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
      `t:B`] CURVE_EVAL_IN_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_add l q (ring_mul l (h(c:A)) e):B` THEN
  ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(RING_RULE
   `ring_mul l e t = ring_sub l z q
    ==> ring_sub l z (ring_add l q (ring_mul l ((h:A->B) c) e)) =
        ring_mul l e (ring_neg l (ring_sub l (h c) t))`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l (h(c:A)) t:B`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `&n * &1:int`; `&1:int`; `e:B`;
                 `ring_neg l (ring_sub l (h(c:A)) t):B`]
    CURVE_APPROX_NEAR_MUL) THEN
  ASM_SIMP_TAC[RING_NEG; RING_SUB; RING_NEG_EQ_0; CURVE_ORD_NEG] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "e" THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `u:B`; `n:num`] CURVE_ORD_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
      UNDISCH_TAC
       `ring_sub l (h(c:A)) t:B = ring_0 l \/
        &0 < curve_ord l w (ring_sub l (h c) t)` THEN
      MATCH_MP_TAC(TAUT `(b ==> c) ==> a \/ b ==> a \/ c`) THEN
      INT_ARITH_TAC];
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> a \/ b ==> a \/ c`) THEN
    INT_ARITH_TAC]);;

(* A product of powers of the g u (u over W minus w): a unit at w, of order  *)
(* at least N at the other places of W                                       *)
let CURVE_FIBRE_PRODUCT = prove
 (`!k l (h:A->B) W (g:(B->bool)->B) N w.
        field l /\ FINITE W /\ w IN W /\
        (!u. u IN W ==> curve_place (k,l) h u) /\
        (!u. u IN W ==> g u IN ring_carrier l /\ ~(g u = ring_0 l)) /\
        (!u u'. u IN W /\ u' IN W ==> &0 <= curve_ord l u (g u')) /\
        (!u. u IN W ==> curve_ord l u (g u) = &1) /\
        (!u u'. u IN W /\ u' IN W /\ ~(u = u')
                ==> curve_ord l u (g u') = &0)
        ==> ~(ring_product l (W DELETE w) (\u. ring_pow l (g u) N) =
              ring_0 l) /\
            curve_ord l w
             (ring_product l (W DELETE w) (\u. ring_pow l (g u) N)) = &0 /\
            !u. u IN W /\ ~(u = w)
                ==> &N <= curve_ord l u
                           (ring_product l (W DELETE w)
                             (\u. ring_pow l (g u) N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain (l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN W
        ==> curve_ord l u
             (ring_product l (W DELETE w) (\u. ring_pow l (g u) N)) =
            isum (W DELETE w) (\u'. &N * curve_ord l u ((g:(B->bool)->B) u'))`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:B->bool`;
                   `(W:(B->bool)->bool) DELETE w`;
                   `\u. ring_pow l ((g:(B->bool)->B) u) N`]
      CURVE_ORD_RING_PRODUCT) THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `u':B->bool` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FINITE_DELETE] THEN
    REWRITE_TAC[NOT_EXISTS_THM; IN_DELETE;
                TAUT `~((p /\ q) /\ r) <=> p /\ q ==> ~r`] THEN
    X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0];
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ISUM_EQ_0 THEN
    X_GEN_TAC `u:B->bool` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    BETA_TAC THEN ASM_SIMP_TAC[INT_MUL_RZERO];
    X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(u:B->bool) IN W DELETE w` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_DELETE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\u'. &N * curve_ord l u ((g:(B->bool)->B) u')`;
                   `(W:(B->bool)->bool) DELETE w`; `u:B->bool`]
      ISUM_DELETE) THEN
    ASM_SIMP_TAC[FINITE_DELETE] THEN
    MATCH_MP_TAC(INT_ARITH
     `!s t (N:num). &0 <= s ==> s = t - &N * &1 ==> &N <= t:int`) THEN
    MATCH_MP_TAC ISUM_POS_LE THEN
    REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `u':B->bool` THEN STRIP_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN
    ASM_SIMP_TAC[INT_POS]]);;

(* Chinese remainder theorem along a finite set of rational places: every x  *)
(* in all w of W is congruent to an element of R modulo the N-th powers      *)
let CURVE_FIBRE_APPROX = prove
 (`!k l (h:A->B) W (c:(B->bool)->A) y R x N.
        field_extension (k,l) h /\ FINITE W /\
        (!w. w IN W
             ==> curve_place (k,l) h w /\ curve_place_degree (k,l) h w = 1 /\
                 c w IN ring_carrier k /\
                 curve_ord l w (ring_sub l y (h(c w))) = &1 /\
                 R SUBSET w /\ x IN w) /\
        (!w w'. w IN W /\ w' IN W /\ ~(w = w') ==> ~(c w = c w')) /\
        R subring_of l /\ y IN R /\ (!a. a IN ring_carrier k ==> h a IN R)
        ==> ?r. r IN R /\
                !w. w IN W
                    ==> ring_sub l x r = ring_0 l \/
                        &N <= curve_ord l w (ring_sub l x r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "W") STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(R:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `!u. u IN W ==> curve_place (k,l) (h:A->B) u` ASSUME_TAC THENL
   [USE_THEN "W" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN W ==> curve_ord l u (ring_sub l y ((h:A->B)(c u))) = &1`
  ASSUME_TAC THENL
   [USE_THEN "W" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN W ==> ring_sub l y ((h:A->B)((c:(B->bool)->A) u)) IN R`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
    USE_THEN "W" (MP_TAC o SPEC `u:B->bool`) THEN
    REWRITE_TAC[ASSUME `(u:B->bool) IN W`] THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN W
        ==> ring_sub l y ((h:A->B)((c:(B->bool)->A) u)) IN ring_carrier l /\
            ~(ring_sub l y (h(c u)) = ring_0 l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      DISCH_TAC THEN
      SUBGOAL_THEN
       `curve_ord l u (ring_sub l y ((h:A->B)(c(u:B->bool)))) = &1`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[curve_ord] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u u'. u IN W /\ u' IN W
           ==> &0 <= curve_ord l u
                      (ring_sub l y ((h:A->B)((c:(B->bool)->A) u')))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:B->bool`; `u':B->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "W" (MP_TAC o SPEC `u:B->bool`) THEN
    REWRITE_TAC[ASSUME `(u:B->bool) IN W`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub l y ((h:A->B)(c(u':B->bool))) IN R` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(R:B->bool) SUBSET u` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u u'. u IN W /\ u' IN W /\ ~(u = u')
           ==> curve_ord l u
                (ring_sub l y ((h:A->B)((c:(B->bool)->A) u'))) = &0`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w:B->bool`; `w':B->bool`] THEN STRIP_TAC THEN
    USE_THEN "W" (MP_TAC o SPEC `w:B->bool`) THEN
    REWRITE_TAC[ASSUME `(w:B->bool) IN W`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:(B->bool)->A) w' IN ring_carrier k`
    ASSUME_TAC THENL
     [USE_THEN "W" (MP_TAC o SPEC `w':B->bool`) THEN
      REWRITE_TAC[ASSUME `(w':B->bool) IN W`] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B)(c(w:B->bool)) IN ring_carrier l /\
      h((c:(B->bool)->A) w') IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ABBREV_TAC
     `a = ring_sub l ((h:A->B)(c(w:B->bool))) (h((c:(B->bool)->A) w'))` THEN
    SUBGOAL_THEN
     `(a:B) IN ring_carrier l /\ ~(a = ring_0 l) /\ curve_ord l w a = &0`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `a = (h:A->B)(ring_sub k (c(w:B->bool)) ((c:(B->bool)->A) w'))`
      SUBST1_TAC THENL
       [EXPAND_TAC "a" THEN ASM_SMT_TAC[RING_HOMOMORPHISM_SUB]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_SUB];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
          `ring_sub k (c(w:B->bool)) ((c:(B->bool)->A) w')`]
          RING_MONOMORPHISM_EQ_0) THEN
        ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
        MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          CURVE_ORD_CONST) THEN
        ASM_SIMP_TAC[RING_SUB]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l y ((h:A->B)((c:(B->bool)->A) w')) =
      ring_add l a (ring_sub l y (h(c(w:B->bool))))`
    SUBST1_TAC THENL
     [EXPAND_TAC "a" THEN
      MP_TAC(RING_RULE
       `ring_sub l y ((h:A->B)((c:(B->bool)->A) w')) =
        ring_add l (ring_sub l (h(c w)) (h(c w')))
                   (ring_sub l y (h(c(w:B->bool))))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:B`;
                   `ring_sub l y ((h:A->B)(c(w:B->bool)))`]
      CURVE_ORD_ADD_STRICT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `P = \w:B->bool. ring_product l ((W:(B->bool)->bool) DELETE w)
          (\u. ring_pow l (ring_sub l y ((h:A->B)((c:(B->bool)->A) u))) N)`
  THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> (P:(B->bool)->B) w IN R /\ P w IN ring_carrier l /\
            ~(P w = ring_0 l) /\ P w IN w /\ ring_inv l (P w) IN w /\
            !w'. w' IN W /\ ~(w' = w) ==> &N <= curve_ord l w' (P w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "P" THEN BETA_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `W:(B->bool)->bool`;
      `\u. ring_sub l y ((h:A->B)((c:(B->bool)->A) u))`; `N:num`;
      `w:B->bool`] CURVE_FIBRE_PRODUCT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[RING_PRODUCT] THEN
    SUBGOAL_THEN
     `ring_product l ((W:(B->bool)->bool) DELETE w)
       (\u. ring_pow l (ring_sub l y ((h:A->B)((c:(B->bool)->A) u))) N)
      IN R`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
      ASM_SIMP_TAC[IN_SUBRING_POW; IN_DELETE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `ring_product l ((W:(B->bool)->bool) DELETE w)
        (\u. ring_pow l (ring_sub l y ((h:A->B)((c:(B->bool)->A) u))) N)`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. ?q. w IN W
            ==> q IN R /\
                (ring_sub l (ring_mul l x (ring_inv l ((P:(B->bool)->B) w)))
                   q = ring_0 l \/
                 &N <= curve_ord l w
                        (ring_sub l (ring_mul l x (ring_inv l (P w))) q))`
  MP_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN
    USE_THEN "W" (MP_TAC o SPEC `w:B->bool`) THEN
    REWRITE_TAC[ASSUME `(w:B->bool) IN W`] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `ring_sub l y ((h:A->B)(c(w:B->bool)))`; `R:B->bool`;
      `ring_mul l x (ring_inv l ((P:(B->bool)->B) w))`; `N:num`]
      CURVE_PLACE_DIGITS) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `q:(B->bool)->B`)] THEN
  EXISTS_TAC
   `ring_sum l W (\w. ring_mul l ((P:(B->bool)->B) w) (q w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_SIMP_TAC[IN_SUBRING_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  USE_THEN "W" (MP_TAC o SPEC `w:B->bool`) THEN
  REWRITE_TAC[ASSUME `(w:B->bool) IN W`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w'. w' IN W
         ==> (q:(B->bool)->B) w' IN R /\ q w' IN ring_carrier l /\ q w' IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w':B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(q:(B->bool)->B) w' IN R` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`R SUBSET ring_carrier (l:B ring)`; `(R:B->bool) SUBSET w`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`;
    `\w. ring_mul l ((P:(B->bool)->B) w) ((q:(B->bool)->B) w)`;
    `W:(B->bool)->bool`; `w:B->bool`] RING_SUM_DELETE) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_TAC THEN
  MP_TAC(RING_RULE
   `ring_sub l x (ring_sum l W (\w. ring_mul l ((P:(B->bool)->B) w) (q w))) =
    ring_sub l (ring_sub l x (ring_mul l (P w) (q w)))
     (ring_sub l (ring_sum l W (\w. ring_mul l (P w) (q w)))
                 (ring_mul l (P(w:B->bool)) (q w)))`) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_APPROX_NEAR_SUB) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_SUM] THEN
  SUBGOAL_THEN
   `(P:(B->bool)->B) w IN ring_carrier l /\
    ring_inv l (P w) IN ring_carrier l /\
    ring_mul l x (ring_inv l (P w)) IN ring_carrier l /\
    ring_sub l (ring_mul l x (ring_inv l (P w))) ((q:(B->bool)->B) w) IN
    ring_carrier l /\
    &0 <= curve_ord l w (P w) /\
    ring_mul l (P w) (ring_inv l (P w)) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(P:(B->bool)->B) w IN ring_carrier l /\ ~(P w = ring_0 l) /\
      P w IN w /\ (q:(B->bool)->B) w IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL; RING_SUB; FIELD_MUL_RINV] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(RING_RULE
     `ring_mul l ((P:(B->bool)->B) w) (ring_inv l (P w)) = ring_1 l
      ==> ring_sub l x (ring_mul l (P w) (q w)) =
          ring_mul l (P w)
           (ring_sub l (ring_mul l x (ring_inv l (P w))) (q(w:B->bool)))`) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `&0:int`; `&N:int`; `(P:(B->bool)->B) w`;
      `ring_sub l (ring_mul l x (ring_inv l ((P:(B->bool)->B) w)))
        ((q:(B->bool)->B) w)`] CURVE_APPROX_NEAR_MUL) THEN
    ASM_SIMP_TAC[INT_ADD_LID];
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_APPROX_NEAR_SUM) THEN
    ASM_REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `w':B->bool` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&N <= curve_ord l w ((P:(B->bool)->B) w')` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `!w''. w'' IN W /\ ~(w'' = w')
              ==> &N <= curve_ord l w'' ((P:(B->bool)->B) w')`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:(B->bool)->B) w' IN ring_carrier l /\
      (q:(B->bool)->B) w' IN ring_carrier l /\
      (q w' = ring_0 l \/ &0 <= curve_ord l w (q w'))`
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
     [ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `(q:(B->bool)->B) w' = ring_0 l` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `&N:int`; `&0:int`; `(P:(B->bool)->B) w'`;
      `(q:(B->bool)->B) w'`] CURVE_APPROX_NEAR_MUL) THEN
    ASM_REWRITE_TAC[INT_ADD_RID]]);;

(* An element in every place over v is integral over v                       *)
let CURVE_INTEGRAL_OF_PLACES = prove
 (`!k l l' (h:A->B) (j:B->C) v f.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v /\
        f IN ring_carrier l' /\
        (!w. curve_place (k,l') (j o h) w /\
             (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
             ==> f IN w)
        ==> integral_element (subring_generated l v,l') j f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  SUBGOAL_THEN
   `(f:C) IN {x | integral_element (subring_generated l v,l') (j:B->C) x}`
  MP_TAC THENL
   [ASM_CASES_TAC `f:C = ring_0 l'` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC IN_SUBRING_0 THEN
      MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
        CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
      ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`]
        CURVE_INTEGRAL_CLOSURE_OF_ORD_GEN) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `f:C`] CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[IN_ELIM_THM]]);;

(* The monogenic integral closure, with y - c of order 1 at every place over *)
(* v                                                                         *)
let CURVE_INTEGRAL_CLOSURE_MONOGENIC_GEN = prove
 (`!k l l' (h:A->B) (j:B->C) v.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        curve_place (k,l) h v /\ ~(curve_place_degree (k,l) h v = 0)
        ==> ?y. integral_element (subring_generated l v,l') j y /\
                {x | integral_element (subring_generated l v,l') j x} =
                ring_carrier(subring_generated l' (y INSERT IMAGE j v)) /\
                !w. curve_place (k,l') (j o h) w /\
                    (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
                    ==> ?c. c IN ring_carrier k /\
                            curve_ord l' w (ring_sub l' y (j(h c))) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC
  THENL [ASM_MESON_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  ABBREV_TAC
   `W = {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
             !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}` THEN
  SUBGOAL_THEN
   `(!w. w IN W ==> curve_place (k,l') ((j:B->C) o (h:A->B)) w) /\
    (!w. w IN W ==> !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
    (!w. curve_place (k,l') (j o h) w /\
         (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
         ==> w IN W)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (W:(C->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT_FIBER_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN W ==> curve_place_degree (k,l') ((j:B->C) o (h:A->B)) w = 1`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_PLACE_DEGREE_RESTRICT) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_POS) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MESON[MULT_EQ_0; LT_NZ]
     `!a b:num. ~(a = 0) /\ 0 < b ==> ~(a * b = 0)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c:(C->bool)->A.
        (!w. w IN W ==> c w IN ring_carrier k) /\
        (!w w'. w IN W /\ w' IN W /\ ~(w = w') ==> ~(c w = c w'))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`W:(C->bool)->bool`; `ring_carrier k:A->bool`]
      CARD_LE_FINITE_INFINITE) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE; le_c] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN W ==> (h:A->B)((c:(C->bool)->A) w) IN v /\
                   (j:B->C)(h(c w)) IN ring_carrier l'`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B)((c:(C->bool)->A) w) IN v` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `W:(C->bool)->bool`;
    `\w:C->bool. (j:B->C)(h((c:(C->bool)->A) w))`; `\w:C->bool. --(&1):int`]
   CURVE_PLACES_APPROX_EQ)) THEN
  ASM_SIMP_TAC[INT_NEG_NEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `Sc = {x | integral_element (subring_generated l v,l') (j:B->C) x}` THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w. w IN W ==> (Sc:C->bool) SUBSET w` ASSUME_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:C) IN Sc` ASSUME_TAC THENL
   [EXPAND_TAC "Sc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `y:C`] CURVE_INTEGRAL_OF_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:C->bool) IN W` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[o_THM] o
      MATCH_MP CURVE_PLACE_IMP o check (fun th -> concl th =
      `curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w`)) THEN
    SUBGOAL_THEN
     `ring_sub l' y ((j:B->C)(h((c:(C->bool)->A) w))) IN w`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_SUB] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:C) = ring_add l' (ring_sub l' y ((j:B->C)(h((c:(C->bool)->A) w))))
                         (j(h(c w)))`
    SUBST1_TAC THENL
     [MP_TAC(RING_RULE
       `ring_add l' (ring_sub l' y ((j:B->C)(h((c:(C->bool)->A) w))))
                    (j(h(c w))) = (y:C)`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `M = subring_generated l' ((y:C) INSERT IMAGE (j:B->C) v)` THEN
  SUBGOAL_THEN `ring_carrier M SUBSET (Sc:C->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier M subring_of (l':C ring) /\ (y:C) IN ring_carrier M /\
    (!a. a IN v ==> (j:B->C) a IN ring_carrier M)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
                      ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = curve_uniformizer l (v:B->bool)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l v (p:B) = &1` THEN
    ASM_REWRITE_TAC[curve_ord] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) p IN ring_carrier l' /\ ~(j p = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `p:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?N. !w. w IN W
            ==> ramification_index
                 (subring_generated l v,subring_generated l' w) (j:B->C)
                 {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}
                <= N`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `IMAGE (\w. ramification_index
                  (subring_generated l v,subring_generated l' w) (j:B->C)
                  {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))})
            (W:(C->bool)->bool)` num_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN Sc
        ==> ?r z. r IN ring_carrier M /\ z IN Sc /\
                  x = ring_add l' r (ring_mul l' ((j:B->C) p) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
      `W:(C->bool)->bool`; `c:(C->bool)->A`; `y:C`;
      `ring_carrier M:C->bool`; `x:C`; `N:num`] CURVE_FIBRE_APPROX) THEN
    ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN `(Sc:C->bool) SUBSET w` MP_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MAP_EVERY UNDISCH_TAC
         [`ring_carrier M SUBSET (Sc:C->bool)`; `(x:C) IN Sc`] THEN
        SET_TAC[];
        ASM_SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `r:C` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `ring_carrier M SUBSET ring_carrier (l':C ring) /\
      (Sc:C->bool) SUBSET ring_carrier l'`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `(r:C) IN ring_carrier l' /\ (x:C) IN ring_carrier l'`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `r:C` THEN
    EXISTS_TAC
     `ring_mul l' (ring_sub l' x r) (ring_inv l' ((j:B->C) p))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "Sc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
        `j:B->C`; `v:B->bool`;
        `ring_mul l' (ring_sub l' x r) (ring_inv l' ((j:B->C) p))`]
        CURVE_INTEGRAL_OF_PLACES) THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_INV] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(w:C->bool) IN W` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
        `j:B->C`; `v:B->bool`; `w:C->bool`; `p:B`] CURVE_ORD_RESTRICT) THEN
      ASM_SIMP_TAC[INT_MUL_RID] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
        `w:C->bool`; `(j:B->C) p`] CURVE_ORD_INV) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
        check (fun th -> concl th =
        `curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w`)) THEN
      SUBGOAL_THEN
       `ramification_index (subring_generated l v,subring_generated l' w)
         (j:B->C) {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}
        <= N`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ABBREV_TAC
       `e = ramification_index (subring_generated l v,subring_generated l' w)
             (j:B->C)
             {u | u IN w /\ (u = ring_0 l' \/ ~(ring_inv l' u IN w))}` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
        `w:C->bool`; `&N:int`; `--(&e):int`;
        `ring_sub l' x r:C`; `ring_inv l' ((j:B->C) p)`]
        CURVE_APPROX_NEAR_MUL) THEN
      ASM_SIMP_TAC[RING_SUB; RING_INV; INT_LE_REFL] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_INV] THEN
      UNDISCH_TAC `e <= (N:num)` THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
      UNDISCH_TAC
       `&N + --(&e) <= curve_ord l' w
          (ring_mul l' (ring_sub l' x r) (ring_inv l' ((j:B->C) p)))` THEN
      INT_ARITH_TAC;
      MP_TAC(ISPECL [`l':C ring`; `(j:B->C) p`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(RING_RULE
       `ring_mul l' ((j:B->C) p) (ring_inv l' (j p)) = ring_1 l'
        ==> x = ring_add l' r (ring_mul l' (j p)
                 (ring_mul l' (ring_sub l' x r) (ring_inv l' (j p))))`) THEN
      ASM_SIMP_TAC[RING_INV]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `M:C ring`;
    `subring_generated l' (Sc:C->bool)`; `j:B->C`; `j:B->C`; `I:C->C`;
    `p:B`] FINITE_ALGEBRA_NAKAYAMA_SURJECTIVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "M" THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
                   CARRIER_SUBRING_GENERATED_SUBRING] THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      EXPAND_TAC "Sc" THEN
      MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_CLOSURE_FINITE THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN CONJ_TAC THENL
       [EXPAND_TAC "M" THEN
        MP_TAC(ISPECL [`l':C ring`; `(y:C) INSERT IMAGE (j:B->C) v`]
          RING_HOMOMORPHISM_INCLUSION) THEN
        REWRITE_TAC[GSYM I_DEF];
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_I]];
      REWRITE_TAC[I_THM];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`;
        `{u:B | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}`]
        LOCAL_RING_JACOBSON_RADICAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
          `{u:B | u IN v /\ (u = ring_0 l \/ ~(ring_inv l u IN v))}`]
          CURVE_PLACE_MAXIMAL_IDEAL) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
        `ring_inv l (p:B)`] CURVE_PLACE_MEM_ORD) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
        `p:B`] CURVE_ORD_INV) THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
      REWRITE_TAC[INT_ARITH `~(&0:int <= -- &1)`];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; I_THM;
       CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
        SUBRING_GENERATED))));
       CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
        SUBRING_GENERATED))))]];
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_I] THEN
    DISCH_THEN(ASSUME_TAC o SYM)] THEN
  EXISTS_TAC `y:C` THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(y:C) IN Sc` THEN EXPAND_TAC "Sc" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    EXISTS_TAC `(c:(C->bool)->A) w` THEN
    SUBGOAL_THEN `(w:C->bool) IN W` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The trace of a regular differential                                       *)
(* ------------------------------------------------------------------------- *)

(* The minimal polynomial of an element integral over a valuation subring    *)
(* has its coefficients there                                                *)
let MINIMAL_POLYNOMIAL_VALUATION_SUBRING = prove
 (`!(l:B ring) (l':C ring) j v y.
        field_extension (l,l') j /\ algebraic_over (l,l') j y /\
        valuation_subring l v /\
        integral_element (subring_generated l v,l') j y
        ==> !n. coeff n (minimal_polynomial (l,l') j y) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of l /\ field (l:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring; field_extension]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_element] o
    check (fun th -> concl th =
      `integral_element (subring_generated l v,l') (j:B->C) y`)) THEN
  REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:(1->num)->B` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `q:(1->num)->B`]
    IN_POLY_RING_SUBRING_GENERATED_COEFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `y:C`; `q:(1->num)->B`]
    MINIMAL_POLYNOMIAL_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `l:B ring`; `I:B->B`;
                 `minimal_polynomial (l,l') (j:B->C) y`; `q:(1->num)->B`]
    INTEGRAL_ELEMENT_MONIC_DIVISOR_GEN) THEN
  ASM_SIMP_TAC[I_O_ID; MINIMAL_POLYNOMIAL_IN_CARRIER;
               MINIMAL_POLYNOMIAL_MONIC] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `v:B->bool`] RING_HOMOMORPHISM_INCLUSION) THEN
    REWRITE_TAC[GSYM I_DEF];
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[]]);;

(* S = O_v[y] gives l(y) = l'                                                *)
let CURVE_MONOGENIC_GENERATOR = prove
 (`!k l l' (h:A->B) (j:B->C) v y.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v /\
        y IN ring_carrier l' /\
        {x | integral_element (subring_generated l v,l') j x} =
        ring_carrier(subring_generated l' (y INSERT IMAGE j v))
        ==> subring_generated l' (y INSERT IMAGE j (ring_carrier l)) = l' /\
            !x. x IN ring_carrier l'
                ==> x IN ring_carrier
                      (subfield_generated l'
                        (y INSERT IMAGE j (ring_carrier l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field (l':C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  SUBGOAL_THEN `algebraic_over (l,l') (j:B->C) y` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `y:C`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated l' ((y:C) INSERT IMAGE (j:B->C) v))
    SUBSET ring_carrier(subfield_generated l' (y INSERT IMAGE j
                                                 (ring_carrier l)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      can (find_term ((=) `subfield_generated:C ring->(C->bool)->C ring`))
          (concl th))) THEN
    MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `(s:B->bool) SUBSET t ==> (y:C) INSERT IMAGE (j:B->C) s SUBSET
                               y INSERT IMAGE j t`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l'
        ==> x IN ring_carrier (subfield_generated l'
                 ((y:C) INSERT IMAGE (j:B->C) (ring_carrier l)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`] CURVE_INTEGRAL_CLOSURE_DEDEKIND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[field_of_fractions] THEN
    DISCH_THEN(MP_TAC o SPEC `x:C` o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[I_THM; SUBRING_GENERATED_BY_SUBRING_GENERATED;
                    CONJUNCT1(CONJUNCT2 SUBRING_GENERATED)] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC
     `F' = ring_carrier(subfield_generated l'
             ((y:C) INSERT IMAGE (j:B->C) (ring_carrier l)))` THEN
    SUBGOAL_THEN `(F':C->bool) subfield_of l' /\ (a:C) IN F' /\ b IN F'`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "F'" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:C) IN ring_carrier l' /\ b IN ring_carrier l'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `x = ring_mul l' (ring_inv l' b) (a:C)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `a:C`)) THEN
      MP_TAC(ISPECL [`l':C ring`; `b:C`] FIELD_MUL_LINV) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(RING_RULE
       `ring_mul l' (ring_inv l' b) b = ring_1 l'
        ==> x = ring_mul l' (ring_inv l' b) (ring_mul l' b (x:C))`) THEN
      ASM_SIMP_TAC[RING_INV];
      MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_SIMP_TAC[IN_SUBFIELD_INV]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated l'
     ((y:C) INSERT IMAGE (j:B->C) (ring_carrier l))) = ring_carrier l'`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    ASM_REWRITE_TAC[SUBSET];
    REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER]]);;

(* A k-derivation of l extends along a finite separable l -> l' (primitive   *)
(* element and a lift into the trivial extension ring)                       *)
let DERIVATION_EXTEND_SEPARABLE = prove
 (`!k l l' (h:A->B) (j:B->C) D.
        ring_homomorphism(k,l) h /\
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        derivation (k,l) h (ring_module l) D
        ==> ?D'. derivation (k,l') (j o h) (ring_module l') D' /\
                 !a. a IN ring_carrier l ==> D'(j a) = j(D a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `ring_homomorphism(l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> concl th =
      `derivation (k,l) (h:A->B) (ring_module l) D`)) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`]
    PRIMITIVE_ELEMENT_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `algebraic_over (l,l') (j:B->C) y /\ separable_element (l,l') j y`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[separable_extension; algebraic_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`;
                 `\x:B. (j:B->C) x,((j:B->C) o (D:B->B)) x`; `y:C`]
    TRIVIAL_EXTENSION_LIFT_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION THEN
    EXISTS_TAC `k:A ring` THEN EXISTS_TAC `h:A->B` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    REWRITE_TAC[derivation; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                o_THM] THEN
    FIRST_ASSUM((fun th ->
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
      ASSUME_TAC(MATCH_MP
        (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) o
      check (fun th -> concl th = `ring_homomorphism(l,l') (j:B->C)`)) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
    MP_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `lf:C->C#C` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `SND o (lf:C->C#C)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_DERIVATION THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP; o_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[o_THM] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ASM_SIMP_TAC[o_THM]]);;

(* Two ring identities for the polynomial induction below                    *)
let SUBRING_SUB_ADD_CLOSED = prove
 (`!(s:B ring) R a b c d e.
        R subring_of s /\
        a IN ring_carrier s /\ b IN ring_carrier s /\ c IN ring_carrier s /\
        d IN ring_carrier s /\ e IN ring_carrier s /\
        ring_sub s a (ring_mul s c e) IN R /\
        ring_sub s b (ring_mul s d e) IN R
        ==> ring_sub s (ring_add s a b) (ring_mul s (ring_add s c d) e) IN R`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub s (ring_add s a b) (ring_mul s (ring_add s c d) e) =
    ring_add s (ring_sub s a (ring_mul s c e))
               (ring_sub s b (ring_mul s d (e:B)))`
  SUBST1_TAC THENL
   [MP_TAC(RING_RULE
     `ring_sub s (ring_add s a b) (ring_mul s (ring_add s c d) e) =
      ring_add s (ring_sub s a (ring_mul s c e))
                 (ring_sub s b (ring_mul s d (e:B)))`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]]);;

let SUBRING_SUB_LEIBNIZ = prove
 (`!(s:B ring) R a b da db a' b' e.
        R subring_of s /\
        a IN ring_carrier s /\ b IN ring_carrier s /\
        da IN ring_carrier s /\ db IN ring_carrier s /\
        a' IN ring_carrier s /\ b' IN ring_carrier s /\ e IN ring_carrier s /\
        a IN R /\ b IN R /\
        ring_sub s da (ring_mul s a' e) IN R /\
        ring_sub s db (ring_mul s b' e) IN R
        ==> ring_sub s (ring_add s (ring_mul s a db) (ring_mul s b da))
             (ring_mul s (ring_add s (ring_mul s a' b) (ring_mul s a b')) e)
            IN R`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub s (ring_add s (ring_mul s a db) (ring_mul s b da))
     (ring_mul s (ring_add s (ring_mul s a' b) (ring_mul s a b')) e) =
    ring_add s (ring_mul s a (ring_sub s db (ring_mul s b' e)))
               (ring_mul s b (ring_sub s da (ring_mul s a' (e:B))))`
  SUBST1_TAC THENL
   [MP_TAC(RING_RULE
     `ring_sub s (ring_add s (ring_mul s a db) (ring_mul s b da))
       (ring_mul s (ring_add s (ring_mul s a' b) (ring_mul s a b')) e) =
      ring_add s (ring_mul s a (ring_sub s db (ring_mul s b' e)))
                 (ring_mul s b (ring_sub s da (ring_mul s a' (e:B))))`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[IN_SUBRING_MUL]]);;

(* The differential of f(y): D(f(y)) - f'(y) D(y) lies in a subring R        *)
(* containing y, j(r) and D(j(r))                                            *)
let DERIVATION_POLY_EXTEND_SUBRING = prove
 (`!(t:K ring) (r:A ring) (s:B ring) g (j:A->B) D R y p.
        ring_homomorphism(r,s) j /\ derivation (t,s) g (ring_module s) D /\
        R subring_of s /\ y IN R /\
        (!a. a IN ring_carrier r ==> j a IN R /\ D(j a) IN R) /\
        p IN ring_carrier(poly_ring r (:1))
        ==> poly_extend (r,s) j (\u. y) p IN R /\
            ring_sub s (D(poly_extend (r,s) j (\u. y) p))
              (ring_mul s (poly_extend (r,s) j (\u. y) (poly_deriv r p))
                          (D y)) IN R`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  DISCH_TAC THEN REWRITE_TAC[DERIVATION_RING_MODULE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(R:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (:1),s)
    (poly_extend (r,s) (j:A->B) (\u:1. y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
    ASSUME_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
      (CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] th)))) THEN
  SUBGOAL_THEN
   `!p q. p IN ring_carrier(poly_ring r (:1)) /\
          q IN ring_carrier(poly_ring r (:1))
          ==> poly_deriv r (ring_add (poly_ring r (:1)) p q) =
              ring_add (poly_ring r (:1)) (poly_deriv r p) (poly_deriv r q) /\
              poly_deriv r (ring_mul (poly_ring r (:1)) p q) =
              ring_add (poly_ring r (:1))
               (ring_mul (poly_ring r (:1)) (poly_deriv (r:A ring) p) q)
               (ring_mul (poly_ring r (:1)) p (poly_deriv r q))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN
    SIMP_TAC[POLY_DERIV_ADD; POLY_DERIV_MUL; RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (:1))
        ==> p IN ring_carrier(poly_ring r (:1)) /\
            poly_extend (r,s) (j:A->B) (\u:1. y) p IN R /\
            ring_sub s ((D:B->B)(poly_extend (r,s) j (\u. y) p))
              (ring_mul s (poly_extend (r,s) j (\u. y) (poly_deriv r p))
                          (D y)) IN R`
  (fun th -> MP_TAC(SPEC `p:(1->num)->A` th) THEN
              ASM_REWRITE_TAC[] THEN SIMP_TAC[]) THEN
  MATCH_MP_TAC POLY_RING_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_EXTEND_CONST; POLY_DERIV_CONST;
                 POLY_EXTEND_0] THEN
    SUBGOAL_THEN
     `(D:B->B)((j:A->B) c) IN ring_carrier s /\ D y IN ring_carrier s`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO];
    X_GEN_TAC `i:1` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i = one` SUBST1_TAC THENL [MESON_TAC[one]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_VAR; IN_UNIV; POLY_EXTEND_VAR; POLY_DERIV_VAR;
                 POLY_EXTEND_CONST; RING_1] THEN
    SUBGOAL_THEN `(j:A->B)(ring_1 r) = ring_1 s` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_SUB_REFL; IN_SUBRING_0];
    MAP_EVERY X_GEN_TAC [`p1:(1->num)->A`; `q1:(1->num)->A`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; POLY_DERIV_IN_CARRIER; IN_SUBRING_ADD] THEN
    SUBGOAL_THEN
     `poly_extend (r,s) (j:A->B) (\u:1. y) p1 IN ring_carrier s /\
      poly_extend (r,s) j (\u:1. y) q1 IN ring_carrier s /\
      poly_extend (r,s) j (\u:1. y) (poly_deriv r p1) IN ring_carrier s /\
      poly_extend (r,s) j (\u:1. y) (poly_deriv r q1) IN ring_carrier s`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(D:B->B) y IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUBRING_SUB_ADD_CLOSED THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`p1:(1->num)->A`; `q1:(1->num)->A`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD; POLY_DERIV_IN_CARRIER;
                 IN_SUBRING_MUL] THEN
    SUBGOAL_THEN
     `poly_extend (r,s) (j:A->B) (\u:1. y) p1 IN ring_carrier s /\
      poly_extend (r,s) j (\u:1. y) q1 IN ring_carrier s /\
      poly_extend (r,s) j (\u:1. y) (poly_deriv r p1) IN ring_carrier s /\
      poly_extend (r,s) j (\u:1. y) (poly_deriv r q1) IN ring_carrier s`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(D:B->B) y IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; POLY_DERIV_IN_CARRIER] THEN
    MATCH_MP_TAC SUBRING_SUB_LEIBNIZ THEN ASM_SIMP_TAC[]]);;

(* The trace of a regular differential is regular: if g d(j p) is regular at *)
(* every place over v (p of order 1 at v), then Tr g is in v (k              *)
(* algebraically closed; every characteristic)                               *)
let CURVE_TRACE_DIFFERENTIAL_REGULAR = prove
 (`!k l l' (h:A->B) (j:B->C) v p g.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_extension (k,l') (j o h) /\
        curve_over (k,l') (j o h) /\
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        curve_place (k,l) h v /\ p IN ring_carrier l /\ curve_ord l v p = &1 /\
        g IN ring_carrier l' /\
        (!w. curve_place (k,l') (j o h) w /\
             (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
             ==> curve_kahler_coeff (k,l') (j o h) (curve_uniformizer l' w)
                  (SND(kahler_module (k,l') (j o h)) g
                    (kahler_d (k,l') (j o h) (j p))) IN w)
        ==> algebra_trace (l,l') j g IN v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "reg"))))))))))))) THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC
  THENL [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,l') (j:B->C) /\
                ring_homomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_INTEGRAL_CLOSURE_MONOGENIC_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[CURVE_OVER_IMP]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yw")))) THEN
  ABBREV_TAC
   `Sc = {x | integral_element (subring_generated l v,l') (j:B->C) x}` THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:C) IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `y:C`] CURVE_MONOGENIC_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebraic_over (l,l') (j:B->C) y /\ separable_element (l,l') j y`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension;
                  separable_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:B) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[transcendental_over] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x0:B`; `v:B->bool`;
                 `p:B`] CURVE_UNIFORMIZER_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `D:B->B`] DERIVATION_EXTEND_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D':C->C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[transcendental_over] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `algebraic_extension
     (subfield_generated l' (x1 INSERT IMAGE ((j:B->C) o (h:A->B))
                                    (ring_carrier k)),l') I`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  ABBREV_TAC `f = minimal_polynomial (l,l') (j:B->C) y` THEN
  SUBGOAL_THEN `!n. coeff n (f:(1->num)->B) IN v` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC MINIMAL_POLYNOMIAL_VALUATION_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(1->num)->B) IN ring_carrier(poly_ring l (:1)) /\
    f IN ring_carrier(poly_ring (subring_generated l v) (:1)) /\
    poly_separable l f /\
    poly_extend (l,l') (j:B->C) (\u. y) f = ring_0 l'`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(f:(1->num)->B) IN ring_carrier(poly_ring l (:1))`
    ASSUME_TAC THENL
     [EXPAND_TAC "f" THEN MATCH_MP_TAC MINIMAL_POLYNOMIAL_IN_CARRIER THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_POLY_RING_SUBRING_GENERATED_COEFF] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "f" THEN ASM_SMT_TAC[separable_element];
      EXPAND_TAC "f" THEN MATCH_MP_TAC MINIMAL_POLYNOMIAL_VANISHES THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `fd = poly_extend (l,l') (j:B->C) (\u. y) (poly_deriv l f)` THEN
  SUBGOAL_THEN `(fd:C) IN ring_carrier l' /\ ~(fd = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `f:(1->num)->B`;
                   `y:C`] POLY_SEPARABLE_ROOT_DERIV) THEN
    ASM_SIMP_TAC[poly_eval; GSYM POLY_EXTEND_EVALUATE] THEN
    FIRST_ASSUM((fun th ->
      REWRITE_TAC[GSYM(MATCH_MP POLY_EXTEND_EVALUATE th)]) o
      check (fun th -> concl th = `ring_homomorphism(l,l') (j:B->C)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring l (:1),l')
       (poly_extend (l,l') (j:B->C) (\u:1. y))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "fd" THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; POLY_DERIV_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [DERIVATION_RING_MODULE] o check (fun th -> concl th =
    `derivation (k,l') ((j:B->C) o (h:A->B)) (ring_module l') D'`)) THEN
  SUBGOAL_THEN `ring_mul l' fd ((D':C->C) y) IN Sc` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `subring_generated l (v:B->bool)`;
      `l':C ring`; `(j:B->C) o (h:A->B)`; `j:B->C`; `D':C->C`;
      `ring_carrier(subring_generated l' ((y:C) INSERT IMAGE (j:B->C) v))`;
      `y:C`; `f:(1->num)->B`] DERIVATION_POLY_EXTEND_SUBRING) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
                   SUBRING_SUBRING_GENERATED;
                   CARRIER_SUBRING_GENERATED_SUBRING] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_INSERT];
        X_GEN_TAC `a:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(a:B) IN ring_carrier l /\ (D:B->B) a IN v`
        STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED;
                    POLY_DERIV_SUBRING_GENERATED] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `(D':C->C) (ring_0 l') = ring_0 l'` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `ring_module l':C group#(C->C->C)`; `D':C->C`]
        DERIVATION_0) THEN
      ASM_REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l' fd ((D':C->C) y) IN ring_carrier l'`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_LZERO] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul l' fd ((D':C->C) y) =
      ring_neg l' (ring_neg l' (ring_mul l' fd (D' y)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_NEG_NEG];
      MATCH_MP_TAC IN_SUBRING_NEG THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
        (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
        ==> ring_mul l' g fd IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
      check (fun th -> concl th =
      `curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`] CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `u = curve_uniformizer l' (w:C->bool)` THEN STRIP_TAC THEN
    USE_THEN "yw" (MP_TAC o SPEC `w:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "reg" (MP_TAC o SPEC `w:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(j:B->C)(h(c:A)) IN ring_carrier l' /\ j p IN ring_carrier l'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ABBREV_TAC `z = ring_sub l' y ((j:B->C)(h(c:A)))` THEN
    SUBGOAL_THEN `(z:C) IN ring_carrier l'` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `x1:C`;
                   `w:C->bool`; `u:C`; `z:C`]
      CURVE_KAHLER_D_UNIFORMIZER_UNIT_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `un:C` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `al = curve_kahler_coeff (k,l') ((j:B->C) o (h:A->B)) u
            (kahler_d (k,l') (j o h) (j(p:B)))` THEN
    SUBGOAL_THEN `(al:C) IN ring_carrier l'` ASSUME_TAC THENL
     [EXPAND_TAC "al" THEN REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `kahler_d (k,l') ((j:B->C) o (h:A->B)) (j(p:B)) =
      SND(kahler_module (k,l') (j o h)) al (kahler_d (k,l') (j o h) u)`
    ASSUME_TAC THENL
     [EXPAND_TAC "al" THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER THEN
      EXISTS_TAC `x1:C` THEN EXISTS_TAC `w:C->bool` THEN
      ASM_SIMP_TAC[KAHLER_D_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_kahler_coeff (k,l') ((j:B->C) o (h:A->B)) u
       (SND(kahler_module (k,l') (j o h)) g
         (kahler_d (k,l') (j o h) (j(p:B)))) = ring_mul l' g al`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `g:C`;
                     `al:C`; `kahler_d (k,l') ((j:B->C) o (h:A->B)) u`]
        KAHLER_MODULE_MUL_SMUL) THEN
      ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CURVE_KAHLER_COEFF_EQ_UNIFORMIZER THEN
      EXISTS_TAC `x1:C` THEN EXISTS_TAC `w:C->bool` THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l' al ((D':C->C) u) = ring_1 l'` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `x1:C`;
                     `w:C->bool`; `u:C`; `D':C->C`; `(j:B->C) p`]
        CURVE_DERIVATION_CHAIN_RULE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `(D':C->C) z = ring_mul l' un (D' u)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `x1:C`;
                     `w:C->bool`; `u:C`; `D':C->C`; `z:C`]
        CURVE_DERIVATION_CHAIN_RULE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC CURVE_KAHLER_COEFF_EQ_UNIFORMIZER THEN
      EXISTS_TAC `x1:C` THEN EXISTS_TAC `w:C->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(D':C->C) y = D' z` ASSUME_TAC THENL
     [SUBGOAL_THEN `(y:C) = ring_add l' z ((j:B->C)(h(c:A)))` SUBST1_TAC
      THENL
       [EXPAND_TAC "z" THEN
        MP_TAC(RING_RULE
         `ring_add l' (ring_sub l' y ((j:B->C)(h(c:A)))) (j(h c)) =
          (y:C)`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(D':C->C)((j:B->C)(h(c:A))) = ring_0 l'` SUBST1_TAC
      THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `c:A` o check (fun th ->
          can (find_term ((=) `ring_0 l':C`)) (concl th) &&
          can (find_term ((=) `D':C->C`)) (concl th) &&
          is_forall(concl th) &&
          can (find_term ((=) `ring_carrier (k:A ring)`)) (concl th))) THEN
        ASM_REWRITE_TAC[o_THM];
        ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(D':C->C) u IN ring_carrier l' /\ D' y IN ring_carrier l'`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l' g fd =
      ring_mul l' (ring_mul l' (ring_mul l' g al)
                               (ring_mul l' fd ((D':C->C) y)))
                  (ring_inv l' un)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l':C ring`; `un:C`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(D':C->C) y = ring_mul l' un (D' u)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(RING_RULE
       `ring_mul l' al ((D':C->C) u) = ring_1 l' /\
        D' y = ring_mul l' un (D' u) /\
        ring_mul l' un (ring_inv l' un) = ring_1 l'
        ==> ring_mul l' g fd =
            ring_mul l' (ring_mul l' (ring_mul l' g al)
                                     (ring_mul l' fd (D' y)))
                        (ring_inv l' un)`) THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l' fd ((D':C->C) y) IN w` ASSUME_TAC THENL
     [SUBGOAL_THEN `(Sc:C->bool) SUBSET w` MP_TAC THENL
       [EXPAND_TAC "Sc" THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                       `j:B->C`; `v:B->bool`; `w:C->bool`]
          CURVE_PLACE_CENTRE) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `ring_mul l' fd ((D':C->C) y) IN Sc` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l' un IN (w:C->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `un:C`] CURVE_PLACE_UNIT_ORD) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l' g al IN (w:C->bool)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `curve_kahler_coeff (k,l') ((j:B->C) o (h:A->B)) u
         (SND(kahler_module (k,l') (j o h)) g
           (kahler_d (k,l') (j o h) (j(p:B)))) IN w` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l' g fd IN
    ring_carrier(subring_generated l' ((y:C) INSERT IMAGE (j:B->C) v))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_mul l' (g:C) fd IN (Sc:C->bool)` MP_TAC THENL
     [EXPAND_TAC "Sc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j:B->C`; `v:B->bool`; `ring_mul l' g fd:C`]
        CURVE_INTEGRAL_OF_PLACES) THEN
      ASM_SIMP_TAC[RING_MUL];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_div l' (ring_mul l' g fd) fd = (g:C)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`l':C ring`; `fd:C`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(RING_RULE
     `ring_mul l' fd (ring_inv l' fd) = ring_1 l'
      ==> ring_mul l' (ring_mul l' g fd) (ring_inv l' fd) = (g:C)`) THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `v:B->bool`; `y:C`;
                 `ring_mul l' g fd:C`] ALGEBRA_TRACE_EULER_LEMMA) THEN
  ASM_REWRITE_TAC[]);;
