(* ========================================================================= *)
(* Spans of integer power series over a valuation ring, inside the Laurent   *)
(* series.                                                                   *)
(*                                                                           *)
(* k a field, v a valuation subring with maximal ideal m, N an additive      *)
(* subgroup of Z[[q]]. The v-span of the images of N in k((q)),              *)
(*   ring_span (subring_generated k v,laurent_field k) (laurent_const k)     *)
(*             (IMAGE (int_series_c k) N),                                   *)
(* consists of series with coefficients in v (LAURENT_SUBRING_SPAN_INTEGRAL) *)
(* and corresponds to the span over v of the images of N in v[[q]] and to    *)
(* a part of the span over k in k[[q]] (LAURENT_EMBED_SUBRING_MODULE_SPAN,   *)
(* LAURENT_SUBRING_SPAN_EMBED). For N saturated every nonzero element of the *)
(* k-span is a constant times an element of the v-span with nonzero          *)
(* reduction modulo m (INT_QEXP_SUBRING_SPAN_SCALE, from                     *)
(* POWSER_EXISTS_EQ_C_MUL_MAP_AND_MEM_SPAN_OF_SATURATED), and an element of  *)
(* the v-span whose reduction is zero is a constant of m times an element    *)
(* of the v-span (INT_QEXP_SUBRING_SPAN_NONPRIMITIVE).                       *)
(* ========================================================================= *)

let mg_red_span_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ffk_gaussrp.ml";;
type_invention_error := true;;

let mg_red_span_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Constants and integer series have coefficients in every subring; an       *)
(* integer series with constant term 1 and its inverse.                      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_CONST_INTEGRAL_COEFFS = prove
 (`!(k:B ring) v a.
        field k /\ v subring_of k /\ a IN v
        ==> laurent_const k a IN laurent_integral_coeffs k v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[LAURENT_CONST] THEN GEN_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_0]);;

let INT_SERIES_C_INTEGRAL_COEFFS = prove
 (`!(k:B ring) v (p:(1->num)->int).
        field k /\ v subring_of k
        ==> int_series_c k p IN laurent_integral_coeffs k v`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM;
              INT_SERIES_POWSER_CLAUSES] THEN
  MP_TAC(ISPEC `k:B ring` LRF_EMBED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_EMBED; INT_SERIES_POWSER_CLAUSES] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[COEFF; o_THM] THEN
  ASM_SIMP_TAC[IN_SUBRING_INT; IN_SUBRING_0]);;

let INT_SERIES_C_MUL_INV_CONST_1 = prove
 (`!(k:B ring) (p:(1->num)->int).
        field k /\ coeff 0 p = &1
        ==> ring_mul (laurent_field k) (int_series_c k p)
              (int_series_c k (ring_inv (powser_ring integer_ring (:1)) p)) =
            ring_1(laurent_field k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:B ring` INT_SERIES_C_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit (powser_ring integer_ring (:1)) (p:(1->num)->int)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_UNIT_POWSER_RING; POWSER_RING_1_IN_CARRIER] THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    UNDISCH_TAC `coeff 0 (p:(1->num)->int) = &1` THEN
    REWRITE_TAC[COEFF_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 INTEGER_RING)));
                RING_UNIT_1];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`p:(1->num)->int`; `ring_inv (powser_ring integer_ring (:1))
       (p:(1->num)->int)`] o
   MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[POWSER_RING_1_IN_CARRIER; INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_MUL_RINV] THEN
  FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1));;

(* ------------------------------------------------------------------------- *)
(* From the span over v in v[[q]] to the v-span inside k((q)).               *)
(* ------------------------------------------------------------------------- *)

let LAURENT_EMBED_SUBRING_MODULE_SPAN = prove
 (`!(k:B ring) v (N:((1->num)->int)->bool) (u:(1->num)->B).
        field k /\ v subring_of k /\
        u IN module_span (subring_generated (k:B ring) v) (algebra_module
            (subring_generated (k:B ring) v,powser_ring (subring_generated (k:B
            ring) v) (:1)) (poly_const (subring_generated (k:B ring) v)))
            (IMAGE (\p:(1->num)->int. ring_of_int (subring_generated (k:B ring)
            v) o p) N)
        ==> (!i. u i IN v) /\ laurent_embed k u IN ring_span (subring_generated
            (k:B ring) v,laurent_field k) (laurent_const k) (IMAGE
            (int_series_c k) (N:((1->num)->int)->bool))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  SIMP_TAC[MODULE_SPAN_ALGEBRA_MODULE; RING_HOMOMORPHISM_POWSER_CONST] THEN
  SPEC_TAC(`u:(1->num)->B`,`u:(1->num)->B`) THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated (k:B ring) v) = v` ASSUME_TAC
      THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:B ring` LRF_EMBED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[poly_0; poly_const; COND_ID]) THEN
  MATCH_MP_TAC ring_span_INDUCT THEN
  CONJ_TAC THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES; poly_0; poly_const; COND_ID;
                CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[IN_SUBRING_0; RING_SPAN_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:(1->num)->int` THEN DISCH_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED; o_THM] THEN
    ASM_SIMP_TAC[IN_SUBRING_INT] THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(ISPEC `k:B ring`
      INT_SERIES_POWSER_CLAUSES)))] THEN
    MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    REWRITE_TAC[INT_SERIES_POWSER_CLAUSES] THEN
    ASM_SIMP_TAC[INT_SERIES_POWSER_CLAUSES];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:(1->num)->B`; `y:(1->num)->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_add (powser_ring (subring_generated (k:B ring) v) (:1))
        (x:(1->num)->B) y = poly_add k x y`
    SUBST1_TAC THENL
     [REWRITE_TAC[POWSER_RING_CLAUSES; poly_add; CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:(1->num)->B) IN ring_carrier(powser_ring (k:B ring) (:1)) /\
         (y:(1->num)->B) IN ring_carrier(powser_ring (k:B ring) (:1))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[POWSER_RING_1_IN_CARRIER] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[poly_add] THEN ASM_SIMP_TAC[IN_SUBRING_ADD];
      ASM_SIMP_TAC[RING_SPAN_ADD]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `x:(1->num)->B`] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (powser_ring (subring_generated (k:B ring) v) (:1)) (poly_const
       (subring_generated (k:B ring) v) a) (x:(1->num)->B) = (\i:1->num.
       ring_mul k a (x i)) /\
    ring_mul (powser_ring (k:B ring) (:1)) (poly_const k a) x = (\i:1->num.
        ring_mul k (a:B) (x i))`
  (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "km")) THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES] THEN CONJ_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POWSER_MUL_CONST o lhand o snd) THEN
    ASM_SIMP_TAC[ring_powerseries; INFINITE; FINITE_MONOMIAL_VARS_1;
                 CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  REMOVE_THEN "km" (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `poly_const k (a:B) IN ring_carrier(powser_ring (k:B ring) (:1)) /\
       (x:(1->num)->B) IN ring_carrier(powser_ring (k:B ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING_1_IN_CARRIER; poly_const] THEN CONJ_TAC THEN
    GEN_TAC THEN TRY COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_RING_CLAUSES; GSYM laurent_const] THEN
  MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[LAURENT_CONST]);;

(* ------------------------------------------------------------------------- *)
(* From the v-span inside k((q)) to the span over k in k[[q]].               *)
(* ------------------------------------------------------------------------- *)

let LAURENT_SUBRING_SPAN_EMBED = prove
 (`!(k:B ring) v (N:((1->num)->int)->bool)
     (ys:((1->num)->B)#((1->num)->B)->bool).
        field k /\ v subring_of k /\ ys IN ring_span (subring_generated (k:B
            ring) v,laurent_field k) (laurent_const k) (IMAGE (int_series_c k)
            (N:((1->num)->int)->bool))
        ==> ?vs. vs IN ring_span (k:B ring,powser_ring k (:1)) (poly_const k)
            (IMAGE (\p:(1->num)->int. ring_of_int k o p)
            (N:((1->num)->int)->bool)) /\ ys = laurent_embed k vs`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  SPEC_TAC(`ys:((1->num)->B)#((1->num)->B)->bool`,`ys:((1->num)->B)#((1->
      num)->B)->bool`) THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated (k:B ring) v) = v` ASSUME_TAC
      THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:B ring` LRF_EMBED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN ring_span (k:B ring,powser_ring k (:1)) (poly_const k)
      (IMAGE (\p:(1->num)->int. ring_of_int k o p) (N:((1->num)->int)->bool))
      ==> x IN ring_carrier(powser_ring (k:B ring) (:1))` ASSUME_TAC THENL
   [MESON_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC ring_span_INDUCT THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ring_0(powser_ring (k:B ring) (:1))` THEN
       REWRITE_TAC[RING_SPAN_0] THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:(1->num)->int` THEN DISCH_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    EXISTS_TAC `ring_of_int (k:B ring) o (p:(1->num)->int)` THEN
    REWRITE_TAC[INT_SERIES_POWSER_CLAUSES] THEN
    MATCH_MP_TAC RING_SPAN_INC THEN
    REWRITE_TAC[INT_SERIES_POWSER_CLAUSES; IN_IMAGE] THEN
    EXISTS_TAC `p:(1->num)->int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y1:((1->num)->B)#((1->num)->B)->bool`;
       `y2:((1->num)->B)#((1->num)->B)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `v1:(1->num)->B` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `v2:(1->num)->B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_add (powser_ring (k:B ring) (:1)) v1 v2` THEN CONJ_TAC
        THENL
     [MATCH_MP_TAC RING_SPAN_ADD THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[POWSER_RING_CLAUSES]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `y1:((1->num)->B)#((1->num)->B)->bool`] THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `v1:(1->num)->B` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(a:B) IN ring_carrier k /\ poly_const k (a:B) IN ring_carrier(powser_ring
       (k:B ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul (powser_ring (k:B ring) (:1)) (poly_const k a) v1` THEN
      CONJ_TAC THENL
   [MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[POWSER_RING_CLAUSES; GSYM laurent_const]]);;

(* ------------------------------------------------------------------------- *)
(* The elements of the v-span have coefficients in v.                        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_SUBRING_SPAN_INTEGRAL = prove
 (`!(k:B ring) v (N:((1->num)->int)->bool)
     (ys:((1->num)->B)#((1->num)->B)->bool).
        field k /\ v subring_of k /\ ys IN ring_span (subring_generated (k:B
            ring) v,laurent_field k) (laurent_const k) (IMAGE (int_series_c k)
            (N:((1->num)->int)->bool))
        ==> ys IN laurent_integral_coeffs k v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  SPEC_TAC(`ys:((1->num)->B)#((1->num)->B)->bool`,`ys:((1->num)->B)#((1->
      num)->B)->bool`) THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`] LAURENT_INTEGRAL_COEFFS_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ring_span_INDUCT THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_0 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[INT_SERIES_C_INTEGRAL_COEFFS];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:B`; `x:((1->num)->B)#((1->num)->B)->bool`] THEN
        STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LAURENT_CONST_INTEGRAL_COEFFS THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(a:B) IN ring_carrier(subring_generated (k:B ring) v)` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]]);;

(* ------------------------------------------------------------------------- *)
(* An integer outside the maximal ideal of a valuation ring: its powers are  *)
(* units of the valuation ring.                                              *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_OF_INT_POW_INV = prove
 (`!(k:B ring) v m n a.
        valuation_subring k v /\ maximal_ideal (subring_generated (k:B ring) v)
            m /\
        ~(ring_of_int k n IN m)
        ==> ?c. c IN v /\ ring_mul k c (ring_of_int k (n pow a)) = ring_1 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring) /\ (v:B->bool) subring_of k`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  ABBREV_TAC `x:B = ring_of_int k n` THEN
  SUBGOAL_THEN `(x:B) IN v` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:B = ring_0 k) /\ ring_inv k x IN v` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `x:B`]
      RING_UNIT_SUBRING_GENERATED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`subring_generated (k:B ring) v`; `m:B->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_IMP_LOCAL] THEN
    DISCH_THEN(fun th -> UNDISCH_TAC `~((x:B) IN m)` THEN SUBST1_TAC th) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  EXISTS_TAC `ring_pow k (ring_inv k (x:B)) a` THEN
  ASM_SIMP_TAC[IN_SUBRING_POW; RING_OF_INT_POW] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_LINV; RING_POW_ONE]);;

(* ------------------------------------------------------------------------- *)
(* Scaling: for a saturated subgroup N of Z[[q]] a nonzero element of the    *)
(* k-span of N is a constant times an element of the v-span with nonzero     *)
(* reduction.                                                                *)
(* ------------------------------------------------------------------------- *)

let INT_QEXP_SUBRING_SPAN_SCALE = prove
 (`!(k:B ring) v m (N:((1->num)->int)->bool) (vs:(1->num)->B).
        field k /\ valuation_subring k v /\ maximal_ideal (subring_generated
            (k:B ring) v) m /\
        N subgroup_of ring_additive_group (powser_ring integer_ring (:1)) /\
        (!(n:int) p. ~(n = &0) /\ (\i. n * p i) IN N ==> p IN N) /\
        vs IN ring_span (k:B ring,powser_ring k (:1)) (poly_const k) (IMAGE
            (\p:(1->num)->int. ring_of_int k o p) (N:((1->num)->int)->bool)) /\
            ~(vs = ring_0(powser_ring (k:B ring) (:1)))
        ==> ?c ys. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                   ys IN ring_span (subring_generated (k:B ring)
                       v,laurent_field k) (laurent_const k) (IMAGE
                       (int_series_c k) (N:((1->num)->int)->bool)) /\
                   ~(laurent_coeffmap (k:B ring,quotient_ring
                       (subring_generated k v) m) (ring_coset
                       (subring_generated k v) m) ys = ring_0(laurent_field
                       (quotient_ring (subring_generated (k:B ring) v) m))) /\
                   laurent_embed k vs = ring_mul (laurent_field (k:B ring))
                       (laurent_const k c) ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (k:B ring) v) m` ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal (subring_generated (k:B ring) v) m` THEN
    SIMP_TAC[maximal_ideal; proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated (k:B ring) v) m)`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated (k:B ring) v,quotient_ring
      (subring_generated (k:B ring) v) m) (ring_coset (subring_generated (k:B
      ring) v) m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN v ==> (ring_coset (subring_generated (k:B ring) v) m a
      = ring_0(quotient_ring (subring_generated (k:B ring) v) m) <=> a IN m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `v:B->bool`; `m:B->bool`; `N:((1->num)->int)->bool`;
       `vs:(1->num)->B`]
   POWSER_EXISTS_EQ_C_MUL_MAP_AND_MEM_SPAN_OF_SATURATED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[MODULE_SPAN_ALGEBRA_MODULE; RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `u:(1->num)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_TAC `i0:1->num`)
       ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `N:((1->num)->int)->bool`;
      `u:(1->num)->B`]
    LAURENT_EMBED_SUBRING_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `c:B` THEN EXISTS_TAC `laurent_embed k (u:(1->num)->B)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(u:(1->num)->B) IN ring_carrier(powser_ring (k:B ring) (:1)) /\ poly_const
       k (c:B) IN ring_carrier(powser_ring (k:B ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[POWSER_RING_1_IN_CARRIER] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPEC `k:B ring` LRF_EMBED) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[th; POWSER_RING_CLAUSES; GSYM laurent_const])] THEN
  MP_TAC(ISPECL [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`;
      `u:(1->num)->B`]
    LAURENT_COEFFMAP_INTEGRAL_EMBED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(ring_coset (subring_generated (k:B ring) v) m o (u:(1->num)->B)) IN
       ring_carrier(powser_ring (quotient_ring (subring_generated (k:B ring) v)
       m) (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING_1_IN_CARRIER; o_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
        `subring_generated (k:B ring) v` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP LAURENT_FIELD (ASSUME `field(quotient_ring (subring_generated
      (k:B ring) v) m)`)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`powser_ring (quotient_ring (subring_generated (k:B ring) v)
      m) (:1)`; `laurent_field (quotient_ring (subring_generated (k:B ring) v)
      m)`; `laurent_embed (quotient_ring (subring_generated (k:B ring) v) m)`;
      `ring_coset (subring_generated (k:B ring) v) m o (u:(1->num)->B)`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o C AP_THM `i0:1->num`) THEN
  REWRITE_TAC[o_THM; POWSER_RING_CLAUSES; poly_0; poly_const; COND_ID] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An element of the v-span with reduction zero is a constant, whose class   *)
(* in the residue field is zero, times an element of the v-span.             *)
(* ------------------------------------------------------------------------- *)

let INT_QEXP_SUBRING_SPAN_NONPRIMITIVE = prove
 (`!(k:B ring) v m (N:((1->num)->int)->bool)
     (ys:((1->num)->B)#((1->num)->B)->bool).
        field k /\ valuation_subring k v /\ maximal_ideal (subring_generated
            (k:B ring) v) m /\
        N subgroup_of ring_additive_group (powser_ring integer_ring (:1)) /\
        (!(n:int) p. ~(n = &0) /\ (\i. n * p i) IN N ==> p IN N) /\
        ys IN ring_span (subring_generated (k:B ring) v,laurent_field k)
            (laurent_const k) (IMAGE (int_series_c k)
            (N:((1->num)->int)->bool)) /\ laurent_coeffmap (k:B
            ring,quotient_ring (subring_generated k v) m) (ring_coset
            (subring_generated k v) m) ys = ring_0(laurent_field (quotient_ring
            (subring_generated (k:B ring) v) m))
        ==> ?c ys'. c IN v /\
                    laurent_const (quotient_ring (subring_generated (k:B ring)
                        v) m) (ring_coset (subring_generated (k:B ring) v) m c)
                        = ring_0(laurent_field (quotient_ring
                        (subring_generated (k:B ring) v) m)) /\
                    ys' IN ring_span (subring_generated (k:B ring)
                        v,laurent_field k) (laurent_const k) (IMAGE
                        (int_series_c k) (N:((1->num)->int)->bool)) /\
                    ys = ring_mul (laurent_field (k:B ring)) (laurent_const k
                        c) ys'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (k:B ring) v) m` ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal (subring_generated (k:B ring) v) m` THEN
    SIMP_TAC[maximal_ideal; proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated (k:B ring) v) m)`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated (k:B ring) v,quotient_ring
      (subring_generated (k:B ring) v) m) (ring_coset (subring_generated (k:B
      ring) v) m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field (k:B ring)) /\ field(laurent_field
      (quotient_ring (subring_generated (k:B ring) v) m))` STRIP_ASSUME_TAC
      THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`] LAURENT_INTEGRAL_COEFFS_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x. x IN laurent_integral_coeffs (k:B ring) v ==> x IN
      ring_carrier(laurent_field (k:B ring))` ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ys:((1->num)->B)#((1->num)->B)->bool) IN
      laurent_integral_coeffs (k:B ring) v /\ ring_1(laurent_field (k:B ring))
      IN laurent_integral_coeffs (k:B ring) v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LAURENT_SUBRING_SPAN_INTEGRAL THEN
      EXISTS_TAC `N:((1->num)->int)->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_coeffmap (k:B ring,quotient_ring (subring_generated k
      v) m) (ring_coset (subring_generated k v) m) (ring_1(laurent_field (k:B
      ring))) = ring_1(laurent_field (quotient_ring (subring_generated (k:B
      ring) v) m))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v)
       m`; `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`]
      LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1(laurent_field (quotient_ring (subring_generated (k:B
      ring) v) m)) = ring_0(laurent_field (quotient_ring (subring_generated
      (k:B ring) v) m)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  ASM_CASES_TAC `(ys:((1->num)->B)#((1->num)->B)->bool) = ring_0(laurent_field
      (k:B ring))` THENL
   [MAP_EVERY EXISTS_TAC [`ring_0 (k:B ring)`; `ring_0(laurent_field (k:B
       ring))`] THEN
    ASM_SIMP_TAC[IN_SUBRING_0; RING_SPAN_0] THEN
    MP_TAC(ISPEC `k:B ring` LAURENT_CONST) THEN
    MP_TAC(ISPEC `quotient_ring (subring_generated (k:B ring) v) m`
        LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
      check (fun th -> free_in `m:B->bool` (concl th))) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `N:((1->num)->int)->bool`;
      `ys:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_SUBRING_SPAN_EMBED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:(1->num)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN `~(vs = ring_0(powser_ring (k:B ring) (:1)))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `laurent_embed k (vs:(1->num)->B) =
        (ys:((1->num)->B)#((1->num)->B)->bool)` THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES] THEN ASM_SIMP_TAC[LRF_EMBED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `v:B->bool`; `m:B->bool`; `N:((1->num)->int)->bool`;
       `vs:(1->num)->B`]
   INT_QEXP_SUBRING_SPAN_SCALE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN
      `ys':((1->num)->B)#((1->num)->B)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (ASSUME_TAC o SYM))))))) THEN
  SUBGOAL_THEN `(ys':((1->num)->B)#((1->num)->B)->bool) IN
      laurent_integral_coeffs (k:B ring) v` ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_SUBRING_SPAN_INTEGRAL THEN
    EXISTS_TAC `N:((1->num)->int)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `v:B->bool`; `m:B->bool`; `c:B`;
       `ys:((1->num)->B)#((1->num)->B)->bool`; `ring_1(laurent_field (k:B
       ring))`; `ys':((1->num)->B)#((1->num)->B)->bool`; `ring_1(laurent_field
       (k:B ring))`]
   LAURENT_INTEGRAL_PRIMITIVE_RELATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LID]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel")) THEN
  MP_TAC(ISPECL [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v)
      m`; `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`;
      `ys':((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `laurent_const (quotient_ring (subring_generated (k:B ring) v)
      m) (ring_coset (subring_generated (k:B ring) v) m c) IN
      ring_carrier(laurent_field (quotient_ring (subring_generated (k:B ring)
      v) m))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `quotient_ring (subring_generated (k:B ring) v) m`
       LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
        `subring_generated (k:B ring) v` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_const (quotient_ring (subring_generated (k:B ring) v)
      m) (ring_coset (subring_generated (k:B ring) v) m c) =
      ring_0(laurent_field (quotient_ring (subring_generated (k:B ring) v) m))`
  ASSUME_TAC THENL
   [REMOVE_THEN "rel" (MP_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_1; RING_MUL;
                 INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c:B`; `ys':((1->num)->B)#((1->num)->B)->bool`] THEN
      ASM_REWRITE_TAC[]);;

the_interface := mg_red_span_saved_interface;;
type_invention_error := mg_red_span_saved_tie;;
