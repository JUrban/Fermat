(* ========================================================================= *)
(* The finite layers of the local field inside an algebraic closure of Q:    *)
(* the trace from the layer F_(n f) to the layer F_f.                        *)
(*                                                                           *)
(* In the setting of FLT/mg_loc_defs.ml let ph be a Frobenius element        *)
(* of G_f: an element of G_f with ph(x) = x^q modulo m on v, q = p^f. For c  *)
(* in F_(n f) the trace is the sum of the ph^i(c), i < n.                    *)
(*                                                                           *)
(*   LOCAL_LAYER_TRACE_IN          the trace of an element of F_(n f) lies   *)
(*                                 in F_f                                    *)
(*   LOCAL_LAYER_TRACE_SURJECTIVE  every element of the valuation ring of    *)
(*                                 F_f is, modulo m, the trace of an         *)
(*                                 element of the valuation ring of F_(n f)  *)
(*                                                                           *)
(* The second rests on the trace of finite fields being onto, here in the    *)
(* form FINITE_FIELD_LAYER_TRACE_SURJECTIVE for the layers of the solutions  *)
(* of X^q = X and X^(q^n) = X in a field.                                    *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

needs "FLT/mg_loc_field.ml";;

let mg_loc_trace_saved_interface = !the_interface;;
let mg_loc_trace_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A sum over a full period of a periodic sequence does not change under     *)
(* a shift by one.                                                           *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_SHIFT_PERIOD = prove
 (`!(r:A ring) a n.
        1 <= n /\ (!i. a i IN ring_carrier r) /\ a n = a 0
        ==> ring_sum r (0..n-1) (\i. a (i + 1)) = ring_sum r (0..n-1) a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`1`; `r:A ring`; `a:num->A`; `0`; `n - 1`]
    RING_SUM_OFFSET) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> n - 1 + 1 = n`; ADD_CLAUSES] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:num->A`; `0`; `n - 1`]
    RING_SUM_CLAUSES_LEFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:num->A`; `1`; `n:num`]
    RING_SUM_CLAUSES_RIGHT) THEN
  ASM_REWRITE_TAC[LE_0; ADD_CLAUSES] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The trace of F_(n f) lies in F_f.                                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_TRACE_IN = prove
 (`!(k:A ring) v m p f n ph c.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ 1 <= n /\
        ph IN group_carrier(local_layer_group k m p f) /\
        (!x. x IN v ==> ring_sub k (ph x) (ring_pow k x (p EXP f)) IN m) /\
        c IN local_layer_field k m p (n * f)
        ==> ring_sum k (0..n-1)
              (\i. group_pow (local_layer_group k m p f) ph i c)
            IN local_layer_field k m p f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `a = \i. group_pow (local_layer_group (k:A ring) m p f) ph i (c:A)` THEN
  SUBGOAL_THEN `!i. (a:num->A) i IN local_layer_field k m p (n * f)`
  (LABEL_TAC "F1") THENL
   [EXPAND_TAC "a" THEN X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC LOCAL_LAYER_FIELD_STABLE THEN EXISTS_TAC `v:A->bool` THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (a:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN USE_THEN "F1" (MP_TAC o SPEC `i:num`) THEN
    REWRITE_TAC[local_layer_field; IN_FIXED_FIELD] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (ph:A->A) (a i) = a (i + 1)` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    REWRITE_TAC[GSYM ADD1; group_pow; LOCAL_LAYER_GROUP; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:num->A) n = a 0` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[group_pow; LOCAL_LAYER_GROUP; I_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                   `n:num`; `ph:A->A`] LOCAL_LAYER_FROBENIUS_POW_IN) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `c IN local_layer_field (k:A ring) m p (n * f)` THEN
    REWRITE_TAC[local_layer_field; IN_FIXED_FIELD] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `tr:A = ring_sum k (0..n-1) a` THEN
  SUBGOAL_THEN `(tr:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "tr" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:A->A. h IN group_carrier(local_layer_group k m p (n * f))
             ==> h tr = tr`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `n * f:num`; `h:A->A`]
      LOCAL_LAYER_GROUP_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPECL [`a:num->A`; `0..n-1`] o
      MATCH_MP RING_HOMOMORPHISM_SUM o CONJUNCT1) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "tr" THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "F1" (MP_TAC o SPEC `i:num`) THEN
    REWRITE_TAC[local_layer_field; IN_FIXED_FIELD] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ph:A->A) tr = tr` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                   `ph:A->A`] LOCAL_LAYER_GROUP_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPECL [`a:num->A`; `0..n-1`] o
      MATCH_MP RING_HOMOMORPHISM_SUM o CONJUNCT1) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "tr" THEN
    TRANS_TAC EQ_TRANS `ring_sum k (0..n-1) (\i. (a:num->A) (i + 1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_REWRITE_TAC[o_THM];
      MATCH_MP_TAC RING_SUM_SHIFT_PERIOD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. group_pow (local_layer_group k m p f) ph i (tr:A) = tr`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; LOCAL_LAYER_GROUP; I_THM; o_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[local_layer_field; IN_FIXED_FIELD] THEN
  X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `n:num`; `ph:A->A`; `t:A->A`] LOCAL_LAYER_GROUP_COSETS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`
   (X_CHOOSE_THEN `h:A->A` STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[LOCAL_LAYER_GROUP; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* In a field l in which the solutions of X^q = X and of X^(q^n) = X are     *)
(* subfields of q and of q^n elements, every solution of X^q = X is the sum  *)
(* of the y^(q^i), i < n, for a solution y of the second equation: the       *)
(* trace of finite fields is onto.                                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_FIELD_LAYER_TRACE_SURJECTIVE = prove
 (`!(l:A ring) q n a.
        2 <= q /\ 1 <= n /\
        {x | x IN ring_carrier l /\ ring_pow l x q = x} subfield_of l /\
        {x | x IN ring_carrier l /\ ring_pow l x q = x} HAS_SIZE q /\
        {x | x IN ring_carrier l /\ ring_pow l x (q EXP n) = x}
        subfield_of l /\
        {x | x IN ring_carrier l /\ ring_pow l x (q EXP n) = x}
        HAS_SIZE q EXP n /\
        a IN ring_carrier l /\ ring_pow l a q = a
        ==> ?y. y IN ring_carrier l /\ ring_pow l y (q EXP n) = y /\
                ring_sum l (0..n-1) (\i. ring_pow l y (q EXP i)) = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:A. y IN {x | x IN ring_carrier l /\ ring_pow l x q = x} <=>
          y IN ring_carrier l /\ ring_pow l y q = y`
  MP_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `s1 = {x:A | x IN ring_carrier l /\ ring_pow l x q = x}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!y:A. y IN {x | x IN ring_carrier l /\ ring_pow l x (q EXP n) = x} <=>
          y IN ring_carrier l /\ ring_pow l y (q EXP n) = y`
  MP_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `sn = {x:A | x IN ring_carrier l /\ ring_pow l x (q EXP n) = x}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(s1:A->bool) subring_of l /\ (sn:A->bool) subring_of l /\
    field(subring_generated l s1) /\ field(subring_generated l sn)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(s1:A->bool) subfield_of l` THEN
    UNDISCH_TAC `(sn:A->bool) subfield_of l` THEN SIMP_TAC[subfield_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated l (s1:A->bool)) = s1 /\
    ring_carrier(subring_generated l (sn:A->bool)) = sn`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier l /\ ring_pow l x q = x
          ==> ring_pow l x (q EXP n) = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `q:num`; `1`; `x:A`]
      FINITE_FIELD_LAYER_POW) THEN
    ASM_REWRITE_TAC[EXP_1; MULT_CLAUSES] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (subring_generated l (s1:A->bool),subring_generated l sn) (\x. x)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(sn:A->bool) /\ CARD(sn:A->bool) = q EXP n /\
    CARD(s1:A->bool) = q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(sn:A->bool) HAS_SIZE q EXP n` THEN
    UNDISCH_TAC `(s1:A->bool) HAS_SIZE q` THEN SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:A. x`; `subring_generated l (s1:A->bool)`;
                 `subring_generated l (sn:A->bool)`]
    CARD_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[EQ_EXP] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= q ==> ~(q = 0) /\ ~(q = 1)`] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`\x:A. x`; `subring_generated l (s1:A->bool)`;
                 `subring_generated l (sn:A->bool)`]
    ALGEBRA_TRACE_SURJECTIVE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(y:A) IN sn` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_THEN
   `!y:A. y IN sn <=> y IN ring_carrier l /\ ring_pow l y (q EXP n) = y`
   (K ALL_TAC) THEN
  EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\x:A. x`; `subring_generated l (s1:A->bool)`;
                 `subring_generated l (sn:A->bool)`; `y:A`]
    ALGEBRA_TRACE_NORM_FINITE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `!i. ring_pow l (y:A) (q EXP i) IN sn` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
               NUMSEG_LT; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The trace modulo m: the residue of the sum of the ph^i(c), i < n, is the  *)
(* sum of the powers y^(q^i) of the residue y of c.                          *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_TRACE_RESIDUE = prove
 (`!(k:A ring) v m p f n ph c.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        ph IN group_carrier(local_layer_group k m p f) /\
        (!x. x IN v ==> ring_sub k (ph x) (ring_pow k x (p EXP f)) IN m) /\
        c IN v
        ==> ring_sum k (0..n-1)
              (\i. group_pow (local_layer_group k m p f) ph i c) IN v /\
            ring_coset (subring_generated k v) m
             (ring_sum k (0..n-1)
               (\i. group_pow (local_layer_group k m p f) ph i c)) =
            ring_sum (quotient_ring (subring_generated k v) m) (0..n-1)
             (\i. ring_pow (quotient_ring (subring_generated k v) m)
                    (ring_coset (subring_generated k v) m c)
                    ((p EXP f) EXP i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `local_layer_group (k:A ring) m p f`; `ph:A->A`; `p EXP f`]
    LOCAL_PLACE_FROBENIUS_POW) THEN
  ASM_REWRITE_TAC[LOCAL_LAYER_GROUP] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                   `ph:A->A`] LOCAL_LAYER_GROUP_RING_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN `i:num` o SPECL [`i:num`; `c:A`]) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `0..n-1`;
    `\i. group_pow (local_layer_group (k:A ring) m p f) ph i (c:A)`]
    RING_SUM_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[SET_RULE `{x:num | x IN s} = s`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`\i. group_pow (local_layer_group (k:A ring) m p f) ph i (c:A)`;
      `0..n-1`]
     (MATCH_MP RING_HOMOMORPHISM_SUM (el 1 (CONJUNCTS th)))) THEN
    LABEL_TAC "red_eq" (el 4 (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated k (v:A->bool)`; `0..n-1`;
      `\i. group_pow (local_layer_group (k:A ring) m p f) ph i (c:A)`]
     RING_SUM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `ring_pow k (c:A) ((p EXP f) EXP i) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_MAP_OPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `(p EXP f) EXP i`] o el 5 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "red_eq" (MP_TAC o SPECL
   [`group_pow (local_layer_group (k:A ring) m p f) ph i (c:A)`;
    `ring_pow k (c:A) ((p EXP f) EXP i)`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The trace is onto modulo m.                                               *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_TRACE_SURJECTIVE = prove
 (`!(k:A ring) v m p f n ph x.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ 1 <= n /\
        ph IN group_carrier(local_layer_group k m p f) /\
        (!x. x IN v ==> ring_sub k (ph x) (ring_pow k x (p EXP f)) IN m) /\
        x IN v /\ x IN local_layer_field k m p f
        ==> ?c. c IN v /\ c IN local_layer_field k m p (n * f) /\
                ring_sub k
                 (ring_sum k (0..n-1)
                   (\i. group_pow (local_layer_group k m p f) ph i c)) x
                IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  SUBGOAL_THEN `1 <= n * f /\ (p EXP f) EXP n = p EXP (n * f)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `1 <= n` THEN UNDISCH_TAC `1 <= f` THEN
      REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
      CONV_TAC TAUT;
      REWRITE_TAC[EXP_EXP] THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n * f:num`]
    QBAR_TEICHMULLER_LAYER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
                       ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
    QBAR_TEICHMULLER_LAYER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
                       ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_RESIDUE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_coset (subring_generated k v) m (x:A)`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_INTER] THEN EXISTS_TAC `x:A` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k (v:A->bool)) m`; `p EXP f`; `n:num`;
    `ring_coset (subring_generated k v) m (x:A)`]
   FINITE_FIELD_LAYER_TRACE_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:num`] LOCAL_PLACE_PRIME_POWER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n * f:num`]
    LOCAL_LAYER_RESIDUE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `y:A->bool`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `n:num`; `ph:A->A`; `c:A`] LOCAL_LAYER_TRACE_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_sum k (0..n-1)
       (\i. group_pow (local_layer_group (k:A ring) m p f) ph i (c:A))`;
    `x:A`] o el 4 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_loc_trace_saved_interface;;
type_invention_error := mg_loc_trace_saved_tie;;
