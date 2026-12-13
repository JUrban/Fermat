(* ========================================================================== *)
(* Integers of the bottom coefficient field at a place over the prime q: the *)
(* coefficient subring of the rationals and the residue map.                 *)
(*                                                                            *)
(* As in FLT/nodecoeffuniformizer.ml: k is any field with the valuation      *)
(* subring v; the residue field of characteristic q is a field f with        *)
(* ring_char f = q; the kernel condition (red c = 0 iff c is in the maximal  *)
(* ideal of v) is red c = ring_0 f iff c is a nonunit of v; the coefficient  *)
(* subring is coeff_subring v K and the residue map is red. The bottom       *)
(* intermediate field is IMAGE hq (ring_carrier rational_field) for a ring   *)
(* homomorphism hq from rational_field to k (as in the files on place        *)
(* specializations).                                                         *)
(*                                                                            *)
(* One general lemma (an integer prime to q is a unit of v), no new          *)
(* definitions, overloads or infix. Numeral priority: real, pinned after the *)
(* needs; prioritize_real at the end, then the interface is restored.        *)
(* ========================================================================== *)

needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/floor.ml";;
needs "Library/integer.ml";;
needs "Library/primitive.ml";;
needs "Library/rational_field.ml";;
needs "ANT/valuation_ring.ml";;
needs "FLT/nodecoeffdvr.ml";;

let nodecoeffbot_saved_interface = !the_interface;;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* General lemma: for a valuation subring v of k with a residue map red onto  *)
(* a field of characteristic q (red c = 0 iff c is a nonunit of v), every     *)
(* integer m with ~(q divides m) is a unit of v (its residue is nonzero).     *)
(* -------------------------------------------------------------------------- *)

let RING_OF_INT_UNIT_VALUATION_SUBRING_RESIDUE_CHAR = prove
 (`!(k:A ring) (f:B ring) v (red:A->B) q m.
     valuation_subring k v /\ field f /\ prime q /\ ring_char f = q /\
     ring_homomorphism(subring_generated k v,f) red /\
     (!c. c IN v
          ==> (red c = ring_0 f <=> ~ring_unit (subring_generated k v) c)) /\
     ~(&q divides m)
     ==> ring_unit (subring_generated k v) (ring_of_int k m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int (k:A ring) m IN v` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_int (k:A ring) m`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~a ==> (a <=> ~b) ==> b`) THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `f:B ring`; `red:A->B`]
    RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[RING_OF_INT_EQ_0]);;

(* -------------------------------------------------------------------------- *)
(* RED_RESTRICT_BOT_EQ_ZERO_IFF_EXISTS_EQ_NAT_CAST_MUL: for c in the         *)
(* coefficient subring of the bottom field (a rational in v), red c = 0 iff  *)
(* c = q * d for some d in that subring. Proof: c = a / b in lowest terms (a *)
(* local copy of RATIONAL_COPRIME_FRAC of Elliptic/mordell.ml); if q divides *)
(* b then a is a unit of v, so c is one; else b is a unit, q divides a and d *)
(* = (a / q) / b.                                                            *)
(* -------------------------------------------------------------------------- *)

let RED_RESTRICT_BOT_EQ_ZERO_IFF_EXISTS_EQ_NAT_CAST_MUL =
  let lowest = prove
   (`!x. rational x
         ==> ?p q. coprime(p,q) /\ ~(q = &0) /\
                   x = real_of_int p / real_of_int q`,
    GEN_TAC THEN REWRITE_TAC[rational] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:real` (X_CHOOSE_THEN `n:real`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`int_of_real m`; `int_of_real n`]
      INT_GCD_COPRIME_EXISTS) THEN
    ABBREV_TAC `g = gcd(int_of_real m,int_of_real n)` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `real_of_int(int_of_real m) = m /\
                  real_of_int(int_of_real n) = n`
    MP_TAC THENL [ASM_MESON_TAC[int_rep; is_int; integer]; ALL_TAC] THEN
    ASM_REWRITE_TAC[int_mul_th] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    REWRITE_TAC[int_eq; int_of_num_th] THEN
    UNDISCH_TAC `~(real_of_int b * real_of_int g = &0)` THEN
    CONV_TAC REAL_FIELD) in
  prove
 (`!(k:A ring) (f:B ring) (hq:real->A) v (red:A->B) q c.
     ring_homomorphism(rational_field,k) hq /\
     valuation_subring k v /\ field f /\ prime q /\ ring_char f = q /\
     ring_homomorphism(subring_generated k v,f) red /\
     (!c. c IN v
          ==> (red c = ring_0 f <=> ~ring_unit (subring_generated k v) c)) /\
     c IN coeff_subring v (IMAGE hq (ring_carrier rational_field))
     ==> (red c = ring_0 f <=>
          ?d. d IN coeff_subring v (IMAGE hq (ring_carrier rational_field)) /\
              c = ring_mul k (ring_of_num k q) d)`,
  REWRITE_TAC[coeff_subring; IN_INTER; IN_IMAGE; IN_RATIONAL_FIELD] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (hq:real->A)(real_of_int n) = ring_of_int k n`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `!n. ring_of_int rational_field n = real_of_int n`
     (fun th -> REWRITE_TAC[GSYM th]) THENL
     [REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_OF_NUM; RING_OF_INT_NEG] THEN
      REWRITE_TAC[RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES; int_of_num_th;
                  int_neg_th];
      ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN v ==> (red:A->B) y IN ring_carrier f` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated (k:A ring) v` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z. y IN v /\ z IN v
          ==> (red:A->B)(ring_mul k y z) = ring_mul f (red y) (red z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `f:B ring`; `red:A->B`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (red:A->B)(ring_of_int k n) = ring_of_int f n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `f:B ring`; `red:A->B`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_int (k:A ring) n IN v` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `(red:A->B)(ring_of_num k q) = ring_0 f` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_EQ_0;
                    INT_DIVIDES_REFL];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) SUBST1_TAC)) THEN
    ASM_SIMP_TAC[IN_SUBRING_NUM; RING_MUL_LZERO]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP lowest) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(real_of_int b = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int (k:A ring) a = ring_mul k c (ring_of_int k b)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(ASSUME
     `!n. (hq:real->A)(real_of_int n) = ring_of_int k n`)] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(rational_field,k) (hq:real->A)`)) THEN
    REWRITE_TAC[IN_RATIONAL_FIELD] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`real_of_int a / real_of_int b`; `real_of_int b`]) THEN
    SIMP_TAC[RATIONAL_INTEGER; INTEGER_REAL_OF_INT; RATIONAL_CLOSED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; REAL_DIV_RMUL];
    ALL_TAC] THEN
  ASM_CASES_TAC `(&q:int) divides b` THENL
   [SUBGOAL_THEN `~((&q:int) divides a)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`&q:int`; `a:int`; `b:int`] INT_COPRIME_PRIME) THEN
      ASM_REWRITE_TAC[INT_PRIME] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `v:A->bool`; `red:A->B`;
                   `q:num`; `a:int`]
      RING_OF_INT_UNIT_VALUATION_SUBRING_RESIDUE_CHAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check
      (fun th -> lhs(concl th) = `ring_of_int (k:A ring) a`)) THEN
    MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `c:A`;
                   `ring_of_int (k:A ring) b`] RING_UNIT_MUL_EQ) THEN
    SIMP_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING
      (ASSUME `(v:A->bool) subring_of k`); ASSUME `(c:A) IN v`;
      ASSUME `!n. ring_of_int (k:A ring) n IN v`] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC `c:A` (ASSUME
     `!c. c IN v ==> ((red:A->B) c = ring_0 f <=>
                      ~ring_unit (subring_generated k v) c)`)) THEN
    REWRITE_TAC[ASSUME `(c:A) IN v`; ASSUME `(red:A->B) c = ring_0 f`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `v:A->bool`; `red:A->B`;
                 `q:num`; `b:int`]
    RING_OF_INT_UNIT_VALUATION_SUBRING_RESIDUE_CHAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[SUBRING_GENERATED] o
    REWRITE_RULE[ring_unit; MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING
      (ASSUME `(v:A->bool) subring_of k`)]) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  UNDISCH_TAC `ring_of_int (k:A ring) a = ring_mul k c (ring_of_int k b)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC(AP_TERM `red:A->B` th)) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_OF_INT] THEN
  REWRITE_TAC[RING_OF_INT_EQ_0] THEN ASM_REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `a1:int`) THEN
  SUBGOAL_THEN `!s t. rational s /\ rational t
                      ==> (hq:real->A)(s * t) = ring_mul k (hq s) (hq t)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `hq:real->A`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `rational(real_of_int a1 / real_of_int b)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED; RATIONAL_INTEGER; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k ((hq:real->A)(real_of_int a1 / real_of_int b))
             (ring_of_int k b) = ring_of_int k a1`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME
     `!n. (hq:real->A)(real_of_int n) = ring_of_int k n`)] THEN
    MP_TAC(SPECL [`real_of_int a1 / real_of_int b`; `real_of_int b`] (ASSUME
     `!s t. rational s /\ rational t
            ==> (hq:real->A)(s * t) = ring_mul k (hq s) (hq t)`)) THEN
    SIMP_TAC[RATIONAL_INTEGER; INTEGER_REAL_OF_INT; ASSUME
      `rational(real_of_int a1 / real_of_int b)`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[REAL_DIV_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hq:real->A)(real_of_int a1 / real_of_int b) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `(hq:real->A)(real_of_int a1 / real_of_int b)` THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (ring_of_int k a1) y =
      (hq:real->A)(real_of_int a1 / real_of_int b)`
    (SUBST1_TAC o SYM) THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
        (fun th -> rand(concl th) = `ring_of_int (k:A ring) a1`)) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_OF_INT; RING_MUL_RID];
      ASM_SMT_TAC[IN_SUBRING_MUL]];
    EXISTS_TAC `real_of_int a1 / real_of_int b` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (k:A ring) q = (hq:real->A)(&q)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RATIONAL_FIELD_OPS] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `c:A`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `x:real`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `a:int`)) THEN
  MP_TAC(SPECL [`&q:real`; `real_of_int a1 / real_of_int b`] (ASSUME
   `!s t. rational s /\ rational t
          ==> (hq:real->A)(s * t) = ring_mul k (hq s) (hq t)`)) THEN
  SIMP_TAC[RATIONAL_NUM; ASSUME `rational(real_of_int a1 / real_of_int b)`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; real_div; REAL_MUL_ASSOC]);;

prioritize_real();;

the_interface := nodecoeffbot_saved_interface;;
