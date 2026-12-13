(* ========================================================================= *)
(* Valuation subrings, continued: a Frobenius element at a valuation subring *)
(* v lying over q acts as x |-> x^q on the n-th roots of unity for every n   *)
(* coprime to q, and the residue field of a valuation subring lying over a   *)
(* prime p has characteristic p.                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Multivariate/infinite_galois.ml";;
needs "FLT/galrep.ml";;
type_invention_error := true;;

let valuationtr23_saved_interface = !the_interface;;
prioritize_num();;

(* If an ideal j of r does not contain 1 but contains the image of the       *)
(* natural number n, then it does not contain the image of any m coprime to  *)
(* n.                                                                        *)
let RING_OF_NUM_COPRIME_NOT_IN_IDEAL = prove
 (`!(r:A ring) j m n.
        ring_ideal r j /\ ~(ring_1 r IN j) /\ coprime(m,n) /\
        ring_of_num r n IN j
        ==> ~(ring_of_num r m IN j)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (INTEGER_RULE
   `!a b:int. coprime(a,b) ==> ?x y. a * x + b * y = &1`) o
   REWRITE_RULE[num_coprime]) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN
  DISCH_THEN(MP_TAC o AP_TERM `ring_of_int (r:A ring)`) THEN
  REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL; RING_OF_INT_OF_NUM;
              RING_OF_NUM_1] THEN
  DISCH_THEN(fun th -> UNDISCH_TAC `~(ring_1 (r:A ring) IN j)` THEN
    REWRITE_TAC[GSYM th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_ideal]) THEN
  ASM_SMT_TAC[RING_OF_INT; RING_OF_NUM; RING_MUL_SYM; SUBSET]);;

(* A Frobenius element f at a valuation subring v lying over q sends every   *)
(* n-th root of unity z, n coprime to q, to z^q.                             *)
(* The field extension is the pair (k,l) with the map h, and f               *)
(* is the Frobenius (is_frobenius_at: f in the decomposition group of m,     *)
(* acting as x |-> x^q on the residue field).                                *)
let IS_FROBENIUS_AT_ROOT_OF_UNITY = prove
 (`!(k:A ring) (l:B ring) h v m q n f z.
        valuation_lies_over l (v,m) q /\ is_frobenius_at (k,l) h (v,m) q f /\
        coprime(n,q) /\ z IN ring_carrier l /\ ring_pow l z n = ring_1 l
        ==> f z = ring_pow l z q`,
  REWRITE_TAC[valuation_lies_over; is_frobenius_at] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[PROPER_IDEAL] o
    MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]) THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ring_endomorphism] THEN
    MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
    MATCH_MP_TAC GALOIS_GROUP_RING_AUTOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN
    UNDISCH_TAC
     `(f:B->B) IN
      group_carrier(decomposition_group(k:A ring,l:B ring) h m)` THEN
    REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B->B) IN s ==> x IN t`) THEN
    REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `coprime(0,q)` THEN REWRITE_TAC[COPRIME_0] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_of_int (l:B ring) (&1) IN m` THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier l /\ ring_pow l x n = ring_1 l ==> x IN v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B->bool`]
      VALUATION_SUBRING_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC ROOT_OF_UNITY_IN_RING_OF_INTEGERS THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B->B) z IN ring_carrier l /\ ring_pow l (f z) n = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`z:B`; `n:num`] o
      MATCH_MP RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN v /\ (f:B->B) z IN v` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l (z:B) q IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `z:B`; `q:num`]
      RING_POW) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l (ring_pow l (z:B) q) n = ring_1 l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (l:B ring) n IN m)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`;
                   `n:num`; `q:num`] RING_OF_NUM_COPRIME_NOT_IN_IDEAL) THEN
    ASM_SIMP_TAC[RING_OF_NUM_SUBRING_GENERATED; MAXIMAL_IMP_RING_IDEAL;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`; `n:num`;
                 `(f:B->B) z`; `ring_pow l (z:B) q`]
    ROOTS_OF_UNITY_EQ_MOD_IDEAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_POW_SUBRING_GENERATED;
               RING_SUB_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
               CONJUNCT2 SUBRING_GENERATED; MAXIMAL_IMP_RING_IDEAL;
               INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN]);;

(* The same for n not divisible by the prime q.                              *)
(* Stated for any (k,l) h as above.                                          *)
let IS_FROBENIUS_AT_ROOT_OF_UNITY_NOT_DIVIDES = prove
 (`!(k:A ring) (l:B ring) h v m q n f z.
        prime q /\ valuation_lies_over l (v,m) q /\
        is_frobenius_at (k,l) h (v,m) q f /\
        ~(q divides n) /\ z IN ring_carrier l /\ ring_pow l z n = ring_1 l
        ==> f z = ring_pow l z q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IS_FROBENIUS_AT_ROOT_OF_UNITY THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `h:A->B`; `v:B->bool`; `m:B->bool`; `n:num`] THEN
  ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]);;

(* The same for the p^e-th roots of unity, p a prime other than q.           *)
(* As for the previous theorem.                                              *)
let IS_FROBENIUS_AT_ROOT_OF_UNITY_PRIME_POWER = prove
 (`!(k:A ring) (l:B ring) h v m p q e f z.
        prime p /\ prime q /\ ~(q = p) /\ valuation_lies_over l (v,m) q /\
        is_frobenius_at (k,l) h (v,m) q f /\
        z IN ring_carrier l /\ ring_pow l z (p EXP e) = ring_1 l
        ==> f z = ring_pow l z q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IS_FROBENIUS_AT_ROOT_OF_UNITY THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `h:A->B`; `v:B->bool`; `m:B->bool`; `p EXP e`] THEN
  ASM_MESON_TAC[DISTINCT_PRIME_COPRIME; COPRIME_LEXP]);;

(* The residue field of a valuation subring lying over a prime p has         *)
(* characteristic p.                                                         *)
(* The residue field is quotient_ring (subring_generated l v) m;             *)
(* stated for any ring l.                                                    *)
let VALUATION_LIES_OVER_RESIDUE_CHAR = prove
 (`!(l:A ring) v m p.
        prime p /\ valuation_lies_over l (v,m) p
        ==> ring_char(quotient_ring (subring_generated l v) m) = p`,
  SMT_TAC[VALUATION_LIES_OVER_PRIME; VALUATION_SUBRING_RESIDUE_CHAR]);;

the_interface := valuationtr23_saved_interface;;
