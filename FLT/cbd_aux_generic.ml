(* ========================================================================= *)
(* The tables of the two cyclic descents of Langlands-Tunnell are generic:   *)
(* AUX_GENERIC_K6 and AUX_GENERIC_K.                                         *)
(*                                                                           *)
(* cbd_generic (k,l) h xi md chis tb says: for every level (s,U) of l and    *)
(* every nonzero ideal M of the integers of k there is a nonzero integer a   *)
(* of k, 1 modulo M and positive at the real embeddings, whose image h a is  *)
(* an element of an annihilator for U, lies in no prime of s, and for which  *)
(* the scalar cbd_comp_scalar l (h a) tb of the companion is not 0. For the  *)
(* tower Q0 < K < K6 < L of FLT/ltgalois.ml (Gal(L/Q0) = GL2(F3), K          *)
(* and K6 the fixed fields of lt_det_ker and lt_quat_h):                     *)
(*                                                                           *)
(* AUX_GENERIC_K6: the seed table over K6 is generic for (K,K6), I.          *)
(* AUX_GENERIC_K: a table over K whose formal base change to K6 agrees with  *)
(*   the seed away from a finite set is generic for (Qr,K), hq (Qr the       *)
(*   rationals inside the reals).                                            *)
(* AUX_IDEAL_NUM: a nonzero ideal of the integers of a number field contains *)
(*   a positive integer.                                                     *)
(* AUX_GENERIC_ELEMENT: for a prime p = -1 modulo a suitable m the element   *)
(*   p^2 of k has the first six properties.                                  *)
(*                                                                           *)
(* General lemmas (first section): RING_OF_NUM_IN_RING_OF_INTEGERS,          *)
(* RING_OF_NUM_EXP_IN_PRIME_IDEAL, NUMBER_FIELD_IDEAL_RING_OF_NUM_NONZERO,   *)
(* AUX_IDEAL_NUM, NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP_Q (e(Q|p) = 1 iff    *)
(* the inertia group at Q over the prime field is trivial),                  *)
(* NUMBER_FIELD_RAMIFICATION_INDEX_Q_DIVIDES (e(P|p) divides e(Q|p) for Q    *)
(* above P), NUMBER_FIELD_VALUATION_RING_OF_NUM_PRIME (v_P(p) = e(P|p)),     *)
(* NUMBER_FIELD_VALUATION_RING_OF_NUM_UNRAMIFIED (v_P(p) = 1 at the primes   *)
(* above p of a field inside one in which the inertia groups above p are     *)
(* trivial), NUMBER_FIELD_RATIONAL_PRIMES_FINITE_MULTIPLE (a positive        *)
(* integer that is divisible by every rational prime below a prime of a      *)
(* finite set), HAS_SIZE_DISTINCT_PAIR (two distinct elements of a finite    *)
(* set with at least two elements).                                          *)
(*                                                                           *)
(* Route. Given (s,U) and M: an ideal Ml whose principal level lies in U     *)
(* (GPS_PRINCIPAL); positive integers in M and in Ml (AUX_IDEAL_NUM) and one *)
(* divisible by the rational primes below s; m = their product (for          *)
(* AUX_GENERIC_K times one for the exceptional set of the agreement with the *)
(* seed). A prime p = -1 modulo m whose Frobenius elements in Gal(L/Q0) have *)
(* order 8 and whose inertia groups are trivial (AUX_PRIME_P), and a = p^2:  *)
(* a - 1 = (p - 1)(p + 1) is a multiple of m, and a prime of s that          *)
(* contained a would contain p and a prime divisor of p + 1                  *)
(* (AUX_GENERIC_ELEMENT). The primes of l that contain a are those that      *)
(* contain p: three of K6 resp. one of K (G1_SEED_AT_P), an odd number; the  *)
(* valuation of a there is 2 because p is unramified in L, hence in K6 and K *)
(* (NUMBER_FIELD_VALUATION_RING_OF_NUM_UNRAMIFIED, from                      *)
(* NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP of ANT/nf_decomposition.ml and the  *)
(* tower law of the ramification index over the integers,                    *)
(* NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q of ANT/relative_split.ml); the    *)
(* table there is (0,1): for the seed by G1_SEED_AT_P, for a table over K    *)
(* because the prime of K below p has three primes of K6                     *)
(* above it, so the residue degree is 1 (PRIME_FIBRE_SPLIT_RAMIFICATION_     *)
(* RESIDUE) and the formal base change at them is the table itself           *)
(* (AUXG_SPLIT_PRIME_TABLE). Then satake_pow 2 0 1 = -2 and 1^2 = 1, and     *)
(* ANN_COMP_NONZERO gives the scalar (AUXG_GENERIC_CORE).                    *)
(*                                                                           *)
(* The file uses PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE                      *)
(* (FLT/splitfibre.ml); G1_TOWER (FLT/cbd_tower_join.ml); ANN_COMP_NONZERO   *)
(* (FLT/cbd_ann_spherical.ml); GPS_PRINCIPAL (FLT/cbd_gps_levels.ml);        *)
(* G1_SEED_AT_P (FLT/cbd_seed_frob.ml). AUX_PRIME_P is the theorem of        *)
(* FLT/cbd_aux_primes.ml. type_invention_error is switched off before every  *)
(* needs line and put back at the end; the numeral priorities are set after  *)
(* the needs lines and the interface is restored at the end.                 *)
(* ========================================================================= *)

let cbd_aux_generic_saved_tie = !type_invention_error;;
(* The definitions of FLT/cbd_defs.ml. Then the chain of AUX_PRIME_P.        *)
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "ANT/frobenius_congruence.ml";;
type_invention_error := false;;
needs "FLT/cbd_aux_primes.ml";;
(* The primes above a split prime.                                           *)
(* PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE.                                   *)
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
(* The tower K6 / K / Q in the vocabulary of FLT/cbd_defs.ml: G1_TOWER. *)
type_invention_error := false;;
needs "FLT/cbd_tower_join.ml";;
(* G1_SEED_AT_P.                                                             *)
type_invention_error := false;;
needs "FLT/cbd_seed_frob.ml";;
(* GPS_PRINCIPAL.                                                            *)
type_invention_error := false;;
needs "FLT/cbd_gps_levels.ml";;
(* ANN_COMP_NONZERO.                                                         *)
type_invention_error := false;;
needs "FLT/cbd_ann_spherical.ml";;
type_invention_error := true;;

let cbd_aux_generic_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Integers, prime ideals and rational primes.                               *)
(* ------------------------------------------------------------------------- *)

let RING_OF_NUM_IN_RING_OF_INTEGERS = prove
 (`!(k:A ring) n. ring_of_num k n IN ring_carrier(ring_of_integers k)`,
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_IN_RING_OF_INTEGERS]);;

let RING_OF_NUM_EXP_IN_PRIME_IDEAL = prove
 (`!(r:A ring) j n d.
        prime_ideal r j
        ==> (ring_of_num r (n EXP d) IN j <=>
             ~(d = 0) /\ ring_of_num r n IN j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_OF_NUM_EXP] THEN
  MATCH_MP_TAC RING_POW_IN_PRIME_IDEAL THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

(* A set of elements of a number field that contains a nonzero integer is    *)
(* not the zero ideal.                                                       *)

let NUMBER_FIELD_IDEAL_RING_OF_NUM_NONZERO = prove
 (`!(k:A ring) j n.
        number_field k /\ ~(n = 0) /\ ring_of_num k n IN j
        ==> ~(j = {ring_0 k})`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ring_of_num (k:A ring) n IN j` THEN
  ASM_SIMP_TAC[IN_SING; NUMBER_FIELD_RING_OF_NUM_EQ_0]);;

(* A nonzero ideal of the integers of a number field contains a positive     *)
(* integer: its norm.                                                        *)

let AUX_IDEAL_NUM = prove
 (`!(k:A ring) M.
     number_field k /\ ring_ideal (ring_of_integers k) M /\
     ~(M = {ring_0 k})
     ==> ?m. ~(m = 0) /\ ring_of_num k m IN M`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ideal_norm (ring_of_integers k) (M:A->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `M:A->bool`]
    RING_OF_INTEGERS_FINITE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `M:A->bool`]
      IDEAL_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `M:A->bool`]
      IDEAL_NORM_IN_IDEAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS]]);;

(* The ramification index over the integers is 1 exactly when the inertia    *)
(* group over the prime field is trivial (the absolute form of               *)
(* NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP).                                   *)

let NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP_Q = prove
 (`!(l:A ring) p Q.
        number_field l /\ galois_extension(subfield_generated l {},l) I /\
        prime p /\ prime_ideal (ring_of_integers l) Q /\
        ring_of_num l p IN Q
        ==> (ramification_index (integer_ring,ring_of_integers l)
               (ring_of_int l) Q = 1 <=>
             group_carrier(inertia_group(subfield_generated l {},l) I
                             (ring_of_integers l) Q) = {I})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers l) (Q:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `Q:A->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (l:A ring) {}`; `l:A ring`;
    `ideal_generated (ring_of_integers(subfield_generated l {}))
       {ring_of_num l p:A}`; `Q:A->bool`]
   NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD]);;

(* The ramification index over the integers of a prime divides that of a     *)
(* prime above it.                                                           *)

let NUMBER_FIELD_RAMIFICATION_INDEX_Q_DIVIDES = prove
 (`!(k:A ring) (l:B ring) h P Q.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
        ==> ramification_index (integer_ring,ring_of_integers k)
              (ring_of_int k) P divides
            ramification_index (integer_ring,ring_of_integers l)
              (ring_of_int l) Q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC NUMBER_RULE);;

(* The valuation of a rational prime at a prime above it is the ramification *)
(* index over the integers.                                                  *)

let NUMBER_FIELD_VALUATION_RING_OF_NUM_PRIME = prove
 (`!(k:A ring) P p.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        prime p /\ ring_of_num k p IN P
        ==> dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_num k p) =
            (&(ramification_index (integer_ring,ring_of_integers k)
                 (ring_of_int k) P):int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `p:num`]
    RAMIFICATION_INDEX_PRIME) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_VALUATION_RING_OF_INTEGERS THEN
  ASM_REWRITE_TAC[RING_OF_NUM_IN_RING_OF_INTEGERS] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0; PRIME_IMP_NZ] THEN
  MATCH_MP_TAC NUMBER_FIELD_IDEAL_RING_OF_NUM_NONZERO THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ));;

(* If the inertia groups of l over its prime field at the primes above p are *)
(* trivial, then p has valuation 1 at every prime above p of a number field  *)
(* k with a homomorphism into l: p is unramified in k.                       *)

let NUMBER_FIELD_VALUATION_RING_OF_NUM_UNRAMIFIED = prove
 (`!(k:A ring) (l:B ring) h p P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q
             ==> group_carrier(inertia_group(subfield_generated l {},l) I
                                 (ring_of_integers l) Q) = {I}) /\
        prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P
        ==> dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_num k p) = (&1:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(P = {ring_0 (k:A ring)})` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_IDEAL_RING_OF_NUM_NONZERO THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_of_num l p:B IN Q` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`; `Q:B->bool`]
    NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP_Q) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_RAMIFICATION_INDEX_Q_DIVIDES) THEN
  ASM_REWRITE_TAC[DIVIDES_ONE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p:num`]
    NUMBER_FIELD_VALUATION_RING_OF_NUM_PRIME) THEN
  ASM_REWRITE_TAC[]);;

(* A positive integer that is divisible by every rational prime that lies in *)
(* a prime ideal of the integers belonging to a given finite set.            *)

let NUMBER_FIELD_RATIONAL_PRIMES_FINITE_MULTIPLE = prove
 (`!(k:A ring) t.
        number_field k /\ FINITE t
        ==> ?m. ~(m = 0) /\
                !j p. j IN t /\ prime_ideal (ring_of_integers k) j /\
                      prime p /\ ring_of_num k p IN j
                      ==> p divides m`,
  GEN_TAC THEN ASM_CASES_TAC `number_field (k:A ring)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [EXISTS_TAC `1` THEN REWRITE_TAC[NOT_IN_EMPTY] THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j0:A->bool`; `t:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC
   `?q. prime q /\ prime_ideal (ring_of_integers k) (j0:A->bool) /\
        ring_of_num (k:A ring) q IN j0`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q * m:num` THEN
    ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN
    MAP_EVERY X_GEN_TAC [`j:A->bool`; `p:num`] THEN
    REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_CASES_TAC `p:num = q` THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `j0:A->bool`; `q:num`; `p:num`]
        RING_OF_NUM_COPRIME_NOT_IN_PRIME) THEN
      ASM_SIMP_TAC[DISTINCT_PRIME_COPRIME];
      MATCH_MP_TAC DIVIDES_LMUL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `j:A->bool` THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[IN_INSERT] THEN
    MAP_EVERY X_GEN_TAC [`j:A->bool`; `p:num`] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `j:A->bool` THEN
      ASM_REWRITE_TAC[]]]);;

(* A finite set with at least two elements has two distinct elements.        *)

let HAS_SIZE_DISTINCT_PAIR = prove
 (`!(s:A->bool) n.
        s HAS_SIZE n /\ 2 <= n ==> ?a b. a IN s /\ b IN s /\ ~(a = b)`,
  REWRITE_TAC[HAS_SIZE] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `s:A->bool` CARD_LE_1) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n <= 1)`] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The element a = p^2.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The second Satake power sum at (0,1). (The general form of the second     *)
(* power sum is LT_G8_SATAKE_23 of FLT/ltresidual.ml, which is not           *)
(* under FLT/cbd_defs.ml.)                                                   *)

let AUXG_SATAKE_POW_2 = prove
 (`satake_pow complex_ring 2 (Cx(&0)) (Cx(&1)) = --Cx(&2)`,
  SUBGOAL_THEN
   `satake_pow complex_ring 2 (Cx(&0)) (Cx(&1)) =
    satake_pow complex_ring (0 + 2) (Cx(&0)) (Cx(&1))`
  SUBST1_TAC THENL [REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[satake_pow] THEN REWRITE_TAC[ADD_CLAUSES; satake_pow] THEN
  REWRITE_TAC[COMPLEX_RING_SUB; COMPLEX_RING_CLAUSES;
              COMPLEX_RING_OF_NUM] THEN
  CONV_TAC COMPLEX_RING);;

let AUXG_SQUARE_MINUS_ONE = prove
 (`!m p. ~(p = 0) /\ (p + 1) MOD m = 0 ==> ?d. p EXP 2 = 1 + m * d`,
  REWRITE_TAC[MOD_EQ_0] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c:num`)) THEN
  EXISTS_TAC `c * (p - 1)` THEN
  SUBGOAL_THEN `m * c * (p - 1) = (p + 1) * (p - 1)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  UNDISCH_TAC `~(p = 0)` THEN SPEC_TAC(`p:num`,`p:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[NOT_SUC; SUC_SUB1; EXP_2] THEN ARITH_TAC);;

let AUXG_MOD_MULT = prove
 (`!m n x. x MOD (m * n) = 0 ==> x MOD m = 0 /\ n divides x`,
  REWRITE_TAC[GSYM DIVIDES_MOD] THEN CONV_TAC NUMBER_RULE);;

let AUXG_LEVEL_PRIMES = prove
 (`!(k:A ring) s U.
        cbd_level k s U
        ==> FINITE s /\
            (!p. p IN s
                 ==> prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The first four properties of p^2 in one field: an integer, not 0, 1       *)
(* modulo an ideal that contains a divisor m of p + 1, positive at the real  *)
(* embeddings.                                                               *)

let AUXG_NUM_ELEMENT = prove
 (`!(k:A ring) M m p.
        number_field k /\ ring_ideal (ring_of_integers k) M /\
        ~(m = 0) /\ ring_of_num k m IN M /\ prime p /\ (p + 1) MOD m = 0
        ==> ring_of_num k (p EXP 2) IN ring_carrier(ring_of_integers k) /\
            ~(ring_of_num k (p EXP 2) = ring_0 k) /\
            ring_sub k (ring_of_num k (p EXP 2)) (ring_1 k) IN M /\
            (!e. e IN real_embeddings k
                 ==> &0 < Re(e(ring_of_num k (p EXP 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  REWRITE_TAC[RING_OF_NUM_IN_RING_OF_INTEGERS] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0; EXP_EQ_0] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`m:num`; `p:num`] AUXG_SQUARE_MINUS_ONE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
    REWRITE_TAC[GSYM RING_OF_NUM_1] THEN
    SIMP_TAC[GSYM RING_OF_NUM_SUB; LE_ADD; ADD_SUB2] THEN
    REWRITE_TAC[RING_OF_NUM_MUL] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `M:A->bool`;
                   `ring_of_num k m:A`; `ring_of_num k d:A`]
      IN_RING_IDEAL_RMUL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_IN_RING_OF_INTEGERS];
    X_GEN_TAC `e:A->complex` THEN
    REWRITE_TAC[real_embeddings; complex_embeddings; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    REWRITE_TAC[COMPLEX_RING_OF_NUM; RE_CX; REAL_OF_NUM_LT; EXP_LT_0] THEN
    ASM_REWRITE_TAC[]]);;

(* The six properties of a = p^2 that do not involve the table.              *)

let AUX_GENERIC_ELEMENT = prove
 (`!(k:A ring) (l:B ring) h U s M Ml m p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     cbd_level l s U /\
     ring_ideal (ring_of_integers k) M /\ ~(M = {ring_0 k}) /\
     ring_ideal (ring_of_integers l) Ml /\ ~(Ml = {ring_0 l}) /\
     adelic_principal_level l Ml INTER finite_adelic_gl_subgroup l
     SUBSET U /\
     ~(m = 0) /\ ring_of_num k m IN M /\ ring_of_num l m IN Ml /\
     (!Q. Q IN s ==> ?q. prime q /\ q divides m /\ ring_of_num l q IN Q) /\
     prime p /\ (p + 1) MOD m = 0
     ==> ring_of_num k (p EXP 2) IN ring_carrier(ring_of_integers k) /\
         ~(ring_of_num k (p EXP 2) = ring_0 k) /\
         ring_sub k (ring_of_num k (p EXP 2)) (ring_1 k) IN M /\
         (!e. e IN real_embeddings k
              ==> &0 < Re(e(ring_of_num k (p EXP 2)))) /\
         (?Ml'. cbd_annihilator_element l U Ml'
                  (h(ring_of_num k (p EXP 2)))) /\
         (!Q. Q IN s ==> ~(h(ring_of_num k (p EXP 2)) IN Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:A->bool`; `m:num`; `p:num`]
    AUXG_NUM_ELEMENT) THEN
  MP_TAC(ISPECL [`l:B ring`; `Ml:B->bool`; `m:num`; `p:num`]
    AUXG_NUM_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `Ml:B->bool` THEN ASM_REWRITE_TAC[cbd_annihilator_element];
    ALL_TAC] THEN
  X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP AUXG_LEVEL_PRIMES) THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`; `q:num`; `p EXP 2`]
    RING_OF_NUM_COPRIME_NOT_IN_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
  UNDISCH_TAC `(p + 1) MOD m = 0` THEN
  UNDISCH_TAC `(q:num) divides m` THEN
  REWRITE_TAC[GSYM DIVIDES_MOD] THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The valuation of p^2 at a prime above an unramified p, and the primes of  *)
(* p^2.                                                                      *)
(* ------------------------------------------------------------------------- *)

(* Under the hypotheses of NUMBER_FIELD_VALUATION_RING_OF_NUM_UNRAMIFIED the *)
(* square of p has valuation 2 at every prime of k above p.                  *)

let AUXG_VALUATION_SQUARE = prove
 (`!(k:A ring) (l:B ring) h p P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q
             ==> group_carrier(inertia_group(subfield_generated l {},l) I
                                 (ring_of_integers l) Q) = {I}) /\
        prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P
        ==> dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_num k (p EXP 2)) = (&2:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num k p:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(P = {ring_0 (k:A ring)})` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_IDEAL_RING_OF_NUM_NONZERO THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`; `P:A->bool`]
    NUMBER_FIELD_VALUATION_RING_OF_NUM_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[RING_OF_NUM_EXP] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k p:A`; `2`]
    NUMBER_FIELD_VALUATION_POW) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC INT_REDUCE_CONV);;

let AUXG_ANN_PRIMES_SQUARE = prove
 (`!(k:A ring) p.
        cbd_ann_primes k (ring_of_num k (p EXP 2)) =
        {P | prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_ann_primes; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers k) (P:A->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `p:num`; `2`]
    RING_OF_NUM_EXP_IN_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; ARITH_EQ]));;

(* An integer m such that no prime above a rational prime p = -1 modulo m    *)
(* belongs to a given finite set.                                            *)

let AUXG_AVOID_FINITE = prove
 (`!(k:A ring) t.
        number_field k /\ FINITE t
        ==> ?m. ~(m = 0) /\
                !p j. prime p /\ m divides (p + 1) /\
                      prime_ideal (ring_of_integers k) j /\
                      ring_of_num k p IN j
                      ==> ~(j IN t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    NUMBER_FIELD_RATIONAL_PRIMES_FINITE_MULTIPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `j:A->bool`] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:A->bool`; `p:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `p divides 1` MP_TAC THENL
   [UNDISCH_TAC `(m:num) divides (p + 1)` THEN
    UNDISCH_TAC `(p:num) divides m` THEN CONV_TAC NUMBER_RULE;
    REWRITE_TAC[DIVIDES_ONE] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1]]);;

let AUXG_NUM_MULTIPLE_IN_IDEAL = prove
 (`!(k:A ring) M m d.
        ring_ideal (ring_of_integers k) M /\ ring_of_num k m IN M
        ==> ring_of_num k (m * d) IN M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_OF_NUM_MUL] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `M:A->bool`;
                 `ring_of_num k m:A`; `ring_of_num k d:A`]
    IN_RING_IDEAL_RMUL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_IN_RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Without the tower: a table over l that has, for every modulus m, a prime  *)
(* p = -1 (mod m) with an odd number of primes of l above it, at which p^2   *)
(* has valuation 2 and the table is (0,1), is generic for every number field *)
(* k with a homomorphism into l. (k is on the type B so that                 *)
(* ANN_COMP_NONZERO and GPS_PRINCIPAL are used over l:A ring, the type of    *)
(* their texts.)                                                             *)
(* ------------------------------------------------------------------------- *)

let AUXG_GENERIC_CORE = prove
 (`!(k:B ring) (l:A ring) h xc md chis N ea eb chi chv.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        real_infinite_places l = {} /\
        hecke_character l xc /\ cbd_xi_positive l xc /\
        cbd_cuspidal l xc (cbd_ktypes l) ((N,ea,eb),chi,chv) /\
        cbd_table_spherical l (cbd_ktypes l) ((N,ea,eb),chi,chv) /\
        cbd_table_casimir l (cbd_ktypes l) ((N,ea,eb),chi,chv)
          (Cx(&1 / &4)) /\
        (!m. ~(m = 0)
             ==> ?p. prime p /\ (p + 1) MOD m = 0 /\
                     ODD(CARD {P | prime_ideal (ring_of_integers l) P /\
                                   ring_of_num l p IN P}) /\
                     (!P. prime_ideal (ring_of_integers l) P /\
                          ring_of_num l p IN P
                          ==> dedekind_valuation (ring_of_integers l,l) I P
                                (ring_of_num l (p EXP 2)) = (&2:int) /\
                              ea P = Cx(&0) /\ eb P = Cx(&1)))
        ==> cbd_generic (k,l) h xc md chis ((N,ea,eb),chi,chv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(LABEL_TAC "primes") THEN
  REWRITE_TAC[cbd_generic] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `number_field (l:A ring) /\ cbd_level l s U`
   (MP_TAC o MATCH_MP GPS_PRINCIPAL) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ml:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `M:B->bool`] AUX_IDEAL_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mk:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:A ring`; `Ml:A->bool`] AUX_IDEAL_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ml:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP AUXG_LEVEL_PRIMES) THEN
  MP_TAC(ISPECL [`l:A ring`; `s:(A->bool)->bool`]
    NUMBER_FIELD_RATIONAL_PRIMES_FINITE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ms:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "below"))) THEN
  REMOVE_THEN "primes" (MP_TAC o SPEC `(mk:num) * ml * ms`) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "vals"))))) THEN
  EXISTS_TAC `ring_of_num (k:B ring) (p EXP 2)` THEN
  MATCH_MP_TAC(TAUT
   `(p1 /\ p2 /\ p3 /\ p4 /\ p5 /\ p6) /\ p7
    ==> p1 /\ p2 /\ p3 /\ p4 /\ p5 /\ p6 /\ p7`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC AUX_GENERIC_ELEMENT THEN
    MAP_EVERY EXISTS_TAC [`Ml:A->bool`; `(mk:num) * ml * ms`] THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC AUXG_NUM_MULTIPLE_IN_IDEAL THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(mk:num) * ml * ms = ml * mk * ms` SUBST1_TAC THENL
       [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
      MATCH_MP_TAC AUXG_NUM_MULTIPLE_IN_IDEAL THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `Q:A->bool` o CONJUNCT2 o
        MATCH_MP AUXG_LEVEL_PRIMES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:A ring`; `Q:A->bool`]
        RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
      ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "below" (MP_TAC o SPECL [`Q:A->bool`; `q:num`]) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  REWRITE_TAC[cbd_seen_by] THEN
  MP_TAC(ISPECL [`l:A ring`; `ring_of_num (l:A ring) (p EXP 2)`]
    ANN_COMP_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_IN_RING_OF_INTEGERS] THEN
    MP_TAC(ISPECL [`l:A ring`; `p EXP 2`] NUMBER_FIELD_RING_OF_NUM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXP_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC
   `xc:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
  ASM_REWRITE_TAC[AUXG_ANN_PRIMES_SQUARE; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "vals" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; AUXG_SATAKE_POW_2; COMPLEX_POW_ONE]);;

(* ------------------------------------------------------------------------- *)
(* For a table below: at a prime of k with several primes of l above it      *)
(* the formal base change of a table over k is the table itself.             *)
(* ------------------------------------------------------------------------- *)

(* In a cyclic extension of prime degree, at a prime Q of l in a fibre that  *)
(* is not a singleton, the formal base change of (a,b) is (a P, b P): the    *)
(* residue degree is 1.                                                      *)

let AUXG_SPLIT_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) h sg (a:(A->bool)->complex) b P Q.
        cbd_cyclic_extension (k,l) h sg /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(?w. prime_fibre (k,l) h P = {w}) /\ Q IN prime_fibre (k,l) h P
        ==> satake_pow complex_ring
              (residue_degree (ring_of_integers k,ring_of_integers l) h Q)
              (a {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q})
              (b {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q}) =
            a P /\
            ring_pow complex_ring
              (b {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q})
              (residue_degree (ring_of_integers k,ring_of_integers l) h Q) =
            b P`,
  REWRITE_TAC[cbd_cyclic_extension] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `P:A->bool`;
                `Q:B->bool`] PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_IMP_FIELD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `(Q:B->bool) IN prime_fibre (k:A ring,l) h P` THEN
  REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[satake_pow; COMPLEX_RING_POW; COMPLEX_POW_1]);;

(* A prime of l above p lies above the only prime of k above p.              *)

let AUXG_PRIME_ABOVE_FIBRE = prove
 (`!(k:A ring) (l:B ring) h p P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        (!R. prime_ideal (ring_of_integers k) R /\ ring_of_num k p IN R
             ==> R = P) /\
        prime p /\
        prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P /\
        prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q
        ==> Q IN prime_fibre (k,l) h P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_IMP_FIELD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(P = {ring_0 (k:A ring)})` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_IDEAL_RING_OF_NUM_NONZERO THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                         `ring_of_integers l:B ring`]
      PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
    REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM_IN_RING_OF_INTEGERS] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    ASM_REWRITE_TAC[]]);;

(* If p has one prime P of k above it and two distinct primes Q, Q' of l,    *)
(* the formal base change of (a,b) at Q is (a P, b P).                       *)

let AUXG_SPLIT_PRIME_TABLE = prove
 (`!(k:A ring) (l:B ring) h sg (a:(A->bool)->complex) b p P Q Q'.
        cbd_cyclic_extension (k,l) h sg /\ prime p /\
        (!R. prime_ideal (ring_of_integers k) R /\ ring_of_num k p IN R
             ==> R = P) /\
        prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P /\
        prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q /\
        prime_ideal (ring_of_integers l) Q' /\ ring_of_num l p IN Q' /\
        ~(Q' = Q)
        ==> satake_pow complex_ring
              (residue_degree (ring_of_integers k,ring_of_integers l) h Q)
              (a {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q})
              (b {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q}) =
            a P /\
            ring_pow complex_ring
              (b {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q})
              (residue_degree (ring_of_integers k,ring_of_integers l) h Q) =
            b P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC AUXG_SPLIT_BASE_CHANGE THEN EXISTS_TAC `sg:B->B` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`; `P:A->bool`;
                 `Q:B->bool`] AUXG_PRIME_ABOVE_FIBRE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`; `P:A->bool`;
                 `Q':B->bool`] AUXG_PRIME_ABOVE_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_IDEAL_RING_OF_NUM_NONZERO THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    DISCH_THEN(X_CHOOSE_TAC `w:B->bool`) THEN
    UNDISCH_TAC `(Q:B->bool) IN prime_fibre (k:A ring,l) h P` THEN
    UNDISCH_TAC `(Q':B->bool) IN prime_fibre (k:A ring,l) h P` THEN
    UNDISCH_TAC `~(Q':B->bool = Q)` THEN
    ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[]]);;

(* The values of a table over k at the only prime above p, when p has three  *)
(* primes of l above it, none of them exceptional, at which a table over l   *)
(* that agrees with the formal base change is (0,1).                         *)

let AUXG_SPLIT_PRIME_VALUES = prove
 (`!(k:A ring) (l:B ring) h sg (a:(A->bool)->complex) b
    (a2:(B->bool)->complex) b2 t p P.
        cbd_cyclic_extension (k,l) h sg /\ prime p /\
        {Q | prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q}
        HAS_SIZE 3 /\
        {R | prime_ideal (ring_of_integers k) R /\ ring_of_num k p IN R}
        HAS_SIZE 1 /\
        prime_ideal (ring_of_integers k) P /\ ring_of_num k p IN P /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q
             ==> ~(Q IN t) /\ a2 Q = Cx(&0) /\ b2 Q = Cx(&1)) /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             ~(Q IN t)
             ==> satake_pow complex_ring
                   (residue_degree
                      (ring_of_integers k,ring_of_integers l) h Q)
                   (a {x | x IN ring_carrier(ring_of_integers k) /\
                           h x IN Q})
                   (b {x | x IN ring_carrier(ring_of_integers k) /\
                           h x IN Q}) = a2 Q /\
                 ring_pow complex_ring
                   (b {x | x IN ring_carrier(ring_of_integers k) /\
                           h x IN Q})
                   (residue_degree
                      (ring_of_integers k,ring_of_integers l) h Q) = b2 Q)
        ==> a P = Cx(&0) /\ b P = Cx(&1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast ths)) THEN
    LABEL_TAC "vs" (el 6 ths) THEN LABEL_TAC "agree" (el 7 ths)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL
   [`{Q | prime_ideal (ring_of_integers l) Q /\
          ring_of_num (l:B ring) p IN Q}`; `3`] HAS_SIZE_DISTINCT_PAIR) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:B->bool` (X_CHOOSE_THEN `q2:B->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(q2 = {ring_0 (l:B ring)})` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_IDEAL_RING_OF_NUM_NONZERO THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    ALL_TAC] THEN
  REMOVE_THEN "vs" (MP_TAC o SPEC `q2:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!R. prime_ideal (ring_of_integers k) R /\ ring_of_num (k:A ring) p IN R
        ==> R = P`
  ASSUME_TAC THENL
   [X_GEN_TAC `R:A->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HAS_SIZE_1_EXISTS]) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                `a:(A->bool)->complex`; `b:(A->bool)->complex`; `p:num`;
                `P:A->bool`; `q2:B->bool`; `q1:B->bool`]
    AUXG_SPLIT_PRIME_TABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  REMOVE_THEN "agree" (MP_TAC o SPEC `q2:B->bool`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tower Q0 < K < K6 < L: the two statements.                            *)
(* ------------------------------------------------------------------------- *)

(* The facts of G1_TOWER that are used.                                      *)

let AUXG_TOWER = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> number_field
              (subfield_generated L (fixed_field L (lt_det_ker L e))) /\
            number_field
              (subfield_generated L (fixed_field L (lt_quat_h L e))) /\
            number_field (subfield_generated real_ring {}) /\
            real_infinite_places
              (subfield_generated L (fixed_field L (lt_det_ker L e))) = {} /\
            real_infinite_places
              (subfield_generated L (fixed_field L (lt_quat_h L e))) = {} /\
            ?sg3. cbd_cyclic_extension
                    (subfield_generated L (fixed_field L (lt_det_ker L e)),
                     subfield_generated L (fixed_field L (lt_quat_h L e)))
                    I sg3`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP G1_TOWER) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `sg3:A->A` THEN ASM_REWRITE_TAC[]);;

(* The fields K and K6 and the seed, as terms for the instantiations.        *)

let cbdaux2_kf =
 `subfield_generated (L:A ring)
    (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))`;;

let cbdaux2_k6f =
 `subfield_generated (L:A ring)
    (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))`;;

let cbdaux2_seed =
 `eigensystem_map lt_iota
    (lt_lift_trace_seed (L:A ring) (e:(A->A)->int^2^2) (lt_quat_h L e))`;;

(* The seed is written as a triple (N2,a2,b2) in the goal, and the equation  *)
(* is kept as an assumption.                                                 *)

let AUXG_SEED_TAC =
  MP_TAC(ISPEC cbdaux2_seed PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `N2:A->bool` (X_CHOOSE_THEN
   `ab:((A->bool)->complex)#((A->bool)->complex)` MP_TAC)) THEN
  MP_TAC(ISPEC `ab:((A->bool)->complex)#((A->bool)->complex)`
    PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:(A->bool)->complex` (X_CHOOSE_THEN
   `b2:(A->bool)->complex` SUBST1_TAC)) THEN
  DISCH_THEN(fun th -> SUBST1_TAC th THEN ASSUME_TAC th);;

(* The cardinality of a set that some assumption gives by HAS_SIZE.          *)

let AUXG_CARD_TAC =
  EVERY_ASSUM(fun th ->
    try REWRITE_TAC[MATCH_MP HAS_SIZE_CARD th] with Failure _ -> ALL_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV;;

(* The seed table over K6 is seen from K at every level.                     *)

let AUX_GENERIC_K6 = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e
     ==> (!xi ch.
           hecke_character
             ((subfield_generated L (fixed_field L (lt_quat_h L e))):A ring)
             xi /\
           has_modulus
             (subfield_generated L (fixed_field L (lt_quat_h L e))) xi (&1) /\
           cbd_xi_positive
             (subfield_generated L (fixed_field L (lt_quat_h L e))) xi /\
           cbd_cuspidal
             (subfield_generated L (fixed_field L (lt_quat_h L e))) xi
             (cbd_ktypes
               (subfield_generated L (fixed_field L (lt_quat_h L e))))
             ((eigensystem_map lt_iota
                (lt_lift_trace_seed L e (lt_quat_h L e))),cbd_weight_type
              (subfield_generated L (fixed_field L (lt_quat_h L e)))
              (&0),ch) /\
           cbd_table_casimir
             (subfield_generated L (fixed_field L (lt_quat_h L e)))
             (cbd_ktypes
               (subfield_generated L (fixed_field L (lt_quat_h L e))))
             ((eigensystem_map lt_iota
                (lt_lift_trace_seed L e (lt_quat_h L e))),cbd_weight_type
              (subfield_generated L (fixed_field L (lt_quat_h L e)))
              (&0),ch)
             (Cx(&1 / &4)) /\
           cbd_table_spherical
             (subfield_generated L (fixed_field L (lt_quat_h L e)))
             (cbd_ktypes
               (subfield_generated L (fixed_field L (lt_quat_h L e))))
             ((eigensystem_map lt_iota
                (lt_lift_trace_seed L e (lt_quat_h L e))),cbd_weight_type
              (subfield_generated L (fixed_field L (lt_quat_h L e)))
              (&0),ch)
           ==> cbd_generic
                 ((subfield_generated L (fixed_field L (lt_det_ker L e))):A
                  ring,(subfield_generated L (fixed_field L (lt_quat_h L e))))
                 I xi (&1)
                 (cbd_ktypes
                   (subfield_generated L (fixed_field L (lt_quat_h L e))))
                 ((eigensystem_map lt_iota
                    (lt_lift_trace_seed L e (lt_quat_h L
                    e))),cbd_weight_type
                  (subfield_generated L (fixed_field L (lt_quat_h L e)))
                  (&0),ch))`,
  REPEAT GEN_TAC THEN AUXG_SEED_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP AUXG_TOWER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC AUXG_GENERIC_CORE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `m:num` o MATCH_MP AUX_PRIME_P) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "frob"))) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`p:num`; `N2:A->bool`; `a2:(A->bool)->complex`;
    `b2:(A->bool)->complex`] o MATCH_MP G1_SEED_AT_P) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "seed"))) THEN
  CONJ_TAC THENL [AUXG_CARD_TAC; ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "seed" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [cbdaux2_k6f; `L:A ring`; `I:A->A`; `p:num`; `P:A->bool`]
    AUXG_VALUATION_SQUARE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
                  RING_OF_NUM_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN USE_THEN "frob" (fun th -> MESON_TAC[th]));;

(* A table over K whose formal base change to K6 agrees with the seed away   *)
(* from a finite set is seen from the rationals at every level.              *)

let AUX_GENERIC_K = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e
     ==> (!hq sgq xi N a b wt ch.
           cbd_cyclic_extension
             ((subfield_generated real_ring {}):real
              ring,(subfield_generated L (fixed_field L (lt_det_ker L e))):A
              ring)
             hq sgq /\
           hecke_character
             (subfield_generated L (fixed_field L (lt_det_ker L e))) xi /\
           has_modulus
             (subfield_generated L (fixed_field L (lt_det_ker L e))) xi
             (&1) /\
           cbd_xi_positive
             (subfield_generated L (fixed_field L (lt_det_ker L e))) xi /\
           cbd_cuspidal
             (subfield_generated L (fixed_field L (lt_det_ker L e))) xi
             (cbd_ktypes
               (subfield_generated L (fixed_field L (lt_det_ker L e))))
             ((N,a,b),cbd_weight_type
              (subfield_generated L (fixed_field L (lt_det_ker L e)))
              wt,ch) /\
           agrees_away_from_finite
             ((subfield_generated L (fixed_field L (lt_quat_h L e))):A ring)
             (formal_base_change
               ((subfield_generated L (fixed_field L (lt_det_ker L
                e))),(subfield_generated L (fixed_field L (lt_quat_h L e))))
               I complex_ring (N,a,b))
             (eigensystem_map lt_iota
               (lt_lift_trace_seed L e (lt_quat_h L e))) /\
           cbd_table_casimir
             (subfield_generated L (fixed_field L (lt_det_ker L e)))
             (cbd_ktypes
               (subfield_generated L (fixed_field L (lt_det_ker L e))))
             ((N,a,b),cbd_weight_type
              (subfield_generated L (fixed_field L (lt_det_ker L e)))
              wt,ch)
             (Cx(&1 / &4)) /\
           cbd_table_spherical
             (subfield_generated L (fixed_field L (lt_det_ker L e)))
             (cbd_ktypes
               (subfield_generated L (fixed_field L (lt_det_ker L e))))
             ((N,a,b),cbd_weight_type
              (subfield_generated L (fixed_field L (lt_det_ker L e)))
              wt,ch)
           ==> cbd_generic
                 ((subfield_generated real_ring
                  {}),(subfield_generated L (fixed_field L (lt_det_ker L e))))
                 hq xi (&1)
                 (cbd_ktypes
                   (subfield_generated L (fixed_field L (lt_det_ker L e))))
                 ((N,a,b),cbd_weight_type
                  (subfield_generated L (fixed_field L (lt_det_ker L e)))
                  wt,ch))`,
  REPEAT GEN_TAC THEN AUXG_SEED_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP AUXG_TOWER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[formal_base_change; agrees_away_from_finite] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:(A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "agree"))) THEN
  MATCH_MP_TAC AUXG_GENERIC_CORE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [cbdaux2_k6f; `t:(A->bool)->bool`] AUXG_AVOID_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "avoid"))) THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `m * m0:num` o MATCH_MP AUX_PRIME_P) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP AUXG_MOD_MULT) (LABEL_TAC "frob"))) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`p:num`; `N2:A->bool`; `a2:(A->bool)->complex`;
    `b2:(A->bool)->complex`] o MATCH_MP G1_SEED_AT_P) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "seed"))) THEN
  CONJ_TAC THENL [AUXG_CARD_TAC; ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [cbdaux2_kf; `L:A ring`; `I:A->A`; `p:num`; `P:A->bool`]
      AUXG_VALUATION_SQUARE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
                    RING_OF_NUM_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "frob" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [cbdaux2_kf; cbdaux2_k6f; `I:A->A`; `sg3:A->A`;
    `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
    `t:(A->bool)->bool`; `p:num`; `P:A->bool`]
   AUXG_SPLIT_PRIME_VALUES) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
   [USE_THEN "avoid" MATCH_MP_TAC THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED];
    USE_THEN "seed" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

the_interface := cbd_aux_generic_saved_interface;;
type_invention_error := cbd_aux_generic_saved_tie;;
