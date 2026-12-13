(* ========================================================================= *)
(* THE INERTIA GROUPS OVER p ACT NONTRIVIALLY ON THE p-POWER ROOTS OF UNITY. *)
(*                                                                           *)
(* Setting: k an algebraically closed field of characteristic 0, algebraic   *)
(* over its prime field (an algebraic closure of the rationals), (v,m) a     *)
(* valuation subring of k with its maximal ideal lying over the prime p      *)
(* (valuation_lies_over k (v,m) p of FLT/galrep.ml), and the inertia         *)
(* group inertia_group (subfield_generated k {},k) I (subring_generated k v) *)
(* m of that valuation inside the Galois group of k over the rationals.      *)
(*                                                                           *)
(* THE THEOREMS.                                                             *)
(*  QBAR_INERTIA_MOVES_ROOT_OF_UNITY: if z has multiplicative order p^n and  *)
(*     2 < p^n, some element of the inertia group moves z. (For p^n = 2 the  *)
(*     root of unity -1 is rational and nothing moves it.)                   *)
(*  QBAR_INERTIA_MOVES_PRIME_ROOT_OF_UNITY: for an odd prime q some element  *)
(*     of the inertia group of a valuation over q moves some q-th root of    *)
(*     unity: the rational prime q is ramified in the field of the q-th      *)
(*     roots of unity.                                                       *)
(*                                                                           *)
(* The proofs: the cyclotomic character modulo p^n maps the inertia group    *)
(* onto the units of Z/p^n, in the form of QBAR_INERTIA_ROOTS_OF_UNITY_      *)
(* PRIME_POWER of FLT/cycloinertia.ml: for every unit c some inertia         *)
(* element acts on the p^n-th roots of unity as x |-> x^c. At c = p^n - 1    *)
(* (inversion) an element f with f z = z would give z^2 = 1, so the order    *)
(* p^n of z would divide 2. A root of unity of order q exists by             *)
(* ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY.                       *)
(*                                                                           *)
(* The needs line is read as in a fresh load of that file. The text is       *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_galois_unramified_cyc_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cycloinertia.ml";;
type_invention_error := true;;

let mg_galois_unramified_cyc_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An inertia element that inverts the p^n-th roots of unity moves every     *)
(* root of unity of order p^n > 2.                                           *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_MOVES_ROOT_OF_UNITY = prove
 (`!(k:A ring) v m p n z.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        z IN ring_carrier k /\ ring_order k z = p EXP n /\ 2 < p EXP n
        ==> ?f. f IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) /\
                ~(f z = z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p EXP n` (ARITH_RULE
   `!N. 2 < N ==> ~(N = 0) /\ N - 1 < N /\ (N - 1) + 1 = N`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n:num`;
                 `&(p EXP n - 1):int`]
    QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; INT_OF_NUM_EQ] THEN
    EXISTS_TAC `p EXP n - 1` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `p EXP n - 1` (NUMBER_RULE `!a. coprime(a,a + 1)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_pow k (z:A) (p EXP n) = ring_1 k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (z:A) (p EXP n - 1) = z` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (z:A) 2 = ring_1 k` MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p EXP n - 1`; `1`] RING_POW_ADD) THEN
    ASM_SIMP_TAC[RING_POW_1; RING_POW_2] THEN MESON_TAC[];
    ASM_SIMP_TAC[RING_POW_EQ_1] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For an odd prime q some inertia element of a valuation over q moves a     *)
(* q-th root of unity.                                                       *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_MOVES_PRIME_ROOT_OF_UNITY = prove
 (`!(k:D ring) q v mm.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime q /\ ~(q = 2) /\ valuation_lies_over k (v,mm) q
        ==> ?a z. a IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                           (subring_generated k v) mm) /\
                  z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\
                  ~(a z = z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ 2 < q` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:D` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:D ring`; `v:D->bool`; `mm:D->bool`; `q:num`; `1`;
                 `z:D`] QBAR_INERTIA_MOVES_ROOT_OF_UNITY) THEN
  ASM_SIMP_TAC[EXP_1; GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:D->D` THEN STRIP_TAC THEN
  EXISTS_TAC `z:D` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_POW_RING_ORDER]);;

the_interface := mg_galois_unramified_cyc_saved_interface;;
type_invention_error := mg_galois_unramified_cyc_saved_tie;;
