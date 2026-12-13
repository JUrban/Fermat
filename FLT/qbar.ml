(* ========================================================================= *)
(* Galois theory of Q-bar at its valuations over a prime p. The setting: k   *)
(* is a field of characteristic 0, Galois over its prime subfield k0 =       *)
(* subfield_generated k {} (Q-bar, or any algebraic Galois                   *)
(* extension of Q); G = galois_group(k0,k) I; v is a valuation subring of k  *)
(* with maximal ideal m over p,                                              *)
(*                                                                           *)
(*   valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\     *)
(*   !n. ring_of_int k n IN m <=> &p divides n                               *)
(*                                                                           *)
(* (ANT/valuation_residue.ml); Q_V = m INTER                                 *)
(* ring_carrier(ring_of_integers k); D_V = decomposition_group(k0,k) I Q_V,  *)
(* the stabilizer of v (ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_GROUP);    *)
(* I_V = inertia_group(k0,k) I (ring_of_integers k) Q_V. At finite level,    *)
(* for e IN finite_galois_subfields(k0,k) I (FLT/infgalois.ml) the number    *)
(* field L = subfield_generated k e has the prime Q_L = m INTER              *)
(* ring_carrier(ring_of_integers L) above p, with D_{Q_L} and I_{Q_L} as in  *)
(* ANT/decomposition.ml, and res_e f = \x. if x IN e then f x else x. The    *)
(* residue field is k(V) = quotient_ring (subring_generated k v) m, and F_p  *)
(* is the image of k0 INTER v in it.                                         *)
(*                                                                           *)
(*   G is transitive on the valuation subrings over p                        *)
(*                            (QBAR_VALUATION_SUBRING_TRANSITIVE)            *)
(*   res_e(D_V) = D_{Q_L}     (QBAR_DECOMPOSITION_GROUP_RESTRICTION)         *)
(*   res_e(I_V) = I_{Q_L}     (QBAR_INERTIA_GROUP_RESTRICTION)               *)
(*   for e SUBSET e' with Q_L' unramified, Q_L is unramified and             *)
(*   res_e Frob_{Q_L'} = Frob_{Q_L}                                          *)
(*                            (QBAR_FROBENIUS_ELEMENT_RESTRICTION)           *)
(*   some f IN D_V has f(x) == x^p (mod m) on O_k and restricts to           *)
(*   Frob_{Q_L} at every unramified finite level (QBAR_FROBENIUS_LIFT);      *)
(*   such f form one coset of I_V (QBAR_FROBENIUS_COSET)                     *)
(*   k(V) is the image of O_k (QBAR_RESIDUE_FIELD_RING_OF_INTEGERS)          *)
(*   D_V maps onto Gal(k(V)/F_p) by f |-> (X |-> f(X))                       *)
(*                            (QBAR_DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM) *)
(*   k0 INTER v = {a / b | ~(p divides b)}, a copy of Z_(p)                  *)
(*                            (QBAR_VALUATION_PRIME_SUBFIELD)                *)
(*   for a number subfield l and Q = m INTER O_l, x IN v iff v_Q(x) >= 0     *)
(*   and x IN m iff v_Q(x) > 0 (QBAR_NUMBER_SUBFIELD_VALUATION)              *)
(*   so v INTER l is a DVR with maximal ideal m INTER l                      *)
(*                            (QBAR_NUMBER_SUBFIELD_DVR); Z_(p) = v INTER k0 *)
(*   is a DVR with fraction field k0, maximal ideal (p) and units a / b      *)
(*   with p dividing neither (QBAR_VALUATION_PRIME_SUBFIELD_DVR)             *)
(*   every x IN m has a power in p v (QBAR_VALUATION_POW_DIVISIBLE), so a    *)
(*   homomorphism from v to a field of characteristic p has kernel m         *)
(*                            (QBAR_VALUATION_REDUCTION_KERNEL)              *)
(*   f IN D_V makes f(z) / z a unit of v, i.e. v o f = v                     *)
(*                            (QBAR_DECOMPOSITION_GROUP_VALUATION)           *)
(*   for any valuation subring v, over p or not, an f IN Gal(k / k0) with    *)
(*   f(v) = v makes f(z) / z a unit of v, the Galois orbit of z being finite *)
(*                            (QBAR_STABILIZER_DIV_UNIT)                     *)
(*   I_V = the f with f(v) = v and f(a) == a (mod m) on v                    *)
(*                            (QBAR_INERTIA_GROUP_VALUATION)                 *)
(*   the tame character tame_character (k,v,m) z f is the residue of f(z) /  *)
(*   z when f(z) / z IN v, and 0 otherwise (this                             *)
(*   file's one constant); for f IN I_V, f(z) = a z with a a unit of v whose *)
(*   residue is tame_character (k,v,m) z f, and the tame character is 1 on   *)
(*   units                                                                   *)
(*                            (QBAR_INERTIA_GROUP_TAME_UNIT)                 *)
(*   so it depends on z only up to units of v                                *)
(*                            (QBAR_INERTIA_GROUP_TAME_DIV)                  *)
(*   roots of unity of order prime to p are distinct mod m                   *)
(*                            (QBAR_ROOTS_OF_UNITY_EQ_MOD); that I_V fixes   *)
(*   them and a Frobenius lift raises them to the p-th power is              *)
(*   QBAR_CYCLOTOMIC_INERTIA and QBAR_CYCLOTOMIC_CONGRUENCE of               *)
(*   FLT/cyclochar.ml                                                        *)
(*   the inertia field of Q in a finite Galois L has e = f = 1 below Q       *)
(*                            (NUMBER_FIELD_INERTIA_FIELD); at level e it    *)
(*   is the subfield of I_V-fixed elements, with p a uniformizer and the     *)
(*   residue classes of O_e (QBAR_FINITE_INERTIA_FIELD), so an I_V-fixed     *)
(*   c IN v is p^s times a unit of v                                         *)
(*                            (QBAR_INERTIA_GROUP_FIXED_UNIT), finitely many *)
(*   lie in a DVR inside v with p irreducible                                *)
(*                            (QBAR_INERTIA_GROUP_FIXED_DVR), and every      *)
(*   residue class of v has an I_V-fixed representative                      *)
(*                            (QBAR_INERTIA_GROUP_FIXED_RESIDUE)             *)
(*   the decomposition field F = fixed_field k D_V and its valuation ring O  *)
(*   = v INTER F, the henselization of Z_(p): Gal(k/F) = Gal(k/O) = D_V      *)
(*                            (QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP)        *)
(*   O is a valuation subring of F, the elements of k fixed by Gal(k/O) are  *)
(*   those of F, each a fraction of elements of O, and the inclusion of O in *)
(*   k is a monomorphism (the (L1) hypotheses of FLAT_CONDITION_JOINT        *)
(*   and FLAT_CONDITION_PUSHFORWARD)                                         *)
(*                            (QBAR_DECOMPOSITION_FIELD_DESCENT)             *)
(*   O is a DVR (so a PID) with uniformizer p: each nonzero c IN O is p^s    *)
(*   times a unit of O                                                       *)
(*                            (QBAR_DECOMPOSITION_FIELD_DVR)                 *)
(*   for k algebraically closed, k(V) is an algebraic closure of F_p         *)
(*                            (QBAR_RESIDUE_FIELD_ALGEBRAIC_CLOSURE)         *)
(*                                                                           *)
(* Routes: each result lifts compatible finite data by the compactness of    *)
(* the Krull topology, GALOIS_GROUP_COMPATIBLE_RESTRICTIONS, on families     *)
(* S(e) of elements of Gal(L/k0): the t with t(Q_L) = Q'_L (nonempty by      *)
(* GALOIS_GROUP_TRANSITIVE_PRIME_IDEALS); the t IN D_{Q_L} or I_{Q_L}        *)
(* agreeing with a given element on e INTER e' (nonempty by                  *)
(* QBAR_FINITE_DECOMPOSITION_LIFT and QBAR_FINITE_INERTIA_LIFT, through an   *)
(* upper bound of e and e', FINITE_GALOIS_SUBFIELDS_UPPER_BOUND); the t IN   *)
(* D_{Q_L} with t(x) == x^p (mod Q_L) on O_L                                 *)
(* (DECOMPOSITION_GROUP_FROBENIUS_EXISTS; the image of k0 in O_L / Q_L has p *)
(* elements, QBAR_RESIDUE_PRIME_FIELD_CARD); and, for r IN Gal(k(V)/F_p),    *)
(* the t IN D_{Q_L} inducing r on the image F_L of O_L in k(V), a finite     *)
(* subfield (QBAR_RESIDUE_SUBFIELD) on which r is a power X |-> X^(p^j) of   *)
(* Frobenius (QBAR_RESIDUE_FROBENIUS_POWER, by GALOIS_GROUP_FINITE_FIELD),   *)
(* so that the j-th power of the Frobenius lift, whose residue automorphism  *)
(* is X |-> X^p, gives an element. Restriction from L' to L is               *)
(* GALOIS_GROUP_RESTRICTION_NORMAL (QBAR_FINITE_RESTRICTION); a lift in      *)
(* D_{Q_L'} of t IN D_{Q_L} is corrected by an element of Gal(L'/L) moving   *)
(* the prime back (transitivity over L), and a lift in I_{Q_L'} of t IN      *)
(* I_{Q_L} by an element of D_{Q_L'}(L'/L) with the same residue             *)
(* automorphism (DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM over L). Membership *)
(* in D_V and I_V is decided by the finite levels (QBAR_DECOMPOSITION_LOCAL, *)
(* QBAR_INERTIA_LOCAL), and f(v) = v' follows from f(Q_V) = Q'_V by          *)
(* ALGEBRAIC_VALUATION_SUBRING_LOCALIZATION. An f fixing the decomposition   *)
(* field F is in D_V because, at each finite Galois level e, D_e =           *)
(* res_e(D_V) has fixed field F INTER e and so is Gal(e/(F INTER e)) by the  *)
(* finite correspondence (GALOIS_GROUP_FIXED_FIELD); and O = v INTER F is a  *)
(* DVR because I_V SUBSET D_V, so that QBAR_INERTIA_GROUP_FIXED_UNIT applies *)
(* to its elements.                                                          *)
(*                                                                           *)
(* The valuation results work in a number subfield l containing the          *)
(* elements, where v INTER l is the localization of O_l at Q                 *)
(* (VALUATION_SUBRING_NUMBER_SUBFIELD), so that v_Q decides membership in v  *)
(* and in m; D_V acts on v_Q through a finite Galois subfield                *)
(* (NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE), a power x^N / p of x IN m    *)
(* lies in v by the valuation axiom since v_Q(p) is finite, and roots of     *)
(* unity are compared in v by ROOTS_OF_UNITY_EQ_MOD_IDEAL.                   *)
(*                                                                           *)
(* Reference: Neukirch, Algebraic Number Theory, Chap. II, section 9:        *)
(* Proposition (9.1), p. 167 (transitivity, by the same compactness          *)
(* argument); Definitions (9.2) and (9.3), pp. 167-168 (D_V and I_V);        *)
(* Proposition (9.4), p. 169 (restriction maps D and I into D and I; here    *)
(* onto); Proposition (9.9), p. 172 (the residue map onto Gal(k(V)/F_p),     *)
(* there by density).                                                        *)
(*                                                                           *)
(* Uses: ANT/valuation_residue.ml (and through it ANT/decomposition.ml and   *)
(* ANT/nf_decomposition.ml) and FLT/infgalois.ml, loaded in that order:      *)
(* infgalois.ml loads Multivariate (through profinite.ml), whose real        *)
(* priority the ANT files are not tested under.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 52 of the 60 theorems of this file are kept.  *)

needs "ANT/valuation_residue.ml";;
needs "FLT/infgalois.ml";;

(* ------------------------------------------------------------------------- *)
(* Finite Galois subextensions and the primes below a valuation over p.      *)
(* ------------------------------------------------------------------------- *)

let QBAR_FINITE_GALOIS_SUBFIELD = prove
 (`!(k:A ring) e.
        ring_char k = 0 /\
        e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> e subfield_of k /\
            ring_carrier(subfield_generated k e) = e /\
            ring_carrier(subfield_generated k {}) SUBSET e /\
            number_field(subfield_generated k e) /\
            finite_extension(subfield_generated k {},
                             subfield_generated k e) I /\
            galois_extension(subfield_generated k {},
                             subfield_generated k e) I`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS; IMAGE_I] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated k e) = (e:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[number_field; RING_CHAR_SUBFIELD_GENERATED;
                  PRIME_SUBFIELD_SUBFIELD_GENERATED]);;

let QBAR_RING_OF_INTEGERS_SUBFIELD = prove
 (`!(k:A ring) e.
        e subfield_of k
        ==> ring_carrier(ring_of_integers(subfield_generated k e)) =
            ring_carrier(ring_of_integers k) INTER e`,
  SIMP_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED;
           CARRIER_SUBFIELD_GENERATED_SUBFIELD]);;

let QBAR_PRIME_ABOVE = prove
 (`!(k:A ring) v m p e.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ (!n. ring_of_int k n IN m <=> &p divides n) /\
        e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> maximal_ideal (ring_of_integers(subfield_generated k e))
             (m INTER
              ring_carrier(ring_of_integers(subfield_generated k e))) /\
            ~(m INTER ring_carrier(ring_of_integers(subfield_generated k e)) =
              {ring_0 k}) /\
            FINITE(ring_carrier
             (quotient_ring (ring_of_integers(subfield_generated k e))
               (m INTER
                ring_carrier(ring_of_integers(subfield_generated k e))))) /\
            {a | a IN ring_carrier(subfield_generated k {}) /\
                 a IN m INTER
                      ring_carrier(ring_of_integers(subfield_generated k e))} =
            {ring_of_int k n | n | &p divides n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
    VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ring_of_int (k:A ring) n IN
        ring_carrier(subfield_generated k {})`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `n:int`]
      RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(m INTER ring_carrier(ring_of_integers(subfield_generated k e)) =
      {ring_0 (k:A ring)})`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_of_int (k:A ring) (&p) IN {ring_0 k}` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[IN_INTER; RING_OF_INT_IN_RING_OF_INTEGERS;
                   QBAR_RING_OF_INTEGERS_SUBFIELD;
                   INTEGER_RULE `!a:int. a divides a`] THEN
      ASM SET_TAC[];
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_INT_EQ_0;
                      INTEGER_RULE `!x:int. &0 divides x <=> x = &0`] THEN
      ASM_MESON_TAC[INT_OF_NUM_EQ; PRIME_0]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_0(ring_of_integers(subfield_generated k e)) = ring_0 (k:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS; CONJUNCT2 SUBFIELD_GENERATED]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; CONJUNCT2 SUBFIELD_GENERATED];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN X_GEN_TAC `a:A` THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_PRIME_SUBFIELD) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A`) THEN
    ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER] THEN
    DISCH_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `?n. (a:A) = ring_of_int k n`
       (X_CHOOSE_THEN `n:int` SUBST_ALL_TAC) THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `n:int` THEN ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `n:int`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN ASM SET_TAC[]]]);;

let QBAR_RESIDUE_PRIME_FIELD_CARD = prove
 (`!(k:A ring) v m p e.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ (!n. ring_of_int k n IN m <=> &p divides n) /\
        e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> CARD {ring_coset (ring_of_integers(subfield_generated k e))
                   (m INTER
                    ring_carrier(ring_of_integers(subfield_generated k e)))
                   (I a) | a |
                  a IN ring_carrier(subfield_generated k {}) /\
                  I a IN
                  ring_carrier(ring_of_integers(subfield_generated k e))} =
            p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[I_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(subfield_generated k {}) /\
        a IN ring_carrier(ring_of_integers(subfield_generated k e)) <=>
        ?n. a = ring_of_int (k:A ring) n`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER] THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_PRIME_SUBFIELD) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A`) THEN
    UNDISCH_TAC
     `ring_carrier(subfield_generated k {}) SUBSET (e:A->bool)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_of_int (k:A ring) n IN
        ring_carrier(ring_of_integers(subfield_generated k e))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) e`; `n:int`]
      RING_OF_INT_IN_RING_OF_INTEGERS) THEN
    REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n n'. ring_coset (ring_of_integers(subfield_generated k e))
            (m INTER ring_carrier(ring_of_integers(subfield_generated k e)))
            (ring_of_int k n) =
           ring_coset (ring_of_integers(subfield_generated k e))
            (m INTER ring_carrier(ring_of_integers(subfield_generated k e)))
            (ring_of_int (k:A ring) n') <=>
           &p divides (n - n')`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_COSET_EQ o lhand o snd) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_OF_INTEGERS; RING_SUB_SUBFIELD_GENERATED;
                GSYM RING_OF_INT_SUB; IN_INTER] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_coset (ring_of_integers(subfield_generated k e))
      (m INTER ring_carrier(ring_of_integers(subfield_generated k e))) a | a |
     a IN ring_carrier(subfield_generated k {}) /\
     a IN ring_carrier(ring_of_integers(subfield_generated k e))} =
    IMAGE (\i. ring_coset (ring_of_integers(subfield_generated k e))
                (m INTER ring_carrier(ring_of_integers(subfield_generated k e)))
                (ring_of_int (k:A ring) (&i))) {i | i < p}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `X:A->bool` THEN ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `a:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:int`) ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `num_of_int(n rem &p)` THEN
      SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS] THEN CONJ_TAC THENL
       [REWRITE_TAC[INT_REM_DIV] THEN CONV_TAC INTEGER_RULE;
        REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS] THEN
        MATCH_MP_TAC INT_LT_REM THEN REWRITE_TAC[INT_OF_NUM_LT] THEN
        UNDISCH_TAC `prime p` THEN REWRITE_TAC[GSYM LT_NZ] THEN
        MESON_TAC[PRIME_IMP_NZ; LT_NZ]];
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_of_int (k:A ring) (&i)` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [MESON_TAC[]; CONV_TAC INTEGER_RULE]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `&p:int` THEN
  ASM_REWRITE_TAC[int_congruent; GSYM int_divides] THEN
  UNDISCH_TAC `i < p:num` THEN UNDISCH_TAC `j < p:num` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC);;

(* The prime field and the number subfields at v: Z_(p) = k0 INTER v; on a   *)
(* number subfield l the Dedekind valuation v_Q at Q = m INTER O_l decides   *)
(* membership in v and in m, so v INTER l is the DVR of v_Q                  *)
(* (DEDEKIND_VALUATION_RING_DVR), and Z_(p) is a DVR with maximal ideal (p); *)
(* elements of m have powers in p v, so a reduction to characteristic p      *)
(* kills exactly m.                                                          *)

let QBAR_VALUATION_PRIME_SUBFIELD = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> v INTER ring_carrier(subfield_generated k {}) =
            {ring_div k (ring_of_int k a) (ring_of_int k b) | a,b |
             ~(&p divides (b:int))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_carrier(subfield_generated (k:A ring) {})`]
    VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
               SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
               NUMBER_FIELD_PRIME_SUBFIELD;
               RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN
  ASM_MESON_TAC[]);;

let QBAR_NUMBER_SUBFIELD_VALUATION = prove
 (`!(k:A ring) v m l x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        l subfield_of k /\ number_field(subfield_generated k l) /\
        ~(m INTER ring_carrier(ring_of_integers(subfield_generated k l)) =
          {ring_0 k}) /\
        x IN l /\ ~(x = ring_0 k)
        ==> (x IN v <=>
             &0 <= dedekind_valuation
                    (ring_of_integers(subfield_generated k l),
                     subfield_generated k l) I
                    (m INTER
                     ring_carrier(ring_of_integers(subfield_generated k l)))
                    x) /\
            (x IN m <=>
             &0 < dedekind_valuation
                   (ring_of_integers(subfield_generated k l),
                    subfield_generated k l) I
                   (m INTER
                    ring_carrier(ring_of_integers(subfield_generated k l)))
                   x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `(!y:A. y IN m ==> y IN v) /\
    (!y:A. y IN v /\ ~(y IN m) ==> ~(y = ring_0 k) /\ ring_inv k y IN v) /\
    (!y:A. y IN v /\ ~(y = ring_0 k) /\ ~(ring_inv k y IN v) ==> y IN m)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. y IN v ==> y IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:A->bool`]
    VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A->bool`] QBAR_RING_OF_INTEGERS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field(subfield_generated k (l:A->bool)) /\
    ring_carrier(subfield_generated k l) = l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  ABBREV_TAC `L = subfield_generated k (l:A->bool)` THEN
  ABBREV_TAC `Q = m INTER ring_carrier(ring_of_integers(L:A ring))` THEN
  SUBGOAL_THEN
   `ring_0 L = ring_0 k /\ ring_mul L = ring_mul (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Q = {ring_0(L:A ring)})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN v /\ z IN l /\ ~(z = ring_0 k)
          ==> &0 <= dedekind_valuation (ring_of_integers L,L) I Q z /\
              (z IN m ==> &0 < dedekind_valuation (ring_of_integers L,L) I Q z)`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN v INTER l` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> ONCE_REWRITE_TAC[th]) o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `ring_div:A ring->A->A->A`))
        (concl th))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN v /\ (s:A) IN v /\ a IN l /\ s IN l /\
                  a IN ring_carrier k /\ s IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[VALUATION_SUBRING_RING_OF_INTEGERS; SUBSET; IN_INTER];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(s:A = ring_0 k) /\ ~((s:A) IN Q)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_INTER]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k s (z:A) = a` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV] THEN
      ASM_SIMP_TAC[RING_MUL_SYM; RING_INV] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV] THEN
      ASM_SIMP_TAC[RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_mul k s (z:A) = ring_0 k` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `z = ring_div k (a:A) s`)) THEN
    MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `z:A`; `a:A`; `s:A`]
        NUMBER_FIELD_VALUATION) THEN
    MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `s:A`]
        NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `s:A`]
        NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
    MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `a:A`]
        NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
    MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `a:A`]
        NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    CONJ_TAC THENL [ASM_INT_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `(a:A) IN Q` MP_TAC THENL
     [EXPAND_TAC "Q" THEN REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_mul k s (z:A) = a`)) THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                     `s:A`; `z:A`] IN_RING_IDEAL_LMUL) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED];
      ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv L x = ring_inv k (x:A) /\ ring_inv k x IN l /\
    ~(ring_inv k x = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_inv L x = ring_inv k (x:A)` ASSUME_TAC THENL
     [EXPAND_TAC "L" THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[RING_INV];
      ASM_SMT_TAC[FIELD_INV_EQ_0; SUBSET; subfield_of]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `x:A`]
    NUMBER_FIELD_VALUATION_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:A) IN v` THENL
   [USE_THEN "val" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(x:A) IN m` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_inv k (x:A) IN v` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "val" (MP_TAC o SPEC `ring_inv k x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:A->bool`] SUBFIELD_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (x:A) IN v` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `(\/)`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (ring_inv k x) = (x:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (x:A) IN m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      is_imp(snd(dest_forall(concl th))) &&
      rand(snd(dest_forall(concl th))) = `(y:A) IN m`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "val" (MP_TAC o SPEC `ring_inv k x:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `~((x:A) IN m)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < dedekind_valuation (ring_of_integers L,L) I Q (ring_inv k (x:A))`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let QBAR_NUMBER_SUBFIELD_DVR = prove
 (`!(k:A ring) v m l.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        l subfield_of k /\ number_field(subfield_generated k l) /\
        ~(m INTER ring_carrier(ring_of_integers(subfield_generated k l)) =
          {ring_0 k})
        ==> DVR(subring_generated k (v INTER l)) /\
            maximal_ideal (subring_generated k (v INTER l)) (m INTER l) /\
            !x. ring_unit (subring_generated k (v INTER l)) x <=>
                x IN v /\ x IN l /\ ~(x IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `(v INTER l:A->bool) subring_of k /\ l SUBSET ring_carrier k /\
    ring_carrier(subfield_generated k l) = l /\
    field(subfield_generated k l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBRING_OF_INTER; SUBFIELD_IMP_SUBRING_OF;
                 SUBFIELD_OF_IMP_SUBSET; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (subfield_generated k l) (v INTER l) =
    subring_generated k (v INTER l:A->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBRING_GENERATED;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN `(v INTER l:A->bool) subring_of (subfield_generated k l)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SUBRING_OF_SUBFIELD_GENERATED_EQ; INTER_SUBSET];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:A->bool`]
    VALUATION_SUBRING_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x:A. ring_unit (subring_generated k (v INTER l)) x <=>
          x IN v /\ x IN l /\ ~(x IN m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN v INTER l` THENL
     [ASM_SIMP_TAC[RING_UNIT_SUBRING_OF_FIELD] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_INTER]) THEN ASM_REWRITE_TAC[IN_INTER] THEN
      SUBGOAL_THEN `ring_inv k (x:A) IN l` (fun th -> REWRITE_TAC[th]) THENL
       [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
        VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC TAUT;
      SUBGOAL_THEN `~ring_unit (subring_generated k (v INTER l)) (x:A)`
        (fun th -> REWRITE_TAC[th]) THENL
       [DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
        UNDISCH_TAC `~((x:A) IN v INTER l)` THEN
        REWRITE_TAC[IN_INTER] THEN CONV_TAC TAUT]];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:A->bool`]
    VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `L = subfield_generated k (l:A->bool)` THEN
  ABBREV_TAC `Q = m INTER ring_carrier(ring_of_integers(L:A ring))` THEN
  MP_TAC(ISPEC `L:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers L:A ring`; `L:A ring`; `I:A->A`;
                 `Q:A->bool`] DEDEKIND_VALUATION_RING_DVR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    SUBGOAL_THEN `ring_0 L = ring_0 (k:A ring)` SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `(a:A ring) = b ==> DVR a ==> DVR b`) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    rhs(concl th) = `subring_generated k (v INTER l:A->bool)`)) THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN
  SUBGOAL_THEN `ring_0 L = ring_0 (k:A ring)` SUBST1_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:A) IN l` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:A->bool`; `x:A`]
    QBAR_NUMBER_SUBFIELD_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]));;

let QBAR_VALUATION_PRIME_SUBFIELD_DVR = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ (!n. ring_of_int k n IN m <=> &p divides n)
        ==> DVR(subring_generated k
                 (v INTER ring_carrier(subfield_generated k {}))) /\
            field_of_fractions
             (subring_generated k
               (v INTER ring_carrier(subfield_generated k {})),
              subfield_generated k {}) I /\
            maximal_ideal
             (subring_generated k
               (v INTER ring_carrier(subfield_generated k {})))
             (m INTER ring_carrier(subfield_generated k {})) /\
            m INTER ring_carrier(subfield_generated k {}) =
            ideal_generated
             (subring_generated k
               (v INTER ring_carrier(subfield_generated k {})))
             {ring_of_num k p} /\
            (!x. ring_unit
                  (subring_generated k
                    (v INTER ring_carrier(subfield_generated k {})))
                  x <=>
                 ?a b. ~(&p divides a) /\ ~(&p divides b) /\
                       x = ring_div k (ring_of_int k a) (ring_of_int k b))`,
  let lemma = prove
   (`!k a b:A. field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
               ~(b = ring_0 k)
               ==> ring_mul k (ring_div k a b) b = a`,
    FIELD_TAC) in
  let hm = `!n. ring_of_int (k:A ring) n IN m <=> &p divides n`
  and hmul = `!y z:A. y IN v /\ z IN m
                      ==> ring_mul k y z IN m /\ ring_mul k z y IN m`
  and hinv = `!y:A. y IN v /\ ~(y IN m) ==> ring_inv k y IN v`
  and hdiv = `!a b. ~(&p divides b) /\
                    ring_div k (ring_of_int k a) (ring_of_int k b)
                    IN (m:A->bool)
                    ==> &p divides a` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `(!y:A. y IN m ==> y IN v) /\
    (!y:A. y IN v /\ ~(y IN m) ==> ring_inv k y IN v) /\
    (!y z:A. y IN v /\ z IN m ==> ring_mul k y z IN m /\ ring_mul k z y IN m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
        VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
        VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                     `y:A`; `z:A`] IN_RING_IDEAL_LMUL);
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                     `z:A`; `y:A`] IN_RING_IDEAL_RMUL)] THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (k:A ring) {}) subfield_of k /\
    subfield_generated k (ring_carrier(subfield_generated k {})) =
    subfield_generated k {}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_VALUATION_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "zp" o REWRITE_RULE[IN_ELIM_THM; IN_INTER] o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  ABBREV_TAC `K0 = ring_carrier(subfield_generated (k:A ring) {})` THEN
  SUBGOAL_THEN `K0 subring_of (k:A ring) /\ (v INTER K0) subring_of k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; SUBRING_OF_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN (m:A->bool) /\ ring_of_num k p IN K0 /\
    ring_of_num k p IN v /\ ~(ring_of_num k p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_NUM] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `&p:int` (ASSUME hm)) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; INTEGER_RULE `(x:int) divides x`];
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `K0:A->bool`]
    QBAR_NUMBER_SUBFIELD_DVR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. ring_of_num k p IN s`) THEN
    ASM_REWRITE_TAC[IN_INTER; IN_SING; NOT_IN_EMPTY; IN_ELIM_THM; IN_UNIV] THEN
    EXISTS_TAC `&p:int` THEN REWRITE_TAC[RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!b:int. ~(&p divides b) ==> ~(ring_of_int k b = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT_EQ_0] THEN
    MESON_TAC[INTEGER_RULE `!p b:int. &0 divides b ==> p divides b`];
    ALL_TAC] THEN
  SUBGOAL_THEN hdiv ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (ring_div k (ring_of_int k a) (ring_of_int k b))
                 (ring_of_int k b) = ring_of_int k a:A`
    ASSUME_TAC THENL
     [MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[RING_OF_INT]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [GSYM(ASSUME hm)] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`ring_of_int k b:A`;
                  `ring_div k (ring_of_int k a) (ring_of_int k b):A`]
      (ASSUME hmul)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "zp" (fun zp ->
  REPEAT CONJ_TAC THENL
   [(* fraction field *)
    REWRITE_TAC[field_of_fractions] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_monomorphism; ring_homomorphism; I_THM; IMAGE_I;
                  CONJUNCT2 SUBRING_GENERATED;
                  CONJUNCT2 SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `subfield_generated (k:A ring) {}`
      RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[field_of_fractions] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_OF_INTEGERS;
                 CONJUNCT2 SUBRING_GENERATED; CONJUNCT2 SUBFIELD_GENERATED;
                 I_THM] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:A` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV; IN_INTER] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_INT];
    (* the maximal ideal is (p) *)
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; SING_SUBSET; EMPTY_SUBSET;
                   IN_INTER]] THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:A) IN v` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `y:A` zp) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `y:A`)) THEN
    SUBGOAL_THEN `&p divides (a:int)` MP_TAC THENL
     [MATCH_MP_TAC(ASSUME hdiv) THEN EXISTS_TAC `b:int` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:int` SUBST_ALL_TAC)] THEN
    SUBGOAL_THEN
     `ring_of_num k p IN
      ring_carrier(subring_generated k (v INTER K0:A->bool))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_INTER]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
    REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_INTER;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    EXISTS_TAC `ring_div k (ring_of_int k c) (ring_of_int k b:A)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[zp] THEN
      MAP_EVERY EXISTS_TAC [`c:int`; `b:int`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_div; RING_OF_INT_MUL; RING_OF_INT_OF_NUM] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_INT; RING_OF_NUM; RING_INV]];
    (* units *)
    X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJ_ASSOC] THEN REWRITE_TAC[zp] THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` STRIP_ASSUME_TAC))
        ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
      MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      UNDISCH_TAC
       `~(ring_div k (ring_of_int k a) (ring_of_int k b) IN (m:A->bool))` THEN
      REWRITE_TAC[ring_div] THEN
      SUBGOAL_THEN
       `ring_of_int k a IN (m:A->bool) /\
        ring_inv k (ring_of_int k b) IN (v:A->bool)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          MATCH_MP_TAC(ASSUME hinv) THEN ASM_SIMP_TAC[IN_SUBRING_INT]];
        ALL_TAC] THEN
      MP_TAC(SPECL [`ring_inv k (ring_of_int k b):A`; `ring_of_int k a:A`]
        (ASSUME hmul)) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
        STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
      CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        UNDISCH_TAC `~(&p divides (a:int))` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(ASSUME hdiv) THEN EXISTS_TAC `b:int` THEN
        ASM_REWRITE_TAC[]]]]));;

let QBAR_FINITE_RESTRICTION = prove
 (`!(k:A ring) e e'.
        ring_char k = 0 /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        e' IN finite_galois_subfields(subfield_generated k {},k) I /\
        e SUBSET e'
        ==> (!f. f IN group_carrier
                       (galois_group(subfield_generated k {},
                                     subfield_generated k e') I)
                 ==> IMAGE f e = e) /\
            group_epimorphism
             (galois_group(subfield_generated k {},
                           subfield_generated k e') I,
              galois_group(subfield_generated k {},
                           subfield_generated k e) I)
             (\f x. if x IN e then f x else x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e':A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k e':A ring`; `e:A->bool`]
    GALOIS_GROUP_RESTRICTION_NORMAL) THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated k e') e =
    subfield_generated k (e:A->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; FINITE_IMP_FIELD_EXTENSION;
               SUBFIELD_OF_SUBFIELD_GENERATED]);;

let QBAR_RESTRICTION = prove
 (`!(k:A ring) e.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> (!f. f IN group_carrier
                       (galois_group(subfield_generated k {},k) I)
                 ==> IMAGE f e = e) /\
            group_epimorphism
             (galois_group(subfield_generated k {},k) I,
              galois_group(subfield_generated k {},
                           subfield_generated k e) I)
             (\f x. if x IN e then f x else x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `e:A->bool`]
    GALOIS_GROUP_RESTRICTION_NORMAL) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; GALOIS_IMP_FIELD_EXTENSION]);;

let QBAR_RESTRICTION_IMAGE = prove
 (`!(f:A->A) e s.
        (!x y. f x = f y ==> x = y) /\ IMAGE f e = e
        ==> IMAGE (\x. if x IN e then f x else x) (s INTER e) =
            IMAGE f s INTER e`,
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Transitivity of G on the valuation subrings over p.                       *)
(* ------------------------------------------------------------------------- *)

let QBAR_VALUATION_SUBRING_TRANSITIVE = prove
 (`!(k:A ring) p v m v' m'.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        valuation_subring k v' /\ maximal_ideal (subring_generated k v') m' /\
        (!n. ring_of_int k n IN m' <=> &p divides n)
        ==> ?f. f IN group_carrier
                      (galois_group(subfield_generated k {},k) I) /\
                IMAGE f (m INTER ring_carrier(ring_of_integers k)) =
                m' INTER ring_carrier(ring_of_integers k) /\
                IMAGE f v = v'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
    `\e:A->bool. {t:A->A | t IN group_carrier
                    (galois_group(subfield_generated (k:A ring) {},
                                  subfield_generated k e) I) /\
              IMAGE t (m INTER
                       ring_carrier(ring_of_integers(subfield_generated k e))) =
              m' INTER ring_carrier(ring_of_integers(subfield_generated k e))}`]
   GALOIS_GROUP_COMPATIBLE_RESTRICTIONS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
      CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`; `p:num`;
                     `e:A->bool`] QBAR_PRIME_ABOVE) THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                     `e:A->bool`] QBAR_PRIME_ABOVE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      MATCH_MP_TAC GALOIS_GROUP_TRANSITIVE_PRIME_IDEALS THEN
      EXISTS_TAC `ring_of_integers(subfield_generated k e):A ring` THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; MAXIMAL_IMP_PRIME_IDEAL;
                   I_THM] THEN
      REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
      MAP_EVERY X_GEN_TAC [`e:A->bool`; `e':A->bool`] THEN STRIP_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `t:A->A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `e':A->bool`]
        QBAR_FINITE_RESTRICTION) THEN
      ASM_REWRITE_TAC[group_epimorphism] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `t:A->A`)
       (MP_TAC o CONJUNCT2)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
      MP_TAC(ISPECL [`k:A ring`; `e':A->bool`]
        QBAR_FINITE_GALOIS_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN
      SUBGOAL_THEN `!x y. (t:A->A) x = t y ==> x = y` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
        DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th]);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `m INTER ring_carrier (ring_of_integers k) INTER e =
        (m INTER ring_carrier (ring_of_integers k) INTER e') INTER (e:A->bool)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `e SUBSET (e':A->bool)` THEN SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`t:A->A`; `e:A->bool`;
                     `m INTER ring_carrier (ring_of_integers k) INTER
                      (e':A->bool)`]
        QBAR_RESTRICTION_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `m':A->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `e SUBSET (e':A->bool)` THEN SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:A->A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `m':A->bool`)) (concl th) &&
    can (find_term ((=) `f:A->A`)) (concl th))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x y. (f:A->A) x = f y ==> x = y` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> IMAGE (f:A->A) (m INTER ring_carrier(ring_of_integers k)) INTER e =
            (m' INTER ring_carrier(ring_of_integers k)) INTER e`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `m':A->bool`))
        (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `f:A->A` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A->A`; `e:A->bool`;
                   `m INTER ring_carrier(ring_of_integers (k:A ring))`]
      QBAR_RESTRICTION_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[SET_RULE
     `((a:A->bool) INTER b) INTER c = a INTER b INTER c`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:A->A) (m INTER ring_carrier(ring_of_integers k)) =
    m' INTER ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s t u (E:(A->bool)->bool). s SUBSET u /\ t SUBSET u /\
                (!x. x IN u ==> ?e. e IN E /\ x IN e) /\
                (!e. e IN E ==> s INTER e = t INTER e)
                ==> s = t`) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_carrier(k:A ring)`;
      `finite_galois_subfields(subfield_generated k {},k)
       (I:A->A)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
      REWRITE_TAC[permutes] THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
      ASM_SMT_TAC[FINITE_GALOIS_SUBFIELDS_ELEMENT]];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_LOCALIZATION) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_LOCALIZATION) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `ring_of_integers k:A ring`; `f:A->A`]
    GALOIS_GROUP_SUBRING_IMAGE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN ring_carrier(ring_of_integers k)
        ==> ((f:A->A) s IN m' <=> s IN m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->A) s IN ring_carrier(ring_of_integers k)` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `IMAGE (f:A->A) (m INTER ring_carrier(ring_of_integers k)) =
                 m' INTER ring_carrier(ring_of_integers k)` THEN
    UNDISCH_TAC `(s:A) IN ring_carrier(ring_of_integers k)` THEN
    UNDISCH_TAC `!x y. (f:A->A) x = f y ==> x = y` THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `!x y. (f:A->A) x = f y ==> x = y`)) THEN
  SUBGOAL_THEN
   `!a s. a IN ring_carrier(ring_of_integers k) /\
          s IN ring_carrier(ring_of_integers k)
          ==> (f:A->A)(ring_div k a s) = ring_div k (f a) (f s)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
      FIELD_HOMOMORPHISM_DIV) THEN
    REWRITE_TAC[MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM
     (ASSUME `f IN group_carrier
                (galois_group(subfield_generated k {},k)
                 (I:A->A))`)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    UNDISCH_TAC `(a:A) IN ring_carrier(ring_of_integers k)` THEN
    UNDISCH_TAC `(s:A) IN ring_carrier(ring_of_integers k)` THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`(f:A->A) a`; `(f:A->A) s`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:A->A) a IN ring_carrier(ring_of_integers k) /\
                  f s IN ring_carrier(ring_of_integers k)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (f:A->A) (ring_carrier(ring_of_integers k)) =
                   ring_carrier(ring_of_integers k)` THEN
      UNDISCH_TAC `(a:A) IN ring_carrier(ring_of_integers k)` THEN
      UNDISCH_TAC `(s:A) IN ring_carrier(ring_of_integers k)` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a':A`
               (X_CHOOSE_THEN `s':A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `?a s. a IN ring_carrier(ring_of_integers k) /\
            s IN ring_carrier(ring_of_integers k) /\
            (f:A->A) a = a' /\ f s = s'`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (f:A->A) (ring_carrier(ring_of_integers k)) =
                   ring_carrier(ring_of_integers k)` THEN
      UNDISCH_TAC `(a':A) IN ring_carrier(ring_of_integers k)` THEN
      UNDISCH_TAC `(s':A) IN ring_carrier(ring_of_integers k)` THEN SET_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_div k (a:A) s` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MAP_EVERY EXISTS_TAC [`a:A`; `s:A`] THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:A` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `m':A->bool`)) (concl th) &&
        can (find_term ((=) `m:A->bool`)) (concl th) &&
        not (can (find_term ((=) `p:num`)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Decomposition and inertia groups under restriction to finite levels.      *)
(* ------------------------------------------------------------------------- *)

let QBAR_FINITE_DECOMPOSITION_LIFT = prove
 (`!(k:A ring) v m p e e' t.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ (!n. ring_of_int k n IN m <=> &p divides n) /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        e' IN finite_galois_subfields(subfield_generated k {},k) I /\
        e SUBSET e' /\
        t IN group_carrier
              (decomposition_group(subfield_generated k {},
                                   subfield_generated k e) I
                (m INTER
                 ring_carrier(ring_of_integers(subfield_generated k e))))
        ==> ?t'. t' IN group_carrier
                        (decomposition_group(subfield_generated k {},
                                             subfield_generated k e') I
                          (m INTER ring_carrier
                            (ring_of_integers(subfield_generated k e')))) /\
                 (\x. if x IN e then t' x else x) = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `e':A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e':A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(t:A->A) IN group_carrier
          (decomposition_group(subfield_generated (k:A ring) {},
                               subfield_generated k e) I
            (m INTER
             ring_carrier(ring_of_integers(subfield_generated k e))))` THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `e':A->bool`]
    QBAR_FINITE_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `t:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A`
             (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `!x y. (s:A->A) x = s y <=> x = y` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      can (find_term ((=) `s:A->A`)) (concl th))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (s:A->A) e = e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(m INTER ring_carrier(ring_of_integers(subfield_generated k e'))) INTER e =
    m INTER ring_carrier(ring_of_integers(subfield_generated k (e:A->bool)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN
    UNDISCH_TAC `e SUBSET (e':A->bool)` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (s:A->A)
     (m INTER ring_carrier(ring_of_integers(subfield_generated k e'))) INTER e =
    m INTER ring_carrier(ring_of_integers(subfield_generated k (e:A->bool)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->A`; `e:A->bool`;
      `m INTER
       ring_carrier(ring_of_integers(subfield_generated k (e':A->bool)))`]
      QBAR_RESTRICTION_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `t = (\x. if x IN e then (s:A->A) x else x)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated k e') e =
    subfield_generated k (e:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(subfield_generated k e,subfield_generated k e') I /\
    galois_extension(subfield_generated k e,subfield_generated k (e':A->bool))
      I`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `subfield_generated k e':A ring`; `e:A->bool`]
      FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `subfield_generated k e':A ring`; `e:A->bool`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k e':A ring`;
                 `ring_of_integers(subfield_generated k e'):A ring`; `s:A->A`;
                 `m INTER ring_carrier(ring_of_integers
                                       (subfield_generated k (e':A->bool)))`]
    GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS;
                  INTER_SUBSET] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k e:A ring`;
                 `subfield_generated k e':A ring`;
                 `ring_of_integers(subfield_generated k e'):A ring`;
                 `IMAGE (s:A->A) (m INTER ring_carrier(ring_of_integers
                                       (subfield_generated k (e':A->bool))))`;
                 `m INTER ring_carrier(ring_of_integers
                                       (subfield_generated k (e':A->bool)))`]
    GALOIS_GROUP_TRANSITIVE_PRIME_IDEALS) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS;
               MAXIMAL_IMP_PRIME_IDEAL; I_THM] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `IMAGE (s:A->A)
       (m INTER ring_carrier(ring_of_integers(subfield_generated k e')))
         INTER e =
      m INTER
        ring_carrier(ring_of_integers(subfield_generated k
                                      (e:A->bool)))` THEN
    UNDISCH_TAC
     `(m INTER ring_carrier(ring_of_integers(subfield_generated k e')))
      INTER e =
      m INTER
        ring_carrier(ring_of_integers(subfield_generated k
                                      (e:A->bool)))` THEN
    SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `u:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k e':A ring`; `e:A->bool`]
    IN_GALOIS_GROUP_INTERMEDIATE) THEN
  ASM_SIMP_TAC[IMAGE_I; SUBFIELD_OF_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
  EXISTS_TAC `(u:A->A) o (s:A->A)` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `IMAGE (u:A->A)
       (IMAGE (s:A->A)
         (m INTER ring_carrier (ring_of_integers (subfield_generated k e')))) =
      m INTER ring_carrier (ring_of_integers (subfield_generated k e'))` THEN
    REWRITE_TAC[o_THM] THEN SET_TAC[];
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `IMAGE (s:A->A) e = e` THEN UNDISCH_TAC `(x:A) IN e` THEN
    SET_TAC[]]);;

let QBAR_FINITE_DECOMPOSITION_RESTRICT = prove
 (`!(k:A ring) m e e' t.
        ring_char k = 0 /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        e' IN finite_galois_subfields(subfield_generated k {},k) I /\
        e SUBSET e' /\
        t IN group_carrier
              (decomposition_group(subfield_generated k {},
                                   subfield_generated k e') I
                (m INTER
                 ring_carrier(ring_of_integers(subfield_generated k e'))))
        ==> (\x. if x IN e then t x else x) IN
            group_carrier
             (decomposition_group(subfield_generated k {},
                                  subfield_generated k e) I
               (m INTER
                ring_carrier(ring_of_integers(subfield_generated k e))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `e':A->bool`]
    QBAR_FINITE_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `t:A->A`) (MP_TAC o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `e':A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x y. (t:A->A) x = t y <=> x = y` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      can (find_term ((=) `t:A->A`)) (concl th) &&
      can (find_term ((=) `galois_group:A ring#A ring->(A->A)->(A->A)group`))
          (concl th))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th]);
    ALL_TAC] THEN
  UNDISCH_TAC
   `IMAGE (t:A->A)
     (m INTER ring_carrier(ring_of_integers(subfield_generated k e'))) =
    m INTER ring_carrier(ring_of_integers(subfield_generated k e'))` THEN
  ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `m INTER ring_carrier (ring_of_integers k) INTER e =
    (m INTER ring_carrier (ring_of_integers k) INTER e') INTER (e:A->bool)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `e SUBSET (e':A->bool)` THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`t:A->A`; `e:A->bool`;
                 `m INTER ring_carrier (ring_of_integers k) INTER
                  (e':A->bool)`]
    QBAR_RESTRICTION_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `e SUBSET (e':A->bool)` THEN SET_TAC[]);;

let QBAR_DECOMPOSITION_LOCAL = prove
 (`!(k:A ring) m f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> (f IN group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                      (m INTER ring_carrier(ring_of_integers k))) <=>
             !e. e IN finite_galois_subfields
                        (subfield_generated k {},k) I
                 ==> (\x. if x IN e then f x else x) IN
                     group_carrier
                      (decomposition_group(subfield_generated k {},
                                           subfield_generated k e) I
                        (m INTER ring_carrier
                          (ring_of_integers(subfield_generated k e)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x y. (f:A->A) x = f y ==> x = y` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> ((\x. if x IN e then f x else x) IN
             group_carrier
              (galois_group(subfield_generated k {},
                            subfield_generated k e) I) /\
             (IMAGE (\x. if x IN e then f x else x)
               (m INTER
                ring_carrier(ring_of_integers(subfield_generated k e))) =
              m INTER ring_carrier(ring_of_integers(subfield_generated k e)) <=>
              IMAGE (f:A->A) (m INTER ring_carrier(ring_of_integers k)) INTER
                e =
              (m INTER ring_carrier(ring_of_integers k)) INTER e))`
  MP_TAC THENL
   [X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_RESTRICTION) THEN
    ASM_REWRITE_TAC[group_epimorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `f:A->A`)
               (MP_TAC o CONJUNCT2)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN
    MP_TAC(ISPECL [`f:A->A`; `e:A->bool`;
                   `m INTER ring_carrier(ring_of_integers (k:A ring))`]
      QBAR_RESTRICTION_IMAGE) THEN
    ASM_REWRITE_TAC[SET_RULE
     `((a:A->bool) INTER b) INTER c = a INTER b INTER c`];
    ALL_TAC] THEN
  SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN EQ_TAC THENL
   [SIMP_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `!s t u (E:(A->bool)->bool). s SUBSET u /\ t SUBSET u /\
              (!x. x IN u ==> ?e. e IN E /\ x IN e) /\
              (!e. e IN E ==> s INTER e = t INTER e)
              ==> s = t`) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_carrier(k:A ring)`;
    `finite_galois_subfields(subfield_generated k {},k) (I:A->A)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    REWRITE_TAC[permutes] THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ASM_MESON_TAC[FINITE_GALOIS_SUBFIELDS_ELEMENT]]);;

let QBAR_DECOMPOSITION_GROUP_RESTRICTION = prove
 (`!(k:A ring) p v m e.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> IMAGE (\f x. if x IN e then f x else x)
                  (group_carrier
                    (decomposition_group(subfield_generated k {},k) I
                       (m INTER ring_carrier(ring_of_integers k)))) =
            group_carrier
             (decomposition_group(subfield_generated k {},
                                  subfield_generated k e) I
               (m INTER
                ring_carrier(ring_of_integers(subfield_generated k e))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `f:A->A` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) IN group_carrier
                   (galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(f:A->A) IN group_carrier
         (decomposition_group(subfield_generated k {},k) I
            (m INTER ring_carrier(ring_of_integers k)))` THEN
      SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `f:A->A`]
      QBAR_DECOMPOSITION_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:A->bool`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
    `\e':A->bool.
       {t':A->A | t' IN group_carrier
                    (decomposition_group
                      (subfield_generated (k:A ring) {},
                       subfield_generated k e') I
                      (m INTER
                       ring_carrier(ring_of_integers(subfield_generated k
                                                     e')))) /\
                  !x. x IN e /\ x IN e' ==> t' x = (t:A->A) x}`]
   GALOIS_GROUP_COMPATIBLE_RESTRICTIONS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
       [X_GEN_TAC `e':A->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
         [ALL_TAC;
          REWRITE_TAC[SUBSET; IN_ELIM_THM; DECOMPOSITION_GROUP] THEN
            SIMP_TAC[]] THEN
        MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                       `k:A ring`; `e:A->bool`; `e':A->bool`]
          FINITE_GALOIS_SUBFIELDS_UPPER_BOUND) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `e'':A->bool` STRIP_ASSUME_TAC) THEN
        MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                       `e:A->bool`; `e'':A->bool`; `t:A->A`]
          QBAR_FINITE_DECOMPOSITION_LIFT) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `t'':A->A` STRIP_ASSUME_TAC) THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        EXISTS_TAC `\x. if x IN e' then (t'':A->A) x else x` THEN CONJ_TAC THENL
         [MATCH_MP_TAC QBAR_FINITE_DECOMPOSITION_RESTRICT THEN
          EXISTS_TAC `e'':A->bool` THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) && rhs(concl th) = `t:A->A`)) THEN
          ASM_REWRITE_TAC[]];
        MAP_EVERY X_GEN_TAC [`e1:A->bool`; `e2:A->bool`] THEN STRIP_TAC THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
          X_GEN_TAC `t2:A->A` THEN STRIP_TAC THEN CONJ_TAC THENL
           [MATCH_MP_TAC QBAR_FINITE_DECOMPOSITION_RESTRICT THEN
            EXISTS_TAC `e2:A->bool` THEN ASM_REWRITE_TAC[];
            X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:A->A` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `f:A->A`)) (concl th))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN e` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      UNDISCH_TAC
       `(t:A->A) IN group_carrier
         (decomposition_group
           (subfield_generated k {},subfield_generated k e) I
           (m INTER
            ring_carrier(ring_of_integers(subfield_generated k e))))` THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o CONJUNCT1) THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[permutes] THEN
      ASM_SMT_TAC[]];
    MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `f:A->A`]
      QBAR_DECOMPOSITION_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]]);;

let RING_HOMOMORPHISM_FIXES_SUBRING_GENERATED = prove
 (`!r (f:A->A) s.
        ring_homomorphism(r,r) f /\
        (!x. x IN ring_carrier r /\ x IN s ==> f x = x)
        ==> !x. x IN ring_carrier(subring_generated r s) ==> f x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->A`; `I:A->A`; `r:A ring`; `r:A ring`; `s:A->bool`]
    RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let QBAR_FINITE_INERTIA_LIFT = prove
 (`!(k:A ring) v m p e e' t.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ (!n. ring_of_int k n IN m <=> &p divides n) /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        e' IN finite_galois_subfields(subfield_generated k {},k) I /\
        e SUBSET e' /\
        t IN group_carrier
              (inertia_group(subfield_generated k {},
                             subfield_generated k e) I
                (ring_of_integers(subfield_generated k e))
                (m INTER
                 ring_carrier(ring_of_integers(subfield_generated k e))))
        ==> ?t'. t' IN group_carrier
                        (inertia_group(subfield_generated k {},
                                       subfield_generated k e') I
                          (ring_of_integers(subfield_generated k e'))
                          (m INTER ring_carrier
                            (ring_of_integers(subfield_generated k e')))) /\
                 (\x. if x IN e then t' x else x) = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `e':A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e':A->bool`]
    QBAR_PRIME_ABOVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!f:A->A. f IN group_carrier(galois_group(subfield_generated (k:A ring)
                                         {},subfield_generated k e) I)
        ==> IMAGE f (ring_carrier(ring_of_integers(subfield_generated k e)))
            SUBSET ring_carrier(ring_of_integers(subfield_generated k e))`
  ASSUME_TAC THENL [REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->A. f IN group_carrier(galois_group(subfield_generated (k:A ring)
                                         {},subfield_generated k e') I)
        ==> IMAGE f (ring_carrier(ring_of_integers(subfield_generated k e')))
            SUBSET ring_carrier(ring_of_integers(subfield_generated k e'))`
  ASSUME_TAC THENL [REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->A.
        f IN group_carrier
              (decomposition_group(subfield_generated (k:A ring) {},
                                   subfield_generated k e) I
                (m INTER
                 ring_carrier(ring_of_integers(subfield_generated k e))))
        ==> IMAGE f (ring_carrier(ring_of_integers(subfield_generated k e)))
            SUBSET ring_carrier(ring_of_integers(subfield_generated k e))`
  ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->A.
        f IN group_carrier
              (decomposition_group(subfield_generated (k:A ring) {},
                                   subfield_generated k e') I
                (m INTER
                 ring_carrier(ring_of_integers(subfield_generated k e'))))
        ==> IMAGE f (ring_carrier(ring_of_integers(subfield_generated k e')))
            SUBSET ring_carrier(ring_of_integers(subfield_generated k e'))`
  ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  UNDISCH_TAC
   `(t:A->A) IN group_carrier
     (inertia_group(subfield_generated (k:A ring) {},
                    subfield_generated k e) I
       (ring_of_integers(subfield_generated k e))
       (m INTER ring_carrier(ring_of_integers(subfield_generated k e))))` THEN
  ASM_SIMP_TAC[INERTIA_GROUP; RING_OF_INTEGERS_SUBRING;
               GALOIS_GROUP_RING_OF_INTEGERS; MAXIMAL_IMP_RING_IDEAL;
               IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `e:A->bool`; `e':A->bool`; `t:A->A`]
    QBAR_FINITE_DECOMPOSITION_LIFT) THEN
  ASM_REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `t1 IN group_carrier
     (decomposition_group(subfield_generated (k:A ring) {},
                          subfield_generated k e') I
       (m INTER ring_carrier(ring_of_integers(subfield_generated k e'))))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k e':A ring`;
                 `ring_of_integers(subfield_generated k e'):A ring`;
                 `m INTER ring_carrier(ring_of_integers
                                       (subfield_generated k (e':A->bool)))`;
                 `t1:A->A`] DECOMPOSITION_GROUP_RESIDUE_AUTOMORPHISM) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; MAXIMAL_IMP_RING_IDEAL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated k e') e =
    subfield_generated k (e:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(subfield_generated k e,subfield_generated k e') I /\
    galois_extension(subfield_generated k e,subfield_generated k (e':A->bool))
      I`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `subfield_generated k e':A ring`; `e:A->bool`]
      FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `subfield_generated k e':A ring`; `e:A->bool`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->A. f IN group_carrier(galois_group(subfield_generated (k:A ring) e,
                                             subfield_generated k e') I)
        ==> IMAGE f (ring_carrier(ring_of_integers(subfield_generated k e')))
            SUBSET ring_carrier(ring_of_integers(subfield_generated k e'))`
  ASSUME_TAC THENL [REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k e:A ring`;
                 `subfield_generated k e':A ring`;
                 `ring_of_integers(subfield_generated k e'):A ring`;
                 `m INTER ring_carrier(ring_of_integers
                                       (subfield_generated k (e':A->bool)))`]
    DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; group_epimorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\X. if X IN ring_carrier
                 (quotient_ring (ring_of_integers(subfield_generated k e'))
                   (m INTER ring_carrier(ring_of_integers
                                         (subfield_generated k e'))))
        then IMAGE (t1:A->A) X else X`) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (q <=> p) ==> r`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ring_endomorphism] o
        MATCH_MP RING_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FIXES_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; o_THM; I_THM] THEN
      X_GEN_TAC `X:A->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:A`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `subfield_generated k e':A ring`;
                     `ring_of_integers(subfield_generated k e'):A ring`;
                     `m INTER ring_carrier(ring_of_integers
                                           (subfield_generated k
                                            (e':A->bool)))`;
                     `t1:A->A`; `a:A`]
                       DECOMPOSITION_GROUP_IMAGE_RING_COSET) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; MAXIMAL_IMP_RING_IDEAL] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `(t1:A->A) a = t a` SUBST1_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o C AP_THM `a:A` o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `t:A->A`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(a:A) IN ring_carrier(ring_of_integers(subfield_generated k e))`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(a:A) IN ring_carrier(ring_of_integers(subfield_generated k e'))` THEN
        ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_carrier(ring_of_integers(subfield_generated k e)) SUBSET
        ring_carrier(ring_of_integers(subfield_generated k (e':A->bool)))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN
        UNDISCH_TAC `e SUBSET (e':A->bool)` THEN SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers(subfield_generated k e'):A ring`;
                     `m INTER ring_carrier(ring_of_integers
                                           (subfield_generated k
                                            (e':A->bool)))`;
                     `(t:A->A) a`; `a:A`] RING_COSET_EQ) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[RING_OF_INTEGERS; RING_SUB_SUBFIELD_GENERATED] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_sub (subfield_generated (k:A ring) e)`))
            (concl th))) THEN
      ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN
      ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `u:A->A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
             [`I:A->A`; `u:A->A`; `subfield_generated k {}:A ring`;
                     `subfield_generated k e':A ring`; `e:A->bool`]
        IN_GALOIS_GROUP_INTERMEDIATE) THEN
      ASM_SIMP_TAC[IMAGE_I; SUBFIELD_OF_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!x. x IN ring_carrier(ring_of_integers(subfield_generated k e'))
            ==> ring_sub k ((t1:A->A) x) (u x) IN
                m INTER ring_carrier(ring_of_integers(subfield_generated k e'))`
      ASSUME_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `IMAGE (u:A->A)
           (ring_coset (ring_of_integers(subfield_generated k e'))
             (m INTER ring_carrier(ring_of_integers
                                   (subfield_generated k (e':A->bool)))) x) =
          ring_coset (ring_of_integers(subfield_generated k e'))
             (m INTER ring_carrier(ring_of_integers
                                   (subfield_generated k (e':A->bool))))
                                     (u x) /\
          IMAGE (t1:A->A)
           (ring_coset (ring_of_integers(subfield_generated k e'))
             (m INTER ring_carrier(ring_of_integers
                                   (subfield_generated k (e':A->bool)))) x) =
          ring_coset (ring_of_integers(subfield_generated k e'))
             (m INTER ring_carrier(ring_of_integers
                                   (subfield_generated k (e':A->bool)))) (t1 x)`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN MATCH_MP_TAC DECOMPOSITION_GROUP_IMAGE_RING_COSET THENL
           [MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated k e:A ring`;
                                  `subfield_generated k e':A ring`];
            MAP_EVERY EXISTS_TAC [`I:A->A`;
                                  `subfield_generated k {}:A ring`;
                                  `subfield_generated k e':A ring`]] THEN
          ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; MAXIMAL_IMP_RING_IDEAL;
                       DECOMPOSITION_GROUP; IN_ELIM_THM];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o C AP_THM
         `ring_coset (ring_of_integers(subfield_generated k e'))
            (m INTER ring_carrier(ring_of_integers
                                  (subfield_generated k (e':A->bool)))) x` o
         check (fun th -> is_eq(concl th) && is_abs(lhs(concl th)) &&
                          can (find_term ((=) `u:A->A`)) (concl th))) THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `ring_coset (ring_of_integers(subfield_generated k e'))
            (m INTER ring_carrier(ring_of_integers
                                  (subfield_generated k (e':A->bool)))) x IN
          ring_carrier(quotient_ring (ring_of_integers(subfield_generated k e'))
            (m INTER ring_carrier(ring_of_integers(subfield_generated k e'))))`
        (fun th -> REWRITE_TAC[th]) THENL
         [ASM_SIMP_TAC[QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL; IN_ELIM_THM] THEN
          ASM_SMT_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`ring_of_integers(subfield_generated k e'):A ring`;
                         `m INTER ring_carrier(ring_of_integers
                                               (subfield_generated k
                                                (e':A->bool)))`;
                         `(t1:A->A) x`; `(u:A->A) x`] RING_COSET_EQ) THEN
          ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
          ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          REWRITE_TAC[RING_OF_INTEGERS; RING_SUB_SUBFIELD_GENERATED];
        ALL_TAC] THEN
    SUBGOAL_THEN
       `inverse(u:A->A) IN group_carrier
         (galois_group(subfield_generated k {},subfield_generated k e')
          I)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE]; ALL_TAC] THEN
      SUBGOAL_THEN
       `IMAGE (inverse(u:A->A))
         (m INTER ring_carrier(ring_of_integers(subfield_generated k e'))) =
        m INTER ring_carrier(ring_of_integers(subfield_generated k e'))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
               [`I:A->A`; `u:A->A`; `subfield_generated k {}:A ring`;
                       `subfield_generated k e':A ring`;
                       `m INTER ring_carrier(ring_of_integers
                                             (subfield_generated k
                                              (e':A->bool)))`]
          GALOIS_GROUP_IMAGE_INVERSE) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `e':A->bool`]
        QBAR_FINITE_RESTRICTION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `t1:A->A` o CONJUNCT1) THEN
        ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES o
        MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
          concl th = `(u:A->A) IN group_carrier
            (galois_group(subfield_generated k {},
                          subfield_generated k e') I)`)) THEN
      STRIP_TAC THEN
      EXISTS_TAC `inverse (u:A->A) o (t1:A->A)` THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM IN_IMAGE; GSYM EXTENSION; IMAGE_o] THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[ETA_AX; IMAGE_o] THEN
          ASM_REWRITE_TAC[];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
          SUBGOAL_THEN `(t1:A->A) x IN ring_carrier(subfield_generated k e') /\
                        (u:A->A) x IN ring_carrier(subfield_generated k e')`
          STRIP_ASSUME_TAC THENL
           [CONJ_TAC THEN
            MATCH_MP_TAC(REWRITE_RULE[SUBSET] RING_OF_INTEGERS_SUBSET) THEN
            ASM SET_TAC[];
            ALL_TAC] THEN
          GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
           [SYM(SPEC `x:A` (ASSUME `!x. inverse (u:A->A) (u x) = x`))] THEN
          MP_TAC(SPECL [`(t1:A->A) x`; `(u:A->A) x`]
           (MATCH_MP RING_HOMOMORPHISM_SUB
            (MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM
             (ASSUME `inverse(u:A->A) IN group_carrier
               (galois_group(subfield_generated k {},
                             subfield_generated k e') I)`)))) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          GEN_REWRITE_TAC RAND_CONV
           [SYM(ASSUME `IMAGE (inverse(u:A->A))
             (m INTER ring_carrier(ring_of_integers(subfield_generated k e'))) =
            m INTER
              ring_carrier(ring_of_integers(subfield_generated k e'))`)] THEN
          MATCH_MP_TAC FUN_IN_IMAGE THEN
          ASM_SIMP_TAC[RING_SUB_SUBFIELD_GENERATED];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) && rhs(concl th) = `t:A->A`)) THEN
          REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `x:A` THEN
          COND_CASES_TAC THEN REWRITE_TAC[] THEN
          SUBGOAL_THEN `(u:A->A)((t1:A->A) x) = t1 x` MP_TAC THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN
            UNDISCH_TAC `IMAGE (t1:A->A) e = e` THEN UNDISCH_TAC
              `(x:A) IN e` THEN
            SET_TAC[];
            DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
                       [SYM th]) THEN
            ASM_REWRITE_TAC[]]]]);;

let QBAR_FINITE_INERTIA_RESTRICT = prove
 (`!(k:A ring) m e e' t.
        ring_char k = 0 /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        e' IN finite_galois_subfields(subfield_generated k {},k) I /\
        e SUBSET e' /\
        ring_ideal (ring_of_integers(subfield_generated k e))
         (m INTER ring_carrier(ring_of_integers(subfield_generated k e))) /\
        ring_ideal (ring_of_integers(subfield_generated k e'))
         (m INTER ring_carrier(ring_of_integers(subfield_generated k e'))) /\
        t IN group_carrier
              (inertia_group(subfield_generated k {},
                             subfield_generated k e') I
                (ring_of_integers(subfield_generated k e'))
                (m INTER
                 ring_carrier(ring_of_integers(subfield_generated k e'))))
        ==> (\x. if x IN e then t x else x) IN
            group_carrier
             (inertia_group(subfield_generated k {},
                            subfield_generated k e) I
               (ring_of_integers(subfield_generated k e))
               (m INTER
                ring_carrier(ring_of_integers(subfield_generated k e))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:A->A. f IN group_carrier(galois_group(subfield_generated (k:A ring)
                                         {},subfield_generated k e) I)
        ==> IMAGE f (ring_carrier(ring_of_integers(subfield_generated k e)))
            SUBSET ring_carrier(ring_of_integers(subfield_generated k e))`
  ASSUME_TAC THENL [REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->A. f IN group_carrier(galois_group(subfield_generated (k:A ring)
                                         {},subfield_generated k e') I)
        ==> IMAGE f (ring_carrier(ring_of_integers(subfield_generated k e')))
            SUBSET ring_carrier(ring_of_integers(subfield_generated k e'))`
  ASSUME_TAC THENL [REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `e:A->bool`; `e':A->bool`; `t:A->A`]
    QBAR_FINITE_DECOMPOSITION_RESTRICT) THEN
  UNDISCH_TAC
   `(t:A->A) IN group_carrier
     (inertia_group(subfield_generated (k:A ring) {},
                    subfield_generated k e') I
       (ring_of_integers(subfield_generated k e'))
       (m INTER ring_carrier(ring_of_integers(subfield_generated k e'))))` THEN
  ASM_SIMP_TAC[INERTIA_GROUP; RING_OF_INTEGERS_SUBRING; IN_ELIM_THM;
               DECOMPOSITION_GROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `e':A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN e /\
                x IN ring_carrier(ring_of_integers(subfield_generated k e'))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:A) IN ring_carrier(ring_of_integers(subfield_generated k e))` THEN
    ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER] THEN
    UNDISCH_TAC `e SUBSET (e':A->bool)` THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_sub (subfield_generated (k:A ring) e')`))
        (concl th))) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN `ring_sub k ((t:A->A) x) x IN e` MP_TAC THENL
   [SUBGOAL_THEN `(t:A->A) x IN e` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `e':A->bool`]
        QBAR_FINITE_RESTRICTION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `t:A->A` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(x:A) IN e` THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated k e:A ring`; `(t:A->A) x`; `x:A`]
      RING_SUB) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN SET_TAC[]);;

let QBAR_INERTIA_LOCAL = prove
 (`!(k:A ring) m f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_ideal (ring_of_integers k)
                   (m INTER ring_carrier(ring_of_integers k)) /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> ring_ideal (ring_of_integers(subfield_generated k e))
                  (m INTER
                   ring_carrier(ring_of_integers(subfield_generated k e)))) /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> (f IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (ring_of_integers k)
                      (m INTER ring_carrier(ring_of_integers k))) <=>
             !e. e IN finite_galois_subfields
                        (subfield_generated k {},k) I
                 ==> (\x. if x IN e then f x else x) IN
                     group_carrier
                      (inertia_group(subfield_generated k {},
                                     subfield_generated k e) I
                        (ring_of_integers(subfield_generated k e))
                        (m INTER ring_carrier
                          (ring_of_integers(subfield_generated k e)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!f:A->A. f IN group_carrier(galois_group(subfield_generated (k:A ring)
                                              {},k) I)
         ==> IMAGE f (ring_carrier(ring_of_integers k))
             SUBSET ring_carrier(ring_of_integers k)) /\
    (!e f:A->A. f IN group_carrier(galois_group(subfield_generated (k:A ring)
                                            {},subfield_generated k e)
                                              I)
         ==> IMAGE f (ring_carrier(ring_of_integers(subfield_generated k e)))
             SUBSET ring_carrier(ring_of_integers(subfield_generated k e)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `f:A->A`]
    QBAR_DECOMPOSITION_LOCAL) THEN
  ASM_SIMP_TAC[INERTIA_GROUP; RING_OF_INTEGERS_SUBRING; IN_ELIM_THM;
               DECOMPOSITION_GROUP; RING_SUB_SUBFIELD_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!x y. (f:A->A) x = f y ==> x = y` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th]);
    ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
        CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `e:A->bool`]
               QBAR_FINITE_GALOIS_SUBFIELD) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_RESTRICTION) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `f:A->A` o CONJUNCT1) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER] THEN
        X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
         [ALL_TAC;
          CONJ_TAC THENL [ALL_TAC;
          MP_TAC(ISPECL [`subfield_generated k e:A ring`; `(f:A->A) x`; `x:A`]
            RING_SUB) THEN
          ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN
          DISCH_THEN MATCH_MP_TAC THEN
          UNDISCH_TAC `IMAGE (f:A->A) e = e` THEN UNDISCH_TAC `(x:A) IN e` THEN
          SET_TAC[]]] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `ring_sub (k:A ring)`)) (concl th))) THEN
        ASM_SIMP_TAC[IN_INTER];
    DISCH_TAC THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                       `k:A ring`; `x:A`] FINITE_GALOIS_SUBFIELDS_ELEMENT) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
          UNDISCH_TAC `(x:A) IN ring_carrier(ring_of_integers k)` THEN
            SET_TAC[];
          DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC)] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `ring_sub (k:A ring)`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2 o CONJUNCT2) THEN
        MP_TAC(ISPECL [`k:A ring`; `e:A->bool`]
               QBAR_FINITE_GALOIS_SUBFIELD) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER]]);;

let QBAR_INERTIA_GROUP_RESTRICTION = prove
 (`!(k:A ring) p v m e.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> IMAGE (\f x. if x IN e then f x else x)
                  (group_carrier
                    (inertia_group(subfield_generated k {},k) I
                       (ring_of_integers k)
                       (m INTER ring_carrier(ring_of_integers k)))) =
            group_carrier
             (inertia_group(subfield_generated k {},
                            subfield_generated k e) I
               (ring_of_integers(subfield_generated k e))
               (m INTER
                ring_carrier(ring_of_integers(subfield_generated k e))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers (k:A ring))) /\
    (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
         ==> ring_ideal (ring_of_integers(subfield_generated k e))
              (m INTER ring_carrier(ring_of_integers(subfield_generated k e))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
      MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
      EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `e':A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                     `e':A->bool`] QBAR_PRIME_ABOVE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A->A j. g IN group_carrier
                 (inertia_group(subfield_generated k {},k) I
                   (ring_of_integers k) j)
               ==> g IN group_carrier
                     (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `f:A->A` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) IN group_carrier
                   (galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `f:A->A`] QBAR_INERTIA_LOCAL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:A->bool`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
    `\e':A->bool.
       {t':A->A | t' IN group_carrier
                    (inertia_group
                      (subfield_generated (k:A ring) {},
                       subfield_generated k e') I
                      (ring_of_integers(subfield_generated k e'))
                      (m INTER
                       ring_carrier(ring_of_integers(subfield_generated k
                                                     e')))) /\
                  !x. x IN e /\ x IN e' ==> t' x = (t:A->A) x}`]
   GALOIS_GROUP_COMPATIBLE_RESTRICTIONS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `e':A->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ALL_TAC;
        REWRITE_TAC[SUBSET; IN_ELIM_THM; inertia_group] THEN
        SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]] THEN
      MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `e:A->bool`; `e':A->bool`]
        FINITE_GALOIS_SUBFIELDS_UPPER_BOUND) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e'':A->bool` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                     `e:A->bool`; `e'':A->bool`; `t:A->A`]
        QBAR_FINITE_INERTIA_LIFT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t'':A->A` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `\x. if x IN e' then (t'':A->A) x else x` THEN CONJ_TAC THENL
       [MATCH_MP_TAC QBAR_FINITE_INERTIA_RESTRICT THEN
        EXISTS_TAC `e'':A->bool` THEN ASM_SIMP_TAC[];
        X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `t:A->A`)) THEN
        ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`e1:A->bool`; `e2:A->bool`] THEN STRIP_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `t2:A->A` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC QBAR_FINITE_INERTIA_RESTRICT THEN
        EXISTS_TAC `e2:A->bool` THEN ASM_SIMP_TAC[];
        X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:A->A` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `f:A->A`)) (concl th))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN e` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      SUBGOAL_THEN
       `(t:A->A) IN group_carrier
         (galois_group(subfield_generated k {},
                       subfield_generated k e) I)`
      MP_TAC THENL
       [UNDISCH_TAC
         `(t:A->A) IN group_carrier
           (inertia_group
             (subfield_generated k {},subfield_generated k e) I
             (ring_of_integers(subfield_generated k e))
             (m INTER
              ring_carrier(ring_of_integers(subfield_generated k e))))` THEN
        REWRITE_TAC[inertia_group] THEN
        MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
        DISCH_THEN(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES)] THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[permutes] THEN
      ASM_SMT_TAC[]];
    MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `f:A->A`] QBAR_INERTIA_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[]]);;

(* D_V and I_V by the valuation: an f IN D_V preserves v_Q at every finite   *)
(* level, so f(z) / z is a unit of v; I_V is cut out by congruences mod m on *)
(* v; and the roots of unity of order prime to p stay distinct mod m (so I_V *)
(* fixes them and a Frobenius lift raises them to the p-th power:            *)
(* QBAR_CYCLOTOMIC_INERTIA and QBAR_CYCLOTOMIC_CONGRUENCE of                 *)
(* FLT/cyclochar.ml).                                                        *)
(* Over any base (k,l) h the decomposition and inertia groups of m INTER     *)
(* ring_of_integers l are those of the valuation subring:                    *)
(* ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA_RELATIVE.               *)

let QBAR_INERTIA_GROUP_VALUATION = prove
 (`!(k:A ring) v m.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> group_carrier
             (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers k))) =
            {f | f IN group_carrier
                       (galois_group(subfield_generated k {},k) I) /\
                 IMAGE f v = v /\
                 !a. a IN v ==> ring_sub k (f a) a IN m}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o AP_TERM `group_carrier:((A->A)group)->(A->A)->bool`)
   SUBST1_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DECOMPOSITION_GROUP] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f:A->A. f IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> (IMAGE f m = m <=> IMAGE f v = v)`
  (LABEL_TAC "dv") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `subring_generated k (v:A->bool)`; `m:A->bool`]
    (CONJUNCT1 INERTIA_GROUP)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED; MAXIMAL_IMP_RING_IDEAL;
                 DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
    REMOVE_THEN "dv" (MP_TAC o SPEC `f:A->A`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[SUBSET_REFL];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `f:A->A` THEN
  ASM_CASES_TAC
   `(f:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I)` THEN
  ASM_SIMP_TAC[]);;

let QBAR_DECOMPOSITION_GROUP_VALUATION = prove
 (`!(k:A ring) p v m f z.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        f IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                (m INTER ring_carrier(ring_of_integers k))) /\
        z IN ring_carrier k /\ ~(z = ring_0 k)
        ==> ring_unit (subring_generated k v) (ring_div k (f z) z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `{z:A}`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; EMPTY_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
    QBAR_DECOMPOSITION_GROUP_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `\x:A. if x IN e then (f:A->A) x else x` o
    MATCH_MP (SET_RULE
     `IMAGE (g:C->D) s = t ==> !y. (?x. x IN s /\ y = g x) ==> y IN t`)) THEN
  ANTS_TAC THENL [EXISTS_TAC `f:A->A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
    VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(m INTER ring_carrier(ring_of_integers(subfield_generated k e)) =
      {ring_0 (k:A ring)})`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&p:int` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_of_integers(subfield_generated k (e:A->bool))`))
          (concl th))) THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; INTEGER_RULE `(x:int) divides x`] THEN
    DISCH_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. ring_of_num k p IN s`) THEN
    ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `L = subfield_generated k (e:A->bool)` THEN
  ABBREV_TAC `Q = m INTER ring_carrier(ring_of_integers(L:A ring))` THEN
  ABBREV_TAC `g = \x:A. if x IN e then (f:A->A) x else x` THEN
  SUBGOAL_THEN `ring_0 L = ring_0 k /\ field(L:A ring)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) z = f z` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:A->A) IN group_carrier
       (decomposition_group (subfield_generated k {},k) I
         (m INTER ring_carrier (ring_of_integers k)))` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) z IN e /\ ~(f z = ring_0 k)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(g:A->A) z = f z`)) THEN
      SUBGOAL_THEN `(g:A->A) z IN ring_carrier L` MP_TAC THENL
       [MATCH_MP_TAC(ISPECL [`L:A ring`; `L:A ring`]
          RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
        ASM_REWRITE_TAC[]];
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
        MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o check (fun th ->
          concl th = `(f:A->A) IN group_carrier
                    (galois_group(subfield_generated k {},k) I)`)) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INJECTIVE o CONJUNCT1 o
        GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o check (fun th ->
          concl th = `(f:A->A) IN group_carrier
                    (galois_group(subfield_generated k {},k) I)`)) THEN
      DISCH_THEN(MP_TAC o SPECL [`z:A`; `ring_0 k:A`]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `L:A ring`;
                 `g:A->A`; `Q:A->bool`; `z:A`]
    NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!y:A. y IN e ==> y IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] SUBFIELD_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_div k ((f:A->A) z) z` THEN
  SUBGOAL_THEN `(u:A) IN e` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[ring_div] THEN
    MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (u:A) IN e` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k) /\
                ~(ring_inv k u = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(z:A) IN ring_carrier k /\ (f:A->A) z IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0; FIELD_INV_EQ_0; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN e /\ ~(b = ring_0 k) ==> ring_inv L b = ring_inv k b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "L" THEN
    MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div L ((f:A->A) z) z = u /\ ring_inv L u = ring_inv k (u:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN `ring_mul L = ring_mul (k:A ring)` SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
      ALL_TAC] THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `(f:A->A) z`; `z:A`]
      NUMBER_FIELD_VALUATION_DIV) THEN
  MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `u:A`]
      NUMBER_FIELD_VALUATION_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `e:A->bool`; `u:A`]
      QBAR_NUMBER_SUBFIELD_VALUATION) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `e:A->bool`;
                 `ring_inv k u:A`] QBAR_NUMBER_SUBFIELD_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* The tame character at a valuation subring of Q-bar.
   Helpers first: an f IN Gal(k / k0) stabilizing a valuation subring v
   maps its maximal ideal into itself; every z of k has f^n(z) = z for some
   n >= 1, the Galois orbit of z being finite (GALOIS_GROUP_ORBIT_FINITE);
   so f(z) / z is never in m (else f^(n+1)(z) / z = (f^n(z) / z)
   f^n(f(z) / z) would stay in m, and f^n(z) / z = 1 for the n above), and
   f(z) / z is a unit of v (apply this to f and to f^-1 at f(z)). *)

let QBAR_STABILIZER_MAXIMAL_IDEAL = prove
 (`!(k:A ring) v m f.
        field k /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        IMAGE f v = v
        ==> !x. x IN m ==> f x IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `(f:A->A) x IN v` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC MONO_OR THEN CONJ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    MATCH_MP_TAC MONO_NOT THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k ((f:A->A) x) = f(ring_inv k x)` SUBST_ALL_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A)(ring_inv k x) IN IMAGE f v` MP_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  ASM_MESON_TAC[PERMUTES_INJECTIVE]);;

let QBAR_GALOIS_GROUP_POW_FIXES = prove
 (`!(k:A ring) f z.
        normal_extension(subfield_generated k {},k) I /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        z IN ring_carrier k
        ==> ?n. ~(n = 0) /\
                group_pow (galois_group(subfield_generated k {},k) I)
                          f n z = z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  SUBGOAL_THEN `group_mul G = ((o):(A->A)->(A->A)->(A->A))` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow G (f:A->A) n permutes ring_carrier k`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC GALOIS_GROUP_PERMUTES THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated (k:A ring) {}`]
    THEN ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i j. ~(i = j) /\ group_pow G (f:A->A) i z = group_pow G f j z`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`; `z:A`] GALOIS_GROUP_ORBIT_FINITE) THEN
    ASM_SIMP_TAC[NORMAL_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `\n. group_pow G (f:A->A) n z` INFINITE_IMAGE_INJ) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~b /\ (~a ==> c) ==> (a ==> b) ==> c`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `(:num)` THEN
      REWRITE_TAC[num_INFINITE] THEN REWRITE_TAC[INFINITE] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{(g:A->A) z | g IN group_carrier (G:(A->A)group)}` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
      X_GEN_TAC `n:num` THEN EXISTS_TAC `group_pow G (f:A->A) n` THEN
      ASM_SIMP_TAC[GROUP_POW];
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a < b /\ group_pow G (f:A->A) a z = group_pow G f b z
          ==> ?n. ~(n = 0) /\ group_pow G f n z = z`
  MP_TAC THENL
   [ALL_TAC; DISCH_THEN(fun th -> ASM_MESON_TAC[th; LT_CASES])] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  EXISTS_TAC `b - a:num` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (f:A->A) b z = group_pow G f a (group_pow G f (b - a) z)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `b = a + (b - a):num` (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; o_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INJECTIVE o SPEC `a:num` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "permutes"))
          (concl th))) THEN
  DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
  ASM_MESON_TAC[]);;

let QBAR_STABILIZER_DIV_NOT_MAXIMAL = prove
 (`!(k:A ring) v m g z.
        normal_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        IMAGE g v = v /\ z IN ring_carrier k /\ ~(z = ring_0 k)
        ==> ~(ring_div k (g z) z IN m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMAL_IMP_ALGEBRAIC_EXTENSION; ALGEBRAIC_IMP_FIELD_EXTENSION;
                  field_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  SUBGOAL_THEN `(g:A->A) z IN ring_carrier k /\ ~(g z = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0;
                  PERMUTES_INJECTIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k v) (m:A->bool) /\
    ~(ring_1 k IN m) /\ (m:A->bool) SUBSET v /\ v SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k /\ ring_1 k IN v`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; IN_SUBRING_1];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN
    ASM_SIMP_TAC[RING_INV_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->A`; `z:A`] QBAR_GALOIS_GROUP_POW_FIXES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  SUBGOAL_THEN
   `group_mul G = ((o):(A->A)->(A->A)->(A->A)) /\ group_id G = (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. IMAGE (group_pow G (g:A->A) n) v = v` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; IMAGE_I; IMAGE_o];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_homomorphism(k,k) (group_pow G (g:A->A) n) /\
        group_pow G g n permutes ring_carrier k /\
        (!x. x IN m ==> group_pow G g n x IN m)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `group_pow G (g:A->A) n IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC
       [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GALOIS_GROUP_PERMUTES THEN
      MAP_EVERY EXISTS_TAC
       [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                     `group_pow G (g:A->A) n`]
        QBAR_STABILIZER_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_div k (group_pow G (g:A->A) (SUC n) z) z IN m`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `N - 1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(N = 0) ==> SUC(N - 1) = N`] THEN
    ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV]] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ARITH_RULE `SUC 0 = 1`] THEN ASM_SIMP_TAC[GROUP_POW_1];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `SUC n` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "permutes"))
        (concl th))) THEN
  SUBGOAL_THEN
   `group_pow G (g:A->A) (SUC(SUC n)) z = group_pow G g (SUC n) (g z) /\
    group_pow G g (SUC n) z IN ring_carrier k /\
    group_pow G g (SUC n) (g z) IN ring_carrier k /\
    ~(group_pow G g (SUC n) z = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `SUC(SUC n) = SUC n + 1` SUBST1_TAC THENL
       [ARITH_TAC; ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; o_THM]];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; PERMUTES_INJECTIVE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (group_pow G (g:A->A) (SUC(SUC n)) z) z =
    ring_mul (subring_generated k v)
     (ring_div k (group_pow G g (SUC n) z) z)
     (group_pow G g (SUC n) (ring_div k (g z) z))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    SUBGOAL_THEN
     `group_pow G (g:A->A) (SUC n) (ring_div k (g z) z) =
      ring_div k (group_pow G g (SUC n) (g z)) (group_pow G g (SUC n) z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `group_pow G (g:A->A) (SUC n)`]
        FIELD_HOMOMORPHISM_INV) THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `group_pow G (g:A->A) (SUC n)`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!f a b c:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                   c IN ring_carrier f /\ ~(b = ring_0 f) /\ ~(c = ring_0 f)
                   ==> ring_div f a c =
                       ring_mul f (ring_div f b c) (ring_div f a b)`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_MUL THEN ASM_SIMP_TAC[]);;

let QBAR_STABILIZER_DIV_UNIT = prove
 (`!(k:A ring) v m g z.
        normal_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        IMAGE g v = v /\ z IN ring_carrier k /\ ~(z = ring_0 k)
        ==> ring_unit (subring_generated k v) (ring_div k (g z) z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMAL_IMP_ALGEBRAIC_EXTENSION; ALGEBRAIC_IMP_FIELD_EXTENSION;
                  field_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  SUBGOAL_THEN
   `(g:A->A) z IN ring_carrier k /\ ~(g z = ring_0 k) /\
    inverse g (g z) = z /\
    inverse g IN
      group_carrier(galois_group(subfield_generated k {},k) I) /\
    IMAGE (inverse g) v = v`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; PERMUTES_INJECTIVE];
      ASM_MESON_TAC[PERMUTES_INVERSES];
      ASM_SMT_TAC[GROUP_INV; GALOIS_GROUP];
      MATCH_MP_TAC GALOIS_GROUP_IMAGE_INVERSE THEN
      MAP_EVERY EXISTS_TAC
       [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`; `z:A`]
    QBAR_STABILIZER_DIV_NOT_MAXIMAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `inverse(g:A->A)`;
                 `(g:A->A) z`] QBAR_STABILIZER_DIV_NOT_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `ring_div k z ((g:A->A) z) = ring_inv k (ring_div k (g z) z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                 ~(a = ring_0 f) /\ ~(b = ring_0 f)
                 ==> ring_div f b a = ring_inv f (ring_div f a b)`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k ((g:A->A) z) z IN ring_carrier k /\
    ~(ring_div k ((g:A->A) z) z = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT; RING_INV_INV;
               FIELD_INV_EQ_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_div k ((g:A->A) z) z` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    is_disj(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* NH2, the working forms: for f IN I_V, f(z) / z is a unit of v for z
   nonzero (QBAR_STABILIZER_DIV_UNIT, I_V lying in the stabilizer of v by
   QBAR_INERTIA_GROUP_VALUATION), and its residue is 1 for z a unit of v,
   f(u) - u lying in m; so the residue of f(z) / z depends only on z up to
   units of v. *)

let QBAR_INERTIA_GROUP_DIV_UNIT_RESIDUE = prove
 (`!(k:A ring) v m f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> (!z. z IN ring_carrier k /\ ~(z = ring_0 k)
                 ==> ring_unit (subring_generated k v) (ring_div k (f z) z)) /\
            (!u. ring_unit (subring_generated k v) u
                 ==> ring_coset (subring_generated k v) m (ring_div k (f u) u) =
                     ring_1 (quotient_ring (subring_generated k v) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_NORMAL_EXTENSION) THEN
  SUBGOAL_THEN
   `algebraic_extension(subfield_generated k {},k) (I:A->A) /\
    field(k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMAL_IMP_ALGEBRAIC_EXTENSION; ALGEBRAIC_IMP_FIELD_EXTENSION;
                  field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th] o check (fun th ->
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "inertia_group")) (concl th)))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QBAR_STABILIZER_DIV_UNIT THEN
    EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:A` THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k v) (m:A->bool) /\
    ring_carrier(subring_generated k v) = v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) u IN v /\ u IN ring_carrier k /\ f u IN ring_carrier k /\
    ring_inv k u IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; SUBRING_OF_IMP_SUBSET; SUBSET; RING_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_1; CONJUNCT2 SUBRING_GENERATED] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                 `ring_div k ((f:A->A) u) u`; `ring_1 k:A`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN ANTS_TAC THENL
   [REWRITE_TAC[ring_div] THEN ASM_MESON_TAC[IN_SUBRING_MUL; IN_SUBRING_1];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (subring_generated k v) (ring_div k ((f:A->A) u) u) (ring_1 k) =
    ring_mul (subring_generated k v) (ring_inv k u) (ring_sub k (f u) u)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_sub; CONJUNCT2 SUBRING_GENERATED] THEN
    REWRITE_TAC[GSYM ring_sub] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                 ~(b = ring_0 f)
                 ==> ring_sub f (ring_div f a b) (ring_1 f) =
                     ring_mul f (ring_inv f b) (ring_sub f a b)`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[]);;

let QBAR_INERTIA_GROUP_DIV_RESIDUE_EQ = prove
 (`!(k:A ring) v m f z z'.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k))) /\
        z IN ring_carrier k /\ z' IN ring_carrier k /\
        ~(z = ring_0 k) /\ ~(z' = ring_0 k) /\
        ring_div k z' z IN v /\ ring_div k z z' IN v
        ==> ring_coset (subring_generated k v) m (ring_div k (f z') z') =
            ring_coset (subring_generated k v) m (ring_div k (f z) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    QBAR_INERTIA_GROUP_DIV_UNIT_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "unit") (LABEL_TAC "res")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_NORMAL_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMAL_IMP_ALGEBRAIC_EXTENSION; ALGEBRAIC_IMP_FIELD_EXTENSION;
                  field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:A->bool) subring_of k /\
    ring_ideal (subring_generated k v) (m:A->bool) /\
    ring_carrier(subring_generated k v) = v`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; MAXIMAL_IMP_RING_IDEAL;
                  CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      QBAR_INERTIA_GROUP_VALUATION) THEN
    ASM_SIMP_TAC[NORMAL_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `(f:A->A) IN group_carrier
        (inertia_group(subfield_generated k {},k) I
           (ring_of_integers k)
           (m INTER ring_carrier(ring_of_integers k)))` THEN
     REWRITE_TAC[th]) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (z':A) z IN ring_carrier k /\
    ~(ring_div k (z':A) z = ring_0 k) /\
    z' = ring_mul k z (ring_div k z' z) /\
    ring_unit (subring_generated k v) (ring_div k (z':A) z)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                   ~(b = ring_0 f)
                   ==> a = ring_mul f b (ring_div f a b)`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT; RING_DIV;
                   FIELD_DIV_EQ_0] THEN
      SUBGOAL_THEN `ring_inv k (ring_div k (z':A) z) = ring_div k z z'`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                     ~(a = ring_0 f) /\ ~(b = ring_0 f)
                     ==> ring_inv f (ring_div f a b) = ring_div f b a`,
          FIELD_TAC))) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `w = ring_div k (z':A) z` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `z':A`)) THEN
  SUBGOAL_THEN
   `(f:A->A) z IN ring_carrier k /\ f w IN ring_carrier k /\
    (f:A->A)(ring_mul k z w) = ring_mul k (f z) (f w)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER; RING_HOMOMORPHISM_MUL];
    ALL_TAC] THEN
  USE_THEN "unit" (fun th ->
    let rule = REWRITE_RULE[MATCH_MP RING_UNIT_SUBRING_GENERATED
                 (ASSUME `(v:A->bool) subring_of k`)] in
    STRIP_ASSUME_TAC(rule(MP (SPEC `z:A` th)
      (CONJ (ASSUME `(z:A) IN ring_carrier k`)
            (ASSUME `~(z:A = ring_0 k)`)))) THEN
    STRIP_ASSUME_TAC(rule(MP (SPEC `w:A` th)
      (CONJ (ASSUME `(w:A) IN ring_carrier k`)
            (ASSUME `~(w:A = ring_0 k)`))))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_div k (ring_mul k ((f:A->A) z) (f w)) (ring_mul k z w) =
    ring_mul (subring_generated k v) (ring_div k (f z) z) (ring_div k (f w) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!f a b c d:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                     c IN ring_carrier f /\ d IN ring_carrier f /\
                     ~(b = ring_0 f) /\ ~(d = ring_0 f)
                     ==> ring_div f (ring_mul f a c) (ring_mul f b d) =
                         ring_mul f (ring_div f a b) (ring_div f c d)`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                 `ring_div k ((f:A->A) z) z`; `ring_div k ((f:A->A) w) w`]
    QUOTIENT_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "res" (fun th -> REWRITE_TAC[MP (SPEC `w:A` th)
    (ASSUME `ring_unit (subring_generated k v) (w:A)`)]) THEN
  MATCH_MP_TAC RING_MUL_RID THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* The tame character: the
   residue of f(z) / z at the valuation subring v of k with maximal ideal m
   when f(z) / z IN v, and 0 otherwise. For f in the inertia group I_V and z
   nonzero, f(z) / z is always a unit of v (QBAR_INERTIA_GROUP_TAME_UNIT). *)

let tame_character = new_definition
 `tame_character (k:A ring,v:A->bool,m:A->bool) z (f:A->A) =
        if ring_div k (f z) z IN v
        then ring_coset (subring_generated k v) m (ring_div k (f z) z)
        else ring_0 (quotient_ring (subring_generated k v) m)`;;

(* For f IN I_V, every nonzero z has f(z) = a z
   with a a unit of v whose residue is the tame character of z, and the tame
   character is 1 on the units of v. *)

let QBAR_INERTIA_GROUP_TAME_UNIT = prove
 (`!(k:A ring) v m f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> (!z. z IN ring_carrier k /\ ~(z = ring_0 k)
                 ==> ?a. ring_unit (subring_generated k v) a /\
                         ring_mul k a z = f z /\
                         ring_coset (subring_generated k v) m a =
                         tame_character (k,v,m) z f) /\
            (!u. ring_unit (subring_generated k v) u
                 ==> tame_character (k,v,m) u f =
                     ring_1 (quotient_ring (subring_generated k v) m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP QBAR_INERTIA_GROUP_DIV_UNIT_RESIDUE) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "unit") (LABEL_TAC "res")) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_NORMAL_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring) /\ (v:A->bool) subring_of k` STRIP_ASSUME_TAC
  THENL
   [ASM_SMT_TAC[NORMAL_IMP_ALGEBRAIC_EXTENSION; ALGEBRAIC_IMP_FIELD_EXTENSION;
                  field_extension; valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      QBAR_INERTIA_GROUP_VALUATION) THEN
    ASM_SIMP_TAC[NORMAL_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `(f:A->A) IN group_carrier
        (inertia_group(subfield_generated k {},k) I
           (ring_of_integers k)
           (m INTER ring_carrier(ring_of_integers k)))` THEN
     REWRITE_TAC[th]) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    EXISTS_TAC `ring_div k ((f:A->A) z) z` THEN
    USE_THEN "unit" (fun th -> ASSUME_TAC(MP (SPEC `z:A` th)
      (CONJ (ASSUME `(z:A) IN ring_carrier k`)
            (ASSUME `~(z:A = ring_0 k)`)))) THEN
    ASM_REWRITE_TAC[tame_character] THEN
    SUBGOAL_THEN `ring_div k ((f:A->A) z) z IN v` (fun th -> REWRITE_TAC[th])
    THENL [ASM_MESON_TAC[RING_UNIT_SUBRING_GENERATED]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                 ~(b = ring_0 f)
                 ==> ring_mul f (ring_div f a b) b = a`,
      FIELD_TAC))) THEN
    ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER];
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k)` STRIP_ASSUME_TAC
    THENL
     [UNDISCH_TAC `ring_unit (subring_generated k v) (u:A)` THEN
      ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
      ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    USE_THEN "unit" (fun th -> ASSUME_TAC(MP (SPEC `u:A` th)
      (CONJ (ASSUME `(u:A) IN ring_carrier k`)
            (ASSUME `~(u:A = ring_0 k)`)))) THEN
    REWRITE_TAC[tame_character] THEN
    SUBGOAL_THEN `ring_div k ((f:A->A) u) u IN v` (fun th -> REWRITE_TAC[th])
    THENL [ASM_MESON_TAC[RING_UNIT_SUBRING_GENERATED]; ALL_TAC] THEN
    USE_THEN "res" (fun th -> MATCH_ACCEPT_TAC(MP (SPEC `u:A` th)
      (ASSUME `ring_unit (subring_generated k v) (u:A)`)))]);;

(* The tame character of f IN I_V takes the same value at z and z' when z' / z
   is a unit of v. *)

let QBAR_INERTIA_GROUP_TAME_DIV = prove
 (`!(k:A ring) v m f z z'.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k))) /\
        z IN ring_carrier k /\ z' IN ring_carrier k /\
        ~(z = ring_0 k) /\ ~(z' = ring_0 k) /\
        ring_div k z' z IN v /\ ring_div k z z' IN v
        ==> tame_character (k,v,m) z' f = tame_character (k,v,m) z f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    QBAR_INERTIA_GROUP_DIV_UNIT_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MP (SPEC `z:A` th) (CONJ (ASSUME `(z:A) IN ring_carrier k`)
                                    (ASSUME `~(z:A = ring_0 k)`))) THEN
    MP_TAC(MP (SPEC `z':A` th) (CONJ (ASSUME `(z':A) IN ring_carrier k`)
                                     (ASSUME `~(z':A = ring_0 k)`)))) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[tame_character] THEN
  MATCH_MP_TAC QBAR_INERTIA_GROUP_DIV_RESIDUE_EQ THEN ASM_REWRITE_TAC[]);;

let QBAR_ROOTS_OF_UNITY_EQ_MOD = prove
 (`!(k:A ring) p v m x y d.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_pow k x d = ring_1 k /\ ring_pow k y d = ring_1 k /\
        ~(p divides d) /\ ring_sub k x y IN m
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN v /\ (y:A) IN v` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(SET_RULE `!s t x:A. s SUBSET t /\ x IN s ==> x IN t`) THEN
    EXISTS_TAC `ring_carrier(ring_of_integers k:A ring)` THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_RING_OF_INTEGERS] THEN
    MATCH_MP_TAC ROOT_OF_UNITY_IN_RING_OF_INTEGERS THEN
    EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `d:num`;
                 `x:A`; `y:A`] ROOTS_OF_UNITY_EQ_MOD_IDEAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_POW_SUBRING_GENERATED;
               RING_SUB_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
               CONJUNCT2 SUBRING_GENERATED; MAXIMAL_IMP_RING_IDEAL;
               INTEGRAL_DOMAIN_SUBRING_GENERATED;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM num_divides]);;

(* The inertia field. For L Galois over a number field K with a prime Q over *)
(* P, the fixed field T of I_Q has e(Q INTER T | P) = 1 and f(Q | Q INTER T) *)
(* = 1 (Neukirch I (9.6)), from the decomposition group counts of            *)
(* NUMBER_FIELD_DECOMPOSITION_GROUP for L/T and L/K, since Gal(L/T) = I_Q,   *)
(* and the tower law RAMIFICATION_INDEX_TOWER.                               *)
(*                                                                           *)
(* At a finite level e of k the inertia field of Q_e is the subfield of e    *)
(* fixed by I_V (QBAR_INERTIA_GROUP_RESTRICTION); p is a uniformizer at m    *)
(* there (e = 1 with RAMIFICATION_INDEX_PRIME_SUBFIELD), and its integers    *)
(* meet every residue class of O_e (f = 1 with                               *)
(* RESIDUE_DEGREE_QUOTIENT_RING). The Qbar-level statements choose a level e *)
(* containing the elements.                                                  *)

let QBAR_FINITE_INERTIA_FIELD = prove
 (`!(k:A ring) p v m e.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> ?t. t subfield_of k /\ t SUBSET e /\
                ring_carrier(subfield_generated k {}) SUBSET t /\
                number_field(subfield_generated k t) /\
                (!x. x IN e
                     ==> (x IN t <=>
                          !f. f IN group_carrier
                                    (inertia_group
                                      (subfield_generated k {},k) I
                                      (ring_of_integers k)
                                      (m INTER
                                       ring_carrier(ring_of_integers k)))
                              ==> f x = x)) /\
                dedekind_valuation
                 (ring_of_integers(subfield_generated k t),
                  subfield_generated k t) I
                 (m INTER
                  ring_carrier(ring_of_integers(subfield_generated k t)))
                 (ring_of_num k p) = &1 /\
                (!x. x IN ring_carrier(ring_of_integers(subfield_generated k e))
                     ==> ?y. y IN ring_carrier
                                (ring_of_integers(subfield_generated k t)) /\
                             ring_sub k x y IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
    QBAR_INERTIA_GROUP_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (k:A ring) {}) subfield_of k /\
    subfield_generated k (ring_carrier(subfield_generated k {})) =
    subfield_generated k {} /\
    field(subfield_generated k {}) /\
    field(subfield_generated k e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN (m:A->bool) /\ ~(ring_of_num k p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `&p:int`
       (ASSUME `!n. ring_of_int (k:A ring) n IN m <=> &p divides n`)) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; INTEGER_RULE `(x:int) divides x`];
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_SMT_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_carrier(subfield_generated (k:A ring) {})`]
    VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `K0 = subfield_generated (k:A ring) {}` THEN
  ABBREV_TAC `L = subfield_generated k (e:A->bool)` THEN
  ABBREV_TAC `Q = m INTER ring_carrier(ring_of_integers(L:A ring))` THEN
  ABBREV_TAC
   `G = group_carrier(inertia_group(K0,L) (I:A->A) (ring_of_integers L) Q)` THEN
  SUBGOAL_THEN `(G:(A->A)->bool) subgroup_of galois_group(K0,L) (I:A->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `K0:A ring`; `L:A ring`; `G:(A->A)->bool`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
  ABBREV_TAC `Ti = fixed_field L (G:(A->A)->bool)` THEN
  SUBGOAL_THEN `(Ti:A->bool) SUBSET e /\ Ti subfield_of k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(Ti:A->bool) subfield_of L` THEN EXPAND_TAC "L" THEN
    REWRITE_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `subfield_generated L Ti = subfield_generated k (Ti:A->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED] THEN
    AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `M = subfield_generated k (Ti:A->bool)` THEN
  SUBGOAL_THEN
   `field(M:A ring) /\ ring_carrier M = Ti /\ number_field M /\
    ring_monomorphism(M,L) (I:A->A) /\ ring_monomorphism(K0,L) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `field(M:A ring) /\ ring_carrier M = Ti` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "M" THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                   CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(M,L) (I:A->A)` ASSUME_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `subfield_generated L Ti = (M:A ring)`)) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`M:A ring`; `L:A ring`; `I:A->A`]
        NUMBER_FIELD_HOMOMORPHIC_PREIMAGE) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      MP_TAC(ISPECL [`I:A->A`; `K0:A ring`; `L:A ring`]
        GALOIS_IMP_FIELD_EXTENSION) THEN
      ASM_SIMP_TAC[field_extension]];
    ALL_TAC] THEN
  EXISTS_TAC `Ti:A->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBST1_TAC(SYM(ASSUME `fixed_field L (G:(A->A)->bool) = Ti`)) THEN
    REWRITE_TAC[IN_FIXED_FIELD] THEN
    ASM_REWRITE_TAC[] THEN
    SUBST1_TAC(SYM(ASSUME
     `IMAGE (\f x. if x IN e then (f:A->A) x else x)
        (group_carrier (inertia_group (K0,k) (I:A->A) (ring_of_integers k)
           (m INTER ring_carrier (ring_of_integers k)))) =
      (G:(A->A)->bool)`)) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 M = ring_0 (k:A ring) /\ ring_of_num M = ring_of_num (k:A ring) /\
    ring_of_int M = ring_of_int (k:A ring) /\
    ring_sub L = ring_sub (k:A ring) /\
    subfield_generated M {} = K0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["M"; "L"; "K0"] THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED;
                RING_OF_INT_SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                PRIME_SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers M)
      (m INTER ring_carrier(ring_of_integers M)) /\
    ring_of_num k p IN ring_carrier(ring_of_integers M) /\
    ring_carrier(ring_of_integers M) SUBSET
    ring_carrier(ring_of_integers (L:A ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `Ti:A->bool`]
        VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`M:A ring`; `&p:int`] RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[RING_OF_INT_OF_NUM];
      MP_TAC(ISPECL [`k:A ring`; `Ti:A->bool`]
        QBAR_RING_OF_INTEGERS_SUBFIELD) THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`]
        QBAR_RING_OF_INTEGERS_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num k p IN (Q:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `K0:A ring`; `L:A ring`;
                 `m INTER {ring_of_int k n | n IN (:int)}:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_INERTIA_FIELD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 MAXIMAL_IMP_PRIME_IDEAL] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `ring_0 K0 = ring_0(k:A ring)` SUBST1_TAC THENL
       [SUBST1_TAC(SYM(ASSUME
          `subfield_generated k {} = (K0:A ring)`)) THEN
        REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. ring_of_num k p IN s`) THEN
      ASM_REWRITE_TAC[IN_INTER; IN_SING; NOT_IN_EMPTY; IN_ELIM_THM;
                      IN_UNIV] THEN
      EXISTS_TAC `&p:int` THEN REWRITE_TAC[RING_OF_INT_OF_NUM];
      REWRITE_TAC[IMAGE_I] THEN EXPAND_TAC "Q" THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_UNIV] THEN
      X_GEN_TAC `y:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`L:A ring`; `n:int`] RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      EXPAND_TAC "L" THEN REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED]];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `Q INTER ring_carrier(ring_of_integers M) =
    m INTER ring_carrier(ring_of_integers (M:A ring))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [EXPAND_TAC "Q" THEN ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`M:A ring`;
                   `m INTER ring_carrier(ring_of_integers(M:A ring))`;
                   `ring_of_num k p:A`]
      NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. ring_of_num k p IN s`) THEN
      ASM_REWRITE_TAC[IN_INTER; IN_SING; NOT_IN_EMPTY];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers M:A ring`;
                   `m INTER ring_carrier(ring_of_integers(M:A ring))`; `p:num`]
      RAMIFICATION_INDEX_PRIME) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; IN_INTER] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`M:A ring`;
                   `m INTER ring_carrier(ring_of_integers(M:A ring))`]
      RAMIFICATION_INDEX_PRIME_SUBFIELD) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers M,ring_of_integers L) (I:A->A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers M:A ring`; `ring_of_integers L:A ring`;
                 `I:A->A`; `Q:A->bool`] RESIDUE_DEGREE_QUOTIENT_RING) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; I_THM] THEN
  ABBREV_TAC
   `P' = {y | y IN ring_carrier(ring_of_integers M) /\ (y:A) IN Q}` THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(A->bool)` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `1`)) THEN
  SUBGOAL_THEN `maximal_ideal (ring_of_integers M) (P':A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
    MP_TAC(ISPEC `M:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "P'" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers M:A ring`; `ring_of_integers L:A ring`;
                     `I:A->A`; `Q:A->bool`]
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; I_THM];
      REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. ring_of_num k p IN s`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING; NOT_IN_EMPTY] THEN
      EXPAND_TAC "P'" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:(A->bool)->(A->bool)`;
                 `quotient_ring (ring_of_integers M) (P':A->bool)`;
                 `quotient_ring (ring_of_integers L) (Q:A->bool)`]
    EXTENSION_DEGREE_EQ_1) THEN
  ASM_SIMP_TAC[field_extension; FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL;
               QUOTIENT_RING_CARRIER] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_coset (ring_of_integers L) Q (x:A)` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier(ring_of_integers L)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers L:A ring`; `Q:A->bool`; `x:A`; `a:A`]
    RING_COSET_EQ) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "Q" THEN SIMP_TAC[IN_INTER]);;

let QBAR_INERTIA_GROUP_FIXED_UNIT = prove
 (`!(k:A ring) p v m c.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        c IN v /\ ~(c = ring_0 k) /\
        (!f. f IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (ring_of_integers k)
                     (m INTER ring_carrier(ring_of_integers k)))
             ==> f c = c)
        ==> ?s u. ring_unit (subring_generated k v) u /\
                  c = ring_mul k (ring_pow k (ring_of_num k p) s) u`,
  let lemma = prove
   (`!k a b:A. field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
               ~(b = ring_0 k)
               ==> ring_mul k b (ring_div k a b) = a`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `{c:A}`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; EMPTY_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
    QBAR_FINITE_INERTIA_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(c:A) IN t` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A->bool`]
    VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `Tf = subfield_generated k (t:A->bool)` THEN
  ABBREV_TAC `Qt = m INTER ring_carrier(ring_of_integers(Tf:A ring))` THEN
  SUBGOAL_THEN
   `field(Tf:A ring) /\ ring_carrier Tf = t /\
    ring_0 Tf = ring_0 k /\ ring_mul Tf = ring_mul k /\
    ring_pow Tf = ring_pow (k:A ring) /\ ring_of_num Tf = ring_of_num k /\
    ring_of_int Tf = ring_of_int k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Tf" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
                 RING_OF_NUM_SUBFIELD_GENERATED;
                 RING_OF_INT_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN t /\ ~(x = ring_0 k) ==> ring_inv Tf x = ring_inv k x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Tf" THEN
    MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN t /\ ring_of_num k p IN (Qt:A->bool) /\
    ~(ring_of_num k p = ring_0 k) /\ ~(Qt = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num k p IN (m:A->bool) /\ ~(ring_of_num k p = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPEC `&p:int`
         (ASSUME `!n. ring_of_int (k:A ring) n IN m <=> &p divides n`)) THEN
        REWRITE_TAC[RING_OF_INT_OF_NUM; INTEGER_RULE `(x:int) divides x`];
        ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
        ASM_SMT_TAC[PRIME_IMP_NZ]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num k p IN (Qt:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "Qt" THEN ASM_REWRITE_TAC[IN_INTER] THEN
      MP_TAC(ISPECL [`Tf:A ring`; `&p:int`]
        RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[RING_OF_INT_OF_NUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBRING_NUM; SUBFIELD_IMP_SUBRING_OF] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. ring_of_num k p IN s`) THEN
    ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Qt = {ring_0(Tf:A ring)})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A->bool`; `c:A`]
    QBAR_NUMBER_SUBFIELD_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN
  ABBREV_TAC `P = ring_pow k (ring_of_num k p) s:A` THEN
  ABBREV_TAC `u = ring_div k c P:A` THEN
  SUBGOAL_THEN
   `(P:A) IN t /\ ~(P = ring_0 k) /\ P IN ring_carrier k /\
    (u:A) IN t /\ ~(u = ring_0 k) /\ u IN ring_carrier k /\
    ring_inv k u IN t /\ ~(ring_inv k u = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(P:A) IN t /\ ~(P = ring_0 k) /\ P IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN
      ASM_SIMP_TAC[IN_SUBRING_POW; SUBFIELD_IMP_SUBRING_OF; FIELD_POW_EQ_0;
                   RING_POW; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:A) IN t /\ ~(u = ring_0 k) /\ u IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN REWRITE_TAC[ring_div] THEN
      SUBGOAL_THEN `ring_inv k (P:A) IN t` ASSUME_TAC THENL
       [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     RING_INV; FIELD_INV_EQ_0];
        ASM_SIMP_TAC[RING_MUL; RING_INV]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBFIELD_INV; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`s:num`; `u:A`] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers Tf,Tf) I Qt (u:A) = &0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `u = ring_div Tf c (P:A)` SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Tf:A ring`; `Qt:A->bool`; `c:A`; `P:A`]
      NUMBER_FIELD_VALUATION_DIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `P = ring_pow Tf (ring_of_num k p) s:A` SUBST1_TAC THENL
     [EXPAND_TAC "P" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Tf:A ring`; `Qt:A->bool`; `ring_of_num k p:A`; `s:num`]
      NUMBER_FIELD_VALUATION_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A->bool`; `u:A`]
    QBAR_NUMBER_SUBFIELD_VALUATION) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A->bool`;
                 `ring_inv k u:A`] QBAR_NUMBER_SUBFIELD_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `ring_inv k u = ring_inv Tf (u:A)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tf:A ring`; `Qt:A->bool`; `u:A`]
    NUMBER_FIELD_VALUATION_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let QBAR_INERTIA_GROUP_FIXED_DVR = prove
 (`!(k:A ring) p v m s.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        FINITE s /\ s SUBSET v /\
        (!x f. x IN s /\
               f IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                       (ring_of_integers k)
                       (m INTER ring_carrier(ring_of_integers k)))
               ==> f x = x)
        ==> ?d. s SUBSET d /\ d SUBSET v /\
                v INTER ring_carrier(subfield_generated k {})
                SUBSET d /\
                d subring_of k /\ DVR(subring_generated k d) /\
                ring_irreducible (subring_generated k d) (ring_of_num k p) /\
                !x. x IN d /\ x IN m ==> ~ring_unit (subring_generated k d) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `s:A->bool`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
    QBAR_FINITE_INERTIA_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET t` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN e` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN (m:A->bool) /\ ~(ring_of_num k p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `&p:int`
       (ASSUME `!n. ring_of_int (k:A ring) n IN m <=> &p divides n`)) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; INTEGER_RULE `(x:int) divides x`];
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_SMT_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  ABBREV_TAC `Tf = subfield_generated k (t:A->bool)` THEN
  ABBREV_TAC `Qt = m INTER ring_carrier(ring_of_integers(Tf:A ring))` THEN
  SUBGOAL_THEN
   `field(Tf:A ring) /\ ring_carrier Tf = t /\
    ring_0 Tf = ring_0 k /\ ring_mul Tf = ring_mul (k:A ring) /\
    ring_of_int Tf = ring_of_int k /\ ring_of_num Tf = ring_of_num k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Tf" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED; RING_OF_INT_SUBFIELD_GENERATED;
                 RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN (Qt:A->bool) /\ ring_of_num k p IN t /\
    ring_of_num k p IN v /\ ~(Qt = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_of_num k p IN (Qt:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "Qt" THEN ASM_REWRITE_TAC[IN_INTER] THEN
      MP_TAC(ISPECL [`Tf:A ring`; `&p:int`]
        RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[RING_OF_INT_OF_NUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBRING_NUM; SUBFIELD_IMP_SUBRING_OF] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. ring_of_num k p IN s`) THEN
    ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A->bool`]
    QBAR_NUMBER_SUBFIELD_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A->bool`]
    VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  EXISTS_TAC `v INTER t:A->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    REWRITE_TAC[INTER_SUBSET];
    ASM SET_TAC[];
    ASM_SIMP_TAC[SUBRING_OF_INTER; SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC;
    REWRITE_TAC[IN_INTER] THEN MESON_TAC[]] THEN
  SUBGOAL_THEN `(v INTER t:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBRING_OF_INTER; SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
  REWRITE_TAC[ring_irreducible] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
               IN_INTER] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = ring_0 k) /\ ~(b:A = ring_0 k)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num k p = ring_0 (k:A ring))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_of_num k p:A`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A->bool`; `a:A`]
    QBAR_NUMBER_SUBFIELD_VALUATION) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A->bool`; `b:A`]
    QBAR_NUMBER_SUBFIELD_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Tf:A ring`; `Qt:A->bool`; `a:A`; `b:A`]
    NUMBER_FIELD_VALUATION_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  ASM_INT_ARITH_TAC);;

let QBAR_INERTIA_GROUP_FIXED_RESIDUE = prove
 (`!(k:A ring) p v m x.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        x IN v
        ==> ?y. y IN v /\
                (!f. f IN group_carrier
                           (inertia_group(subfield_generated k {},k) I
                             (ring_of_integers k)
                             (m INTER ring_carrier(ring_of_integers k)))
                     ==> f y = y) /\
                ring_sub k x y IN m`,
  let lemma = prove
   (`!k a s a' s':A.
        field k /\ a IN ring_carrier k /\ s IN ring_carrier k /\
        a' IN ring_carrier k /\ s' IN ring_carrier k /\
        ~(s = ring_0 k) /\ ~(s' = ring_0 k)
        ==> ring_sub k (ring_div k a s) (ring_div k a' s') =
            ring_mul k
             (ring_sub k (ring_mul k (ring_sub k a a') s')
                         (ring_mul k a' (ring_sub k s s')))
             (ring_mul k (ring_inv k s) (ring_inv k s'))`,
    FIELD_TAC)
  and lemma2 = prove
   (`!k s s':A.
        s IN ring_carrier k /\ s' IN ring_carrier k
        ==> s = ring_add k (ring_sub k s s') s'`,
    RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `(!y:A. y IN m ==> y IN v) /\
    (!y:A. y IN v /\ ~(y IN m) ==> ~(y = ring_0 k) /\ ring_inv k y IN v) /\
    (!y z:A. y IN v /\ z IN m ==> ring_mul k y z IN m /\ ring_mul k z y IN m) /\
    (!y z:A. y IN m /\ z IN m ==> ring_sub k y z IN m /\ ring_add k y z IN m) /\
    (!y z:A. y IN v /\ z IN v ==> ring_mul k y z IN v)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
        VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
        VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal (subring_generated k v) (m:A->bool)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    TRY CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                     `y:A`; `z:A`] IN_RING_IDEAL_LMUL);
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                     `z:A`; `y:A`] IN_RING_IDEAL_RMUL);
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                     `y:A`; `z:A`] IN_RING_IDEAL_SUB);
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                     `y:A`; `z:A`] IN_RING_IDEAL_ADD);
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `y:A`; `z:A`]
        IN_SUBRING_MUL)] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `{x:A}`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; EMPTY_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
    QBAR_FINITE_INERTIA_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
    VALUATION_SUBRING_NUMBER_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o
    GEN_REWRITE_RULE I [EXTENSION] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
  SUBGOAL_THEN
   `?a':A. a' IN ring_carrier(ring_of_integers(subfield_generated k t)) /\
           ring_sub k a a' IN m`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_sub (k:A ring)`)) (concl th) &&
      can (find_term ((=) `ring_of_integers(subfield_generated k (e:A->bool))`))
        (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s':A. s' IN ring_carrier(ring_of_integers(subfield_generated k t)) /\
           ring_sub k s s' IN m`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_sub (k:A ring)`)) (concl th) &&
      can (find_term ((=) `ring_of_integers(subfield_generated k (e:A->bool))`))
        (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_RING_OF_INTEGERS_SUBFIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A->bool`] QBAR_RING_OF_INTEGERS_SUBFIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    VALUATION_SUBRING_RING_OF_INTEGERS) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN v /\ s IN v /\ a IN ring_carrier k /\ s IN ring_carrier k /\
    (a':A) IN v /\ s' IN v /\ a' IN ring_carrier k /\ s' IN ring_carrier k /\
    a' IN t /\ s' IN t`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_INTER]) THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((s':A) IN m)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((s:A) IN m)` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A`; `s':A`] lemma2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(s:A = ring_0 k) /\ ring_inv k s IN v /\
    ~(s':A = ring_0 k) /\ ring_inv k s' IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_div k a' s':A` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `ring_div k a' s' IN e /\ ring_div k a' s' IN (t:A->bool)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_div k a' s' IN (t:A->bool)` ASSUME_TAC THENL
       [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC IN_SUBFIELD_MUL THEN
        ASM_SIMP_TAC[IN_SUBFIELD_INV];
        ASM SET_TAC[]];
      ASM_SMT_TAC[]];
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `s:A`; `a':A`; `s':A`] lemma) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition field: its valuation ring, Galois group and DVR.       *)
(* ------------------------------------------------------------------------- *)

(* The decomposition field (the (L1) package of flatness at p). F =
   fixed_field k D_V is the decomposition field and O = v
   INTER F its valuation ring, the henselization of Z_(p). Gal(k/F) = D_V:
   an f IN Gal(k/k0) fixing F restricts, at each finite Galois level e, into
   the subgroup of Gal(e/k0) fixing the fixed field F INTER e of
   D_e = res_e(D_V) (QBAR_DECOMPOSITION_GROUP_RESTRICTION), which is D_e by
   the finite Galois correspondence (GALOIS_GROUP_FIXED_FIELD); so f IN D_V
   by QBAR_DECOMPOSITION_LOCAL. And Gal(k/O) = Gal(k/F) since F = Frac O: an
   x IN F outside v has 1/x IN O. *)

let QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> galois_group
             (subfield_generated k
               (fixed_field k
                 (group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                     (m INTER ring_carrier(ring_of_integers k))))),
              k) I =
            decomposition_group(subfield_generated k {},k) I
              (m INTER ring_carrier(ring_of_integers k)) /\
            galois_group
             (subring_generated k
               (v INTER
                fixed_field k
                 (group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                     (m INTER ring_carrier(ring_of_integers k))))),
              k) I =
            decomposition_group(subfield_generated k {},k) I
              (m INTER ring_carrier(ring_of_integers k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  (* the decomposition group Dg and its fixed field Fd *)
  ABBREV_TAC
   `Dg = decomposition_group(subfield_generated k {},k) (I:A->A)
          (m INTER ring_carrier(ring_of_integers k))` THEN
  SUBGOAL_THEN
   `group_carrier(Dg:(A->A)group) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I) /\
    group_id Dg = I /\ group_inv Dg = inverse /\ group_mul Dg = (o)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Dg" THEN REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Fd = fixed_field k (group_carrier(Dg:(A->A)group))` THEN
  SUBGOAL_THEN
   `(Fd:A->bool) subfield_of k /\
    IMAGE (I:A->A) (ring_carrier(subfield_generated k {})) SUBSET Fd /\
    (!x. x IN Fd <=>
         x IN ring_carrier k /\ !g. g IN group_carrier Dg ==> g x = x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fd" THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
    MATCH_MP_TAC FIXED_FIELD_GALOIS_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Fd:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(v INTER Fd:A->bool) subring_of k` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  (* Gal(k/Fd) = Dg *)
  SUBGOAL_THEN
   `!f:A->A. f IN group_carrier(galois_group(subfield_generated k Fd,k) I) <=>
             f IN group_carrier Dg`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN
    MP_TAC(ISPECL [`I:A->A`; `f:A->A`;
                   `subfield_generated (k:A ring) {}`;
                   `k:A ring`; `Fd:A->bool`] IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL
     [ALL_TAC;
      DISCH_TAC THEN CONJ_TAC THENL [ASM SET_TAC[]; ASM_MESON_TAC[]]] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `f:A->A`]
      QBAR_DECOMPOSITION_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS]) THEN
    ABBREV_TAC
     `De = decomposition_group(subfield_generated k {},
                               subfield_generated k e) (I:A->A)
             (m INTER
              ring_carrier(ring_of_integers(subfield_generated k e)))` THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
      QBAR_DECOMPOSITION_GROUP_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_carrier(De:(A->A)group) subgroup_of
      galois_group(subfield_generated k {},subfield_generated k e) I`
    ASSUME_TAC THENL
     [EXPAND_TAC "De" THEN REWRITE_TAC[decomposition_group] THEN
      REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `subfield_generated k (e:A->bool)`;
                   `group_carrier(De:(A->A)group)`]
      GALOIS_GROUP_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    MP_TAC(ISPECL [`I:A->A`;
                   `(\x. if x IN e then (f:A->A) x else x)`;
                   `subfield_generated (k:A ring) {}`;
                   `subfield_generated k (e:A->bool)`;
                   `fixed_field (subfield_generated k e)
                                (group_carrier(De:(A->A)group))`]
      IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                     `k:A ring`;
                     `e:A->bool`] GALOIS_GROUP_RESTRICTION_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `f:A->A` o CONJUNCT1 o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_FIXED_FIELD] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN e` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:A) IN ring_carrier(subfield_generated k e)` THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      free_in `f:A->A` (concl th) &&
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\y. if y IN e then (g:A->A) y else y` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `De:(A->A)group`)) (concl th))) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
        (fun th -> is_eq(concl th) &&
         rhs(concl th) = `group_carrier(De:(A->A)group)`)) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Gal(k/O) = Gal(k/Fd) *)
  SUBGOAL_THEN
   `!f:A->A.
      f IN group_carrier(galois_group(subring_generated k (v INTER Fd),k) I)
             <=> f IN group_carrier(galois_group(subfield_generated k Fd,k) I)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    MATCH_MP_TAC(TAUT
     `(a /\ b ==> (c <=> d)) ==> (a /\ b /\ c <=> a /\ b /\ d)`) THEN
    STRIP_TAC THEN EQ_TAC THENL
     [DISCH_TAC; ASM_SIMP_TAC[IN_INTER] THEN MESON_TAC[]] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:A) IN v` THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k /\ ~(x = ring_0 k)` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[SUBSET; IN_SUBRING_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:A->A)(ring_inv k x) = ring_inv k x` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INTER] THEN
      ASM_SIMP_TAC[IN_SUBFIELD_INV] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,k) (f:A->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->A)(ring_inv k (ring_inv k x)) = ring_inv k (f(ring_inv k x))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT]];
    ALL_TAC] THEN
  (* the group equalities *)
  REWRITE_TAC[GROUPS_EQ; CONJUNCT2 GALOIS_GROUP] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION] THEN ASM_REWRITE_TAC[]);;

(* The descent clause: O is a subring of k and a valuation subring of F, the
   elements of k fixed by Gal(k/O) = D_V are those of F, and each of them is
   a fraction of elements of O (x itself, or 1/(1/x) when 1/x IN v), in the
   form of FLAT_CONDITION_JOINT and FLAT_CONDITION_PUSHFORWARD at r =
   subring_generated k O, w = k and u = I. *)

let QBAR_DECOMPOSITION_FIELD_DESCENT = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> (v INTER
             fixed_field k
              (group_carrier
                (decomposition_group(subfield_generated k {},k) I
                  (m INTER ring_carrier(ring_of_integers k))))) subring_of k /\
            valuation_subring
             (subfield_generated k
               (fixed_field k
                 (group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                     (m INTER ring_carrier(ring_of_integers k))))))
             (v INTER
              fixed_field k
               (group_carrier
                 (decomposition_group(subfield_generated k {},k) I
                   (m INTER ring_carrier(ring_of_integers k))))) /\
            fixed_field k
             (group_carrier
               (galois_group
                 (subring_generated k
                   (v INTER
                    fixed_field k
                     (group_carrier
                       (decomposition_group(subfield_generated k {},k)
                         I (m INTER ring_carrier(ring_of_integers k))))),
                  k) I)) =
            fixed_field k
             (group_carrier
               (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))) /\
            ring_monomorphism
             (subring_generated k
               (v INTER
                fixed_field k
                 (group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                     (m INTER ring_carrier(ring_of_integers k))))),
              k) I /\
            !y. y IN ring_carrier k /\
                (!g. g IN group_carrier
                           (galois_group
                             (subring_generated k
                               (v INTER
                                fixed_field k
                                 (group_carrier
                                   (decomposition_group
                                     (subfield_generated k {},k) I
                                     (m INTER
                                      ring_carrier(ring_of_integers k))))),
                              k) I)
                     ==> g y = y)
                ==> ?a b.
                      a IN ring_carrier
                            (subring_generated k
                              (v INTER
                               fixed_field k
                                (group_carrier
                                  (decomposition_group
                                    (subfield_generated k {},k) I
                                    (m INTER
                                     ring_carrier(ring_of_integers k)))))) /\
                      b IN ring_carrier
                            (subring_generated k
                              (v INTER
                               fixed_field k
                                (group_carrier
                                  (decomposition_group
                                    (subfield_generated k {},k) I
                                    (m INTER
                                     ring_carrier(ring_of_integers k)))))) /\
                      ~(b = ring_0
                             (subring_generated k
                               (v INTER
                                fixed_field k
                                 (group_carrier
                                   (decomposition_group
                                     (subfield_generated k {},k) I
                                     (m INTER
                                      ring_carrier(ring_of_integers k))))))) /\
                      ring_mul k (I b) y = I a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  ABBREV_TAC
   `Dg = decomposition_group(subfield_generated k {},k) (I:A->A)
          (m INTER ring_carrier(ring_of_integers k))` THEN
  SUBGOAL_THEN
   `group_carrier(Dg:(A->A)group) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Dg" THEN REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Fd = fixed_field k (group_carrier(Dg:(A->A)group))` THEN
  SUBGOAL_THEN
   `(Fd:A->bool) subfield_of k /\
    (!x. x IN Fd <=>
         x IN ring_carrier k /\ !g. g IN group_carrier Dg ==> g x = x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fd" THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`;
                   `group_carrier(Dg:(A->A)group)`]
      FIXED_FIELD_GALOIS_SUBSET) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  SUBGOAL_THEN `(v INTER Fd:A->bool) subring_of k` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
               I_THM] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `Fd:A->bool`]
      VALUATION_SUBRING_SUBFIELD) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_MONOMORPHISM_INCLUSION];
    X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:A) IN Fd` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 k IN (v INTER Fd:A->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_1]; ALL_TAC] THEN
    ASM_CASES_TAC `(y:A) IN v` THENL
     [MAP_EVERY EXISTS_TAC [`y:A`; `ring_1 k:A`] THEN
      ASM_SIMP_TAC[IN_INTER; RING_MUL_LID; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y:A = ring_0 k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `ring_inv k y:A`] THEN
    ASM_SIMP_TAC[IN_INTER; FIELD_MUL_LINV; FIELD_INV_EQ_0; IN_SUBFIELD_INV] THEN
    ASM_MESON_TAC[]]);;

(* O is a DVR with uniformizer p: I_V SUBSET D_V, so an element c of O is
   I_V-fixed and c = p^s u with u a unit of v (QBAR_INERTIA_GROUP_FIXED_UNIT);
   u = c / p^s and 1/u lie in the subfield F, so u is a unit of O. Each
   nonzero ideal is then generated by p^s for the least exponent s of its
   nonzero elements, O is local as a valuation subring of F, and p IN m is
   not a unit. *)

let QBAR_DECOMPOSITION_FIELD_DVR = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> DVR(subring_generated k
                 (v INTER
                  fixed_field k
                   (group_carrier
                     (decomposition_group(subfield_generated k {},k) I
                       (m INTER ring_carrier(ring_of_integers k)))))) /\
            PID(subring_generated k
                 (v INTER
                  fixed_field k
                   (group_carrier
                     (decomposition_group(subfield_generated k {},k) I
                       (m INTER ring_carrier(ring_of_integers k)))))) /\
            !c. c IN v INTER
                     fixed_field k
                      (group_carrier
                        (decomposition_group(subfield_generated k {},k)
                          I (m INTER ring_carrier(ring_of_integers k)))) /\
                ~(c = ring_0 k)
                ==> ?s u. ring_unit
                           (subring_generated k
                             (v INTER
                              fixed_field k
                               (group_carrier
                                 (decomposition_group
                                   (subfield_generated k {},k) I
                                   (m INTER
                                    ring_carrier(ring_of_integers k))))))
                           u /\
                          c = ring_mul k (ring_pow k (ring_of_num k p) s) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `Dg = decomposition_group(subfield_generated k {},k) (I:A->A)
          (m INTER ring_carrier(ring_of_integers k))` THEN
  SUBGOAL_THEN
   `group_carrier(Dg:(A->A)group) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I) /\
    group_carrier
     (inertia_group(subfield_generated k {},k) I (ring_of_integers k)
       (m INTER ring_carrier(ring_of_integers k))) SUBSET
    group_carrier(Dg:(A->A)group)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Dg" THEN CONJ_TAC THENL
     [REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[];
      REWRITE_TAC[decomposition_group; inertia_group] THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `Fd = fixed_field k (group_carrier(Dg:(A->A)group))` THEN
  SUBGOAL_THEN
   `(Fd:A->bool) subfield_of k /\
    (!x. x IN Fd <=>
         x IN ring_carrier k /\ !g. g IN group_carrier Dg ==> g x = x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fd" THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`;
                   `group_carrier(Dg:(A->A)group)`]
      FIXED_FIELD_GALOIS_SUBSET) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `(!x:A. x IN v INTER Fd <=> x IN v /\ x IN Fd) /\
    v INTER Fd SUBSET (v:A->bool) /\ v INTER Fd SUBSET (Fd:A->bool)`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[IN_INTER; INTER_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `?Ov:A->bool. v INTER Fd = Ov`
   (X_CHOOSE_THEN `Ov:A->bool` SUBST_ALL_TAC)
  THENL [MESON_TAC[]; ALL_TAC] THEN
  (* basic facts on p *)
  SUBGOAL_THEN
   `ring_of_num k p IN (Ov:A->bool) /\ ring_of_num k p IN m /\
    ~(ring_of_num k p = ring_0 k) /\ ~(ring_inv k (ring_of_num k p) IN v)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_of_num k p IN (m:A->bool)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&p:int` o check (fun th ->
        can (find_term ((=) `ring_of_int:A ring->int->A`)) (concl th))) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; INTEGER_RULE `!a:int. a divides a`];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num k p = ring_0(k:A ring))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_SMT_TAC[PRIME_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[IN_SUBRING_NUM; SUBFIELD_IMP_SUBRING_OF];
      ALL_TAC] THEN
    UNDISCH_TAC `ring_of_num k p IN (m:A->bool)` THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* the unit form c = p^s u *)
  SUBGOAL_THEN
   `!c. c IN Ov /\ ~(c = ring_0 k)
        ==> ?s u. ring_unit (subring_generated k Ov) u /\
                  c = ring_mul k (ring_pow k (ring_of_num k p) s) (u:A)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN v /\ c IN Fd` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `c:A`]
      QBAR_INERTIA_GROUP_FIXED_UNIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(f:A->A) IN group_carrier Dg` MP_TAC THENL
       [ASM SET_TAC[]; ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_unit (subring_generated k v) (u:A)` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:A) IN Fd` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(u:A) IN ring_carrier k /\
        ring_pow k (ring_of_num k p) s IN ring_carrier k /\
        ~(ring_pow k (ring_of_num k p) s = ring_0 k)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW; RING_OF_NUM; FIELD_POW_EQ_0] THEN
        ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `u = ring_mul k (ring_inv k (ring_pow k (ring_of_num k p) s)) (c:A)`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
          lhs(concl th) = `c:A`)) THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                     ~(a = ring_0 f)
                     ==> b = ring_mul f (ring_inv f a) (ring_mul f a b)`,
          FIELD_TAC))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(Fd:A->bool) subring_of k` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MATCH_MP_TAC IN_SUBFIELD_INV THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBRING_POW THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ASM SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `Fd:A->bool`; `u:A`] IN_SUBFIELD_INV) THEN
    UNDISCH_TAC `(u:A) IN Fd` THEN ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  (* the membership equivalences of Ov and Fd have served; as rewrites they
     would unfold every membership in Ov and Fd *)
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_eq(snd(dest_forall(concl th))) &&
    can (find_term ((=) `Fd:A->bool`)) (concl th)))) THEN
  (* Ov as a ring is the valuation ring of F *)
  SUBGOAL_THEN
   `subring_generated (subfield_generated k Fd) (Ov:A->bool) =
    subring_generated k Ov`
  ASSUME_TAC THENL
   [REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBRING_GENERATED;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN `(Ov:A->bool) subring_of subfield_generated k Fd` ASSUME_TAC
    THENL
     [ASM_REWRITE_TAC[SUBRING_OF_SUBFIELD_GENERATED_EQ] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `valuation_ring(subring_generated k (Ov:A->bool))` ASSUME_TAC
  THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `subring_generated k (Ov:A->bool)`)) THEN
    MATCH_MP_TAC VALUATION_SUBRING_IMP_VALUATION_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* PID: a nonzero ideal j is generated by p^s, s least *)
  SUBGOAL_THEN `PID(subring_generated k (Ov:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID; VALUATION_RING_IMP_INTEGRAL_DOMAIN] THEN
    X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[principal_ideal] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_0 k IN (j:A->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (Ov:A->bool)`; `j:A->bool`]
        IN_RING_IDEAL_0) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    ASM_CASES_TAC `j = {ring_0(k:A ring)}` THENL
     [EXISTS_TAC `ring_0 k:A` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
      MP_TAC(ISPEC `subring_generated k (Ov:A->bool)` IDEAL_GENERATED_0) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `?c:A. c IN j /\ ~(c = ring_0 k)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?s c u. c IN j /\ ~(c = ring_0 k) /\
              ring_unit (subring_generated k Ov) u /\
              c = ring_mul k (ring_pow k (ring_of_num k p) s) (u:A)`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `c:A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_pow:A ring->A->num->A`)) (concl th))) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `c0:A` (X_CHOOSE_THEN `u0:A` STRIP_ASSUME_TAC))
      ASSUME_TAC)) THEN
    EXISTS_TAC `ring_pow k (ring_of_num k p) s:A` THEN
    SUBGOAL_THEN `ring_pow k (ring_of_num k p) s IN (Ov:A->bool)` ASSUME_TAC
    THENL [ASM_SMT_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_unit (subring_generated k Ov) (u0:A)` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
      SUBGOAL_THEN
       `ring_pow k (ring_of_num k p) s =
        ring_mul (subring_generated k Ov) c0 (ring_inv k (u0:A))`
      SUBST1_TAC THENL
       [REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
          lhs(concl th) = `c0:A`)) THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                     ~(b = ring_0 f)
                     ==> a = ring_mul f (ring_mul f a b) (ring_inv f b)`,
          FIELD_TAC))) THEN
        ASM_SIMP_TAC[RING_POW; RING_OF_NUM] THEN
        ASM_SMT_TAC[RING_UNIT_IN_CARRIER; FIELD_UNIT];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `d:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `d = ring_0(k:A ring)` THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subring_generated k (Ov:A->bool)`;
                     `ideal_generated (subring_generated k Ov)
                        {ring_pow k (ring_of_num k p) s:A}`]
        IN_RING_IDEAL_0) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_pow:A ring->A->num->A`)) (concl th) &&
      not(can (find_term ((=) `j:A->bool`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num`
     (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `s <= t:num` MP_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        is_neg(rand(snd(dest_forall(concl th)))))) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`d:A`; `u:A`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[LE_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC)] THEN
    UNDISCH_TAC `ring_unit (subring_generated k Ov) (u:A)` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
    REWRITE_TAC[ring_divides; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul k (ring_pow k (ring_of_num k p) r) (u:A)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_ASSOC; RING_POW; RING_OF_NUM;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  (* DVR *)
  ASM_REWRITE_TAC[DVR] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[VALUATION_RING_IMP_LOCAL]; ALL_TAC] THEN
  REWRITE_TAC[field; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_of_num k p:A` o CONJUNCT2) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
  UNDISCH_TAC `~(ring_inv k (ring_of_num k p) IN (v:A->bool))` THEN
  SUBGOAL_THEN `ring_inv k (ring_of_num k p) = (y:A)` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_OF_NUM] THEN
    ASM SET_TAC[];
    ASM SET_TAC[]]);;

let QBAR_INERTIA_GROUP_INTEGERS_SUBSET_VALUATION = prove
 (`!(k:A ring) v m f.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                (ring_of_integers k)
                (m INTER ring_carrier(ring_of_integers k)))
        ==> f IN group_carrier
                  (inertia_group(subfield_generated k {},k) I
                    (subring_generated k v) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th; IN_ELIM_THM])) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_SMT_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated k v) (m:A->bool)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[inertia_group] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBGROUP_GENERATED_SUBSET_CARRIER) THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->A) a = ring_add k (ring_sub k (f a) a) a`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
       `x IN ring_carrier (k:A ring) /\ y IN ring_carrier k
        ==> ring_add k (ring_sub k x y) y = x`) THEN
      ASM_SMT_TAC[valuation_subring; subring_of; SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      IN_RING_IDEAL_ADD) THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[SUBSET];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    SUBGOAL_THEN `?y. (y:A) IN v /\ (f:A->A) y = x` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (f:A->A) v = v` THEN REWRITE_TAC[EXTENSION; IN_IMAGE]
      THEN ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:A) = ring_sub k (f y) (ring_sub k (f y) y)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `x IN ring_carrier (k:A ring) /\ y IN ring_carrier k
        ==> y = ring_sub k x (ring_sub k x y)`) THEN
      ASM_SMT_TAC[valuation_subring; subring_of; SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      IN_RING_IDEAL_SUB) THEN
    REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius elements: compatibility at finite levels and a lift to D_V.     *)
(* ------------------------------------------------------------------------- *)

let QBAR_FROBENIUS_COSET = prove
 (`!(k:A ring) p v m f g.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        f IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k))) /\
        (!x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (f x) (ring_pow k x p) IN m) /\
        g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> ((!x. x IN ring_carrier(ring_of_integers k)
                  ==> ring_sub k (g x) (ring_pow k x p) IN m) <=>
             inverse f o g IN
             group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:A->A. f IN group_carrier(galois_group(subfield_generated (k:A ring)
                                              {},k) I)
         ==> IMAGE f (ring_carrier(ring_of_integers k))
             SUBSET ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL [REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(f:A->A) IN group_carrier
     (decomposition_group(subfield_generated (k:A ring) {},k) I
        (m INTER ring_carrier(ring_of_integers k)))` THEN
  UNDISCH_TAC
   `(g:A->A) IN group_carrier
     (decomposition_group(subfield_generated (k:A ring) {},k) I
        (m INTER ring_carrier(ring_of_integers k)))` THEN
  ASM_SIMP_TAC[INERTIA_GROUP; DECOMPOSITION_GROUP; RING_OF_INTEGERS_SUBRING;
               IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `inverse(f:A->A) IN group_carrier
     (galois_group(subfield_generated k {},k) I) /\
    inverse f o (g:A->A) IN group_carrier
     (galois_group(subfield_generated k {},k) I) /\
    IMAGE (inverse f) (m INTER ring_carrier(ring_of_integers k)) =
    m INTER ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE; GALOIS_GROUP_COMPOSE] THEN
    MATCH_MP_TAC GALOIS_GROUP_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated k {}:A ring`;
                          `k:A ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IMAGE_o] THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k v) (m:A->bool) /\
    ring_carrier(subring_generated k v) = v /\
    ring_carrier(ring_of_integers k) SUBSET v /\
    ring_sub (subring_generated k v) = ring_sub (k:A ring) /\
    ring_add (subring_generated k v) = ring_add (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; VALUATION_SUBRING_RING_OF_INTEGERS;
                 RING_SUB_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_SMT_TAC[valuation_subring];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES o
    MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      concl th = `(f:A->A) IN group_carrier
        (galois_group(subfield_generated k {},k) I)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ring_of_integers k)
        ==> (ring_sub k ((g:A->A) x) (ring_pow k x p) IN m <=>
             ring_sub k ((inverse f o g) x) x IN
             m INTER ring_carrier(ring_of_integers k))`
  (fun th -> ASM_MESON_TAC[th]) THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  ABBREV_TAC `y = inverse (f:A->A) ((g:A->A) x)` THEN
  SUBGOAL_THEN
   `(g:A->A) x IN ring_carrier(ring_of_integers k) /\
    (f:A->A) x IN ring_carrier(ring_of_integers k) /\
    (y:A) IN ring_carrier(ring_of_integers k) /\
    f y = g x`
  STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (f:A->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
      [`I:A->A`; `subfield_generated k {}:A ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k /\
    ring_pow k x p IN v /\ (g:A->A) x IN v /\ (f:A->A) x IN v /\
    ring_pow k x p IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `x:A`; `p:num`]
      RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`; `p:num`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    UNDISCH_TAC `ring_carrier(ring_of_integers k) SUBSET (v:A->bool)` THEN
    UNDISCH_TAC
     `ring_carrier(ring_of_integers k) SUBSET ring_carrier(k:A ring)` THEN
    UNDISCH_TAC `(x:A) IN ring_carrier(ring_of_integers k)` THEN
    UNDISCH_TAC `(y:A) IN ring_carrier(ring_of_integers k)` THEN
    UNDISCH_TAC `(f:A->A) x IN ring_carrier(ring_of_integers k)` THEN
    UNDISCH_TAC `(g:A->A) x IN ring_carrier(ring_of_integers k)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) (ring_sub k y x) = ring_sub k (g x) (f x)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (y:A) x IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `y:A`; `x:A`] RING_SUB) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) (ring_sub k y x) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!f:A->A s x. IMAGE f s SUBSET s /\ x IN s ==> f x IN s`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
       `(f:A->A) (ring_sub k y x) IN m INTER ring_carrier(ring_of_integers k)`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[IN_INTER] THEN
        SUBGOAL_THEN
         `ring_sub k ((g:A->A) x) ((f:A->A) x) =
          ring_sub (subring_generated k v)
           (ring_sub k (g x) (ring_pow k x p))
             (ring_sub k (f x) (ring_pow k x p))`
        SUBST1_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC(RING_RULE
           `!r a b c:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                        c IN ring_carrier r
                        ==> ring_sub r a b =
                            ring_sub r (ring_sub r a c) (ring_sub r b c)`) THEN
          ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC
            `ring_carrier(ring_of_integers k) SUBSET
             ring_carrier(k:A ring)` THEN
          UNDISCH_TAC `(f:A->A) x IN ring_carrier(ring_of_integers k)` THEN
          UNDISCH_TAC `(g:A->A) x IN ring_carrier(ring_of_integers k)` THEN
          SET_TAC[];
          MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub k (y:A) x = inverse f ((f:A->A) (ring_sub k y x))`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `IMAGE (inverse(f:A->A)) (m INTER ring_carrier(ring_of_integers k)) =
        m INTER ring_carrier(ring_of_integers k)` THEN
      UNDISCH_TAC
       `(f:A->A) (ring_sub k y x) IN m INTER
        ring_carrier(ring_of_integers k)` THEN
      SET_TAC[];
    SUBGOAL_THEN `(f:A->A) (ring_sub k y x) IN m` ASSUME_TAC THENL
       [UNDISCH_TAC
         `IMAGE (f:A->A) (m INTER ring_carrier(ring_of_integers k)) =
          m INTER ring_carrier(ring_of_integers k)` THEN
        UNDISCH_TAC
         `ring_sub k (y:A) x IN m INTER ring_carrier(ring_of_integers k)` THEN
        SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub k ((g:A->A) x) (ring_pow k x p) =
        ring_add (subring_generated k v)
         ((f:A->A) (ring_sub k y x)) (ring_sub k (f x) (ring_pow k x p))`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(RING_RULE
         `!r a b c:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                      c IN ring_carrier r
                      ==> ring_sub r a c =
                          ring_add r (ring_sub r a b) (ring_sub r b c)`) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
          `ring_carrier(ring_of_integers k) SUBSET ring_carrier(k:A ring)` THEN
        UNDISCH_TAC `(f:A->A) x IN ring_carrier(ring_of_integers k)` THEN
        UNDISCH_TAC `(g:A->A) x IN ring_carrier(ring_of_integers k)` THEN
        SET_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[]]]);;

let QBAR_FROBENIUS_LIFT = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> ?f. f IN group_carrier
                      (decomposition_group(subfield_generated k {},k) I
                         (m INTER ring_carrier(ring_of_integers k))) /\
                (!x. x IN ring_carrier(ring_of_integers k)
                     ==> ring_sub k (f x) (ring_pow k x p) IN m) /\
                (!e. e IN finite_galois_subfields
                           (subfield_generated k {},k) I /\
                     group_carrier
                      (inertia_group(subfield_generated k {},
                                     subfield_generated k e) I
                        (ring_of_integers(subfield_generated k e))
                        (m INTER ring_carrier
                          (ring_of_integers(subfield_generated k e)))) =
                     {I}
                     ==> (\x. if x IN e then f x else x) =
                         frobenius_element(subfield_generated k {},
                                           subfield_generated k e) I
                          (ring_of_integers(subfield_generated k e))
                          (m INTER ring_carrier
                            (ring_of_integers(subfield_generated k e))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e f:A->A. f IN group_carrier(galois_group(subfield_generated (k:A ring)
                                            {},subfield_generated k e)
                                              I)
         ==> IMAGE f (ring_carrier(ring_of_integers(subfield_generated k e)))
             SUBSET ring_carrier(ring_of_integers(subfield_generated k e))`
  ASSUME_TAC THENL [REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
    `\e:A->bool.
       {t:A->A | t IN group_carrier
                    (decomposition_group
                      (subfield_generated (k:A ring) {},
                       subfield_generated k e) I
                      (m INTER
                       ring_carrier(ring_of_integers(subfield_generated k
                                                     e)))) /\
                  !x. x IN
                    ring_carrier(ring_of_integers(subfield_generated k e))
                      ==> ring_sub k (t x) (ring_pow k x p) IN
                          m INTER
                          ring_carrier(ring_of_integers(subfield_generated k
                                                        e))}`]
   GALOIS_GROUP_COMPATIBLE_RESTRICTIONS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
         [ALL_TAC;
          REWRITE_TAC[SUBSET; IN_ELIM_THM; DECOMPOSITION_GROUP] THEN
            SIMP_TAC[]] THEN
        MP_TAC(ISPECL [`k:A ring`; `e:A->bool`]
               QBAR_FINITE_GALOIS_SUBFIELD) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(ISPECL
               [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
          QBAR_PRIME_ABOVE) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(ISPECL
               [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
          QBAR_RESIDUE_PRIME_FIELD_CARD) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                       `subfield_generated k e:A ring`;
                       `ring_of_integers(subfield_generated k e):A ring`;
                       `m INTER ring_carrier(ring_of_integers
                                             (subfield_generated k
                                              (e:A->bool)))`]
          DECOMPOSITION_GROUP_FROBENIUS_EXISTS) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; RING_SUB_SUBFIELD_GENERATED;
                        RING_POW_SUBFIELD_GENERATED] THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM];
      MAP_EVERY X_GEN_TAC [`e1:A->bool`; `e2:A->bool`] THEN STRIP_TAC THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `t:A->A` THEN STRIP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC QBAR_FINITE_DECOMPOSITION_RESTRICT THEN
          EXISTS_TAC `e2:A->bool` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `e1:A->bool`]
               QBAR_FINITE_GALOIS_SUBFIELD) THEN
        MP_TAC(ISPECL [`k:A ring`; `e2:A->bool`]
               QBAR_FINITE_GALOIS_SUBFIELD) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `(x:A) IN e1 /\
                      x IN
                        ring_carrier(ring_of_integers(subfield_generated k e2))`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC
           `(x:A) IN
            ring_carrier(ring_of_integers(subfield_generated k e1))` THEN
          ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER] THEN
          UNDISCH_TAC `e1 SUBSET (e2:A->bool)` THEN SET_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `ring_pow (k:A ring)`)) (concl th) &&
          can (find_term ((=) `t:A->A`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `ring_sub k ((t:A->A) x) (ring_pow k x p) IN e1`
          MP_TAC THENL
         [SUBGOAL_THEN `(t:A->A) x IN e1` ASSUME_TAC THENL
           [MP_TAC(ISPECL [`k:A ring`; `e1:A->bool`; `e2:A->bool`]
              QBAR_FINITE_RESTRICTION) THEN
            ASM_REWRITE_TAC[] THEN
            DISCH_THEN(MP_TAC o SPEC `t:A->A` o CONJUNCT1) THEN
            ANTS_TAC THENL
             [UNDISCH_TAC
               `(t:A->A) IN group_carrier
                 (decomposition_group
                   (subfield_generated k {},subfield_generated k e2) I
                   (m INTER
                    ring_carrier(ring_of_integers(subfield_generated k
                                                  e2))))` THEN
              SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
              UNDISCH_TAC `(x:A) IN e1` THEN SET_TAC[]];
            ALL_TAC] THEN
          MP_TAC(ISPECL [`subfield_generated k e1:A ring`; `(t:A->A) x`;
                         `ring_pow (subfield_generated k e1) (x:A) p`]
                           RING_SUB) THEN
          MP_TAC(ISPECL [`subfield_generated k e1:A ring`; `x:A`; `p:num`]
            RING_POW) THEN
          ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED;
                          RING_POW_SUBFIELD_GENERATED] THEN
          SIMP_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN
        UNDISCH_TAC `e1 SUBSET (e2:A->bool)` THEN SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:A->A` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `f:A->A`)) (concl th))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier
     (decomposition_group(subfield_generated k {},k) I
        (m INTER ring_carrier(ring_of_integers k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `f:A->A`]
      QBAR_DECOMPOSITION_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `x:A`] FINITE_GALOIS_SUBFIELDS_ELEMENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      UNDISCH_TAC `(x:A) IN ring_carrier(ring_of_integers k)` THEN SET_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC)] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `f:A->A`)) (concl th) &&
      can (find_term ((=) `ring_pow (k:A ring)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER];
    ALL_TAC] THEN
  X_GEN_TAC `e:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_RESIDUE_PRIME_FIELD_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k e:A ring`;
                 `ring_of_integers(subfield_generated k e):A ring`;
                 `m INTER ring_carrier(ring_of_integers
                                       (subfield_generated k (e:A->bool)))`]
    FROBENIUS_ELEMENT) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; RING_SUB_SUBFIELD_GENERATED;
                  RING_POW_SUBFIELD_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPEC `\x. if x IN e then (f:A->A) x else x` o
    CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `f:A->A`)) (concl th) &&
    can (find_term ((=) `ring_pow (k:A ring)`)) (concl th))) THEN
  ASM_REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The residue map from D_V onto Gal(k(V)/F_p).                              *)
(* ------------------------------------------------------------------------- *)

let QBAR_RESIDUE_FIELD_RING_OF_INTEGERS = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> ring_carrier(quotient_ring (subring_generated k v) m) =
            IMAGE (ring_coset (subring_generated k v) m)
                  (ring_carrier(ring_of_integers k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k v) (m:A->bool) /\
    ring_carrier(subring_generated k v) = v /\
    ring_carrier(ring_of_integers k) SUBSET v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING;
                 VALUATION_SUBRING_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC; ASM SET_TAC[]] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_LOCALIZATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A`] THEN STRIP_TAC THEN
  UNDISCH_TAC `y = ring_div k a (s:A)` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (s:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `s:A`] FINITE_GALOIS_SUBFIELDS_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:A) IN ring_carrier(ring_of_integers(subfield_generated k e)) /\
    ~(s IN m INTER ring_carrier(ring_of_integers(subfield_generated k e)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER]; ALL_TAC] THEN
  ABBREV_TAC `OL = ring_of_integers(subfield_generated k (e:A->bool))` THEN
  ABBREV_TAC `QL = m INTER ring_carrier(OL:A ring)` THEN
  SUBGOAL_THEN
   `?t:A. t IN ring_carrier OL /\
          ring_sub OL (ring_mul OL s t) (ring_1 OL) IN QL`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
    SUBGOAL_THEN `field(quotient_ring OL (QL:A->bool))` MP_TAC THENL
     [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
    REWRITE_TAC[field] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_coset OL QL (s:A)` o CONJUNCT2) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
                 QUOTIENT_RING_1] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_mul (quotient_ring OL QL) (ring_coset OL QL s)
               (ring_coset OL QL t) =
      ring_coset OL QL (ring_1 OL:A)` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_MUL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`OL:A ring`; `QL:A->bool`; `ring_mul OL s t:A`;
                   `ring_1 OL:A`] RING_COSET_EQ) THEN
    ASM_SIMP_TAC[RING_MUL; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [UNDISCH_TAC `(t:A) IN ring_carrier OL` THEN EXPAND_TAC "OL" THEN
    ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k s t) (ring_1 k) IN (m:A->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_sub OL (ring_mul OL s t) (ring_1 OL) IN (QL:A->bool)` THEN
    MAP_EVERY EXPAND_TAC ["QL"; "OL"] THEN
    REWRITE_TAC[RING_OF_INTEGERS; CONJUNCT2 SUBFIELD_GENERATED;
                RING_SUB_SUBFIELD_GENERATED] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mul k a t:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `a:A`; `t:A`] RING_MUL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mul k a t:A) IN v` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul k a t:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                 `ring_div k a s:A`; `ring_mul k a t:A`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
  SUBGOAL_THEN `~(s:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_0 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_div k a s) (ring_mul k a t) =
    ring_mul k (ring_neg k (ring_div k a s))
               (ring_sub k (ring_mul k s t) (ring_1 k:A))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    MATCH_MP_TAC(RING_RULE
     `!k a s u t:A. a IN ring_carrier k /\ s IN ring_carrier k /\
                    u IN ring_carrier k /\ t IN ring_carrier k /\
                    ring_mul k s u = ring_1 k
                    ==> ring_sub k (ring_mul k a u) (ring_mul k a t) =
                        ring_mul k (ring_neg k (ring_mul k a u))
                          (ring_sub k (ring_mul k s t) (ring_1 k))`) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN
    ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                 `ring_neg (subring_generated k v) (ring_div k a s:A)`;
                 `ring_sub k (ring_mul k s t) (ring_1 k:A)`]
    IN_RING_IDEAL_LMUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `ring_div k a s:A`]
    RING_NEG) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]);;

let QBAR_RESIDUE_SUBFIELD = prove
 (`!(k:A ring) v m p e.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ (!n. ring_of_int k n IN m <=> &p divides n) /\
        e IN finite_galois_subfields(subfield_generated k {},k) I
        ==> IMAGE (ring_coset (subring_generated k v) m)
                  (ring_carrier(ring_of_integers(subfield_generated k e)))
            subfield_of quotient_ring (subring_generated k v) m /\
            FINITE(IMAGE (ring_coset (subring_generated k v) m)
                    (ring_carrier(ring_of_integers(subfield_generated k e))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k v) (m:A->bool) /\
    ring_carrier(subring_generated k v) = v /\
    ring_carrier(ring_of_integers k) SUBSET v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING;
                 VALUATION_SUBRING_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(ring_of_integers(subfield_generated k e)) SUBSET (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `OL = ring_of_integers(subfield_generated k (e:A->bool))` THEN
  ABBREV_TAC `QL = m INTER ring_carrier(OL:A ring)` THEN
  ABBREV_TAC `R = subring_generated k (v:A->bool)` THEN
  SUBGOAL_THEN `field(quotient_ring R (m:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset R m) (ring_carrier OL) subring_of
    quotient_ring R (m:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `R:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    EXPAND_TAC "R" THEN MATCH_MP_TAC SUBRING_OF_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "OL" THEN
    MP_TAC(ISPEC `subfield_generated k (e:A->bool)`
      (CONJUNCT1 RING_OF_INTEGERS_SUBRING)) THEN
    SIMP_TAC[SUBRING_OF_SUBFIELD_GENERATED_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (ring_coset R m) (ring_carrier(OL:A ring)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!(f:A->(A->bool)) (g:A->(A->bool)) s.
          FINITE(IMAGE f s) /\
          (!x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y)
          ==> FINITE(IMAGE g s)`
    MATCH_MP_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `IMAGE (\z. (g:A->(A->bool)) (@x. x IN s /\ (f:A->(A->bool)) x = z))
              (IMAGE f s)` THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(f:A->(A->bool)) x` THEN
      CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
      CONV_TAC SYM_CONV THEN BETA_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_coset OL (QL:A->bool)` THEN CONJ_TAC THENL
     [UNDISCH_TAC `FINITE(ring_carrier(quotient_ring OL (QL:A->bool)))` THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; MAXIMAL_IMP_RING_IDEAL] THEN
      REWRITE_TAC[SIMPLE_IMAGE; ETA_AX];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN v /\ (y:A) IN v` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:A ring`; `m:A->bool`; `x:A`; `y:A`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`OL:A ring`; `QL:A->bool`; `x:A`; `y:A`] RING_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "R" THEN EXPAND_TAC "QL" THEN EXPAND_TAC "OL" THEN
    REWRITE_TAC[RING_SUB_SUBRING_GENERATED; RING_OF_INTEGERS;
                RING_SUB_SUBFIELD_GENERATED] THEN
    SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[subfield_of] THEN
  MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_IMP_FIELD THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_SUBRING_GENERATED THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

let QBAR_RESIDUE_FROBENIUS_POWER = prove
 (`!(k:A ring) v m p e r.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ (!n. ring_of_int k n IN m <=> &p divides n) /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        r IN group_carrier
              (galois_group
                (subring_generated (quotient_ring (subring_generated k v) m)
                  (IMAGE (ring_coset (subring_generated k v) m)
                    {a | a IN ring_carrier(subfield_generated k {}) /\
                         a IN v}),
                 quotient_ring (subring_generated k v) m) I)
        ==> ?j. !x. x IN ring_carrier(ring_of_integers(subfield_generated k e))
                    ==> r(ring_coset (subring_generated k v) m x) =
                        ring_pow (quotient_ring (subring_generated k v) m)
                          (ring_coset (subring_generated k v) m x) (p EXP j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_RESIDUE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_SUBRING_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal (subring_generated k v) (m:A->bool)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated k v) (m:A->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  ABBREV_TAC `R = subring_generated k (v:A->bool)` THEN
  ABBREV_TAC `KV = quotient_ring R (m:A->bool)` THEN
  ABBREV_TAC
   `fl = IMAGE (ring_coset R m)
               (ring_carrier(ring_of_integers(subfield_generated k e))):
         (A->bool)->bool` THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier(ring_of_integers(subfield_generated k e))
          ==> ring_coset R m x IN fl`
  ASSUME_TAC THENL [EXPAND_TAC "fl" THEN SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  ABBREV_TAC `kp = subring_generated (KV:(A->bool)ring)
                                     {ring_of_int KV n | n IN (:int)}` THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(kp:(A->bool)ring)) = p /\ ring_carrier kp SUBSET fl /\
    (r:(A->bool)->(A->bool)) IN group_carrier(galois_group(kp,KV) I)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_carrier (kp:(A->bool)ring) = {ring_of_int KV n | n IN (:int)}`
    ASSUME_TAC THENL
     [EXPAND_TAC "kp" THEN
      SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; PRIME_SUBRING];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `KV:(A->bool)ring` CARD_PRIME_SUBRING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[PRIME_0];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN X_GEN_TAC `n:int` THEN
      MP_TAC(ISPECL [`subring_generated KV (fl:(A->bool)->bool)`; `n:int`]
        RING_OF_INT) THEN
      ASM_SIMP_TAC[RING_OF_INT_SUBRING_GENERATED;
                   CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
      ASM_REWRITE_TAC[IN_GALOIS_GROUP; I_THM; FORALL_IN_GSPEC; IN_UNIV] THEN
      SIMP_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (r:(A->bool)->(A->bool)) fl = fl` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`KV:(A->bool)ring`; `fl:(A->bool)->bool`]
      FINITE_SUBFIELD_EXPLICIT) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ABBREV_TAC `q = CARD(fl:(A->bool)->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN `IMAGE (r:(A->bool)->(A->bool)) fl SUBSET fl` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A->bool) IN ring_carrier KV /\ ring_pow KV x q = x`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(x:A->bool) IN fl` THEN
        FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
        REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `KV:(A->bool)ring` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`KV:(A->bool)ring`; `KV:(A->bool)ring`;
                       `r:(A->bool)->(A->bool)`] RING_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`x:A->bool`; `q:num`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `fl:(A->bool)->bool`)) THEN
    MP_TAC(ISPECL [`fl:(A->bool)->bool`; `r:(A->bool)->(A->bool)`]
      SURJECTIVE_IFF_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
        can (find_term ((=) `kp:(A->bool)ring`)) (concl th))) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th]) THEN
      MESON_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(A->bool)->(A->bool)`; `r:(A->bool)->(A->bool)`;
                 `kp:(A->bool)ring`; `KV:(A->bool)ring`; `fl:(A->bool)->bool`]
    GALOIS_GROUP_RESTRICT) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:(A->bool)->(A->bool)`; `kp:(A->bool)ring`;
                 `subfield_generated KV (fl:(A->bool)->bool)`]
    GALOIS_GROUP_FINITE_FIELD) THEN
  MP_TAC(ISPECL [`I:(A->bool)->(A->bool)`; `kp:(A->bool)ring`;
                 `subfield_generated KV (fl:(A->bool)->bool)`]
    FINITE_FIELD_GALOIS_EXTENSION) THEN
  SUBGOAL_THEN
   `field_extension(kp,subfield_generated KV fl) (I:(A->bool)->(A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN EXPAND_TAC "kp" THEN
    REWRITE_TAC[FIELD_EXTENSION_FROM_PRIME_SUBRING] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
               RING_POW_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`galois_group(kp,subfield_generated KV fl) (I:(A->bool)->(A->bool))`;
    `\x. if x IN fl then ring_pow KV x p else x:A->bool`]
   FINITE_CYCLIC_GROUP_POWERS) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC
     `(\x. if x IN fl then (r:(A->bool)->(A->bool)) x else x) IN
      group_carrier(galois_group(kp,subfield_generated KV fl) I)` THEN
    REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (MP_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`I:(A->bool)->(A->bool)`; `kp:(A->bool)ring`;
                 `subfield_generated KV (fl:(A->bool)->bool)`; `p:num`;
                 `j:num`] GALOIS_GROUP_POW_RING_POW) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
               RING_POW_SUBFIELD_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `j:num` THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `ring_coset R m (x:A)`) THEN
  ASM_SIMP_TAC[]);;

let QBAR_DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> group_epimorphism
             (decomposition_group (subfield_generated k {},k) I
                (m INTER ring_carrier(ring_of_integers k)),
              galois_group
               (subring_generated (quotient_ring (subring_generated k v) m)
                 (IMAGE (ring_coset (subring_generated k v) m)
                    {a | a IN ring_carrier(subfield_generated k {}) /\
                         a IN v}),
                quotient_ring (subring_generated k v) m) I)
             (\f X. if X IN ring_carrier
                             (quotient_ring (subring_generated k v) m)
                    then IMAGE f X else X)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k v) (m:A->bool) /\
    ring_carrier(subring_generated k v) = v /\
    ring_carrier(ring_of_integers k) SUBSET v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING;
                 VALUATION_SUBRING_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_RESIDUE_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!g x:A. g IN group_carrier
              (decomposition_group (subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k))) /\
            x IN v
            ==> IMAGE g (ring_coset (subring_generated k v) m x) =
                ring_coset (subring_generated k v) m (g x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC DECOMPOSITION_GROUP_IMAGE_RING_COSET THEN
    MAP_EVERY EXISTS_TAC
     [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`] THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN v
          ==> ring_coset (subring_generated k v) m x IN
              ring_carrier(quotient_ring (subring_generated k v) m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated k (v:A->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN ring_carrier(quotient_ring (subring_generated k v) m)
        ==> ?y:A. y IN ring_carrier(ring_of_integers k) /\
                  X = ring_coset (subring_generated k v) m y`
  (LABEL_TAC "surj") THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
      QBAR_RESIDUE_FIELD_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_FROBENIUS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:A->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `(f0:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f0:A->A) IN group_carrier
       (decomposition_group (subfield_generated k {},k) I
          (m INTER ring_carrier(ring_of_integers k)))` THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\X. if X IN ring_carrier(quotient_ring (subring_generated k v) m)
         then IMAGE (f0:A->A) X else X) =
    (\X. if X IN ring_carrier(quotient_ring (subring_generated k v) m)
         then ring_pow (quotient_ring (subring_generated k v) m) X p else X)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `X:A->bool` THEN
    BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    REMOVE_THEN "surj" (MP_TAC o SPEC `X:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `(y:A) IN v /\ (f0:A->A) y IN v /\ ring_pow k y p IN v`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS (ASSUME
       `(f0:A->A) IN
        group_carrier(galois_group(subfield_generated k {},k) I)`)) THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `y:A`; `p:num`]
        RING_POW) THEN
      ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
      UNDISCH_TAC `(y:A) IN ring_carrier(ring_of_integers k)` THEN
      UNDISCH_TAC `ring_carrier(ring_of_integers k) SUBSET (v:A->bool)` THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (f0:A->A) (ring_coset (subring_generated k v) m y) =
      ring_coset (subring_generated k v) m (f0 y)`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub k ((f0:A->A) y) (ring_pow k y p) IN m`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `y:A` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `f0:A->A`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `(f0:A->A) y`; `ring_pow k (y:A) p`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                   `quotient_ring (subring_generated k v) (m:A->bool)`;
                   `ring_coset (subring_generated k v) (m:A->bool)`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j X. X IN ring_carrier(quotient_ring (subring_generated (k:A ring) v) m)
          ==> IMAGE (group_pow (decomposition_group
                       (subfield_generated k {},k) I
                       (m INTER ring_carrier(ring_of_integers k)))
                     (f0:A->A) j) X =
              ring_pow (quotient_ring (subring_generated k v) m) X (p EXP j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`f0:A->A`; `j:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_POW_RING_POW] THEN
    DISCH_THEN(MP_TAC o C AP_THM `X:A->bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_EPIMORPHISM_ALT; group_image; SUBSET; IN_IMAGE] THEN
  X_GEN_TAC `r:(A->bool)->(A->bool)` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
    `\e:A->bool.
       {t:A->A | t IN group_carrier
                    (decomposition_group
                      (subfield_generated (k:A ring) {},
                       subfield_generated k e) I
                      (m INTER
                       ring_carrier(ring_of_integers(subfield_generated k e))))
                 /\
                 !x. x IN ring_carrier(ring_of_integers(subfield_generated k e))
                     ==> ring_coset (subring_generated k v) m (t x) =
                         (r:(A->bool)->(A->bool))
                           (ring_coset (subring_generated k v) m x)}`]
   GALOIS_GROUP_COMPATIBLE_RESTRICTIONS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ALL_TAC;
        REWRITE_TAC[SUBSET; IN_ELIM_THM; DECOMPOSITION_GROUP] THEN
        SIMP_TAC[]] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                     `e:A->bool`; `r:(A->bool)->(A->bool)`]
        QBAR_RESIDUE_FROBENIUS_POWER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ABBREV_TAC
       `g = group_pow (decomposition_group
                       (subfield_generated k {},k) I
                       (m INTER ring_carrier(ring_of_integers k)))
                      (f0:A->A) j` THEN
      SUBGOAL_THEN
       `(g:A->A) IN group_carrier
          (decomposition_group (subfield_generated k {},k) I
             (m INTER ring_carrier(ring_of_integers k)))`
      ASSUME_TAC THENL
       [EXPAND_TAC "g" THEN MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `\x. if x IN e then (g:A->A) x else x` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `g:A->A`]
          QBAR_DECOMPOSITION_LOCAL) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC
           `(g:A->A) IN group_carrier
             (decomposition_group (subfield_generated k {},k) I
                (m INTER ring_carrier(ring_of_integers k)))` THEN
          SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
          ALL_TAC] THEN
        DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `e:A->bool`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN e /\ x IN v` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `(x:A) IN ring_carrier(ring_of_integers(subfield_generated k e))` THEN
        ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER] THEN
        UNDISCH_TAC `ring_carrier(ring_of_integers k) SUBSET (v:A->bool)` THEN
        SET_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `p EXP j`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`g:A->A`; `x:A`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `IMAGE:(A->A)->(A->bool)->(A->bool)`)) (concl th) &&
        not (can (find_term ((=) `f0:A->A`)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXPAND_TAC "g" THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `f0:A->A`)) (concl th) &&
        can (find_term ((=) `group_pow:(A->A)group->(A->A)->num->(A->A)`))
            (concl th))) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`e1:A->bool`; `e2:A->bool`] THEN STRIP_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `t:A->A` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC QBAR_FINITE_DECOMPOSITION_RESTRICT THEN
        EXISTS_TAC `e2:A->bool` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `e1:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
      MP_TAC(ISPECL [`k:A ring`; `e2:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(x:A) IN e1 /\
        x IN ring_carrier(ring_of_integers(subfield_generated k e2))`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `(x:A) IN
          ring_carrier(ring_of_integers(subfield_generated k e1))` THEN
        ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER] THEN
        UNDISCH_TAC `e1 SUBSET (e2:A->bool)` THEN SET_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `t:A->A`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:A->A` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `f:A->A`)) (concl th))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier
     (decomposition_group(subfield_generated k {},k) I
        (m INTER ring_carrier(ring_of_integers k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A->bool`; `f:A->A`]
      QBAR_DECOMPOSITION_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `X:A->bool` THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      can (find_term ((=) `r:(A->bool)->(A->bool)`)) (concl th))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [permutes]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "surj" (MP_TAC o SPEC `X:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `y:A`] FINITE_GALOIS_SUBFIELDS_ELEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    UNDISCH_TAC `(y:A) IN ring_carrier(ring_of_integers k)` THEN SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `f:A->A`)) (concl th) &&
    can (find_term ((=) `r:(A->bool)->(A->bool)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:A` o CONJUNCT2) THEN
  ASM_SIMP_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(y:A) IN ring_carrier(ring_of_integers k)` THEN
  UNDISCH_TAC `ring_carrier(ring_of_integers k) SUBSET (v:A->bool)` THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Z_(p) inside a field of characteristic 0. rat_localized_at k p = {a / b | *)
(* ~(p divides b)}. For a valuation subring v of k over p it is v INTER k0,  *)
(* k0 the prime field (RAT_LOCALIZED_AT_PLACE, by                            *)
(* QBAR_VALUATION_PRIME_SUBFIELD). Since a place over p exists (ANT's        *)
(* VALUATION_SUBRING_OVER_PRIME), it is a subring of k inside k0, a DVR and  *)
(* so a PID, with fraction field k0 (RAT_LOCALIZED_AT_DVR, by                *)
(* QBAR_VALUATION_PRIME_SUBFIELD_DVR). If k is Galois over k0, an element of *)
(* k fixed by every automorphism fixing Z_(p) lies in k0                     *)
(* (FIXED_FIELD_GALOIS_GROUP) and so is a fraction of elements of Z_(p)      *)
(* (RAT_LOCALIZED_AT_DESCENT): the descent hypothesis of finflat.ml's        *)
(* closure laws at r = Z_(p), w = k and u = \x. x. The automorphisms of k    *)
(* fixing Z_(p) are those fixing k0 (RAT_LOCALIZED_AT_GALOIS_GROUP). For a   *)
(* place (v,m) over p of k Galois over k0, the ring O = v INTER F of the     *)
(* decomposition field F has residue field F_p: every c in O is congruent    *)
(* mod m to an integer (QBAR_DECOMPOSITION_FIELD_RESIDUE, as the             *)
(* decomposition group maps onto the Galois group of the residue field,      *)
(* QBAR_FROBENIUS_LIFT), so O = Z + p^n O for every n                        *)
(* (QBAR_DECOMPOSITION_FIELD_APPROXIMATION, by the form c = p^s u of the     *)
(* elements of O in QBAR_DECOMPOSITION_FIELD_DVR). The maximal ideal of      *)
(* Z_(p) is (p), with finite residue field F_p                               *)
(* (RAT_LOCALIZED_AT_RESIDUE_FINITE, the same argument at a place over p).   *)
(* ------------------------------------------------------------------------- *)

let rat_localized_at = new_definition
 `rat_localized_at (k:A ring) p =
        {ring_div k (ring_of_int k a) (ring_of_int k b) | a,b |
         ~(&p divides (b:int))}`;;

let RAT_LOCALIZED_AT_PLACE = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> rat_localized_at k p =
            v INTER ring_carrier(subfield_generated k {})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rat_localized_at] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC QBAR_VALUATION_PRIME_SUBFIELD THEN
  EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[]);;

let RAT_LOCALIZED_AT_DVR = prove
 (`!(k:A ring) p.
        field k /\ ring_char k = 0 /\ prime p
        ==> rat_localized_at k p subring_of k /\
            rat_localized_at k p SUBSET
            ring_carrier(subfield_generated k {}) /\
            DVR(subring_generated k (rat_localized_at k p)) /\
            PID(subring_generated k (rat_localized_at k p)) /\
            field_of_fractions
             (subring_generated k (rat_localized_at k p),
              subfield_generated k {}) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    RAT_LOCALIZED_AT_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_VALUATION_PRIME_SUBFIELD_DVR) THEN
  ASM_SIMP_TAC[DVR] THEN STRIP_TAC THEN
  REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC SUBRING_OF_INTER THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; SUBFIELD_SUBFIELD_GENERATED]);;

let RAT_LOCALIZED_AT_DESCENT = prove
 (`!(k:A ring) p.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime p
        ==> !y. y IN ring_carrier k /\
                (!g. g IN group_carrier
                           (galois_group
                             (subring_generated k (rat_localized_at k p),k)
                             (\x. x))
                     ==> g y = y)
                ==> ?a b.
                      a IN ring_carrier
                            (subring_generated k (rat_localized_at k p)) /\
                      b IN ring_carrier
                            (subring_generated k (rat_localized_at k p)) /\
                      ~(b = ring_0
                             (subring_generated k (rat_localized_at k p))) /\
                      ring_mul k b y = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `y:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `y IN ring_carrier(subfield_generated (k:A ring) {})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`]
      FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC
     `(g:A->A) IN
      group_carrier(galois_group(subfield_generated k {},k) I)` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC
     `x IN ring_carrier
             (subring_generated k (rat_localized_at k p:A->bool))` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:A` o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  ASM_REWRITE_TAC[I_THM; CONJUNCT2 SUBFIELD_GENERATED;
                  CONJUNCT2 SUBRING_GENERATED]);;

let RAT_LOCALIZED_AT_GALOIS_GROUP = prove
 (`!(k:A ring) p.
        field k /\ ring_char k = 0 /\ prime p
        ==> galois_group(subring_generated k (rat_localized_at k p),k)
                        (\x. x) =
            galois_group(subfield_generated k {},k) I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:A. x`;
                 `subring_generated k (rat_localized_at k p:A->bool)`;
                 `k:A ring`] GALOIS_GROUP_SUBFIELD_GENERATED_IMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUBFIELDS_GENERATED_EQ THEN
  X_GEN_TAC `h:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_0 k IN (h:A->bool) /\ ring_0 k IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_0] THEN
    ASM_MESON_TAC[SUBFIELD_IMP_SUBRING_OF; subring_of];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ q ==> (p <=> q)`) THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  MATCH_MP_TAC(SET_RULE
   `!s t h u:A->bool. s SUBSET t /\ t SUBSET h ==> u INTER s SUBSET h`) THEN
  EXISTS_TAC `ring_carrier(subfield_generated (k:A ring) {})` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM SET_TAC[]);;

let QBAR_DECOMPOSITION_FIELD_RESIDUE = prove
 (`!(k:A ring) p v m c.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        c IN v /\
        c IN fixed_field k
              (group_carrier
                (decomposition_group(subfield_generated k {},k) I
                  (m INTER ring_carrier(ring_of_integers k))))
        ==> ?n. ring_sub k c (ring_of_int k n) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k v) (m:A->bool) /\
    ring_carrier(subring_generated k v) = v /\
    m SUBSET v /\ ring_carrier(ring_of_integers k) SUBSET v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING;
                 VALUATION_SUBRING_RING_OF_INTEGERS] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_FROBENIUS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:A->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `?y:A. y IN ring_carrier(ring_of_integers k) /\ ring_sub k c y IN m`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_coset (subring_generated k v) m (c:A) IN
      ring_carrier(quotient_ring (subring_generated k v) m)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated k (v:A->bool)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
      QBAR_RESIDUE_FIELD_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `c:A`;
                   `y:A`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f0:A->A) c = c` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:A) IN fixed_field k
        (group_carrier
          (decomposition_group(subfield_generated k {},k) I
            (m INTER ring_carrier(ring_of_integers k))))` THEN
    REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism k (f0:A->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_RING_AUTOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
    UNDISCH_TAC
     `(f0:A->A) IN group_carrier
        (decomposition_group(subfield_generated k {},k) I
          (m INTER ring_carrier(ring_of_integers k)))` THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (f0:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(ring_of_integers k) SUBSET ring_carrier(k:A ring) /\
    (v:A->bool) SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[RING_OF_INTEGERS_SUBRING; subring_of];
      ASM_SMT_TAC[subring_of]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN m ==> (f0:A->A) z IN m` ASSUME_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `z:A = ring_0 k` THENL
     [ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism(k:A ring,k) f0`)] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `f0:A->A`; `z:A`] QBAR_DECOMPOSITION_GROUP_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f0:A->A) z = ring_mul k (ring_div k (f0 z) z) z`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      SUBGOAL_THEN `(f0:A->A) z IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `ring_div k ((f0:A->A) z) z`; `z:A`] IN_RING_IDEAL_LMUL) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit] o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_unit")) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k /\ (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f0:A->A) y IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. x IN m /\ y IN m ==> ring_sub k x y IN m`
  ASSUME_TAC THENL
   [MESON_TAC[REWRITE_RULE[RING_SUB_SUBRING_GENERATED]
     (ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
        IN_RING_IDEAL_SUB);
      ASSUME `ring_ideal (subring_generated k v) (m:A->bool)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k (ring_pow k (y:A) p) y IN m` ASSUME_TAC THENL
   [MP_TAC(RING_RULE
     `ring_sub (k:A ring) (ring_pow k (y:A) p) y =
      ring_sub k (ring_sub k (ring_sub k c y) (ring_sub k c ((f0:A->A) y)))
                 (ring_sub k (f0 y) (ring_pow k y p))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM((fun th -> MATCH_MP_TAC th THEN CONJ_TAC THENL
      [MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
       SUBGOAL_THEN `ring_sub k (c:A) ((f0:A->A) y) = f0(ring_sub k c y)`
       SUBST1_TAC THENL
        [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
           (ASSUME `ring_homomorphism(k:A ring,k) f0`)];
         ASM_SIMP_TAC[]];
       ASM_SIMP_TAC[]]) o check (fun th ->
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_sub")) (concl th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring (subring_generated k v) (m:A->bool)) = p /\
    field(quotient_ring (subring_generated k v) (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_CHAR THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_QUOTIENT_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated k v,
                      quotient_ring (subring_generated k v) (m:A->bool))
                     (ring_coset (subring_generated k v) m)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. a IN v /\ b IN v
            ==> (ring_coset (subring_generated k v) m a =
                 ring_coset (subring_generated k v) m b <=>
                 ring_sub k a b IN m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `a:A`;
                   `b:A`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPEC `quotient_ring (subring_generated k v) (m:A->bool)`
    FROBENIUS_FIXED) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_coset (subring_generated k v) m (y:A)` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
  SUBGOAL_THEN `(y:A) IN v` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated k (v:A->bool)` THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`y:A`; `p:num`] (MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
        `ring_homomorphism(subring_generated k v,
                           quotient_ring (subring_generated k v) (m:A->bool))
                          (ring_coset (subring_generated k v) m)`))) THEN
      ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `ring_pow k (y:A) p IN v` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `y:A`; `p:num`]
          RING_POW) THEN
        ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED];
        ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` ASSUME_TAC) THEN EXISTS_TAC `n:int` THEN
  SUBGOAL_THEN `ring_of_int (k:A ring) (n:int) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `n:int`] RING_OF_INT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated k v) m (ring_of_int k (n:int)) =
    ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) n`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `n:int` (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
     `ring_homomorphism(subring_generated k v,
                        quotient_ring (subring_generated k v) (m:A->bool))
                       (ring_coset (subring_generated k v) m)`))) THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated k v) m (ring_of_int k n) =
    ring_coset (subring_generated k v) (m:A->bool) (y:A)`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub k c (ring_of_int k n) =
    ring_add k (ring_sub k c y)
     (ring_neg k (ring_sub k (ring_of_int k n) (y:A)))`
  SUBST1_TAC THENL
   [MP_TAC(RING_RULE
     `ring_sub (k:A ring) c (ring_of_int k n) =
      ring_add k (ring_sub k c y)
       (ring_neg k (ring_sub k (ring_of_int k n) (y:A)))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
    IN_RING_IDEAL_ADD) THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
    IN_RING_IDEAL_NEG) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED] THEN
  DISCH_THEN(fun neg -> DISCH_THEN(fun add ->
    MATCH_MP_TAC add THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; MATCH_MP_TAC neg THEN ASM_REWRITE_TAC[]])));;

let QBAR_DECOMPOSITION_FIELD_APPROXIMATION = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> !n c.
              c IN v INTER
                   fixed_field k
                    (group_carrier
                      (decomposition_group(subfield_generated k {},k)
                        I (m INTER ring_carrier(ring_of_integers k))))
              ==> ?N d.
                    d IN v INTER
                         fixed_field k
                          (group_carrier
                            (decomposition_group
                              (subfield_generated k {},k)
                              I (m INTER ring_carrier(ring_of_integers k)))) /\
                    ring_sub k c (ring_of_int k N) =
                    ring_mul k (ring_pow k (ring_of_num k p) n) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `O = v INTER
        fixed_field k
         (group_carrier
           (decomposition_group(subfield_generated k {},k) I
             (m INTER ring_carrier(ring_of_integers (k:A ring)))))` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(O:A->bool) subring_of k` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF THEN
    MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
              ring_endomorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k v) (m:A->bool) /\
    ~(ring_1 k IN m) /\ m SUBSET v /\ ring_carrier(subring_generated k v) = v`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROPER_IDEAL] o
      MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    STRIP_TAC THEN MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
      `m:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_int k n IN (O:A->bool)` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`subring_generated k (O:A->bool)`; `n:int`]
      RING_OF_INT) THEN
    ASM_SIMP_TAC[RING_OF_INT_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(O:A->bool) SUBSET v` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN O ==> ?n. ring_sub k c (ring_of_int k n) IN (m:A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC QBAR_DECOMPOSITION_FIELD_RESIDUE THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`] THEN
    UNDISCH_TAC `(c:A) IN O` THEN EXPAND_TAC "O" THEN
    ASM_SIMP_TAC[IN_INTER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. t IN O /\ t IN m
        ==> ?d. d IN O /\ t = ring_mul k (ring_of_num k p) (d:A)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:A` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o check
      (fun th -> concl th = `(O:A->bool) subring_of k`)) THEN
    ASM_CASES_TAC `t:A = ring_0 k` THENL
     [EXISTS_TAC `ring_0 k:A` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RZERO THEN
      REWRITE_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP
      (CONJ (ASSUME `(t:A) IN O`) (ASSUME `~(t:A = ring_0 k)`)) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_unit")) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num`
      (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `O:A->bool`; `u:A`]
      RING_UNIT_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
    ASM_CASES_TAC `s = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `(u:A) IN m` ASSUME_TAC THENL
       [UNDISCH_TAC `(t:A) IN m` THEN ASM_REWRITE_TAC[ring_pow] THEN
        ASM_SIMP_TAC[RING_MUL_LID];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `~(ring_1 k:A IN m)`)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      SUBGOAL_THEN `ring_1 k = ring_mul k (ring_inv k u) (u:A)` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LINV THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                     `ring_inv k (u:A)`; `u:A`] IN_RING_IDEAL_LMUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `s:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
    EXISTS_TAC `ring_mul k (ring_pow k (ring_of_num k p) n) (u:A)` THEN
    ASM_REWRITE_TAC[ring_pow] THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`n:num`,`j:num`) THEN INDUCT_TAC THEN
      ASM_SIMP_TAC[ring_pow; RING_OF_INT_OF_NUM] THEN
      FIRST_ASSUM(MP_TAC o SPEC `&p:int` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_of_int")) (concl th))) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
      ASM_SIMP_TAC[RING_OF_NUM; RING_POW] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN O ==> x IN ring_carrier k` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subring_of] o check
      (fun th -> concl th = `(O:A->bool) subring_of k`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `c:A`] THEN
    ASM_REWRITE_TAC[ring_pow; RING_OF_INT_0] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:int` (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(d:A) IN O`) o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_of_int")) (concl th) &&
    is_exists(rand(snd(strip_forall(concl th)))))) THEN
  DISCH_THEN(X_CHOOSE_TAC `M:int`) THEN
  SUBGOAL_THEN `ring_sub k (d:A) (ring_of_int k M) IN O` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o check
      (fun th -> concl th = `(O:A->bool) subring_of k`)) THEN
    REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub k (d:A) (ring_of_int k M)` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_of_num")) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_unit")) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`(N:int) + &p pow n * (M:int)`; `d':A`] THEN
  ASM_REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL; RING_OF_INT_POW;
                  RING_OF_INT_OF_NUM; ring_pow] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (d:A) IN ring_carrier k /\
                (d':A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(RING_RULE
   `ring_sub (k:A ring) c (ring_of_int k N) =
    ring_mul k (ring_pow k (ring_of_num k p) n) d /\
    ring_sub k d (ring_of_int k M) = ring_mul k (ring_of_num k p) d'
    ==> ring_sub k c
          (ring_add k (ring_of_int k N)
             (ring_mul k (ring_pow k (ring_of_num k p) n) (ring_of_int k M))) =
        ring_mul k (ring_mul k (ring_of_num k p)
                      (ring_pow k (ring_of_num k p) n)) d'`) THEN
  ASM_REWRITE_TAC[]);;
