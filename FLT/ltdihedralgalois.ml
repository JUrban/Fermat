(* ========================================================================= *)
(* Langlands-Tunnell at 3, the Galois side of the dihedral form over K6: the *)
(* lift of e on the quaternion group is induced from a character of order 4, *)
(* and the values of the lifted seed are sums and products of the values of  *)
(* that character at Frobenius elements (group theory, Galois theory and the *)
(* Hilbert theory of the library).                                           *)
(*                                                                           *)
(* Setting (FLT/ltgalois.ml, FLT/ltlift.ml): L is a number field, Galois     *)
(* over its prime subfield Q0 = subfield_generated L {}, G = galois_group    *)
(* (Q0,L) I, and e is a group isomorphism from G onto GL2(F3) =              *)
(* general_linear_group(integer_mod_ring 3). H = lt_quat_h L e, K6 =         *)
(* subfield_generated L (fixed_field L H), and (N,a,b) = lt_lift_trace_seed  *)
(* L e H: a w and b w are the trace and the determinant of lt_lift_of(e s),  *)
(* s = lt_seed_frob L H w, in zsqrtd_ring(--(&2)), whose zero and one are    *)
(* the pairs (&0,&0) and (&1,&0). The hypothesis lt_det_dictionary_row L e   *)
(* of the pinning theorem is not needed and not assumed in this file.        *)
(*                                                                           *)
(* A1 The group. LT_DIHEDRAL_GALOIS_GROUP: H is a normal subgroup of G with  *)
(*    8 elements and e maps it onto the quaternion group of SL2(F3), the set *)
(*    of the x with x^4 = 1 (Library/linear_groups_mod_3.ml). Exactly one g0 *)
(*    in H has e g0 = ring_mat2 (&0) (&2) (&1) (&0), the matrix with the     *)
(*    rows (0,2) and (1,0); it has order 4, C = group_carrier                *)
(*    (subgroup_generated G {g0}) = {I, g0, g0^2, g0^3} has 4 elements and   *)
(*    lies in H, e(g0^2) = ring_mat2 (&2) (&0) (&0) (&2) (minus the          *)
(*    identity), and every s in H outside C has order 4, s^2 = g0^2 and s g0 *)
(*    s^-1 = g0^-1. The parts are LTDG_QUAT_H, LTDG_QUAT_H_GENERATOR and     *)
(*    LTDG_CYCLIC_SUBGROUP; LTDG_OUTSIDE adds: there is an s in H outside C, *)
(*    the product of two such elements lies in C, and conjugation by one of  *)
(*    them inverts every element of C. In the theorems below g0 is a         *)
(*    variable with the two hypotheses g0 IN H and e g0 = ring_mat2 (&0)     *)
(*    (&2) (&1) (&0).                                                        *)
(* A2 The fields. M = subfield_generated L (fixed_field L C).                *)
(*    LT_DIHEDRAL_GALOIS_FIELDS: K6 and M are number fields, K6 inside M     *)
(*    inside L (the inclusions are ring homomorphisms), extension_degree     *)
(*    (K6,M) I = 2, L is Galois over M with galois_group(M,L) I =            *)
(*    subgroup_generated G {g0}, cyclic and abelian with 4 elements.         *)
(* A3 The character. LT_DIHEDRAL_GALOIS_CHARACTER: there is a homomorphism   *)
(*    theta from galois_group(M,L) I to unit_group complex_ring with theta   *)
(*    g0 = ii; every such theta is injective (group_monomorphism),           *)
(*    theta(g0^2) = --Cx(&1), theta s pow 4 = Cx(&1) on C, theta(s c s^-1) = *)
(*    inv(theta c) for s in H outside C and c in C (so theta is not fixed by *)
(*    the conjugation of M over K6: theta(s g0 s^-1) is not theta g0), and   *)
(*    for s in H the determinant of lt_lift_of(e s) is (&1,&0), its trace is *)
(*    (&0,&0) if s is not in C and lt_iota of its trace is theta s +         *)
(*    inv(theta s) if s is in C. In the theorems below theta is a variable   *)
(*    with the two hypotheses group_homomorphism (galois_group(M,L)          *)
(*    I,unit_group complex_ring) theta and theta g0 = ii.                    *)
(* A4 The table. LT_DIHEDRAL_GALOIS_TABLE: there is a finite set t of primes *)
(*    of K6 such that for every nonzero prime w of the integers of K6        *)
(*    outside t: b w = (&1,&0); theta is unramified (artin_unramified_at) at *)
(*    every prime of M over w; for two different primes P1, P2 of M over w,  *)
(*    lt_iota(a w) and lt_iota(b w) are the sum and the product of           *)
(*    artin_local_value (M,L) I theta at P1 and P2; and if only one prime P  *)
(*    of M lies over w, its residue degree over w is 2, a w = (&0,&0) and    *)
(*    lt_iota(b w) = --(artin_local_value (M,L) I theta P). "P over w" is P  *)
(*    INTER ring_carrier(ring_of_integers K6) = w, as in lt_prime_over; the  *)
(*    splitting is stated through the primes over w as said; the residue     *)
(*    degree is residue_degree (ring_of_integers K6,ring_of_integers M) I P  *)
(*    of ANT/prime_split.ml.                                                 *)
(* A5 LT_DIHEDRAL_GALOIS_SPLIT_PRIME: outside every finite set there is a    *)
(*    nonzero prime w of K6 with two different primes P1, P2 of M over it at *)
(*    which theta is unramified and its values artin_local_value (M,L) I     *)
(*    theta are different.                                                   *)
(* A6 LT_DIHEDRAL_GALOIS_DET: b w = (&1,&0) outside a finite set (no g0, no  *)
(*    theta).                                                                *)
(* LT_DIHEDRAL_GALOIS collects A2, A4 and A5 for some M and theta.           *)
(*                                                                           *)
(* The route. A1 is computation with the 2 x 2 matrices over F3              *)
(* (RING_MAT2_MOD_3_TAC), carried to G by the isomorphism e; the description *)
(* of H by lt_p16 agrees with the library's quaternion group (LTDG_Q8_SETS,  *)
(* from LT_G4_Q8_EXPLICIT of FLT/ltresidual.ml). A2 is the Galois            *)
(* correspondence (Library/galois.ml: GALOIS_GROUP_FIXED_FIELD,              *)
(* GALOIS_GROUP_INTERMEDIATE_SUBGROUP_GENERATED,                             *)
(* GALOIS_CORRESPONDENCE_DEGREE) in LTDG_TOWER and                           *)
(* LT_DIHEDRAL_GALOIS_FIELDS. A3: a homomorphism from a cyclic subgroup is   *)
(* given by the image of the generator (LTDG_CYCLIC_SUBGROUP_HOMOMORPHISM),  *)
(* and the traces and determinants are those of LT_SECTION_TRACE_EXPLICIT    *)
(* and LT_SECTION_DET (FLT/ltlift.ml), in LTDG_LIFT_TRACE. A4: for a prime   *)
(* Q of L over an unramified rational prime, with w and P the primes of K6   *)
(* and M under Q, lt_seed_frob L H w is conjugate under H to fq =            *)
(* frobenius_element (K6,L) I (ring_of_integers L) Q (LTDG_SEED_FROBENIUS,   *)
(* from LT_G4_DEGD and LT_G4_FROB_IN of FLT/ltresidual.ml, LTCC_REL_DEG of   *)
(* FLT/ltcentralchar.ml and NUMBER_FIELD_FROBENIUS_ELEMENT_INTERMEDIATE of   *)
(* ANT/decomposition_field.ml); the Frobenius element of Q over M is fq^f, f *)
(* the residue degree of P over w, which is the order of fq modulo C         *)
(* (NUMBER_FIELD_INTERMEDIATE_FROBENIUS_ORDER): 1 if fq is in C and 2 if     *)
(* not, when fq^2 = g0^2; the trace and the determinant of the lift do not   *)
(* change under conjugation (LT_G4_HOM_CONJ_TRACE of FLT/ltresidual.ml);     *)
(* all this in LTDG_LOCAL. Two primes of L over w are conjugate under H      *)
(* (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE); if they lie over different primes *)
(* of M they are not conjugate under C                                       *)
(* (NUMBER_FIELD_PRIME_IDEALS_INTERMEDIATE_CONJUGATE of                      *)
(* ANT/decomposition_field.ml), so fq is in C (as H is the                   *)
(* union of C and one coset) and the two Frobenius elements are inverse to   *)
(* each other; if only one prime of M lies over w, its residue degree is 2   *)
(* by NUMBER_FIELD_FUNDAMENTAL_IDENTITY (LTDG_TABLE_AT). The exceptional set *)
(* consists of the primes of K6 over the rational primes of a finite set     *)
(* outside of which L is unramified (LTDG_EXCEPTIONAL_SET, from              *)
(* LT_G5_UNRAMIFIED_COFINITE of FLT/ltresidual.ml). A5: a rational prime     *)
(* outside a finite set whose Frobenius elements are conjugates of powers    *)
(* g0^n with n odd (NUMBER_FIELD_FROBENIUS_PRIME_EXISTS,                     *)
(* FLT/frobdensity.ml); at a conjugate prime Q of L the Frobenius element    *)
(* is g0^n, the prime w under Q splits in M by the fundamental identity, and *)
(* the two values are ii^n and its inverse.                                  *)
(*                                                                           *)
(* The first section has general lemmas: an element of order 4               *)
(* (LTDG_GROUP_ELEMENT_ORDER_EQ_4) and homomorphisms from cyclic subgroups   *)
(* (LTDG_CYCLIC_SUBGROUP_HOMOMORPHISM), both corollaries of theorems of      *)
(* Library/grouptheory.ml; a prime over an intermediate field                *)
(* (LTDG_PRIME_OVER_INCLUSION), the value of artin_local_value at an         *)
(* unramified prime of an abelian extension                                  *)
(* (LTDG_ARTIN_LOCAL_VALUE_UNRAMIFIED) and the unramified primes of a        *)
(* subfield (LTDG_EXCEPTIONAL_SET).                                          *)
(*                                                                           *)
(* The file needs FLT/ltcentralchar.ml (with it FLT/ltresidual.ml,           *)
(* FLT/ltgalois.ml, FLT/ltlift.ml, FLT/frobdensity.ml and the ANT files),    *)
(* Library/linear_groups_mod_3.ml and FLT/artinabelian.ml                    *)
(* (artin_local_value), in this order. FLT/artinabelian.ml leaves            *)
(* type_invention_error set to true, and the files of FLT/ltcentralchar.ml   *)
(* do not all load with the flag set (Library/rstc.ml); so the flag is       *)
(* switched off for the needs lines, whatever was loaded before, and put     *)
(* back to its value on entry after them. The file sets its own numeral      *)
(* priorities after the needs lines and restores the interface at the end.   *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 34 theorems of this file are kept.  *)

let ltdihedralgalois_saved_tie = !type_invention_error;;
type_invention_error := false;;

needs "FLT/ltcentralchar.ml";;
needs "Library/linear_groups_mod_3.ml";;
needs "FLT/artinabelian.ml";;

type_invention_error := ltdihedralgalois_saved_tie;;

let ltdihedralgalois_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: groups.                                                   *)
(* ------------------------------------------------------------------------- *)

let LTDG_GROUP_ELEMENT_ORDER_EQ_4 = prove
 (`!G (x:A).
        x IN group_carrier G
        ==> (group_element_order G x = 4 <=>
             group_pow G x 4 = group_id G /\
             ~(group_pow G x 2 = group_id G))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `2`; `1`]
    GROUP_ELEMENT_ORDER_UNIQUE_PRIMEPOW) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

(* A homomorphism from the cyclic subgroup of x with x |-> y exists if the   *)
(* order of y divides that of x (Library/grouptheory.ml: the equivalence).   *)

let LTDG_CYCLIC_SUBGROUP_HOMOMORPHISM = prove
 (`!(G:A group) (G':B group) x y.
        x IN group_carrier G /\ y IN group_carrier G' /\
        group_element_order G' y divides group_element_order G x
        ==> ?f. group_homomorphism(subgroup_generated G {x},G') f /\
                f x = y`,
  SIMP_TAC[CYCLIC_SUBGROUP_HOMOMORPHISM_EXISTS_EQ]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: primes and Frobenius elements over an intermediate field. *)
(* ------------------------------------------------------------------------- *)

(* In an abelian extension, at a prime P of k below a prime Q with           *)
(* ramification index 1, psi is unramified and artin_local_value is psi of   *)
(* the Frobenius element at Q (whichever prime above P was chosen).          *)

let LTDG_ARTIN_LOCAL_VALUE_UNRAMIFIED = prove
 (`!(h:A->B) k l (psi:(B->B)->complex) P Q.
        number_field l /\ galois_extension(k,l) h /\
        abelian_group(galois_group(k,l) h) /\
        psi I = Cx(&1) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        ramification_index (ring_of_integers k,ring_of_integers l) h Q = 1
        ==> artin_unramified_at (k,l) h psi P /\
            artin_local_value (k,l) h psi P =
            psi(frobenius_element (k,l) h (ring_of_integers l) Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
  REWRITE_TAC[artin_local_value] THEN
  REWRITE_TAC[artin_unramified_at] THEN
  ABBREV_TAC
   `Q' = @Q:B->bool. prime_ideal (ring_of_integers l) Q /\
                     IMAGE (h:A->B) P SUBSET Q` THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) (Q':B->bool) /\
    IMAGE (h:A->B) P SUBSET Q'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q'" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                 `Q:B->bool`; `Q':B->bool`]
    NUMBER_FIELD_ABELIAN_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                 `Q:B->bool`]
    NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[IN_SING] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* The exceptional set: outside a finite set of primes of a subfield, the    *)
(* rational prime under a prime is unramified in L.                          *)

let LTDG_EXCEPTIONAL_SET = prove
 (`!(L:B ring) s.
        number_field L
        ==> ?t. FINITE t /\
                !w. prime_ideal (ring_of_integers(subfield_generated L s)) w /\
                    ~(w = {ring_0 L}) /\ ~(w IN t)
                    ==> ?l. prime l /\ ring_of_num L l IN w /\
                            !Q. prime_ideal (ring_of_integers L) Q /\
                                ring_of_num L l IN Q
                                ==> ramification_index
                                      (integer_ring,ring_of_integers L)
                                      (ring_of_int L) Q = 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t0:num->bool` STRIP_ASSUME_TAC o
    MATCH_MP LT_G5_UNRAMIFIED_COFINITE) THEN
  SUBGOAL_THEN `number_field(subfield_generated (L:B ring) s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\l. {w | prime_ideal
                             (ring_of_integers(subfield_generated L s)) w /\
                           ring_of_num (subfield_generated (L:B ring) s) l
                           IN w})
                  {l | l IN t0 /\ prime l})` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FINITE_RESTRICT;
                 FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (L:B ring) s`; `w:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
   `(?!x:num. P x) ==> ?x. P x`)) THEN
  REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num` o
    GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED]);;

(* A prime of the upper field lies over p iff it contains p (inclusions).    *)

let LTDG_PRIME_OVER_INCLUSION = prove
 (`!(k:A ring) l p P.
        field k /\ number_field l /\ ring_homomorphism(k,l) I /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P
        ==> (P INTER ring_carrier(ring_of_integers k) = p <=> p SUBSET P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `I:A->A`; `p:A->bool`;
                 `P:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[IMAGE_I; I_THM] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The quaternion group of SL2(Z/3), by computation: the description of it   *)
(* by lt_p16 agrees with the library's; its elements outside the cyclic      *)
(* subgroup generated by m = [0 2; 1 0] have square -1, trace 0 and          *)
(* conjugate m to its inverse m^3 = [0 1; 2 0], and the product of two of    *)
(* them lies in the cyclic subgroup (the case a = m of the theorems of       *)
(* Library/linear_groups_mod_3.ml for an element a of the quaternion group). *)
(* ------------------------------------------------------------------------- *)

let LTDG_Q8_SETS = prove
 (`!x:int^2^2.
        x IN IMAGE (ring_matrix_map lt_red) lt_p16 /\
        ring_matrix_det (integer_mod_ring 3) x = &1 <=>
        x IN {x | x IN group_carrier
                         (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))}`,
  GEN_TAC THEN
  REWRITE_TAC[LT_G4_Q8_EXPLICIT; SL2_MOD_3_QUATERNION_ELEMENTS] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC TAUT);;

(* The eight elements of the quaternion group.                               *)

let LTDG_Q8_CASES = prove
 (`!x:int^2^2.
        x IN {x | x IN group_carrier
                         (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))}
        ==> x = ring_mat2 (&1) (&0) (&0) (&1) \/
            x = ring_mat2 (&0) (&2) (&1) (&0) \/
            x = ring_mat2 (&2) (&0) (&0) (&2) \/
            x = ring_mat2 (&0) (&1) (&2) (&0) \/
            ring_matrix_mul (integer_mod_ring 3) x x =
            ring_mat2 (&2) (&0) (&0) (&2) /\
            ring_matrix_mul (integer_mod_ring 3) x
              (ring_mat2 (&0) (&2) (&1) (&0)) =
            ring_matrix_mul (integer_mod_ring 3)
              (ring_mat2 (&0) (&1) (&2) (&0)) x /\
            ring_matrix_trace (integer_mod_ring 3) x = &0 /\
            ~(x = ring_mat2 (&1) (&0) (&0) (&1)) /\
            ~(x = ring_mat2 (&2) (&0) (&0) (&2))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ring_mat2 (&0) (&2) (&1) (&0):int^2^2`; `x:int^2^2`]
    SL2_MOD_3_QUATERNION_COMMUTE_OR_INVERT) THEN
  MP_TAC(SPEC `x:int^2^2` SL2_MOD_3_QUATERNION_NONCENTRAL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS] THEN
  CONV_TAC(DEPTH_CONV RING_MAT2_MOD_3_CONV) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC TAUT);;

(* The product of two elements outside the cyclic subgroup lies in it.       *)

let LTDG_Q8_OUTSIDE_MUL = prove
 (`!x y:int^2^2.
        x IN {x | x IN group_carrier
                         (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        y IN {x | x IN group_carrier
                         (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        ~(x IN {ring_mat2 (&1) (&0) (&0) (&1), ring_mat2 (&0) (&2) (&1) (&0),
                ring_mat2 (&2) (&0) (&0) (&2),
                ring_mat2 (&0) (&1) (&2) (&0)}) /\
        ~(y IN {ring_mat2 (&1) (&0) (&0) (&1), ring_mat2 (&0) (&2) (&1) (&0),
                ring_mat2 (&2) (&0) (&0) (&2),
                ring_mat2 (&0) (&1) (&2) (&0)})
        ==> ring_matrix_mul (integer_mod_ring 3) x y IN
            {ring_mat2 (&1) (&0) (&0) (&1), ring_mat2 (&0) (&2) (&1) (&0),
             ring_mat2 (&2) (&0) (&0) (&2), ring_mat2 (&0) (&1) (&2) (&0)}`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`ring_mat2 (&0) (&2) (&1) (&0):int^2^2`; `x:int^2^2`;
                `y:int^2^2`] SL2_MOD_3_QUATERNION_OUTSIDE_CYCLIC_MUL) THEN
  CONV_TAC(DEPTH_CONV RING_MAT2_MOD_3_CONV) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_REDUCE_CONV THEN
  MATCH_MP_TAC(TAUT `p ==> (p /\ q ==> r) ==> (q ==> r)`) THEN
  REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS; IN_INSERT; RING_MAT2_EQ] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The powers of m = [0 2; 1 0], the traces of m and m^3, and two elements   *)
(* of the quaternion group: m and [1 1; 1 2].                                *)

let LTDG_M_POWERS = prove
 (`ring_matrix_mul (integer_mod_ring 3)
     (ring_mat2 (&0) (&2) (&1) (&0)) (ring_mat2 (&0) (&2) (&1) (&0)) =
   ring_mat2 (&2) (&0) (&0) (&2) /\
   ring_matrix_mul (integer_mod_ring 3)
     (ring_mat2 (&0) (&2) (&1) (&0)) (ring_mat2 (&2) (&0) (&0) (&2)) =
   ring_mat2 (&0) (&1) (&2) (&0) /\
   ring_matrix_mul (integer_mod_ring 3)
     (ring_mat2 (&0) (&2) (&1) (&0)) (ring_mat2 (&0) (&1) (&2) (&0)) =
   ring_mat2 (&1) (&0) (&0) (&1) /\
   ring_matrix_mul (integer_mod_ring 3)
     (ring_mat2 (&2) (&0) (&0) (&2)) (ring_mat2 (&2) (&0) (&0) (&2)) =
   ring_mat2 (&1) (&0) (&0) (&1) /\
   ring_matrix_trace (integer_mod_ring 3) (ring_mat2 (&0) (&2) (&1) (&0)) =
   &0 /\
   ring_matrix_trace (integer_mod_ring 3) (ring_mat2 (&0) (&1) (&2) (&0)) =
   &0 /\
   ring_mat2 (&0) (&2) (&1) (&0) IN
   {x | x IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
        group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
        group_id (special_linear_group(integer_mod_ring 3))} /\
   ring_mat2 (&1) (&1) (&1) (&2) IN
   {x | x IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
        group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
        group_id (special_linear_group(integer_mod_ring 3))}`,
  REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS] THEN RING_MAT2_MOD_3_TAC);;

(* ------------------------------------------------------------------------- *)
(* A1: the quaternion group H = lt_quat_h L e and its cyclic subgroup C.     *)
(* ------------------------------------------------------------------------- *)

let LTDG_ISOMORPHISM_FACTS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e
        ==> group_homomorphism
              (galois_group(subfield_generated L {},L) I,
               general_linear_group(integer_mod_ring 3)) e /\
            (!x. x IN group_carrier(galois_group(subfield_generated L {},L) I)
                 ==> e x IN
                     group_carrier
                       (general_linear_group(integer_mod_ring 3))) /\
            (!y. y IN group_carrier(general_linear_group(integer_mod_ring 3))
                 ==> ?x. x IN group_carrier
                               (galois_group(subfield_generated L {},L) I) /\
                         e x = y) /\
            (!x y. x IN group_carrier
                          (galois_group(subfield_generated L {},L) I) /\
                   y IN group_carrier
                          (galois_group(subfield_generated L {},L) I) /\
                   e x = e y
                   ==> x = y) /\
            (!x y. x IN group_carrier
                          (galois_group(subfield_generated L {},L) I) /\
                   y IN group_carrier
                          (galois_group(subfield_generated L {},L) I)
                   ==> e(group_mul
                           (galois_group(subfield_generated L {},L) I) x y) =
                       ring_matrix_mul (integer_mod_ring 3) (e x) (e y)) /\
            e(group_id(galois_group(subfield_generated L {},L) I)) =
            ring_mat2 (&1) (&0) (&0) (&1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "img") ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "img" (fun th -> REWRITE_TAC[GSYM th]) THEN
    SIMP_TAC[FUN_IN_IMAGE];
    USE_THEN "img" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP); LT_GL2_F3_ID]]);;

(* The consequences of the isomorphism e as labelled assumptions.            *)

let LTDG_ISO_TAC =
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP LTDG_ISOMORPHISM_FACTS th) in
    EVERY(map2 LABEL_TAC ["hom"; "into"; "onto"; "inj"; "mul"; "id"] ths));;

(* An instance of a labelled assumption of the form "!x.. p ==> q": p is     *)
(* proved from the assumptions and q is put in front of the goal. (After     *)
(* MP_TAC of the instance, ASM_REWRITE_TAC would rewrite the instance to T   *)
(* with the assumption itself.)                                              *)

let LTDG_USE_TAC lab tms =
  USE_THEN lab (MP_TAC o SPECL tms) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

(* Membership in H in terms of e and the quaternion group of the library.    *)

let LTDG_IN_QUAT_H = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g.
        g IN lt_quat_h L e <=>
        g IN group_carrier(galois_group(subfield_generated L {},L) I) /\
        e g IN
        {x | x IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
             group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
             group_id (special_linear_group(integer_mod_ring 3))}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM LTDG_Q8_SETS] THEN
  REWRITE_TAC[lt_quat_h; lt_sylow_h; lt_det_ker; IN_INTER; IN_ELIM_THM;
              IN_IMAGE; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[]);;

(* H is a normal subgroup, e maps it onto the quaternion group, and it has 8 *)
(* elements.                                                                 *)

let LTDG_QUAT_H = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e
        ==> lt_quat_h L e normal_subgroup_of
            galois_group(subfield_generated L {},L) I /\
            IMAGE e (lt_quat_h L e) =
            {x | x IN group_carrier
                        (special_linear_group(integer_mod_ring 3)) /\
                 group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                 group_id (special_linear_group(integer_mod_ring 3))} /\
            lt_quat_h L e HAS_SIZE 8`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LTDG_ISO_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN
    ASM_SIMP_TAC[LT_G4_QUAT_H_SUBGROUP; SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN
    USE_THEN "hom" (MATCH_MP_TAC o MATCH_MP LT_G4_QUAT_H_NORMAL) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[EXTENSION; IN_IMAGE; LTDG_IN_QUAT_H] THEN
    X_GEN_TAC `y:int^2^2` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:int^2^2) IN group_carrier(general_linear_group(integer_mod_ring 3))`
    MP_TAC THENL
     [POP_ASSUM MP_TAC THEN
      REWRITE_TAC[IN_ELIM_THM; SPECIAL_LINEAR_GROUP;
                  GENERAL_LINEAR_GROUP] THEN
      SIMP_TAC[RING_UNIT_1];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "onto" (MP_TAC o C MATCH_MP th)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B->B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MP_TAC SL2_MOD_3_QUATERNION_HAS_SIZE THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HAS_SIZE_IMAGE_INJ_EQ THEN
    REWRITE_TAC[LTDG_IN_QUAT_H] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The element g0 of H with e g0 = [0 2; 1 0].                               *)

let LTDG_QUAT_H_GENERATOR = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e
        ==> ?g0. g0 IN lt_quat_h L e /\
                 e g0 = ring_mat2 (&0) (&2) (&1) (&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP LTDG_QUAT_H) THEN
  REWRITE_TAC[EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_mat2 (&0) (&2) (&1) (&0):int^2^2`) THEN
  REWRITE_TAC[LTDG_M_POWERS; IN_IMAGE] THEN MESON_TAC[]);;

(* The powers of the generator.                                              *)

let LTDG_GENERATOR_POWERS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0.
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0)
        ==> g0 IN group_carrier(galois_group(subfield_generated L {},L) I) /\
            e(group_pow (galois_group(subfield_generated L {},L) I) g0 2) =
            ring_mat2 (&2) (&0) (&0) (&2) /\
            e(group_pow (galois_group(subfield_generated L {},L) I) g0 3) =
            ring_mat2 (&0) (&1) (&2) (&0) /\
            group_pow (galois_group(subfield_generated L {},L) I) g0 4 =
            group_id (galois_group(subfield_generated L {},L) I) /\
            group_element_order
              (galois_group(subfield_generated L {},L) I) g0 = 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LTDG_ISO_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  SUBGOAL_THEN `(g0:B->B) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(g0:B->B) IN lt_quat_h L (e:(B->B)->int^2^2)` THEN
    ASM_SIMP_TAC[LTDG_IN_QUAT_H];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (e:(B->B)->int^2^2) (group_pow G g0 n) =
        group_pow (general_linear_group(integer_mod_ring 3))
                  (ring_mat2 (&0) (&2) (&1) (&0)) n`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    USE_THEN "hom" (MP_TAC o SPECL [`g0:B->B`; `n:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (g0:B->B) 4 = group_id G`
  ASSUME_TAC THENL
   [USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID] THEN RING_MAT2_MOD_3_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LTDG_GROUP_ELEMENT_ORDER_EQ_4] THEN
  REPEAT CONJ_TAC THENL
   [RING_MAT2_MOD_3_TAC;
    RING_MAT2_MOD_3_TAC;
    DISCH_THEN(MP_TAC o AP_TERM `e:(B->B)->int^2^2`) THEN
    ASM_REWRITE_TAC[] THEN RING_MAT2_MOD_3_TAC]);;

(* The cyclic subgroup C generated by g0: its elements, and the elements of  *)
(* H outside it.                                                             *)

let LTDG_IN_CYCLIC_SUBGROUP = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0.
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0)
        ==> (!s. s IN group_carrier
                       (subgroup_generated
                         (galois_group(subfield_generated L {},L) I) {g0})
                 ==> s IN group_carrier
                            (galois_group(subfield_generated L {},L) I) /\
                     e s IN {ring_mat2 (&1) (&0) (&0) (&1),
                             ring_mat2 (&0) (&2) (&1) (&0),
                             ring_mat2 (&2) (&0) (&0) (&2),
                             ring_mat2 (&0) (&1) (&2) (&0)}) /\
            (!s. s IN group_carrier
                       (galois_group(subfield_generated L {},L) I) /\
                 e s IN {ring_mat2 (&1) (&0) (&0) (&1),
                         ring_mat2 (&0) (&2) (&1) (&0),
                         ring_mat2 (&2) (&0) (&0) (&2),
                         ring_mat2 (&0) (&1) (&2) (&0)}
                 ==> s IN group_carrier
                            (subgroup_generated
                              (galois_group(subfield_generated L {},L) I)
                              {g0}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_GENERATOR_POWERS) THEN
  ASM_REWRITE_TAC[] THEN LTDG_ISO_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `g0:B->B`]
    FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
  ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  REWRITE_TAC[ARITH_RULE `n < 4 <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3`] THEN
  REWRITE_TAC[RIGHT_OR_DISTRIB; EXISTS_OR_THM; UNWIND_THM2] THEN
  CONJ_TAC THEN X_GEN_TAC `s:B->B` THENL
   [DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_POW_1] THEN
    ASM_REWRITE_TAC[group_pow];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)) THENL
     [DISJ1_TAC; DISJ2_TAC THEN DISJ1_TAC;
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC;
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_POW_1] THEN
    ASM_REWRITE_TAC[group_pow]]);;

(* g0 has order 4, C = {I, g0, g0^2, g0^3} has 4 elements and lies in H,     *)
(* e(g0^2) is minus the identity; the elements of H outside C have order 4   *)
(* and square g0^2, and they conjugate g0 to its inverse.                    *)

let LTDG_CYCLIC_SUBGROUP = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0.
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0)
        ==> group_element_order
              (galois_group(subfield_generated L {},L) I) g0 = 4 /\
            group_carrier
              (subgroup_generated
                (galois_group(subfield_generated L {},L) I) {g0}) =
            {I, g0,
             group_pow (galois_group(subfield_generated L {},L) I) g0 2,
             group_pow (galois_group(subfield_generated L {},L) I) g0 3} /\
            group_carrier
              (subgroup_generated
                (galois_group(subfield_generated L {},L) I) {g0})
            HAS_SIZE 4 /\
            group_carrier
              (subgroup_generated
                (galois_group(subfield_generated L {},L) I) {g0})
            SUBSET lt_quat_h L e /\
            e(group_pow (galois_group(subfield_generated L {},L) I) g0 2) =
            ring_mat2 (&2) (&0) (&0) (&2) /\
            (!s. s IN lt_quat_h L e /\
                 ~(s IN group_carrier
                         (subgroup_generated
                           (galois_group(subfield_generated L {},L) I)
                           {g0}))
                 ==> group_element_order
                       (galois_group(subfield_generated L {},L) I) s = 4 /\
                     group_pow
                       (galois_group(subfield_generated L {},L) I) s 2 =
                     group_pow
                       (galois_group(subfield_generated L {},L) I) g0 2 /\
                     group_conjugation
                       (galois_group(subfield_generated L {},L) I) s g0 =
                     group_inv
                       (galois_group(subfield_generated L {},L) I) g0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_GENERATOR_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_IN_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inC") THEN
  LTDG_ISO_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  ABBREV_TAC `C = group_carrier(subgroup_generated G {g0:B->B})` THEN
  SUBGOAL_THEN `FINITE(C:(B->B)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN
    ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER; ARITH_EQ];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:(B->B)group`; `g0:B->B`]
      FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    GEN_TAC THEN
    REWRITE_TAC[ARITH_RULE `n < 4 <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3`] THEN
    REWRITE_TAC[RIGHT_OR_DISTRIB; EXISTS_OR_THM; UNWIND_THM2] THEN
    ASM_SIMP_TAC[GROUP_POW_1] THEN REWRITE_TAC[group_pow] THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP];
    ASM_REWRITE_TAC[HAS_SIZE] THEN
    MP_TAC(ISPECL [`G:(B->B)group`; `g0:B->B`]
      CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[];
    EXPAND_TAC "C" THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN
    USE_THEN "hom" MP_TAC THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[LT_G4_QUAT_H_SUBGROUP];
    ALL_TAC] THEN
  X_GEN_TAC `s:B->B` THEN
  REWRITE_TAC[LTDG_IN_QUAT_H] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  USE_THEN "inC" (MP_TAC o MATCH_MP MONO_NOT o SPEC `s:B->B` o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `(e:(B->B)->int^2^2) s` LTDG_Q8_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_pow G (s:B->B) 2 = group_pow G g0 2`
  ASSUME_TAC THENL
   [USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW] THEN
    MP_TAC(ISPECL [`G:(B->B)group`; `s:B->B`] GROUP_POW_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LTDG_GROUP_ELEMENT_ORDER_EQ_4] THEN REPEAT CONJ_TAC THENL
   [SUBST1_TAC(ARITH_RULE `4 = 2 * 2`) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW] THEN
    ASM_SIMP_TAC[GROUP_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o AP_TERM `e:(B->B)->int^2^2`) THEN
    ASM_REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[];
    SUBGOAL_THEN `group_inv G (g0:B->B) = group_pow G g0 3`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_LINV_EQ; GROUP_POW] THEN
      SUBGOAL_THEN
       `group_mul G (g0:B->B) (group_pow G g0 3) = group_pow G g0 (1 + 3)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1];
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[group_conjugation] THEN
    MP_TAC(ISPECL [`G:(B->B)group`; `s:B->B`; `g0:B->B`;
                   `group_pow G (g0:B->B) 3`]
     (GROUP_RULE
       `!G s g c:A.
          group_mul G s (group_mul G g (group_inv G s)) = c <=>
          group_mul G s g = group_mul G c s`)) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN(K ALL_TAC) THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_MUL]]);;

(* The elements of H outside C: there is one, the product of two of them     *)
(* lies in C, and conjugation by one of them inverts the elements of C.      *)

let LTDG_OUTSIDE = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0.
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0)
        ==> (?h. h IN lt_quat_h L e /\
                 ~(h IN group_carrier
                         (subgroup_generated
                           (galois_group(subfield_generated L {},L) I)
                           {g0}))) /\
            (!s t. s IN lt_quat_h L e /\ t IN lt_quat_h L e /\
                   ~(s IN group_carrier
                           (subgroup_generated
                             (galois_group(subfield_generated L {},L) I)
                             {g0})) /\
                   ~(t IN group_carrier
                           (subgroup_generated
                             (galois_group(subfield_generated L {},L) I)
                             {g0}))
                   ==> group_mul
                         (galois_group(subfield_generated L {},L) I) s t IN
                       group_carrier
                         (subgroup_generated
                           (galois_group(subfield_generated L {},L) I)
                           {g0})) /\
            (!s c. s IN lt_quat_h L e /\
                   ~(s IN group_carrier
                           (subgroup_generated
                             (galois_group(subfield_generated L {},L) I)
                             {g0})) /\
                   c IN group_carrier
                         (subgroup_generated
                           (galois_group(subfield_generated L {},L) I)
                           {g0})
                   ==> group_conjugation
                         (galois_group(subfield_generated L {},L) I) s c =
                       group_inv
                         (galois_group(subfield_generated L {},L) I) c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hyp ->
    LABEL_TAC "out" (last(CONJUNCTS(MATCH_MP LTDG_CYCLIC_SUBGROUP hyp))) THEN
    LABEL_TAC "inC" (MATCH_MP LTDG_IN_CYCLIC_SUBGROUP hyp) THEN
    STRIP_ASSUME_TAC(MATCH_MP LTDG_GENERATOR_POWERS hyp) THEN
    LABEL_TAC "img"
     (CONJUNCT1(CONJUNCT2(MATCH_MP LTDG_QUAT_H (CONJUNCT1 hyp)))) THEN
    STRIP_ASSUME_TAC hyp) THEN
  LTDG_ISO_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "img" (MP_TAC o SPEC `ring_mat2 (&1) (&1) (&1) (&2):int^2^2` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[LTDG_M_POWERS; IN_IMAGE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      USE_THEN "inC" (MP_TAC o C MATCH_MP th o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:B->B`; `t:B->B`] THEN
    REWRITE_TAC[LTDG_IN_QUAT_H] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "inC" (fun th ->
      MP_TAC(MATCH_MP MONO_NOT (SPEC `t:B->B` (CONJUNCT2 th))) THEN
      MP_TAC(MATCH_MP MONO_NOT (SPEC `s:B->B` (CONJUNCT2 th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "inC" (MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MATCH_MP_TAC LTDG_Q8_OUTSIDE_MUL THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:B->B`; `c:B->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:B->B) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:B->B) IN lt_quat_h L (e:(B->B)->int^2^2)` THEN
      REWRITE_TAC[LTDG_IN_QUAT_H] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:(B->B)group`; `g0:B->B`]
      FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
    ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER; ARITH_EQ] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC
       `(c:B->B) IN group_carrier(subgroup_generated G {g0})` THEN
      REWRITE_TAC[th; IN_ELIM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (SUBST1_TAC o CONJUNCT2)) THEN
    MP_TAC(ISPECL [`G:(B->B)group`; `G:(B->B)group`;
                   `group_conjugation G (s:B->B)`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION] THEN
    DISCH_THEN(K ALL_TAC) THEN
    USE_THEN "out" (MP_TAC o SPEC `s:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[GROUP_INV_POW]]);;

(* ------------------------------------------------------------------------- *)
(* A2: the fields K6 (fixed by H) and M (fixed by C) inside L.               *)
(* ------------------------------------------------------------------------- *)

(* The theorems with let-bindings are used through LTDG_UNLET.               *)

let LTDG_UNLET = CONV_RULE(TOP_DEPTH_CONV let_CONV);;

(* The tower K6 inside M inside L: the fixed fields are subfields, K6 and M  *)
(* are number fields, the inclusions are homomorphisms, L is Galois over     *)
(* both, and the Galois groups are H and C (a technical lemma; the theorems  *)
(* below take its conjuncts by number).                                      *)

let LTDG_TOWER = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0.
     let Q0 = subfield_generated L {} in
     let G = galois_group(Q0,L) I in
     let H = lt_quat_h L e in
     let C = group_carrier(subgroup_generated G {g0}) in
     let K6 = subfield_generated L (fixed_field L H) in
     let M = subfield_generated L (fixed_field L C) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e /\
     g0 IN H /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0)
     ==> fixed_field L H subfield_of L /\
         fixed_field L C subfield_of L /\
         fixed_field L H SUBSET fixed_field L C /\
         ring_carrier K6 = fixed_field L H /\
         ring_carrier M = fixed_field L C /\
         field K6 /\ field M /\ number_field K6 /\ number_field M /\
         ring_homomorphism(K6,L) I /\ ring_homomorphism(M,L) I /\
         ring_homomorphism(K6,M) I /\
         galois_extension(K6,L) I /\ galois_extension(M,L) I /\
         finite_extension(K6,L) I /\
         group_carrier(galois_group(K6,L) I) = H /\
         group_carrier(galois_group(M,L) I) = C /\
         galois_group(K6,L) I = subgroup_generated G H /\
         galois_group(M,L) I = subgroup_generated G {g0}`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [number_field]) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
  LTDG_ISO_TAC THEN
  USE_THEN "hom" (ASSUME_TAC o MATCH_MP LT_G4_QUAT_H_SUBGROUP) THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  ABBREV_TAC `H = lt_quat_h (L:B ring) (e:(B->B)->int^2^2)` THEN
  ABBREV_TAC `C = group_carrier(subgroup_generated G {g0:B->B})` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(C:(B->B)->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated (L:B ring) {}) /\
    ring_homomorphism(subfield_generated L {},L) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `C:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `fixed_field (L:B ring) H`]
    NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `fixed_field (L:B ring) C`]
    NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `fixed_field (L:B ring) H`]
    GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `fixed_field (L:B ring) C`]
    GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `fixed_field (L:B ring) H SUBSET fixed_field L C`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`;
                   `subfield_generated (L:B ring) (fixed_field L H)`;
                   `L:B ring`; `fixed_field (L:B ring) C`]
      NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`subfield_generated (L:B ring) (fixed_field L H)`;
                   `L:B ring`; `I:B->B`] NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                   `L:B ring`; `fixed_field (L:B ring) H`]
      GALOIS_GROUP_INTERMEDIATE_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                   `L:B ring`; `fixed_field (L:B ring) C`]
      GALOIS_GROUP_INTERMEDIATE_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `group_carrier(subgroup_generated G {g0:B->B})`)) THEN
    REWRITE_TAC[SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED]]);;

(* The rings of integers of K6 and M as subsets of that of L.                *)

let LTDG_TOWER_INTEGERS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0.
     let Q0 = subfield_generated L {} in
     let G = galois_group(Q0,L) I in
     let H = lt_quat_h L e in
     let C = group_carrier(subgroup_generated G {g0}) in
     let K6 = subfield_generated L (fixed_field L H) in
     let M = subfield_generated L (fixed_field L C) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e /\
     g0 IN H /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0)
     ==> ring_carrier(ring_of_integers K6) =
         ring_carrier(ring_of_integers L) INTER fixed_field L H /\
         ring_carrier(ring_of_integers M) =
         ring_carrier(ring_of_integers L) INTER fixed_field L C /\
         ring_carrier(ring_of_integers K6) SUBSET
         ring_carrier(ring_of_integers M) /\
         ring_carrier(ring_of_integers M) SUBSET
         ring_carrier(ring_of_integers L)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [number_field]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_G4_QUAT_H_SUBGROUP o
    MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    (LTDG_UNLET LTDG_TOWER)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`; `L:B ring`;
                 `fixed_field (L:B ring) (lt_quat_h L (e:(B->B)->int^2^2))`]
    NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`; `L:B ring`;
                 `fixed_field (L:B ring)
                   (group_carrier
                     (subgroup_generated
                       (galois_group(subfield_generated (L:B ring) {},L) I)
                       {g0}))`]
    NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`; `L:B ring`;
                 `lt_quat_h (L:B ring) (e:(B->B)->int^2^2)`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`; `L:B ring`;
                 `group_carrier
                   (subgroup_generated
                     (galois_group(subfield_generated (L:B ring) {},L) I)
                     {g0:B->B})`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[INTER_SUBSET] THEN
  UNDISCH_TAC
   `fixed_field (L:B ring) (lt_quat_h L (e:(B->B)->int^2^2)) SUBSET
    fixed_field L
     (group_carrier
       (subgroup_generated
         (galois_group(subfield_generated L {},L) I) {g0}))` THEN
  SET_TAC[]);;

(* A2: K6 inside M inside L, M of degree 2 over K6, L Galois over M with the *)
(* cyclic group C of order 4.                                                *)

let LT_DIHEDRAL_GALOIS_FIELDS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0.
     let Q0 = subfield_generated L {} in
     let G = galois_group(Q0,L) I in
     let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
     let M = subfield_generated L
              (fixed_field L (group_carrier(subgroup_generated G {g0}))) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e /\
     g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0)
     ==> number_field K6 /\ number_field M /\
         ring_homomorphism(K6,M) I /\ ring_homomorphism(M,L) I /\
         ring_carrier K6 SUBSET ring_carrier M /\
         ring_carrier M SUBSET ring_carrier L /\
         extension_degree(K6,M) I = 2 /\
         galois_extension(M,L) I /\
         galois_group(M,L) I = subgroup_generated G {g0} /\
         group_carrier(galois_group(M,L) I) HAS_SIZE 4 /\
         cyclic_group(galois_group(M,L) I) /\
         abelian_group(galois_group(M,L) I)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    (LTDG_UNLET LTDG_TOWER)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP LTDG_QUAT_H) THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  ABBREV_TAC `H = lt_quat_h (L:B ring) (e:(B->B)->int^2^2)` THEN
  ABBREV_TAC `C = group_carrier(subgroup_generated G {g0:B->B})` THEN
  ABBREV_TAC `K6 = subfield_generated (L:B ring) (fixed_field L H)` THEN
  ABBREV_TAC `M = subfield_generated (L:B ring) (fixed_field L C)` THEN
  DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CYCLIC_GROUP_GENERATED; FIXED_FIELD_SUBSET] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `K6:B ring`; `L:B ring`;
                   `fixed_field (L:B ring) C`]
      GALOIS_CORRESPONDENCE_DEGREE) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
    REWRITE_TAC[CYCLIC_GROUP_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* A3: the character theta of C with theta(g0) = ii, and the values of the   *)
(* lift on H in terms of it.                                                 *)
(* ------------------------------------------------------------------------- *)

let LTDG_CHARACTER_EXISTS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0.
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0)
        ==> ?theta. group_homomorphism
                      (subgroup_generated
                        (galois_group(subfield_generated L {},L) I) {g0},
                       unit_group complex_ring) theta /\
                    theta g0 = ii`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_GENERATOR_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC LTDG_CYCLIC_SUBGROUP_HOMOMORPHISM THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ii IN group_carrier(unit_group complex_ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM; II_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID] THEN
  REWRITE_TAC[UNIT_GROUP_POW; COMPLEX_RING_POW; UNIT_GROUP_COMPLEX_RING] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* The values on C of a homomorphism theta with theta g0 = ii; theta is      *)
(* injective.                                                                *)

let LTDG_CHARACTER_VALUES = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0 theta.
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0) /\
        group_homomorphism
          (subgroup_generated
            (galois_group(subfield_generated L {},L) I) {g0},
           unit_group complex_ring) theta /\
        theta g0 = ii
        ==> theta I = Cx(&1) /\
            theta(group_pow
                    (galois_group(subfield_generated L {},L) I) g0 2) =
            --Cx(&1) /\
            theta(group_pow
                    (galois_group(subfield_generated L {},L) I) g0 3) =
            --ii /\
            (!c. c IN group_carrier
                        (subgroup_generated
                          (galois_group(subfield_generated L {},L) I) {g0})
                 ==> ~(theta c = Cx(&0)) /\
                     theta(group_inv
                            (galois_group(subfield_generated L {},L) I) c) =
                     inv(theta c)) /\
            group_monomorphism
              (subgroup_generated
                (galois_group(subfield_generated L {},L) I) {g0},
               unit_group complex_ring) theta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_GENERATOR_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(I:B->B) = group_id(galois_group(subfield_generated (L:B ring) {},L) I)`
  MP_TAC THENL [REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  DISCH_THEN(LABEL_TAC "I") THEN
  SUBGOAL_THEN
   `!n. (theta:(B->B)->complex)(group_pow G g0 n) = ii pow n`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`g0:B->B`; `n:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW o check (fun th ->
        free_in `unit_group complex_ring` (concl th))) THEN
    ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; UNIT_GROUP_POW;
                    COMPLEX_RING_POW; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ii pow 2 = --Cx(&1) /\ ii pow 3 = --ii`
  STRIP_ASSUME_TAC THENL
   [MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> free_in `unit_group complex_ring` (concl th))) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP_COMPLEX_RING] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GROUP_MONOMORPHISM_ALT; CONJUNCT2 SUBGROUP_GENERATED;
                  UNIT_GROUP_COMPLEX_RING] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[IMP_CONJ; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_II; IM_II; RE_CX; IM_CX; RE_NEG; IM_NEG] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]]);;

(* The determinant and the trace of lt_lift_of(e s) for s in H, in terms of  *)
(* theta.                                                                    *)

let LTDG_LIFT_TRACE = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0 theta s.
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0) /\
        group_homomorphism
          (subgroup_generated
            (galois_group(subfield_generated L {},L) I) {g0},
           unit_group complex_ring) theta /\
        theta g0 = ii /\
        s IN lt_quat_h L e
        ==> ring_matrix_det (zsqrtd_ring(--(&2))) (lt_lift_of(e s)) =
            (&1,&0) /\
            (s IN group_carrier
                    (subgroup_generated
                      (galois_group(subfield_generated L {},L) I) {g0})
             ==> lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
                           (lt_lift_of(e s))) =
                 theta s + inv(theta s)) /\
            (~(s IN group_carrier
                      (subgroup_generated
                        (galois_group(subfield_generated L {},L) I) {g0}))
             ==> ring_matrix_trace (zsqrtd_ring(--(&2)))
                   (lt_lift_of(e s)) = (&0,&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`;
                `theta:(B->B)->complex`] LTDG_CHARACTER_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_GENERATOR_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_IN_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inC") THEN
  UNDISCH_TAC `(s:B->B) IN lt_quat_h L (e:(B->B)->int^2^2)` THEN
  REWRITE_TAC[LTDG_IN_QUAT_H] THEN STRIP_TAC THEN
  LTDG_ISO_TAC THEN
  SUBGOAL_THEN
   `(e:(B->B)->int^2^2) I = ring_mat2 (&1) (&0) (&0) (&1)`
  ASSUME_TAC THENL
   [USE_THEN "id" MP_TAC THEN REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  SUBGOAL_THEN
   `(e:(B->B)->int^2^2) s IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`lt_lift_of`; `(e:(B->B)->int^2^2) s`]
    LT_SECTION_TRACE_EXPLICIT) THEN
  MP_TAC(ISPECL [`lt_lift_of`; `(e:(B->B)->int^2^2) s`] LT_SECTION_DET) THEN
  ASM_SIMP_TAC[LT_LIFT_OF_HOMOMORPHISM; LT_LIFT_OF] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM LTDG_Q8_SETS] o
    check (fun th -> can (find_term (fun t ->
      is_const t && fst(dest_const t) = "special_linear_group"))
      (concl th))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `(e:(B->B)->int^2^2) s` LTDG_Q8_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `(s:B->B) IN {I, g0, group_pow G g0 2, group_pow G g0 3}` THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(K ALL_TAC) THEN
    UNDISCH_TAC
     `(s:B->B) IN {I, g0, group_pow G g0 2, group_pow G g0 3}` THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[RING_MAT2_EQ; LTDG_M_POWERS] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[lt_iota; FST; SND; int_of_num_th; int_neg_th;
                COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; CX_NEG;
                COMPLEX_INV_1; COMPLEX_INV_NEG; COMPLEX_INV_II] THEN
    CONV_TAC COMPLEX_RING;
    USE_THEN "inC" (MP_TAC o MATCH_MP MONO_NOT o SPEC `s:B->B` o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A4 to A6: Frobenius elements. First the Frobenius element of the seed: at *)
(* a prime Q of L over an unramified rational prime, with w the prime of K6  *)
(* under Q, lt_seed_frob L H w is conjugate under H to the Frobenius element *)
(* of Q over K6.                                                             *)
(* ------------------------------------------------------------------------- *)

let LTDG_SEED_FROBENIUS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) l Q.
     let Q0 = subfield_generated L {} in
     let G = galois_group(Q0,L) I in
     let H = lt_quat_h L e in
     let K6 = subfield_generated L (fixed_field L H) in
     let w = Q INTER ring_carrier(ring_of_integers K6) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1
     ==> prime_ideal (ring_of_integers K6) w /\ ~(w = {ring_0 L}) /\
         ring_of_num L l IN w /\
         ramification_index (ring_of_integers K6,ring_of_integers L) I Q =
         1 /\
         frobenius_element (K6,L) I (ring_of_integers L) Q IN H /\
         frobenius_element (K6,L) I (ring_of_integers L) Q =
         group_pow G
           (frobenius_element (Q0,L) I (ring_of_integers L) Q)
           (lt_rel_deg G H
             (frobenius_element (Q0,L) I (ring_of_integers L) Q)) /\
         ?s. s IN H /\
             lt_seed_frob L H w =
             group_conjugation G s
               (frobenius_element (K6,L) I (ring_of_integers L) Q)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [number_field]) THEN
  LTDG_ISO_TAC THEN
  USE_THEN "hom" (ASSUME_TAC o MATCH_MP LT_G4_QUAT_H_SUBGROUP) THEN
  MP_TAC(SPECL [`L:B ring`; `lt_quat_h (L:B ring) (e:(B->B)->int^2^2)`;
                `Q:B->bool`; `l:num`] LT_G4_DEGD) THEN
  MP_TAC(SPECL [`L:B ring`; `lt_quat_h (L:B ring) (e:(B->B)->int^2^2)`;
                `Q:B->bool`; `l:num`] LT_G4_DEG0) THEN
  MP_TAC(SPECL [`L:B ring`; `Q:B->bool`; `l:num`] LT_G4_FROB_IN) THEN
  MP_TAC(SPECL [`L:B ring`; `l:num`; `Q:B->bool`] LT_G9_UNRAM_INERTIA) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier(ring_of_integers
           (subfield_generated L (fixed_field L (lt_quat_h L e)))) /\
         x IN Q} =
    Q INTER ring_carrier(ring_of_integers
      (subfield_generated (L:B ring)
         (fixed_field L (lt_quat_h L (e:(B->B)->int^2^2)))))`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L:B ring) {}))
           {ring_of_num L l}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P0im"))) THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (Q:B->bool)` ASSUME_TAC THENL
   [REMOVE_THEN "P0im" (MP_TAC o SPEC `Q:B->bool`) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated (L:B ring) {}) /\
    ring_homomorphism(subfield_generated L {},L) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers(subfield_generated L {}),
      ring_of_integers L) (I:B->B) Q = 1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  ABBREV_TAC `H = lt_quat_h (L:B ring) (e:(B->B)->int^2^2)` THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `fixed_field (L:B ring) H`; `P0:B->bool`;
                 `Q:B->bool`] NUMBER_FIELD_PRIME_IDEAL_INTERMEDIATE) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `fixed_field (L:B ring) H`; `P0:B->bool`;
                 `Q:B->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_INTERMEDIATE) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `fixed_field (L:B ring) H`; `P0:B->bool`;
                 `Q:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  ABBREV_TAC `K6 = subfield_generated (L:B ring) (fixed_field L H)` THEN
  ABBREV_TAC
   `fr = frobenius_element(subfield_generated (L:B ring) {},L) I
           (ring_of_integers L) Q` THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "card") THEN
  DISCH_THEN(LABEL_TAC "frob") THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(LABEL_TAC "inter" o SYM) THEN
  ABBREV_TAC `w = Q INTER ring_carrier(ring_of_integers (K6:B ring))` THEN
  DISCH_THEN(LABEL_TAC "inert") THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "deg")
   (X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "frob" MP_TAC THEN
  USE_THEN "inter" SUBST1_TAC THEN
  USE_THEN "deg" SUBST1_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) =
      `Q INTER ring_carrier(ring_of_integers (K6:B ring))`)) THEN
    ASM_REWRITE_TAC[IN_INTER] THEN
    MP_TAC(ISPECL [`ring_of_integers (K6:B ring)`; `l:num`] RING_OF_NUM) THEN
    EXPAND_TAC "K6" THEN
    REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED];
    USE_THEN "card" (SUBST1_TAC o SYM) THEN
    USE_THEN "inert" SUBST1_TAC THEN
    SUBGOAL_THEN `{I:B->B} INTER H = {I}` SUBST1_TAC THENL
     [MATCH_MP_TAC(SET_RULE `(a:B->B) IN s ==> {a} INTER s = {a}`) THEN
      MP_TAC(ISPECL [`G:(B->B)group`; `H:(B->B)->bool`] IN_SUBGROUP_ID) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP];
      REWRITE_TAC[CARD_SING]];
    MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `fr:B->B`]
      LTCC_REL_DEG) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[]]);;

(* The values at one prime Q of L over an unramified rational prime: w and P *)
(* are the primes of K6 and M under Q, fq the Frobenius element of Q over    *)
(* K6. If fq lies in C the residue degree of P over w is 1 and the Frobenius *)
(* element over M is fq; otherwise the degree is 2 and it is fq^2 = g0^2.    *)

let LTDG_LOCAL = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0 theta (N:B->bool) a b l Q.
     let Q0 = subfield_generated L {} in
     let G = galois_group(Q0,L) I in
     let H = lt_quat_h L e in
     let C = group_carrier(subgroup_generated G {g0}) in
     let K6 = subfield_generated L (fixed_field L H) in
     let M = subfield_generated L (fixed_field L C) in
     let w = Q INTER ring_carrier(ring_of_integers K6) in
     let P = Q INTER ring_carrier(ring_of_integers M) in
     let fq = frobenius_element (K6,L) I (ring_of_integers L) Q in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e /\
     g0 IN H /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0) /\
     group_homomorphism (galois_group(M,L) I,unit_group complex_ring) theta /\
     theta g0 = ii /\
     lt_lift_trace_seed L e H = (N,a,b) /\
     prime l /\
     (!Q'. prime_ideal (ring_of_integers L) Q' /\ ring_of_num L l IN Q'
           ==> ramification_index (integer_ring,ring_of_integers L)
                 (ring_of_int L) Q' = 1) /\
     prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q
     ==> prime_ideal (ring_of_integers K6) w /\ ~(w = {ring_0 L}) /\
         ring_of_num L l IN w /\
         prime_ideal (ring_of_integers M) P /\ ~(P = {ring_0 L}) /\
         P INTER ring_carrier(ring_of_integers K6) = w /\
         ramification_index (ring_of_integers K6,ring_of_integers L) I Q =
         1 /\
         ramification_index (ring_of_integers K6,ring_of_integers M) I P =
         1 /\
         fq IN H /\
         b w = (&1,&0) /\
         artin_unramified_at (M,L) I theta P /\
         (fq IN C
          ==> residue_degree (ring_of_integers K6,ring_of_integers M) I P =
              1 /\
              artin_local_value (M,L) I theta P = theta fq /\
              lt_iota(a w) = theta fq + inv(theta fq)) /\
         (~(fq IN C)
          ==> residue_degree (ring_of_integers K6,ring_of_integers M) I P =
              2 /\
              artin_local_value (M,L) I theta P = --Cx(&1) /\
              a w = (&0,&0))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ramification_index (integer_ring,ring_of_integers L) (ring_of_int L)
      (Q:B->bool) = 1`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `lt_lift_trace_seed (L:B ring) (e:(B->B)->int^2^2) (lt_quat_h L e) =
    (N,a,b)` THEN
  REWRITE_TAC[lt_lift_trace_seed; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `l:num`; `Q:B->bool`]
    (LTDG_UNLET LTDG_SEED_FROBENIUS)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    (LTDG_UNLET LTDG_TOWER)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  LTDG_ISO_TAC THEN
  USE_THEN "hom" (ASSUME_TAC o MATCH_MP LT_G4_QUAT_H_SUBGROUP) THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (galois_group(subfield_generated (L:B ring) {},L) I) {g0:B->B})
    subgroup_of galois_group(subfield_generated L {},L) I`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  ABBREV_TAC `H = lt_quat_h (L:B ring) (e:(B->B)->int^2^2)` THEN
  ABBREV_TAC `C = group_carrier(subgroup_generated G {g0:B->B})` THEN
  ABBREV_TAC `K6 = subfield_generated (L:B ring) (fixed_field L H)` THEN
  ABBREV_TAC `M = subfield_generated (L:B ring) (fixed_field L C)` THEN
  ABBREV_TAC `w = Q INTER ring_carrier(ring_of_integers (K6:B ring))` THEN
  ABBREV_TAC `P = Q INTER ring_carrier(ring_of_integers (M:B ring))` THEN
  ABBREV_TAC
   `fq = frobenius_element (K6,L) I (ring_of_integers L) (Q:B->bool)` THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "CsubH" (el 3 ths) THEN LABEL_TAC "g2" (el 4 ths) THEN
    LABEL_TAC "out" (el 5 ths)) THEN
  STRIP_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [0; 1; 2; 3; 4] THEN
    X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC (last ths)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_homomorphism (subgroup_generated G {g0:B->B},
                        unit_group complex_ring) (theta:(B->B)->complex)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `galois_group(M:B ring,L) (I:B->B)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`;
                `theta:(B->B)->complex`] LTDG_CHARACTER_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "thI" (el 0 ths) THEN LABEL_TAC "th2" (el 1 ths)) THEN
  SUBGOAL_THEN `(w:B->bool) SUBSET Q /\ (P:B->bool) SUBSET Q`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w"; "P"] THEN REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 (K6:B ring) = ring_0 (L:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "K6" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `K6:B ring`; `L:B ring`;
                 `fixed_field (L:B ring) C`; `w:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(SYM(el 0 ths)) THEN
    MP_TAC(el 1 ths) THEN MP_TAC(el 2 ths)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `K6:B ring`; `L:B ring`;
                 `fixed_field (L:B ring) C`; `w:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_INTERMEDIATE_FROBENIUS_ORDER) THEN
  MP_TAC(ISPECL [`I:B->B`; `K6:B ring`; `L:B ring`;
                 `fixed_field (L:B ring) C`; `w:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_INTERMEDIATE) THEN
  MP_TAC(ISPECL [`I:B->B`; `K6:B ring`; `L:B ring`;
                 `fixed_field (L:B ring) C`; `w:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP_INTERMEDIATE) THEN
  MP_TAC(ISPECL [`I:B->B`; `K6:B ring`; `L:B ring`; `w:B->bool`;
                 `Q:B->bool`] NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[IMAGE_I; GROUP_POW_SUBGROUP_GENERATED] THEN
  DISCH_THEN(LABEL_TAC "inert") THEN
  DISCH_THEN(LABEL_TAC "card" o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "frobM") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ord")) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers M,ring_of_integers L) (I:B->B) Q = 1`
  ASSUME_TAC THENL
   [USE_THEN "card" (SUBST1_TAC o SYM) THEN
    USE_THEN "inert" SUBST1_TAC THEN
    SUBGOAL_THEN `{I:B->B} INTER C = {I}` SUBST1_TAC THENL
     [MATCH_MP_TAC(SET_RULE `(a:B->B) IN s ==> {a} INTER s = {a}`) THEN
      MP_TAC(ISPECL [`G:(B->B)group`; `C:(B->B)->bool`]
        IN_SUBGROUP_ID) THEN
      ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP];
      REWRITE_TAC[CARD_SING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `M:B ring`; `L:B ring`;
                 `theta:(B->B)->complex`; `P:B->bool`; `Q:B->bool`]
    LTDG_ARTIN_LOCAL_VALUE_UNRAMIFIED) THEN
  SUBGOAL_THEN `ring_0 (M:B ring) = ring_0 (L:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
    REWRITE_TAC[CYCLIC_GROUP_GENERATED];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x:B->B. x IN H ==> x IN group_carrier G`
  (LABEL_TAC "Hsub") THENL
   [MP_TAC(ISPECL [`G:(B->B)group`; `H:(B->B)->bool`]
      SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fq:B->B) IN group_carrier G /\ (s:B->B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "Hsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `zsqrtd_ring(--(&2))`;
                 `lt_lift_of o (e:(B->B)->int^2^2)`; `s:B->B`; `fq:B->B`]
    LT_G4_HOM_CONJ_TRACE) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
    ASM_REWRITE_TAC[LT_LIFT_OF_HOMOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`;
                `theta:(B->B)->complex`; `fq:B->B`] LTDG_LIFT_TRACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY (fun t -> FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhand(concl th) = t)))
     [`Q INTER ring_carrier(ring_of_integers (M:B ring))`;
      `Q INTER ring_carrier(ring_of_integers (K6:B ring))`] THEN
    MATCH_MP_TAC(SET_RULE
     `(u:B->bool) SUBSET v ==> (q INTER v) INTER u = q INTER u`) THEN
    MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
      (LTDG_UNLET LTDG_TOWER_INTEGERS)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:B->B) IN C` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) =
      `group_carrier(subgroup_generated G {g0:B->B})`)) THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[SING_SUBSET; IN_SING] THEN
    USE_THEN "Hsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `residue_degree (ring_of_integers K6,ring_of_integers M) (I:B->B) P = 1`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM DIVIDES_ONE] THEN
      REMOVE_THEN "ord" (fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[GROUP_POW_1];
      ASM_SIMP_TAC[GROUP_POW_1]];
    USE_THEN "out" (MP_TAC o SPEC `fq:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `group_pow G (g0:B->B) 2 IN C` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBGROUP_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `residue_degree (ring_of_integers K6,ring_of_integers M) (I:B->B) P = 2`
    ASSUME_TAC THENL
     [REMOVE_THEN "ord" (fun th ->
        MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th)) THEN
      ASM_SIMP_TAC[GROUP_POW_1; DIVIDES_ONE] THEN
      MP_TAC PRIME_2 THEN REWRITE_TAC[prime] THEN MESON_TAC[];
      ASM_SIMP_TAC[]]]);;

(* A prime of L over a given prime P of M that lies over w.                  *)

let LTDG_PRIME_ABOVE = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0 l w P.
     let Q0 = subfield_generated L {} in
     let G = galois_group(Q0,L) I in
     let C = group_carrier(subgroup_generated G {g0}) in
     let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
     let M = subfield_generated L (fixed_field L C) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e /\
     g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0) /\
     prime_ideal (ring_of_integers K6) w /\ ~(w = {ring_0 L}) /\
     ring_of_num L l IN w /\
     prime_ideal (ring_of_integers M) P /\
     P INTER ring_carrier(ring_of_integers K6) = w
     ==> ~(P = {ring_0 L}) /\
         ?Q. prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
             Q INTER ring_carrier(ring_of_integers K6) = w /\
             Q INTER ring_carrier(ring_of_integers M) = P /\
             Q INTER fixed_field L C = P`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    (LTDG_UNLET LTDG_TOWER)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  ABBREV_TAC `H = lt_quat_h (L:B ring) (e:(B->B)->int^2^2)` THEN
  ABBREV_TAC `C = group_carrier(subgroup_generated G {g0:B->B})` THEN
  ABBREV_TAC `K6 = subfield_generated (L:B ring) (fixed_field L H)` THEN
  ABBREV_TAC `M = subfield_generated (L:B ring) (fixed_field L C)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_0 (K6:B ring) = ring_0 (L:B ring) /\ ring_0 (M:B ring) = ring_0 L`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["K6"; "M"] THEN REWRITE_TAC[SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(w = {ring_0 (L:B ring)})` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `w:B->bool`)) THEN
    MATCH_MP_TAC(SET_RULE `(a:B) IN s ==> {a} INTER s = {a}`) THEN
    MP_TAC(ISPEC `ring_of_integers (K6:B ring)` RING_0) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`M:B ring`; `L:B ring`; `I:B->B`; `P:B->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:B ring`; `L:B ring`; `P:B->bool`; `Q:B->bool`]
    LTDG_PRIME_OVER_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    (LTDG_UNLET LTDG_TOWER_INTEGERS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:B->bool) SUBSET P` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `w:B->bool`)) THEN
    REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ring_of_num (L:B ring) l IN w` THEN
    UNDISCH_TAC `(w:B->bool) SUBSET P` THEN
    UNDISCH_TAC `(P:B->bool) SUBSET Q` THEN SET_TAC[];
    MP_TAC(ISPECL [`K6:B ring`; `L:B ring`; `w:B->bool`; `Q:B->bool`]
      LTDG_PRIME_OVER_INCLUSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(w:B->bool) SUBSET P` THEN
    UNDISCH_TAC `(P:B->bool) SUBSET Q` THEN SET_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `P:B->bool`)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers (L:B ring)`; `Q:B->bool`]
      RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN SET_TAC[]]);;

(* The table at the primes over one unramified rational prime l.             *)

let LTDG_TABLE_AT = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0 theta (N:B->bool) a b l w.
     let Q0 = subfield_generated L {} in
     let G = galois_group(Q0,L) I in
     let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
     let M = subfield_generated L
              (fixed_field L (group_carrier(subgroup_generated G {g0}))) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e /\
     g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0) /\
     group_homomorphism (galois_group(M,L) I,unit_group complex_ring) theta /\
     theta g0 = ii /\
     lt_lift_trace_seed L e (lt_quat_h L e) = (N,a,b) /\
     prime l /\
     (!Q. prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q
          ==> ramification_index (integer_ring,ring_of_integers L)
                (ring_of_int L) Q = 1) /\
     prime_ideal (ring_of_integers K6) w /\ ~(w = {ring_0 L}) /\
     ring_of_num L l IN w
     ==> b w = (&1,&0) /\
         (!P. prime_ideal (ring_of_integers M) P /\
              P INTER ring_carrier(ring_of_integers K6) = w
              ==> artin_unramified_at (M,L) I theta P) /\
         (!P1 P2. prime_ideal (ring_of_integers M) P1 /\
                  prime_ideal (ring_of_integers M) P2 /\
                  P1 INTER ring_carrier(ring_of_integers K6) = w /\
                  P2 INTER ring_carrier(ring_of_integers K6) = w /\
                  ~(P1 = P2)
                  ==> lt_iota(a w) =
                      artin_local_value (M,L) I theta P1 +
                      artin_local_value (M,L) I theta P2 /\
                      lt_iota(b w) =
                      artin_local_value (M,L) I theta P1 *
                      artin_local_value (M,L) I theta P2) /\
         (!P. prime_ideal (ring_of_integers M) P /\
              P INTER ring_carrier(ring_of_integers K6) = w /\
              (!P'. prime_ideal (ring_of_integers M) P' /\
                    P' INTER ring_carrier(ring_of_integers K6) = w
                    ==> P' = P)
              ==> residue_degree (ring_of_integers K6,ring_of_integers M)
                    I P = 2 /\
                  a w = (&0,&0) /\
                  lt_iota(b w) = --(artin_local_value (M,L) I theta P))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (galois_group(subfield_generated (L:B ring) {},L) I) {g0:B->B})
    subgroup_of galois_group(subfield_generated L {},L) I /\
    lt_quat_h L (e:(B->B)->int^2^2) subgroup_of
    galois_group(subfield_generated L {},L) I`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC LT_G4_QUAT_H_SUBGROUP THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    (LTDG_UNLET LTDG_TOWER)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN
  (* the instances of the local lemma and of the lemma on primes above *)
  MP_TAC(GEN `Q:B->bool` (SPECL
   [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`; `theta:(B->B)->complex`;
    `N:B->bool`; `a:(B->bool)->int#int`; `b:(B->bool)->int#int`; `l:num`;
    `Q:B->bool`] (LTDG_UNLET LTDG_LOCAL))) THEN
  MP_TAC(GEN `P:B->bool` (SPECL
   [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`; `l:num`; `w:B->bool`;
    `P:B->bool`] (LTDG_UNLET LTDG_PRIME_ABOVE))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  ABBREV_TAC `H = lt_quat_h (L:B ring) (e:(B->B)->int^2^2)` THEN
  ABBREV_TAC `C = group_carrier(subgroup_generated G {g0:B->B})` THEN
  ABBREV_TAC `K6 = subfield_generated (L:B ring) (fixed_field L H)` THEN
  ABBREV_TAC `M = subfield_generated (L:B ring) (fixed_field L C)` THEN
  DISCH_THEN(LABEL_TAC "above") THEN DISCH_THEN(LABEL_TAC "local") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "outex")
   (CONJUNCTS_THEN2 (LABEL_TAC "outmul") (LABEL_TAC "outconj"))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_0 (K6:B ring) = ring_0 (L:B ring) /\ ring_0 (M:B ring) = ring_0 L`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["K6"; "M"] THEN REWRITE_TAC[SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (subgroup_generated G {g0:B->B},
                        unit_group complex_ring) (theta:(B->B)->complex)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `galois_group(M:B ring,L) (I:B->B)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`;
                `theta:(B->B)->complex`] LTDG_CHARACTER_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "thinv" o el 3 o CONJUNCTS) THEN
  (* b w = 1, from any prime of L over w *)
  SUBGOAL_THEN `(b:(B->bool)->int#int) w = (&1,&0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K6:B ring`; `L:B ring`; `I:B->B`; `w:B->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`K6:B ring`; `L:B ring`; `w:B->bool`; `Q:B->bool`]
      LTDG_PRIME_OVER_INCLUSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_of_num (L:B ring) l IN Q` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_of_num (L:B ring) l IN w` THEN
      UNDISCH_TAC `(w:B->bool) SUBSET Q` THEN SET_TAC[];
      ALL_TAC] THEN
    LTDG_USE_TAC "local" [`Q:B->bool`] THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lt_iota(&1,&0) = Cx(&1)` ASSUME_TAC THENL
   [REWRITE_TAC[lt_iota; FST; SND; int_of_num_th; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* unramified *)
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    LTDG_USE_TAC "above" [`P:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC)) THEN
    LTDG_USE_TAC "local" [`Q:B->bool`] THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    (* two primes *)
    MAP_EVERY X_GEN_TAC [`P1:B->bool`; `P2:B->bool`] THEN STRIP_TAC THEN
    LTDG_USE_TAC "above" [`P1:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `Q1:B->bool` STRIP_ASSUME_TAC)) THEN
    LTDG_USE_TAC "above" [`P2:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `Q2:B->bool` STRIP_ASSUME_TAC)) THEN
    LTDG_USE_TAC "local" [`Q1:B->bool`] THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `f1 = frobenius_element (K6,L) I (ring_of_integers L) (Q1:B->bool)` THEN
    DISCH_THEN(LABEL_TAC "L1") THEN
    LTDG_USE_TAC "local" [`Q2:B->bool`] THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `f2 = frobenius_element (K6,L) I (ring_of_integers L) (Q2:B->bool)` THEN
    DISCH_THEN(LABEL_TAC "L2") THEN
    SUBGOAL_THEN `(w:B->bool) SUBSET Q1 /\ w SUBSET Q2` STRIP_ASSUME_TAC THENL
     [MAP_EVERY (fun t -> FIRST_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `w:B->bool` &&
        free_in t (concl th)))) [`Q1:B->bool`; `Q2:B->bool`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    (* a conjugating element h of H *)
    MP_TAC(ISPECL [`I:B->B`; `K6:B ring`; `L:B ring`; `w:B->bool`;
                   `Q1:B->bool`; `Q2:B->bool`]
      NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:B->B` STRIP_ASSUME_TAC) THEN
    (* no element of C carries Q1 to Q2 *)
    MP_TAC(ISPECL [`I:B->B`; `K6:B ring`; `L:B ring`;
                   `fixed_field (L:B ring) C`; `w:B->bool`;
                   `Q1:B->bool`; `Q2:B->bool`]
      NUMBER_FIELD_PRIME_IDEALS_INTERMEDIATE_CONJUGATE) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`] THEN
    DISCH_THEN(LABEL_TAC "noC") THEN
    SUBGOAL_THEN `~((h:B->B) IN C)` ASSUME_TAC THENL
     [DISCH_TAC THEN USE_THEN "noC" (MP_TAC o SPEC `h:B->B`) THEN
      REWRITE_TAC[NOT_IMP] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* the Frobenius element at Q1 fixes Q1 and conjugates to that at Q2 *)
    MP_TAC(ISPECL [`I:B->B`; `K6:B ring`; `L:B ring`; `w:B->bool`;
                   `Q1:B->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
    USE_THEN "L1" (fun th -> ASM_REWRITE_TAC[IMAGE_I; th]) THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (MP_TAC o SPEC `h:B->B` o CONJUNCT2)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f1:B->B) IN H` ASSUME_TAC THENL
     [USE_THEN "L1" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    SUBGOAL_THEN `(f1:B->B) IN C` ASSUME_TAC THENL
     [ASM_CASES_TAC `(f1:B->B) IN C` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "noC" (MP_TAC o SPEC
       `group_mul G (h:B->B) (group_inv G f1)`) THEN
      REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
       [USE_THEN "outmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN DISCH_TAC THEN
        UNDISCH_TAC `~((f1:B->B) IN C)` THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:(B->B)group`; `C:(B->B)->bool`;
                       `group_inv G (f1:B->B)`] IN_SUBGROUP_INV) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC GROUP_INV_INV THEN
        MP_TAC(ISPECL [`G:(B->B)group`; `H:(B->B)->bool`]
          SUBGROUP_OF_IMP_SUBSET) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP; IMAGE_o] THEN
        MP_TAC(ISPECL [`I:B->B`; `f1:B->B`; `K6:B ring`; `L:B ring`;
                       `Q1:B->bool`] GALOIS_GROUP_IMAGE_INVERSE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `f2:B->B`)) THEN
    SUBGOAL_THEN `(h:B->B) o (f1:B->B) o inverse h = group_inv G f1`
    SUBST1_TAC THENL
     [USE_THEN "outconj" (MP_TAC o SPECL [`h:B->B`; `f1:B->B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXPAND_TAC "G" THEN REWRITE_TAC[group_conjugation; GALOIS_GROUP];
      DISCH_TAC] THEN
    SUBGOAL_THEN `group_inv G (f1:B->B) IN C` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
    USE_THEN "thinv" (MP_TAC o SPEC `f1:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REMOVE_THEN "L1" MP_TAC THEN REMOVE_THEN "L2" MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RINV] THEN
    REWRITE_TAC[COMPLEX_INV_INV] THEN CONV_TAC COMPLEX_RING;
    (* one prime *)
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    LTDG_USE_TAC "above" [`P:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC)) THEN
    LTDG_USE_TAC "local" [`Q:B->bool`] THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `fq = frobenius_element (K6,L) I (ring_of_integers L) (Q:B->bool)` THEN
    DISCH_THEN(LABEL_TAC "L1") THEN
    MP_TAC(ISPECL [`K6:B ring`; `M:B ring`; `I:B->B`; `w:B->bool`]
      NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN
    SUBGOAL_THEN
     `{P':B->bool | prime_ideal (ring_of_integers M) P' /\ w SUBSET P'} = {P}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `P':B->bool` THEN EQ_TAC THENL
       [STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`K6:B ring`; `M:B ring`; `w:B->bool`; `P':B->bool`]
          LTDG_PRIME_OVER_INCLUSION) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rand(concl th) = `w:B->bool` &&
          free_in `P:B->bool` (concl th))) THEN
        REWRITE_TAC[INTER_SUBSET]];
      ALL_TAC] THEN
    REWRITE_TAC[NSUM_SING] THEN
    USE_THEN "L1" (fun th -> REWRITE_TAC[th; MULT_CLAUSES]) THEN
    SUBGOAL_THEN `extension_degree(K6:B ring,M) (I:B->B) = 2`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
        (LTDG_UNLET LT_DIHEDRAL_GALOIS_FIELDS)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "L1" MP_TAC THEN
    ASM_CASES_TAC `(fq:B->B) IN C` THEN ASM_REWRITE_TAC[] THENL
     [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_NEG_NEG]]]);;

(* ------------------------------------------------------------------------- *)
(* The main theorems.                                                        *)
(* ------------------------------------------------------------------------- *)

(* A3: the character theta of C = Gal(L/M) with theta g0 = ii, its values    *)
(* under conjugation by H, and the determinant and the trace of the lift on  *)
(* H.                                                                        *)

let LT_DIHEDRAL_GALOIS_CHARACTER = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0.
     let Q0 = subfield_generated L {} in
     let G = galois_group(Q0,L) I in
     let H = lt_quat_h L e in
     let C = group_carrier(subgroup_generated G {g0}) in
     let M = subfield_generated L (fixed_field L C) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e /\
     g0 IN H /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0)
     ==> (?theta. group_homomorphism
                    (galois_group(M,L) I,unit_group complex_ring) theta /\
                  theta g0 = ii) /\
         (!theta. group_homomorphism
                    (galois_group(M,L) I,unit_group complex_ring) theta /\
                  theta g0 = ii
                  ==> group_monomorphism
                        (galois_group(M,L) I,unit_group complex_ring) theta /\
                      theta(group_pow G g0 2) = --Cx(&1) /\
                      (!s. s IN C ==> theta s pow 4 = Cx(&1)) /\
                      (!s c. s IN H /\ ~(s IN C) /\ c IN C
                             ==> theta(group_conjugation G s c) =
                                 inv(theta c)) /\
                      (!s. s IN H /\ ~(s IN C)
                           ==> ~(theta(group_conjugation G s g0) =
                                 theta g0)) /\
                      (!s. s IN H
                           ==> ring_matrix_det (zsqrtd_ring(--(&2)))
                                 (lt_lift_of(e s)) = (&1,&0)) /\
                      (!s. s IN C
                           ==> lt_iota(ring_matrix_trace
                                         (zsqrtd_ring(--(&2)))
                                         (lt_lift_of(e s))) =
                               theta s + inv(theta s)) /\
                      (!s. s IN H /\ ~(s IN C)
                           ==> ring_matrix_trace (zsqrtd_ring(--(&2)))
                                 (lt_lift_of(e s)) = (&0,&0)))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    (LTDG_UNLET LTDG_TOWER)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o el 18 o CONJUNCTS) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LTDG_CHARACTER_EXISTS THEN
    EXISTS_TAC `e:(B->B)->int^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `theta:(B->B)->complex` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`;
                `theta:(B->B)->complex`] LTDG_CHARACTER_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `group_carrier
       (subgroup_generated
         (galois_group(subfield_generated (L:B ring) {},L) I) {g0:B->B}) =
      {I, g0,
       group_pow (galois_group(subfield_generated L {},L) I) g0 2,
       group_pow (galois_group(subfield_generated L {},L) I) g0 3}`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
        LTDG_CYCLIC_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `s:B->B` THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:B->B`; `c:B->B`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
      LTDG_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:B->B`; `c:B->B`] o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_THEN(LABEL_TAC "conj") THEN
    X_GEN_TAC `s:B->B` THEN STRIP_TAC THEN
    USE_THEN "conj" (MP_TAC o SPECL [`s:B->B`; `g0:B->B`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      REWRITE_TAC[SING_SUBSET; IN_SING] THEN
      MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
        LTDG_GENERATOR_POWERS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_INV_II] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_NEG; IM_NEG; RE_II; IM_II] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `s:B->B` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`;
                `theta:(B->B)->complex`; `s:B->B`] LTDG_LIFT_TRACE) THEN
  ASM_REWRITE_TAC[] THENL
   [SIMP_TAC[];
    ANTS_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    SIMP_TAC[]]);;

(* A4: the table. Outside a finite set of primes w of K6: b w = 1, theta is  *)
(* unramified at the primes of M over w, a w and b w are the sum and the     *)
(* product of the values of theta at two different primes of M over w, and   *)
(* if only one prime of M lies over w, its residue degree is 2, a w = 0 and  *)
(* b w is minus the value of theta there.                                    *)

let LT_DIHEDRAL_GALOIS_TABLE = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0 theta (N:B->bool) a b.
     let Q0 = subfield_generated L {} in
     let G = galois_group(Q0,L) I in
     let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
     let M = subfield_generated L
              (fixed_field L (group_carrier(subgroup_generated G {g0}))) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e /\
     g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0) /\
     group_homomorphism (galois_group(M,L) I,unit_group complex_ring) theta /\
     theta g0 = ii /\
     lt_lift_trace_seed L e (lt_quat_h L e) = (N,a,b)
     ==> ?t. FINITE t /\
             !w. prime_ideal (ring_of_integers K6) w /\
                 ~(w = {ring_0 K6}) /\ ~(w IN t)
                 ==> b w = (&1,&0) /\
                     (!P. prime_ideal (ring_of_integers M) P /\
                          P INTER ring_carrier(ring_of_integers K6) = w
                          ==> artin_unramified_at (M,L) I theta P) /\
                     (!P1 P2. prime_ideal (ring_of_integers M) P1 /\
                              prime_ideal (ring_of_integers M) P2 /\
                              P1 INTER ring_carrier(ring_of_integers K6) =
                              w /\
                              P2 INTER ring_carrier(ring_of_integers K6) =
                              w /\
                              ~(P1 = P2)
                              ==> lt_iota(a w) =
                                  artin_local_value (M,L) I theta P1 +
                                  artin_local_value (M,L) I theta P2 /\
                                  lt_iota(b w) =
                                  artin_local_value (M,L) I theta P1 *
                                  artin_local_value (M,L) I theta P2) /\
                     (!P. prime_ideal (ring_of_integers M) P /\
                          P INTER ring_carrier(ring_of_integers K6) = w /\
                          (!P'. prime_ideal (ring_of_integers M) P' /\
                                P' INTER ring_carrier(ring_of_integers K6) =
                                w
                                ==> P' = P)
                          ==> residue_degree
                                (ring_of_integers K6,ring_of_integers M)
                                I P = 2 /\
                              a w = (&0,&0) /\
                              lt_iota(b w) =
                              --(artin_local_value (M,L) I theta P))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:B ring`;
    `fixed_field (L:B ring) (lt_quat_h L (e:(B->B)->int^2^2))`]
   LTDG_EXCEPTIONAL_SET) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t:(B->bool)->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:B->bool` THEN
  REWRITE_TAC[el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`; `theta:(B->B)->complex`;
    `N:B->bool`; `a:(B->bool)->int#int`; `b:(B->bool)->int#int`; `l:num`;
    `w:B->bool`] (LTDG_UNLET LTDG_TABLE_AT)) THEN
  ASM_REWRITE_TAC[]);;

(* A5: a prime of K6 that splits in M with different values of theta.        *)

let LT_DIHEDRAL_GALOIS_SPLIT_PRIME = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) g0 theta t.
     let Q0 = subfield_generated L {} in
     let G = galois_group(Q0,L) I in
     let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
     let M = subfield_generated L
              (fixed_field L (group_carrier(subgroup_generated G {g0}))) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism (G,general_linear_group(integer_mod_ring 3)) e /\
     g0 IN lt_quat_h L e /\ e g0 = ring_mat2 (&0) (&2) (&1) (&0) /\
     group_homomorphism (galois_group(M,L) I,unit_group complex_ring) theta /\
     theta g0 = ii /\
     FINITE t
     ==> ?w P1 P2.
           prime_ideal (ring_of_integers K6) w /\ ~(w = {ring_0 K6}) /\
           ~(w IN t) /\
           prime_ideal (ring_of_integers M) P1 /\
           prime_ideal (ring_of_integers M) P2 /\
           P1 INTER ring_carrier(ring_of_integers K6) = w /\
           P2 INTER ring_carrier(ring_of_integers K6) = w /\
           ~(P1 = P2) /\
           artin_unramified_at (M,L) I theta P1 /\
           artin_unramified_at (M,L) I theta P2 /\
           ~(artin_local_value (M,L) I theta P1 =
             artin_local_value (M,L) I theta P2)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS) THEN
  ABBREV_TAC
   `N = FST(lt_lift_trace_seed (L:B ring) (e:(B->B)->int^2^2)
              (lt_quat_h L e))` THEN
  ABBREV_TAC
   `a = FST(SND(lt_lift_trace_seed (L:B ring) (e:(B->B)->int^2^2)
                  (lt_quat_h L e)))` THEN
  ABBREV_TAC
   `b = SND(SND(lt_lift_trace_seed (L:B ring) (e:(B->B)->int^2^2)
                  (lt_quat_h L e)))` THEN
  SUBGOAL_THEN
   `lt_lift_trace_seed (L:B ring) (e:(B->B)->int^2^2) (lt_quat_h L e) =
    (N,a,b)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["N"; "a"; "b"] THEN REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`; `theta:(B->B)->complex`;
    `N:B->bool`; `a:(B->bool)->int#int`; `b:(B->bool)->int#int`]
   (LTDG_UNLET LT_DIHEDRAL_GALOIS_TABLE)) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  DISCH_THEN(X_CHOOSE_THEN `t4:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "table"))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t0:num->bool` STRIP_ASSUME_TAC o
    MATCH_MP LT_G5_UNRAMIFIED_COFINITE) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    (LTDG_UNLET LTDG_TOWER)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    LTDG_GENERATOR_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  LTDG_ISO_TAC THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (galois_group(subfield_generated (L:B ring) {},L) I) {g0:B->B})
    subgroup_of galois_group(subfield_generated L {},L) I /\
    lt_quat_h L (e:(B->B)->int^2^2) subgroup_of
    galois_group(subfield_generated L {},L) I`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC LT_G4_QUAT_H_SUBGROUP THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g0:B->B) IN
    group_carrier
     (subgroup_generated
       (galois_group(subfield_generated (L:B ring) {},L) I) {g0})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[SING_SUBSET; IN_SING] THEN
    MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
      LTDG_GENERATOR_POWERS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `G = galois_group(subfield_generated (L:B ring) {},L) I` THEN
  ABBREV_TAC `H = lt_quat_h (L:B ring) (e:(B->B)->int^2^2)` THEN
  ABBREV_TAC `C = group_carrier(subgroup_generated G {g0:B->B})` THEN
  ABBREV_TAC `K6 = subfield_generated (L:B ring) (fixed_field L H)` THEN
  ABBREV_TAC `M = subfield_generated (L:B ring) (fixed_field L C)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_0 (K6:B ring) = ring_0 (L:B ring) /\ ring_0 (M:B ring) = ring_0 L`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["K6"; "M"] THEN REWRITE_TAC[SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (subgroup_generated G {g0:B->B},
                        unit_group complex_ring) (theta:(B->B)->complex)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `galois_group(M:B ring,L) (I:B->B)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* a rational prime p with Frobenius class of g0 *)
  MP_TAC(ISPEC `L:B ring` NUMBER_FIELD_FROBENIUS_PRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`g0:B->B`;
    `t0 UNION IMAGE (\w:B->bool. @p. prime p /\ ring_of_num (L:B ring) p IN w)
                    (t UNION t4)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[FINITE_UNION];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dens")))) THEN
  MP_TAC(ISPECL [`L:B ring`; `p:num`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "dens" (MP_TAC o SPEC `q:B->bool`) THEN
  ASM_REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:B->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o SYM))))) THEN
  (* the prime Q = c(q) of L over p; its Frobenius element is g0^n *)
  SUBGOAL_THEN
   `ramification_index (integer_ring,ring_of_integers L) (ring_of_int L)
      (q:B->bool) = 1`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `p:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L:B ring) {}))
           {ring_of_num L p}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P0im"))) THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (q:B->bool)` ASSUME_TAC THENL
   [REMOVE_THEN "P0im" (MP_TAC o SPEC `q:B->bool`) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers(subfield_generated L {}),
      ring_of_integers L) (I:B->B) q = 1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated L {}:B ring`;
                 `L:B ring`; `P0:B->bool`; `q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS SUBFIELD_GENERATED)] THEN
  DISCH_THEN(MP_TAC o SPEC `c:B->B` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Q = IMAGE (c:B->B) q` THEN
  SUBGOAL_THEN
   `(c:B->B) o
    frobenius_element (subfield_generated L {},L) I (ring_of_integers L) q o
    inverse c =
    group_pow G g0 n`
  SUBST1_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `group_pow G (g0:B->B) n`)) THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[group_conjugation; GALOIS_GROUP];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers L) (Q:B->bool) /\
    ring_of_num (L:B ring) p IN Q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                     `L:B ring`; `c:B->B`; `q:B->bool`]
        GALOIS_GROUP_RING_OF_INTEGERS_IDEAL) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_of_num (L:B ring) p` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`L:B ring`; `L:B ring`; `c:B->B`]
        RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL [`I:B->B`; `c:B->B`;
                       `subfield_generated (L:B ring) {}`; `L:B ring`]
          GALOIS_GROUP_RING_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q':B->bool.
        prime_ideal (ring_of_integers L) Q' /\ ring_of_num L p IN Q'
        ==> ramification_index (integer_ring,ring_of_integers L)
              (ring_of_int L) Q' = 1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (integer_ring,ring_of_integers L) (ring_of_int L)
      (Q:B->bool) = 1`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the primes w and P1 under Q *)
  MP_TAC(SPECL
   [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`; `theta:(B->B)->complex`;
    `N:B->bool`; `a:(B->bool)->int#int`; `b:(B->bool)->int#int`; `p:num`;
    `Q:B->bool`] (LTDG_UNLET LTDG_LOCAL)) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `p:num`; `Q:B->bool`]
    (LTDG_UNLET LTDG_SEED_FROBENIUS)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = Q INTER ring_carrier(ring_of_integers (K6:B ring))` THEN
  ABBREV_TAC `P1 = Q INTER ring_carrier(ring_of_integers (M:B ring))` THEN
  ABBREV_TAC
   `fq = frobenius_element (K6,L) I (ring_of_integers L) (Q:B->bool)` THEN
  DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN
  (* the relative degree of g0^n is 1 *)
  SUBGOAL_THEN `group_pow G (g0:B->B) n IN C` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBGROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (g0:B->B) n IN H` ASSUME_TAC THENL
   [UNDISCH_TAC `group_pow G (g0:B->B) n IN C` THEN
    UNDISCH_TAC `(C:(B->B)->bool) SUBSET H` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `lt_rel_deg G H (group_pow G (g0:B->B) n) = 1`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`G:(B->B)group`; `H:(B->B)->bool`;
                   `group_pow G (g0:B->B) n`] LT_REL_DEG) THEN
    ANTS_TAC THENL
     [EXISTS_TAC `1` THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[GROUP_POW_1; GROUP_POW];
      ALL_TAC] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `0 < d /\ ~(1 < d) ==> d = 1`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
    ASM_SIMP_TAC[GROUP_POW_1; GROUP_POW; ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_1; GROUP_POW] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* w is outside t and t4 *)
  SUBGOAL_THEN `~((w:B->bool) IN t) /\ ~(w IN t4)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `~(p \/ q) ==> ~p /\ ~q`) THEN
    REWRITE_TAC[GSYM IN_UNION] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `p IN IMAGE (\w:B->bool. @p. prime p /\ ring_of_num (L:B ring) p IN w)
                 (t UNION t4)`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `p':num` THEN
    REWRITE_TAC[] THEN EQ_TAC THENL
     [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`K6:B ring`; `w:B->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`p':num`; `p:num`] o CONJUNCT2) THEN
    EXPAND_TAC "K6" THEN REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* a second prime of M over w, by the fundamental identity *)
  MP_TAC(ISPECL [`K6:B ring`; `M:B ring`; `I:B->B`; `w:B->bool`]
    NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  SUBGOAL_THEN `extension_degree(K6:B ring,M) (I:B->B) = 2`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
      (LTDG_UNLET LT_DIHEDRAL_GALOIS_FIELDS)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `{P':B->bool | prime_ideal (ring_of_integers M) P' /\ w SUBSET P'} =
    {P1}`
  THENL
   [ASM_REWRITE_TAC[NSUM_SING] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `(w:B->bool) SUBSET P1` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `w:B->bool` &&
      free_in `P1:B->bool` (concl th))) THEN
    REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?P2:B->bool. prime_ideal (ring_of_integers M) P2 /\ w SUBSET P2 /\
                 ~(P2 = P1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~({P':B->bool | prime_ideal (ring_of_integers M) P' /\ w SUBSET P'} =
        {P1})` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_THEN(LABEL_TAC "noP2") THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `P':B->bool` THEN EQ_TAC THENL
     [STRIP_TAC THEN REMOVE_THEN "noP2" (MP_TAC o SPEC `P':B->bool`) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `P2 INTER ring_carrier(ring_of_integers (K6:B ring)) = w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K6:B ring`; `M:B ring`; `w:B->bool`; `P2:B->bool`]
      LTDG_PRIME_OVER_INCLUSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the table at w for P1 and P2 *)
  REMOVE_THEN "table" (MP_TAC o SPEC `w:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MP_TAC(SPECL [`P1:B->bool`; `P2:B->bool`] (el 2 ths)) THEN
    MP_TAC(SPEC `P2:B->bool` (el 1 ths))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (COMPLEX_RING
   `(z:complex) + i = z + y ==> y = i`)) THEN
  MAP_EVERY EXISTS_TAC [`w:B->bool`; `P1:B->bool`; `P2:B->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  (* the value at g0^n is ii^n with n odd *)
  SUBGOAL_THEN `(theta:(B->B)->complex) (group_pow G g0 n) = ii pow n`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`g0:B->B`; `n:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; UNIT_GROUP_POW;
                    COMPLEX_RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD n` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_EVEN; EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `coprime(2 * m,4)` THEN
    REWRITE_TAC[coprime] THEN
    DISCH_THEN(MP_TAC o SPEC `2`) THEN
    REWRITE_TAC[ARITH_EQ; NOT_IMP] THEN CONJ_TAC THEN
    REWRITE_TAC[divides] THENL
     [EXISTS_TAC `m:num` THEN REFL_TAC;
      EXISTS_TAC `2` THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\z:complex. ii pow n * z`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `ii pow n * inv(ii pow n) = Cx(&1)` SUBST1_TAC THENL
   [MATCH_MP_TAC COMPLEX_MUL_RINV THEN
    REWRITE_TAC[COMPLEX_POW_EQ_0; II_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_POW_2; COMPLEX_POW_POW] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  REWRITE_TAC[GSYM COMPLEX_POW_POW; COMPLEX_POW_II_2; COMPLEX_POW_NEG;
              COMPLEX_POW_ONE] THEN
  ASM_REWRITE_TAC[GSYM NOT_ODD] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX; RE_NEG; IM_NEG] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* The summary: a quadratic extension M of K6 inside L and a character of    *)
(* Gal(L/M) with the table and a split prime where the values differ.        *)

let LT_DIHEDRAL_GALOIS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) (N:B->bool) a b.
     let Q0 = subfield_generated L {} in
     let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism
       (galois_group(Q0,L) I,general_linear_group(integer_mod_ring 3)) e /\
     lt_lift_trace_seed L e (lt_quat_h L e) = (N,a,b)
     ==> ?(M:B ring) theta.
           number_field K6 /\ number_field M /\
           ring_homomorphism(K6,M) I /\ ring_homomorphism(M,L) I /\
           extension_degree(K6,M) I = 2 /\
           galois_extension(M,L) I /\
           abelian_group(galois_group(M,L) I) /\
           group_homomorphism
             (galois_group(M,L) I,unit_group complex_ring) theta /\
           (?t. FINITE t /\
                !w. prime_ideal (ring_of_integers K6) w /\
                    ~(w = {ring_0 K6}) /\ ~(w IN t)
                    ==> b w = (&1,&0) /\
                        (!P. prime_ideal (ring_of_integers M) P /\
                             P INTER ring_carrier(ring_of_integers K6) = w
                             ==> artin_unramified_at (M,L) I theta P) /\
                        (!P1 P2.
                             prime_ideal (ring_of_integers M) P1 /\
                             prime_ideal (ring_of_integers M) P2 /\
                             P1 INTER ring_carrier(ring_of_integers K6) =
                             w /\
                             P2 INTER ring_carrier(ring_of_integers K6) =
                             w /\
                             ~(P1 = P2)
                             ==> lt_iota(a w) =
                                 artin_local_value (M,L) I theta P1 +
                                 artin_local_value (M,L) I theta P2 /\
                                 lt_iota(b w) =
                                 artin_local_value (M,L) I theta P1 *
                                 artin_local_value (M,L) I theta P2) /\
                        (!P. prime_ideal (ring_of_integers M) P /\
                             P INTER ring_carrier(ring_of_integers K6) =
                             w /\
                             (!P'. prime_ideal (ring_of_integers M) P' /\
                                   P' INTER
                                   ring_carrier(ring_of_integers K6) = w
                                   ==> P' = P)
                             ==> residue_degree
                                   (ring_of_integers K6,ring_of_integers M)
                                   I P = 2 /\
                                 a w = (&0,&0) /\
                                 lt_iota(b w) =
                                 --(artin_local_value (M,L) I theta P))) /\
           (!t. FINITE t
                ==> ?w P1 P2.
                      prime_ideal (ring_of_integers K6) w /\
                      ~(w = {ring_0 K6}) /\ ~(w IN t) /\
                      prime_ideal (ring_of_integers M) P1 /\
                      prime_ideal (ring_of_integers M) P2 /\
                      P1 INTER ring_carrier(ring_of_integers K6) = w /\
                      P2 INTER ring_carrier(ring_of_integers K6) = w /\
                      ~(P1 = P2) /\
                      artin_unramified_at (M,L) I theta P1 /\
                      artin_unramified_at (M,L) I theta P2 /\
                      ~(artin_local_value (M,L) I theta P1 =
                        artin_local_value (M,L) I theta P2))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g0:B->B` STRIP_ASSUME_TAC o
    MATCH_MP LTDG_QUAT_H_GENERATOR) THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    (LTDG_UNLET LT_DIHEDRAL_GALOIS_CHARACTER)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `theta:(B->B)->complex` STRIP_ASSUME_TAC o
    CONJUNCT1) THEN
  EXISTS_TAC
   `subfield_generated (L:B ring)
     (fixed_field L
       (group_carrier
         (subgroup_generated
           (galois_group(subfield_generated L {},L) I) {g0:B->B})))` THEN
  EXISTS_TAC `theta:(B->B)->complex` THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`]
    (LTDG_UNLET LT_DIHEDRAL_GALOIS_FIELDS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [0; 1; 2; 3; 6; 7; 11]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL
     [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`; `theta:(B->B)->complex`;
      `N:B->bool`; `a:(B->bool)->int#int`; `b:(B->bool)->int#int`]
     (LTDG_UNLET LT_DIHEDRAL_GALOIS_TABLE)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `t:(B->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`L:B ring`; `e:(B->B)->int^2^2`; `g0:B->B`; `theta:(B->B)->complex`;
      `t:(B->bool)->bool`]
     (LTDG_UNLET LT_DIHEDRAL_GALOIS_SPLIT_PRIME)) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := ltdihedralgalois_saved_interface;;
