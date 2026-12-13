(* ========================================================================= *)
(* The tame character at a place of Q-bar. For k Galois over its prime field *)
(* Q0 = subfield_generated k {}, a place (v,m) of k (v a valuation subring,  *)
(* m its maximal ideal) and f in the inertia group I_V = inertia_group(Q0,k) *)
(* I (ring_of_integers k) (m INTER ring_carrier(ring_of_integers k)) of      *)
(* FLT/qbar.ml, the tame character tame_character (k,v,m) z f of qbar.ml is  *)
(* the residue of f z / z in quotient_ring (subring_generated k v) m. The    *)
(* file adds no constants.                                                   *)
(*                                                                           *)
(* Contents. QBAR_INERTIA_GROUP_SUBRING_EQ: I_V has the carrier of the       *)
(* subring form inertia_group(Q0,k) I (subring_generated k v) m used by      *)
(* galrep.ml, so every result here holds in either form. On I_V the tame     *)
(* character is multiplicative with the second factor anywhere in Gal(k/Q0)  *)
(* (TAME_CHARACTER_MUL), is an n-th root of unity when f fixes z^n           *)
(* (TAME_CHARACTER_POW_EQ_1, and TAME_CHARACTER_POW_SQ_SUB_1 for z^(p^2 - 1) *)
(* = p), does not depend on the choice of a (q^2 - 1)-th root of q           *)
(* (TAME_CHARACTER_EQ_POW_SQ_SUB_1), and is 1 at an inertia element made     *)
(* from a ring automorphism that fixes z (TAME_CHARACTER_RING_AUTOMORPHISM); *)
(* TAME_CHARACTER_UNIT_MUL is QBAR_INERTIA_GROUP_TAME_UNIT for the subring   *)
(* form.                                                                     *)
(* TAME_CHARACTER_PRIMITIVE_ROOT: for k algebraically closed, z^n = p and p  *)
(* not dividing n, some f IN I_V has tame character of order exactly n.      *)
(* TAME_CHARACTER_EQ_1_MOVES_ROOT: for z^(q^2 - 1) = q and a prime lam other *)
(* than q, some f IN I_V has tame character 1 at z and moves a lam-th root   *)
(* of z.                                                                     *)
(* TAME_CHARACTER_SUB_ONE_EQ_OF_NUM: for z in v with residue 1,              *)
(* z <> 1 and a ring endomorphism s of k with s z = z^a, the tame character  *)
(* of z - 1 at s is a, i.e. ring_of_num of the residue field at a.           *)
(* QBAR_INERTIA_NEG_SQRT_PRIME: for an odd prime p, a place (v,m) of k over  *)
(* p and s with s^2 = p, some f in the inertia group of the place (subring   *)
(* form) has f s = -s.                                                       *)
(*                                                                           *)
(* Wild elements. f in a Galois group of l is wild at a place (v,m) of l     *)
(* when f z / z - 1 IN m for every nonzero z; the condition is written out   *)
(* in each statement. Powers of a wild element are wild                      *)
(* (VALUATION_SUBRING_WILD_POW), and a wild f with f^n y = y fixes y when n  *)
(* is a unit at v (VALUATION_SUBRING_WILD_FIXED_POW, by (f^j y - y) / (f y - *)
(* y) == j (mod m)). At a place of Q-bar over the prime q, a wild f has a    *)
(* power f^(q^a) fixing any given finite set                                 *)
(* (QBAR_INERTIA_WILD_PRIME_POW_FIXES, the form needed for                   *)
(* galois_rep_finite_level: f^N x = x for some N > 0 by                      *)
(* QBAR_GALOIS_GROUP_POW_FIXES, and with N = q^a n', q not dividing n', the  *)
(* wild f^(q^a) fixes x), and the commutator of two elements of I_V is wild  *)
(* (QBAR_INERTIA_GROUP_COMMUTATOR_WILD, as the tame character is             *)
(* multiplicative with values in a field). ANT/ramification_groups.ml is not *)
(* needed.                                                                   *)
(*                                                                           *)
(* Route of TAME_CHARACTER_PRIMITIVE_ROOT (Kummer theory with qbar.ml only). *)
(* I_V fixes the n-th roots of unity, as f x - x IN m and distinct n-th      *)
(* roots of unity stay distinct modulo m (QBAR_INERTIA_GROUP_ROOTS_OF_UNITY, *)
(* by QBAR_ROOTS_OF_UNITY_EQ_MOD), so phi(f) = f z / z is a homomorphism     *)
(* from I_V to the group mu_n of size n                                      *)
(* (ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY). With d the size of  *)
(* its image H, every h IN H has h^d = 1 (GROUP_POW_GROUP_ORDER), so I_V     *)
(* fixes z^d, and QBAR_INERTIA_GROUP_FIXED_UNIT writes z^d = p^s u with u a  *)
(* unit of v. Then p^(s n) u^n = p^d, so s n = d (QBAR_PRIME_POW_UNIT_EQ: p  *)
(* is not a unit of v), and with 0 < d <= n this gives d = n and H = mu_n. A *)
(* primitive n-th root of unity in H has a residue of order n, again by      *)
(* QBAR_ROOTS_OF_UNITY_EQ_MOD.                                               *)
(*                                                                           *)
(* Needs: FLT/qbar.ml only (a leaf file with qbar.ml's closure, kept         *)
(* free of heavier edges).                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 17 theorems of this file are kept.  *)

needs "FLT/qbar.ml";;

(* ------------------------------------------------------------------------- *)
(* The two forms of the inertia group at a place.                            *)
(* ------------------------------------------------------------------------- *)

(* The O_k form I_V of qbar.ml and the subring form of the inertia group at  *)
(* a place have the same carrier (QBAR_INERTIA_GROUP_SUBRING_EQ): both are   *)
(* the f IN Gal(k/Q0) with IMAGE f v = v and f a - a IN m for a IN v, by     *)
(* QBAR_INERTIA_GROUP_VALUATION, INERTIA_GROUP_GEN and                       *)
(* VALUATION_SUBRING_DECOMPOSITION_GROUP.                                    *)

let QBAR_INERTIA_GROUP_SUBRING_EQ = prove
 (`!(k:A ring) v m.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> group_carrier
             (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers k))) =
            group_carrier
             (inertia_group(subfield_generated k {},k) I
               (subring_generated k v) m)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QBAR_INERTIA_GROUP_VALUATION] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k (v:A->bool)) = v`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_MESON_TAC[valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `subring_generated k (v:A->bool)`; `m:A->bool`]
    (CONJUNCT1 INERTIA_GROUP)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[VALUATION_SUBRING_DECOMPOSITION_GROUP; IN_ELIM_THM;
                   SUBSET_REFL];
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[DECOMPOSITION_GROUP] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* I_V fixes every n-th root of unity for p not dividing n                   *)
(* (QBAR_INERTIA_GROUP_ROOTS_OF_UNITY): x lies in v, f x - x IN m and f x is *)
(* again an n-th root of unity, so f x = x by QBAR_ROOTS_OF_UNITY_EQ_MOD.    *)

let QBAR_INERTIA_GROUP_ROOTS_OF_UNITY = prove
 (`!(k:A ring) p v m f x n.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k))) /\
        x IN ring_carrier k /\ ring_pow k x n = ring_1 k /\ ~(p divides n)
        ==> f x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
    IMAGE (f:A->A) v = v /\ (!a. a IN v ==> ring_sub k (f a) a IN m)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN group_carrier
            (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers (k:A ring))))` THEN
    ASM_SIMP_TAC[QBAR_INERTIA_GROUP_VALUATION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(n = 0) /\ field(k:A ring) /\ ring_ideal (subring_generated k v) m /\
                ~(ring_1 k IN m)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
      ASM_SMT_TAC[valuation_subring];
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
      FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
      REWRITE_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`]
      VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[TAUT `p \/ ~q <=> q ==> p`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `ring_inv k (x:A)`; `n:num`] RING_POW_IN_IDEAL) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[GSYM RING_INV_POW; RING_INV_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (f:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC QBAR_ROOTS_OF_UNITY_EQ_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `n:num`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(f:A->A) x IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM((fun th -> SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
    MATCH_MP RING_HOMOMORPHISM_1 th; ASSUME `(x:A) IN ring_carrier k`;
    ASSUME `ring_pow k (x:A) n = ring_1 k`]) o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism"
    with Failure _ -> false)));;

(* ------------------------------------------------------------------------- *)
(* The tame character on the inertia group.                                  *)
(* ------------------------------------------------------------------------- *)

(* TAME_CHARACTER_MUL: (f o g) z / z = f(g z / z) (f z / z); when g z / z IN *)
(* v, f moves it within its residue class, and otherwise f(g z / z) is not   *)
(* in v either while f z / z is a unit, so both sides are 0.                 *)

let TAME_CHARACTER_MUL = prove
 (`!(k:A ring) v m z f g.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        z IN ring_carrier k /\ ~(z = ring_0 k) /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k))) /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> tame_character (k,v,m) z (f o g) =
            ring_mul (quotient_ring (subring_generated k v) m)
             (tame_character (k,v,m) z f) (tame_character (k,v,m) z g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ (v:A->bool) subring_of k /\
    ring_carrier(subring_generated k v) = v /\
    ring_ideal (subring_generated k v) m /\
    algebraic_extension(subfield_generated k {},k) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
    IMAGE (f:A->A) v = v /\ (!a. a IN v ==> ring_sub k (f a) a IN m)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN group_carrier
            (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers (k:A ring))))` THEN
    ASM_SIMP_TAC[QBAR_INERTIA_GROUP_VALUATION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,k) (f:A->A) /\ ring_homomorphism(k,k) (g:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    QBAR_INERTIA_GROUP_DIV_UNIT_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) z IN ring_carrier k /\ (g:A->A) z IN ring_carrier k /\
    ring_div k (g z) z IN ring_carrier k /\
    f(ring_div k (g z) z) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER; RING_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k ((f o g) z) z =
    ring_mul k ((f:A->A) (ring_div k ((g:A->A) z) z)) (ring_div k (f z) z)`
  (LABEL_TAC "coc") THENL
   [REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(g:A->A) z = ring_mul k (ring_div k (g z) z) z`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
    THENL
     [MATCH_MP_TAC(GSYM(REWRITE_RULE[IMP_IMP] (prove
       (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                   ~(b = ring_0 f)
                   ==> ring_mul f (ring_div f a b) b = a`,
        FIELD_TAC)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
       ASSUME `ring_div k ((g:A->A) z) z IN ring_carrier k`;
       ASSUME `(z:A) IN ring_carrier k`]) o
      check (fun th -> concl th = `ring_homomorphism(k,k) (f:A->A)`)) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!f a b c:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                   c IN ring_carrier f /\ ~(c = ring_0 f)
                   ==> ring_div f (ring_mul f a b) c =
                       ring_mul f a (ring_div f b c)`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tame_character] THEN USE_THEN "coc" SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ring_div k ((g:A->A) z) z IN v` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `(f:A->A) (ring_div k (g z) z) IN v` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (f:A->A) v = v` THEN
      UNDISCH_TAC `ring_div k ((g:A->A) z) z IN v` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k ((f:A->A) (ring_div k (g z) z)) (ring_div k (f z) z) IN v`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `(f:A->A) (ring_div k (g z) z)`;
                   `ring_div k ((f:A->A) z) z`]
      QUOTIENT_RING_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_coset (subring_generated k v) m
       ((f:A->A) (ring_div k (g z) z)) =
      ring_coset (subring_generated k v) m (ring_div k ((g:A->A) z) z)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_COSET_EQ; RING_SUB_SUBRING_GENERATED]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ring_div k ((g:A->A) z) z`;
      EXISTS_TAC `ring_div k ((f:A->A) z) z`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((f:A->A) (ring_div k (g z) z) IN v)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ring_div k ((g:A->A) z) z IN v)` THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      concl th = `(f:A->A) IN group_carrier(galois_group
                    (subfield_generated k {},k) I)`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INJECTIVE) THEN DISCH_TAC THEN
    UNDISCH_TAC `IMAGE (f:A->A) v = v` THEN
    UNDISCH_TAC `(f:A->A) (ring_div k (g z) z) IN v` THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul k ((f:A->A) (ring_div k (g z) z)) (ring_div k (f z) z) IN v)`
  (fun th -> REWRITE_TAC[th]) THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((f:A->A) (ring_div k (g z) z) IN v)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(f:A->A) (ring_div k (g z) z) =
      ring_mul k (ring_mul k (f (ring_div k (g z) z)) (ring_div k (f z) z))
                 (ring_inv k (ring_div k (f z) z))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GSYM(REWRITE_RULE[IMP_IMP] (prove
       (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                   ~(b = ring_0 f)
                   ==> ring_mul f (ring_mul f a b) (ring_inv f b) = a`,
        FIELD_TAC)))) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_unit k (ring_div k ((f:A->A) z) z)` THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RZERO THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
  EXISTS_TAC `ring_div k ((f:A->A) z) z` THEN ASM_REWRITE_TAC[]);;

(* If f IN I_V fixes z^n, the tame character of z at f is an n-th root of    *)
(* unity in the residue field (TAME_CHARACTER_POW_EQ_1): (f z / z)^n =       *)
(* f(z^n) / z^n = 1.                                                         *)

let TAME_CHARACTER_POW_EQ_1 = prove
 (`!(k:A ring) v m z f n.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        z IN ring_carrier k /\ ~(z = ring_0 k) /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k))) /\
        f(ring_pow k z n) = ring_pow k z n
        ==> ring_pow (quotient_ring (subring_generated k v) m)
             (tame_character (k,v,m) z f) n =
            ring_1 (quotient_ring (subring_generated k v) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ (v:A->bool) subring_of k /\
    ring_carrier(subring_generated k v) = v /\
    ring_ideal (subring_generated k v) m /\
    algebraic_extension(subfield_generated k {},k) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN group_carrier
            (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers (k:A ring))))` THEN
    ASM_SIMP_TAC[QBAR_INERTIA_GROUP_VALUATION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,k) (f:A->A) /\ (f:A->A) z IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM; GALOIS_GROUP_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    QBAR_INERTIA_GROUP_DIV_UNIT_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tame_character] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM((fun th -> SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
    ASSUME `ring_carrier(subring_generated k (v:A->bool)) = v`;
    ASSUME `ring_div k ((f:A->A) z) z IN v`]) o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism" &&
        rand(concl th) = `ring_coset (subring_generated k (v:A->bool)) m`
    with Failure _ -> false)) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_1; RING_POW_SUBRING_GENERATED;
               CONJUNCT2 SUBRING_GENERATED] THEN
  AP_TERM_TAC THEN REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier k /\ ring_inv k z IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; GSYM RING_INV_POW] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th
     |> SPEC `z:A` |> SPEC `n:num` |> C MP (ASSUME `(z:A) IN ring_carrier k`))])
    o check (fun th -> concl th = `ring_homomorphism(k,k) (f:A->A)`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]);;

(* TAME_CHARACTER_POW_SQ_SUB_1: the case z^(p^2 - 1) = p, since f fixes p.   *)

let TAME_CHARACTER_POW_SQ_SUB_1 = prove
 (`!(k:A ring) p v m z f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        z IN ring_carrier k /\ ring_pow k z (p EXP 2 - 1) = ring_of_num k p /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> ring_pow (quotient_ring (subring_generated k v) m)
             (tame_character (k,v,m) z f) (p EXP 2 - 1) =
            ring_1 (quotient_ring (subring_generated k v) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TAME_CHARACTER_POW_EQ_1 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_pow k (ring_0 k) (p EXP 2 - 1) = ring_of_num (k:A ring) p` THEN
    REWRITE_TAC[RING_POW_ZERO] THEN
    SUBGOAL_THEN `~(p EXP 2 - 1 = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      REWRITE_TAC[EXP_2] THEN
      DISCH_TAC THEN MATCH_MP_TAC(ARITH_RULE `2 <= x ==> ~(x - 1 = 0)`) THEN
      MATCH_MP_TAC(ARITH_RULE `2 <= p /\ p <= p * p ==> 2 <= p * p`) THEN
      ASM_REWRITE_TAC[LE_SQUARE_REFL];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_MESON_TAC[PRIME_0];
    SUBGOAL_THEN
     `(f:A->A) IN
      group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers (k:A ring))))` THEN
      ASM_SIMP_TAC[QBAR_INERTIA_GROUP_VALUATION;
                   GALOIS_IMP_ALGEBRAIC_EXTENSION; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,k) (f:A->A)` MP_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN(fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th])]]);;

(* ------------------------------------------------------------------------- *)
(* Primitive values of the tame character.                                   *)
(* ------------------------------------------------------------------------- *)

(* TAME_CHARACTER_SUB_ONE_EQ_OF_NUM: for z in v with residue 1, z <> 1 and a *)
(* ring endomorphism s of k with s z = z^a, the tame character of z - 1 at s *)
(* is a. Here s(z - 1) / (z - 1) = w with w = 1 + z + ... + z^(a-1) (built   *)
(* by induction on a as w(a+1) = z w(a) + 1), and w - a IN m since z - 1 IN  *)
(* m.                                                                        *)

let TAME_CHARACTER_SUB_ONE_EQ_OF_NUM = prove
 (`!(k:A ring) v m z s a.
        field k /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        z IN v /\
        ring_coset (subring_generated k v) m z =
        ring_1 (quotient_ring (subring_generated k v) m) /\
        ~(z = ring_1 k) /\ ring_homomorphism(k,k) s /\ s z = ring_pow k z a
        ==> tame_character (k,v,m) (ring_sub k z (ring_1 k)) s =
            ring_of_num (quotient_ring (subring_generated k v) m) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(v:A->bool) subring_of k /\ ring_carrier(subring_generated k v) = v /\
    ring_ideal (subring_generated k v) m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:A->bool) SUBSET ring_carrier k /\ ring_1 k IN v /\
    (!x y. x IN v /\ y IN v ==> ring_add k x y IN v) /\
    (!x y. x IN v /\ y IN v ==> ring_mul k x y IN v) /\
    (!n. ring_of_num k n IN v) /\ (m:A->bool) SUBSET v /\ ring_0 k IN m /\
    (!x y. x IN m /\ y IN m ==> ring_add k x y IN m) /\
    (!x y. x IN v /\ y IN m ==> ring_mul k x y IN m) /\
    (!x y. ring_sub (subring_generated k v) x y = ring_sub k x y)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_sub; SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      IN_RING_IDEAL_ADD) THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      IN_RING_IDEAL_LMUL) THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      IN_RING_IDEAL_0) THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      RING_IDEAL_IMP_SUBSET) THEN
    MP_TAC(ISPEC `subring_generated k (v:A->bool)` RING_OF_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subring_of] o
      check (fun th -> concl th = `(v:A->bool) subring_of k`)) THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k z (ring_1 k) IN (m:A->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_coset (subring_generated k v) m (z:A) =
      ring_1 (quotient_ring (subring_generated k v) m)` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_1] THEN REWRITE_TAC[SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[RING_COSET_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?w:A. w IN v /\
              ring_mul k (ring_sub k z (ring_1 k)) w =
              ring_sub k (ring_pow k z n) (ring_1 k) /\
              ring_sub k w (ring_of_num k n) IN m`
  (MP_TAC o SPEC `a:num`) THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `ring_0 k:A` THEN REWRITE_TAC[ring_pow; ring_of_num] THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`] (RING_RULE
       `!r z:A. ring_mul r (ring_sub r z (ring_1 r)) (ring_0 r) =
                ring_sub r (ring_1 r) (ring_1 r)`)) THEN
      MP_TAC(ISPEC `k:A ring` (RING_RULE
       `!r:A ring. ring_sub r (ring_0 r) (ring_0 r) = ring_0 r`)) THEN
      ASM_SIMP_TAC[] THEN ASM SET_TAC[];
      FIRST_X_ASSUM(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_add k (ring_mul k z w) (ring_1 k):A` THEN
      SUBGOAL_THEN
       `(w:A) IN ring_carrier k /\ ring_pow k z n IN ring_carrier k /\
        ring_of_num k n IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW; RING_OF_NUM] THEN ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ring_pow; ring_of_num] THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `z:A`; `w:A`; `ring_pow k z n:A`]
         (RING_RULE
          `!r z w p:A. ring_mul r (ring_sub r z (ring_1 r)) w =
                       ring_sub r p (ring_1 r)
                       ==> ring_mul r (ring_sub r z (ring_1 r))
                            (ring_add r (ring_mul r z w) (ring_1 r)) =
                           ring_sub r (ring_mul r z p) (ring_1 r)`)) THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `z:A`; `w:A`; `ring_of_num k n:A`]
         (RING_RULE
          `!r z w n:A. ring_sub r (ring_add r (ring_mul r z w) (ring_1 r))
                                  (ring_add r n (ring_1 r)) =
                       ring_add r (ring_mul r z (ring_sub r w n))
                                  (ring_mul r n (ring_sub r z (ring_1 r)))`))
        THEN ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
        ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (s(ring_sub k z (ring_1 k))) (ring_sub k z (ring_1 k)) = (w:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `s:A->A`] RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `s:A->A`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPECL [`z:A`; `ring_1 k:A`]) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `ring_mul k (ring_sub k z (ring_1 k)) w =
      ring_sub k (ring_pow k z a) (ring_1 k:A)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_sub k z (ring_1 k):A`; `w:A`]
     (prove
      (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                  ~(a = ring_0 f) ==> ring_div f (ring_mul f a b) a = b`,
       FIELD_TAC))) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tame_character] THEN
  MP_TAC(ISPECL
   [`subring_generated k (v:A->bool)`;
    `quotient_ring (subring_generated k v) (m:A->bool)`;
    `ring_coset (subring_generated k v) (m:A->bool)`]
   RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_OF_NUM_SUBRING_GENERATED] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[RING_COSET_EQ]);;

(* In v over p, p^a u = p^b with u a unit of v forces a = b                  *)
(* (QBAR_PRIME_POW_UNIT_EQ), as p is in m and so is not a unit of v.         *)

let QBAR_PRIME_POW_UNIT_EQ = prove
 (`!(k:A ring) p v m u a b.
        ring_char k = 0 /\ prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        ring_unit (subring_generated k v) u /\
        ring_mul k (ring_pow k (ring_of_num k p) a) u =
        ring_pow k (ring_of_num k p) b
        ==> a = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ (v:A->bool) subring_of k /\
    ring_carrier(subring_generated k v) = v /\
    ring_ideal (subring_generated k v) m /\ m SUBSET v /\
    ~(ring_1 k IN m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  ABBREV_TAC `P = ring_of_num k p:A` THEN
  SUBGOAL_THEN
   `(P:A) IN m /\ P IN v /\ P IN ring_carrier k /\ ~(P = ring_0 k) /\
    !x. x IN v /\ ring_mul k P x = ring_1 k ==> F`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN FIRST_ASSUM(MP_TAC o SPEC `&p:int`) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; int_divides] THEN MESON_TAC[INT_MUL_RID];
      DISCH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      EXPAND_TAC "P" THEN REWRITE_TAC[RING_OF_NUM];
      EXPAND_TAC "P" THEN ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_MESON_TAC[PRIME_0];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                     `P:A`; `x:A`] IN_RING_IDEAL_RMUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_unit (subring_generated k v) (u:A)` THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier k /\
    !j. ring_pow k (P:A) j IN v /\
        ring_pow k P j IN ring_carrier k /\ ~(ring_pow k P j = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
    GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ_CASES_TAC(ARITH_RULE `a < b \/ a = b \/ b < (a:num)`) THENL
   [ALL_TAC; ALL_TAC] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  FIRST_X_ASSUM(CHOOSE_THEN SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [LT_EXISTS]) THENL
   [SUBGOAL_THEN `u = ring_pow k (P:A) (SUC d)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_pow k (P:A) a`] THEN
      ASM_SIMP_TAC[FIELD_REGULAR; RING_POW] THEN
      ASM_SIMP_TAC[GSYM RING_POW_ADD];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `ring_mul k (ring_pow k (P:A) d) (ring_inv k u)` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> t = `F`)) (concl th))) THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_POW] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN ASM_SIMP_TAC[FIELD_MUL_RINV];
    SUBGOAL_THEN `ring_mul k (ring_pow k (P:A) (SUC d)) u = ring_1 k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_pow k (P:A) b`] THEN
      ASM_SIMP_TAC[FIELD_REGULAR; RING_POW; RING_MUL; RING_1; RING_MUL_RID] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; GSYM RING_POW_ADD; RING_POW];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul k (ring_pow k (P:A) d) u` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> t = `F`)) (concl th))) THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW] THEN
    ASM_REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)]]);;

(* TAME_CHARACTER_PRIMITIVE_ROOT, by the Kummer argument of the file header. *)

let TAME_CHARACTER_PRIMITIVE_ROOT = prove
 (`!(k:A ring) p v m z n.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\
        ~(p divides n) /\
        z IN ring_carrier k /\ ring_pow k z n = ring_of_num k p
        ==> ?f. f IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (ring_of_integers k)
                         (m INTER ring_carrier(ring_of_integers k))) /\
                ring_order (quotient_ring (subring_generated k v) m)
                 (tame_character (k,v,m) z f) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ (v:A->bool) subring_of k /\
    ring_carrier(subring_generated k v) = v /\
    ring_ideal (subring_generated k v) m /\
    algebraic_extension(subfield_generated k {},k) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET v /\ ~(ring_1 k IN m) /\ ~(n = 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
        RING_IDEAL_IMP_SUBSET) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
      SIMP_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN (m:A->bool) /\ ring_of_num k p IN v /\
    ~(ring_of_num k p = ring_0 k) /\ ~(z = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `p /\ (p ==> q) /\ r /\ (r ==> s) ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `&p:int` o check (is_forall o concl)) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; int_divides] THEN MESON_TAC[INT_MUL_RID];
      ASM SET_TAC[];
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      ASM_MESON_TAC[PRIME_0];
      DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow k (ring_0 k) n = ring_of_num (k:A ring) p` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`]
      VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `ring_inv k (z:A)`; `n:num`] RING_POW_IN_IDEAL) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[GSYM RING_INV_POW] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `ring_of_num k p:A`; `ring_inv k (ring_of_num k p):A`]
      IN_RING_IDEAL_LMUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `MU = {x:A | x IN ring_carrier k /\ ring_pow k x n = ring_1 k}` THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier
             (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers k)))
        ==> f IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            ring_homomorphism(k,k) (f:A->A) /\ f z IN ring_carrier k /\
            ring_div k (f z) z IN v /\ ring_div k (f z) z IN MU /\
            ~(ring_div k (f z) z = ring_0 k) /\
            ring_mul k (ring_div k (f z) z) z = f z`
  (LABEL_TAC "phi") THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers (k:A ring))))` THEN
      ASM_SIMP_TAC[QBAR_INERTIA_GROUP_VALUATION; IN_ELIM_THM];
      DISCH_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
      QBAR_INERTIA_GROUP_DIV_UNIT_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "MU" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th
        |> SPEC `z:A` |> SPEC `n:num`
        |> C MP (ASSUME `(z:A) IN ring_carrier k`))])
        o check (fun th -> concl th = `ring_homomorphism(k,k) (f:A->A)`)) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM((fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th])
        o check (fun th -> concl th = `ring_homomorphism(k,k) (f:A->A)`)) THEN
      MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[RING_OF_NUM];
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                   ~(b = ring_0 f)
                   ==> ring_mul f (ring_div f a b) b = a`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g. f IN group_carrier
               (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k))) /\
          g IN group_carrier
               (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k)))
          ==> ring_div k (((f:A->A) o (g:A->A)) z) z =
              ring_mul k (ring_div k (f z) z) (ring_div k (g z) z)`
  (LABEL_TAC "phimul") THENL
   [MAP_EVERY X_GEN_TAC [`f:A->A`; `g:A->A`] THEN STRIP_TAC THEN
    USE_THEN "phi" (fun th -> MP_TAC(MATCH_MP th (ASSUME
      `f IN group_carrier
            (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers (k:A ring))))`))) THEN
    USE_THEN "phi" (fun th -> MP_TAC(MATCH_MP th (ASSUME
      `g IN group_carrier
            (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers (k:A ring))))`))) THEN
    EXPAND_TAC "MU" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(f:A->A) (ring_div k ((g:A->A) z) z) = ring_div k (g z) z`
    ASSUME_TAC THENL
     [MATCH_MP_TAC QBAR_INERTIA_GROUP_ROOTS_OF_UNITY THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                            `n:num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM((fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> concl th =
        `ring_mul k (ring_div k ((g:A->A) z) z) z = g z`)) THEN
    FIRST_ASSUM((fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
       ASSUME `ring_div k ((g:A->A) z) z IN ring_carrier k`;
       ASSUME `(z:A) IN ring_carrier k`]) o
      check (fun th -> concl th = `ring_homomorphism(k,k) (f:A->A)`)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!f a b c:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                   c IN ring_carrier f /\ ~(c = ring_0 f)
                   ==> ring_div f (ring_mul f a b) c =
                       ring_mul f (ring_div f b c) a`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `H = IMAGE (\f:A->A. ring_div k (f z) z)
              (group_carrier
                (inertia_group(subfield_generated k {},k) I
                  (ring_of_integers k)
                  (m INTER ring_carrier(ring_of_integers k))))` THEN
  SUBGOAL_THEN
   `(H:A->bool) subgroup_of unit_group k /\ H SUBSET MU /\ FINITE H`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "H" THEN
      MP_TAC(ISPECL
       [`inertia_group(subfield_generated k {},k) I
          (ring_of_integers k)
          (m INTER ring_carrier(ring_of_integers (k:A ring)))`;
        `unit_group (k:A ring)`; `\f:A->A. ring_div k (f z) z`]
        SUBGROUP_GROUP_IMAGE) THEN
      REWRITE_TAC[group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM; CONJUNCT2 INERTIA_GROUP] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
        USE_THEN "phi" (fun th -> MP_TAC(MATCH_MP th (ASSUME
          `f IN group_carrier
                (inertia_group(subfield_generated k {},k) I
                   (ring_of_integers k)
                   (m INTER ring_carrier(ring_of_integers (k:A ring))))`))) THEN
        EXPAND_TAC "MU" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[FIELD_UNIT];
        MAP_EVERY X_GEN_TAC [`f:A->A`; `g:A->A`] THEN STRIP_TAC THEN
        USE_THEN "phimul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "H" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `MU:A->bool` THEN ASM_SMT_TAC[HAS_SIZE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!h:A. h IN H ==> ring_pow k h (CARD H) = ring_1 k`
  (LABEL_TAC "Hpow") THENL
   [X_GEN_TAC `h:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated (unit_group k) (H:A->bool)`; `h:A`]
      GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED; UNIT_GROUP_POW;
                 CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier
             (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers k)))
        ==> f(ring_pow k z (CARD(H:A->bool))) = ring_pow k (z:A) (CARD H)`
  (LABEL_TAC "fix") THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    USE_THEN "phi" (fun th -> MP_TAC(MATCH_MP th (ASSUME
      `f IN group_carrier
            (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers (k:A ring))))`))) THEN
    EXPAND_TAC "MU" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_div k ((f:A->A) z) z IN H` ASSUME_TAC THENL
     [EXPAND_TAC "H" THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `f:A->A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
       ASSUME `(z:A) IN ring_carrier k`]) o
      check (fun th -> concl th = `ring_homomorphism(k,k) (f:A->A)`)) THEN
    FIRST_X_ASSUM((fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) o
      check (fun th -> concl th =
        `ring_mul k (ring_div k ((f:A->A) z) z) z = f z`)) THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    USE_THEN "Hpow" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
      `ring_div k ((f:A->A) z) z IN H`)]) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `ring_pow k (z:A) (CARD(H:A->bool))`]
    QBAR_INERTIA_GROUP_FIXED_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_POW_EQ_0]];
    DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `u:A`
      STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier k /\
    ring_unit (subring_generated k v) (ring_pow k (u:A) n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_unit (subring_generated k v) (u:A)` THEN
      ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
      ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `u:A`; `n:num`]
        RING_UNIT_POW) THEN
      ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k (ring_of_num k p) (s * n)) (ring_pow k (u:A) n) =
    ring_pow k (ring_of_num k p) (CARD(H:A->bool))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_of_num k p IN ring_carrier (k:A ring) /\
                  ring_pow k (ring_of_num k p) s IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [SIMP_TAC[RING_OF_NUM; RING_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_MUL] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_POW] THEN
    REWRITE_TAC[GSYM(ASSUME `ring_pow k (z:A) (CARD(H:A->bool)) =
       ring_mul k (ring_pow k (ring_of_num k p) s) u`)] THEN
    ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[RING_POW_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `s * n = CARD(H:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC QBAR_PRIME_POW_UNIT_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                          `ring_pow k (u:A) n`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(H:A->bool) = n` ASSUME_TAC THENL
   [SUBGOAL_THEN `CARD(H:A->bool) <= n /\ ~(CARD H = 0)` MP_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `CARD(MU:A->bool) = n /\ FINITE MU` STRIP_ASSUME_TAC
        THENL [ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          concl th = `CARD(MU:A->bool) = n`)) THEN
        MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[CARD_EQ_0] THEN EXPAND_TAC "H" THEN
        REWRITE_TAC[IMAGE_EQ_EMPTY] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        EXISTS_TAC `I:A->A` THEN
        MP_TAC(ISPEC
         `inertia_group(subfield_generated k {},k) I
           (ring_of_integers k)
           (m INTER ring_carrier(ring_of_integers (k:A ring)))` GROUP_ID) THEN
        REWRITE_TAC[CONJUNCT2 INERTIA_GROUP]];
      UNDISCH_TAC `s * n = CARD(H:A->bool)` THEN
      SPEC_TAC(`CARD(H:A->bool)`,`d:num`) THEN GEN_TAC THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_CASES_TAC `s = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      MP_TAC(SPECL [`1`; `s:num`; `n:num`] LE_MULT_RCANCEL) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      UNDISCH_TAC `~(s = 0)` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A) IN H` MP_TAC THENL
   [SUBGOAL_THEN `H:A->bool = MU` SUBST1_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_SMT_TAC[HAS_SIZE];
      EXPAND_TAC "MU" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_POW_RING_ORDER]];
    ALL_TAC] THEN
  EXPAND_TAC "H" THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  EXISTS_TAC `f:A->A` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "phi" (fun th -> MP_TAC(MATCH_MP th (ASSUME
      `f IN group_carrier
            (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers (k:A ring))))`))) THEN
  EXPAND_TAC "MU" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[tame_character] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `w = ring_div k ((f:A->A) z) z`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated k v) m (w:A) IN
    ring_carrier(quotient_ring (subring_generated k v) m)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ORDER_UNIQUE] THEN X_GEN_TAC `l:num` THEN
  FIRST_ASSUM((fun th -> SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
    ASSUME `ring_carrier(subring_generated k (v:A->bool)) = v`;
    ASSUME `(w:A) IN v`]) o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism" &&
        rand(concl th) = `ring_coset (subring_generated k (v:A->bool)) m`
    with Failure _ -> false)) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_1; RING_POW_SUBRING_GENERATED;
               CONJUNCT2 SUBRING_GENERATED] THEN
  SUBGOAL_THEN `ring_pow k (w:A) l IN v /\ ring_1 k IN v` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[IN_SUBRING_POW] THEN ASM_SMT_TAC[subring_of];
         ALL_TAC] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_SUB_SUBRING_GENERATED] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `l:num`] RING_POW_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC QBAR_ROOTS_OF_UNITY_EQ_MOD THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `n:num`] THEN
    ASM_SIMP_TAC[RING_POW; RING_1; RING_POW_ONE] THEN
    ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_1] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* Wild elements.                                                            *)
(* ------------------------------------------------------------------------- *)

(* VALUATION_SUBRING_WILD_POW: the powers of a wild element are wild. f maps *)
(* m into m, as f x = (f x / x) x with f x / x IN v, and f^(n+1) z / z - 1 = *)
(* (f z / z) (f a - 1) + (f z / z - 1) with a = f^n z / z.                   *)

let VALUATION_SUBRING_WILD_POW = prove
 (`!(h:A->B) k l v m f n.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        f IN group_carrier(galois_group(k,l) h) /\
        (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
             ==> ring_sub l (ring_div l (f z) z) (ring_1 l) IN m)
        ==> !z. z IN ring_carrier l /\ ~(z = ring_0 l)
                ==> ring_sub l
                     (ring_div l (group_pow (galois_group(k,l) h) f n z) z)
                     (ring_1 l) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(l:B ring) /\ (v:B->bool) subring_of l /\
    ring_carrier(subring_generated l v) = v /\
    ring_ideal (subring_generated l v) m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:B->bool) SUBSET v /\ ring_0 l IN m /\ ring_1 l IN v /\
    (!x y. x IN m /\ y IN m ==> ring_add l x y IN m) /\
    (!x y. x IN v /\ y IN m ==> ring_mul l x y IN m) /\
    (!x y. x IN v /\ y IN v ==> ring_add l x y IN v)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        RING_IDEAL_IMP_SUBSET) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        IN_RING_IDEAL_0) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ASM_MESON_TAC[IN_SUBRING_1];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        IN_RING_IDEAL_ADD) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        IN_RING_IDEAL_LMUL) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ASM_MESON_TAC[IN_SUBRING_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,l) (f:B->B) /\
    (!x. x IN ring_carrier l ==> f x IN ring_carrier l) /\
    (!x. x IN ring_carrier l /\ ~(x = ring_0 l) ==> ~(f x = ring_0 l))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER];
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
      DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INJECTIVE) THEN
      DISCH_THEN(MP_TAC o SPECL [`x:B`; `ring_0 l:B`]) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; GALOIS_GROUP_RING_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier l /\ ~(z = ring_0 l)
        ==> ring_div l ((f:B->B) z) z IN v`
  (LABEL_TAC "F1") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_div l ((f:B->B) z) z =
      ring_add l (ring_sub l (ring_div l (f z) z) (ring_1 l)) (ring_1 l)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GSYM(REWRITE_RULE[IMP_IMP] (prove
       (`!r x y:B. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> ring_add r (ring_sub r x y) y = x`,
        RING_TAC)))) THEN
      ASM_SIMP_TAC[RING_DIV; RING_1];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `!x y. x IN v /\ y IN v ==> ring_add l x y IN (v:B->bool)`))
      THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(m:B->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN m ==> (f:B->B) x IN m` (LABEL_TAC "F2") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
    ASM_CASES_TAC `x = ring_0 (l:B ring)` THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->B) x = ring_mul l (ring_div l (f x) x) x`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                   ~(b = ring_0 r)
                   ==> ring_mul r (ring_div r a b) b = a`,
        FIELD_TAC))) THEN ASM_SIMP_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
        `!x y. x IN v /\ y IN m ==> ring_mul l x y IN (m:B->bool)`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[group_pow; GALOIS_GROUP; I_THM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV; RING_SUB_REFL; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  REWRITE_TAC[group_pow; GALOIS_GROUP; o_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o check (fun th ->
    free_in `n:num` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_pow (galois_group(k,l) (h:A->B)) f n z IN ring_carrier l`
  MP_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SPEC_TAC(`group_pow (galois_group(k,l) (h:A->B)) f n z`,`y:B`) THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ABBREV_TAC `a = ring_div l y (z:B)` THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier l /\ y = ring_mul l a z`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_DIV];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                   ~(b = ring_0 r)
                   ==> ring_mul r (ring_div r a b) b = a`,
        FIELD_TAC))) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    concl th = `y = ring_mul l (a:B) z`)) THEN
  DISCH_TAC THEN
  FIRST_ASSUM((fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    ASSUME `(a:B) IN ring_carrier l`; ASSUME `(z:B) IN ring_carrier l`]) o
    check (fun th -> concl th = `ring_homomorphism(l,l) (f:B->B)`)) THEN
  SUBGOAL_THEN `(f:B->B) a IN ring_carrier l /\ f z IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_div l (ring_mul l ((f:B->B) a) (f z)) z) (ring_1 l) =
    ring_add l (ring_mul l (ring_div l (f z) z) (ring_sub l (f a) (ring_1 l)))
               (ring_sub l (ring_div l (f z) z) (ring_1 l))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!r a b c:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                   c IN ring_carrier r /\ ~(c = ring_0 r)
                   ==> ring_sub r (ring_div r (ring_mul r a b) c) (ring_1 r) =
                       ring_add r (ring_mul r (ring_div r b c)
                                              (ring_sub r a (ring_1 r)))
                                  (ring_sub r (ring_div r b c) (ring_1 r))`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
    `!x y. x IN m /\ y IN m ==> ring_add l x y IN (m:B->bool)`)) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
    `!x y. x IN v /\ y IN m ==> ring_mul l x y IN (m:B->bool)`)) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub l ((f:B->B) a) (ring_1 l) = f(ring_sub l a (ring_1 l))`
  SUBST1_TAC THENL
   [FIRST_ASSUM((fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
      MATCH_MP RING_HOMOMORPHISM_1 th; RING_1;
      ASSUME `(a:B) IN ring_carrier l`]) o
      check (fun th -> concl th = `ring_homomorphism(l,l) (f:B->B)`));
    USE_THEN "F2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* VALUATION_SUBRING_WILD_FIXED_POW: a wild f with f^n y = y fixes y when n  *)
(* is a unit at v. If w = f y - y is nonzero then (f^j y - y) / w == j (mod  *)
(* m) for all j, by f^(j+1) y - y = f(f^j y - y) + w and f w / w == 1; at j  *)
(* = n this puts n in m.                                                     *)

let VALUATION_SUBRING_WILD_FIXED_POW = prove
 (`!(h:A->B) k l v m f n y.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        f IN group_carrier(galois_group(k,l) h) /\
        (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
             ==> ring_sub l (ring_div l (f z) z) (ring_1 l) IN m) /\
        ~(ring_of_num l n IN m) /\
        y IN ring_carrier l /\ group_pow (galois_group(k,l) h) f n y = y
        ==> f y = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(l:B ring) /\ (v:B->bool) subring_of l /\
    ring_carrier(subring_generated l v) = v /\
    ring_ideal (subring_generated l v) m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:B->bool) SUBSET v /\ ring_0 l IN m /\ ring_1 l IN v /\
    (!x y. x IN m /\ y IN m ==> ring_add l x y IN m) /\
    (!x y. x IN v /\ y IN m ==> ring_mul l x y IN m) /\
    (!x y. x IN v /\ y IN v ==> ring_add l x y IN v) /\
    (!x. x IN m ==> ring_neg l x IN m) /\
    (!j. ring_of_num l j IN v)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        RING_IDEAL_IMP_SUBSET) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        IN_RING_IDEAL_0) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ASM_MESON_TAC[IN_SUBRING_1];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        IN_RING_IDEAL_ADD) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        IN_RING_IDEAL_LMUL) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ASM_MESON_TAC[IN_SUBRING_ADD];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        IN_RING_IDEAL_NEG) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ASM_SIMP_TAC[IN_SUBRING_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,l) (f:B->B) /\
    (!x. x IN ring_carrier l ==> f x IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier l /\ ~(z = ring_0 l)
        ==> ring_div l ((f:B->B) z) z IN v`
  (LABEL_TAC "F1") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_div l ((f:B->B) z) z =
      ring_add l (ring_sub l (ring_div l (f z) z) (ring_1 l)) (ring_1 l)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GSYM(REWRITE_RULE[IMP_IMP] (prove
       (`!r x y:B. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> ring_add r (ring_sub r x y) y = x`,
        RING_TAC)))) THEN
      ASM_SIMP_TAC[RING_DIV; RING_1];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        concl th = `!x y. x IN v /\ y IN v ==> ring_add l x y IN (v:B->bool)`))
      THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(m:B->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN m ==> (f:B->B) x IN m` (LABEL_TAC "F2") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
    ASM_CASES_TAC `x = ring_0 (l:B ring)` THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->B) x = ring_mul l (ring_div l (f x) x) x`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                   ~(b = ring_0 r)
                   ==> ring_mul r (ring_div r a b) b = a`,
        FIELD_TAC))) THEN ASM_SIMP_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
        `!x y. x IN v /\ y IN m ==> ring_mul l x y IN (m:B->bool)`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(f:B->B) y = y` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = ring_sub l ((f:B->B) y) y` THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier l /\ ~(w = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_sub l
         (ring_div l
           (ring_sub l (group_pow (galois_group(k,l) (h:A->B)) f j y) y) w)
         (ring_of_num l j) IN m`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[group_pow; GALOIS_GROUP; I_THM; ring_of_num] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; ring_div; RING_MUL_LZERO; RING_INV; RING_0];
      ALL_TAC] THEN
    REWRITE_TAC[group_pow; GALOIS_GROUP; o_THM; ring_of_num] THEN
    SUBGOAL_THEN
     `group_pow (galois_group(k,l) (h:A->B)) f j y IN ring_carrier l`
    MP_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN
      ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_sub l
       (ring_div l
         (ring_sub l (group_pow (galois_group(k,l) (h:A->B)) f j y) y) w)
       (ring_of_num l j) IN m` THEN
    SPEC_TAC(`group_pow (galois_group(k,l) (h:A->B)) f j y`,`yy:B`) THEN
    X_GEN_TAC `yy:B` THEN REPEAT DISCH_TAC THEN
    ABBREV_TAC `b = ring_div l (ring_sub l yy y) (w:B)` THEN
    SUBGOAL_THEN
     `(b:B) IN ring_carrier l /\ yy = ring_add l (ring_mul l b w) y`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_DIV; RING_SUB];
        MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!r a b c:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                       c IN ring_carrier r /\ ~(c = ring_0 r)
                       ==> a = ring_add r (ring_mul r (ring_div r
                                            (ring_sub r a b) c) c) b`,
          FIELD_TAC))) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l ((f:B->B) yy) y = ring_add l (ring_mul l (f b) (f w)) w`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        concl th = `yy = ring_add l (ring_mul l (b:B) w) y`)) THEN
      FIRST_ASSUM((fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
        MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL;
        ASSUME `(b:B) IN ring_carrier l`; ASSUME `(w:B) IN ring_carrier l`;
        ASSUME `(y:B) IN ring_carrier l`]) o
        check (fun th -> concl th = `ring_homomorphism(l,l) (f:B->B)`)) THEN
      EXPAND_TAC "w" THEN
      SUBGOAL_THEN
       `(f:B->B) b IN ring_carrier l /\ f w IN ring_carrier l /\
        f y IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a c d:B. a IN ring_carrier r /\ c IN ring_carrier r /\
                     d IN ring_carrier r
                     ==> ring_sub r (ring_add r a c) d =
                         ring_add r a (ring_sub r c d)`,
        RING_TAC))) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:B->B) b IN ring_carrier l /\ f w IN ring_carrier l /\
      ring_of_num l j IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l
       (ring_div l (ring_add l (ring_mul l ((f:B->B) b) (f w)) w) w)
       (ring_add l (ring_of_num l j) (ring_1 l)) =
      ring_add l
       (ring_mul l (ring_div l (f w) w) (ring_sub l (f b) (ring_of_num l j)))
       (ring_mul l (ring_of_num l j)
                   (ring_sub l (ring_div l (f w) w) (ring_1 l)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b c w:B. field r /\ a IN ring_carrier r /\
                       b IN ring_carrier r /\ c IN ring_carrier r /\
                       w IN ring_carrier r /\ ~(w = ring_0 r)
                       ==> ring_sub r
                            (ring_div r (ring_add r (ring_mul r a b) w) w)
                            (ring_add r c (ring_1 r)) =
                           ring_add r
                            (ring_mul r (ring_div r b w) (ring_sub r a c))
                            (ring_mul r c (ring_sub r (ring_div r b w)
                                                      (ring_1 r)))`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
      `!x y. x IN m /\ y IN m ==> ring_add l x y IN (m:B->bool)`)) THEN
    CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
      `!x y. x IN v /\ y IN m ==> ring_mul l x y IN (m:B->bool)`)) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub l ((f:B->B) b) (ring_of_num l j) =
      f(ring_sub l b (ring_of_num l j))`
    SUBST1_TAC THENL
     [FIRST_ASSUM((fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; RING_OF_NUM;
        ASSUME `(b:B) IN ring_carrier l`]) o
        check (fun th -> concl th = `ring_homomorphism(l,l) (f:B->B)`));
      USE_THEN "F2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_SUB_REFL; ring_div; RING_MUL_LZERO; RING_INV;
               RING_SUB_LZERO; RING_OF_NUM] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~(ring_of_num l n IN (m:B->bool))` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_of_num l n = ring_neg l (ring_neg l (ring_of_num l n:B))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_NEG_NEG; RING_OF_NUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* QBAR_INERTIA_WILD_PRIME_POW_FIXES, for a finite set as in                 *)
(* galois_rep_finite_level: each x has f^N x = x with N > 0                  *)
(* (QBAR_GALOIS_GROUP_POW_FIXES); with N = q^a n', q not dividing n'         *)
(* (INDEX_DECOMPOSITION), f^(q^a) is wild and fixes x by                     *)
(* VALUATION_SUBRING_WILD_FIXED_POW, and f^(q^a) fixing x gives f^(q^(a +    *)
(* b)) fixing x.                                                             *)

let QBAR_INERTIA_WILD_PRIME_POW_FIXES = prove
 (`!(k:A ring) q v m f s.
        galois_extension(subfield_generated k {},k) I /\
        prime q /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &q divides n) /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        (!z. z IN ring_carrier k /\ ~(z = ring_0 k)
             ==> ring_sub k (ring_div k (f z) z) (ring_1 k) IN m) /\
        FINITE s /\ s SUBSET ring_carrier k
        ==> ?a. !x. x IN s
                    ==> group_pow
                         (galois_group(subfield_generated k {},k) I)
                         f (q EXP a) x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  SUBGOAL_THEN
   `!g y n. g IN group_carrier G /\ (g:A->A) y = y
            ==> group_pow G g n y = y`
  (LABEL_TAC "pfix") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow] THEN EXPAND_TAC "G" THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; I_THM; o_THM] THEN
    UNDISCH_TAC `group_pow G (g:A->A) n y = y` THEN EXPAND_TAC "G" THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b y. group_pow G (f:A->A) (q EXP a) y = y
            ==> group_pow G f (q EXP (a + b)) y = y`
  (LABEL_TAC "mono") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[EXP_ADD] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL] THEN USE_THEN "pfix" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k ==> ?a. group_pow G (f:A->A) (q EXP a) x = x`
  (LABEL_TAC "one") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->A`; `x:A`]
      QBAR_GALOIS_GROUP_POW_FIXES) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`N:num`; `q:num`] INDEX_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `index q N` THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `v:A->bool`; `m:A->bool`;
                   `group_pow G (f:A->A) (q EXP index q N)`; `d:num`; `x:A`]
      VALUATION_SUBRING_WILD_FIXED_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GSYM GROUP_POW_MUL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                     `q EXP index q N`] VALUATION_SUBRING_WILD_POW) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `&d:int` o check (fun th ->
        is_forall(concl th) && free_in `ring_of_int (k:A ring)` (concl th)))
      THEN ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; GSYM num_divides]];
    ALL_TAC] THEN
  UNDISCH_TAC `s SUBSET ring_carrier (k:A ring)` THEN
  UNDISCH_TAC `FINITE (s:A->bool)` THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `0` THEN REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `t:A->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  USE_THEN "one" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(x:A) IN ring_carrier k`))) THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
  EXISTS_TAC `a + b:num` THEN REWRITE_TAC[IN_INSERT] THEN
  X_GEN_TAC `y:A` THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
    USE_THEN "mono" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "mono" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* QBAR_INERTIA_GROUP_COMMUTATOR_WILD: the commutator of two elements of I_V *)
(* is wild, as the tame character at z is multiplicative                     *)
(* (TAME_CHARACTER_MUL) with unit values in the commutative residue field.   *)

let QBAR_INERTIA_GROUP_COMMUTATOR_WILD = prove
 (`!(k:A ring) v m f g.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k))) /\
        g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> !z. z IN ring_carrier k /\ ~(z = ring_0 k)
                ==> ring_sub k
                     (ring_div k ((f o g o inverse f o inverse g) z) z)
                     (ring_1 k) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `IV = inertia_group(subfield_generated k {},k) I
          (ring_of_integers k)
          (m INTER ring_carrier(ring_of_integers (k:A ring)))` THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ (v:A->bool) subring_of k /\
    ring_carrier(subring_generated k v) = v /\
    ring_ideal (subring_generated k v) m /\
    algebraic_extension(subfield_generated k {},k) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier IV
        ==> (s:A->A) IN
            group_carrier(galois_group(subfield_generated k {},k) I)`
  (LABEL_TAC "ivg") THENL
   [EXPAND_TAC "IV" THEN
    ASM_SIMP_TAC[QBAR_INERTIA_GROUP_VALUATION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f o g) IN group_carrier IV /\ (g o f) IN group_carrier IV /\
    (f o g o inverse f o inverse g) IN group_carrier IV /\
    (f o g o inverse f o inverse g) o (g o f) = (f:A->A) o g`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul IV = ((o):(A->A)->(A->A)->(A->A)) /\
      group_inv IV = (inverse:(A->A)->(A->A))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "IV" THEN REWRITE_TAC[INERTIA_GROUP]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_mul IV = ((o):(A->A)->(A->A)->(A->A))`)) THEN
      ASM_SIMP_TAC[GROUP_MUL];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_mul IV = ((o):(A->A)->(A->A)->(A->A))`)) THEN
      ASM_SIMP_TAC[GROUP_MUL];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_mul IV = ((o):(A->A)->(A->A)->(A->A))`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_inv IV = (inverse:(A->A)->(A->A))`)) THEN
      REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[GROUP_INV];
      SUBGOAL_THEN
       `(f:A->A) permutes ring_carrier k /\ g permutes ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[GALOIS_GROUP_PERMUTES]; ALL_TAC] THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      MP_TAC(MATCH_MP PERMUTES_INVERSES
        (ASSUME `(g:A->A) permutes ring_carrier k`)) THEN
      MP_TAC(MATCH_MP PERMUTES_INVERSES
        (ASSUME `(f:A->A) permutes ring_carrier k`)) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier IV
        ==> ring_div k ((s:A->A) z) z IN v /\
            tame_character (k,v,m) z s =
            ring_coset (subring_generated k v) m (ring_div k (s z) z) /\
            ring_unit (quotient_ring (subring_generated k v) m)
                      (tame_character (k,v,m) z s)`
  (LABEL_TAC "tcu") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `s:A->A`]
      QBAR_INERTIA_GROUP_DIV_UNIT_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_div k ((s:A->A) z) z IN v` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[tame_character] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `subring_generated k (v:A->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tame_character (k,v,m) z ((f:A->A) o g o inverse f o inverse g) =
    ring_1 (quotient_ring (subring_generated k v) m)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`;
                   `(f:A->A) o (g:A->A) o inverse (f:A->A) o inverse (g:A->A)`;
                   `(g:A->A) o (f:A->A)`]
      TAME_CHARACTER_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`;
                   `f:A->A`; `g:A->A`] TAME_CHARACTER_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`;
                   `g:A->A`; `f:A->A`] TAME_CHARACTER_MUL) THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `!s. s IN group_carrier IV
          ==> ring_unit (quotient_ring (subring_generated k v) m)
               (ring_coset (subring_generated k v) m
                 (ring_div k ((s:A->A) z) z))`
    (LABEL_TAC "cu") THENL
     [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
      USE_THEN "tcu" (MP_TAC o C MATCH_MP
        (ASSUME `(s:A->A) IN group_carrier IV`)) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "cu" (fun th -> MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP th
      (ASSUME t)))
      [`(f:A->A) IN group_carrier IV`; `(g:A->A) IN group_carrier IV`;
       `((f:A->A) o g o inverse f o inverse g) IN group_carrier IV`]) THEN
    ABBREV_TAC `Q = quotient_ring (subring_generated k v) (m:A->bool)` THEN
    ABBREV_TAC
     `a = ring_coset (subring_generated k v) m
           (ring_div k ((f:A->A) z) z)` THEN
    ABBREV_TAC
     `b = ring_coset (subring_generated k v) m
           (ring_div k ((g:A->A) z) z)` THEN
    ABBREV_TAC
     `c = ring_coset (subring_generated k v) m
           (ring_div k (((f:A->A) o g o inverse f o inverse g) z) z)` THEN
    SUBGOAL_THEN
     `(a:A->bool) IN ring_carrier Q /\ b IN ring_carrier Q /\
      c IN ring_carrier Q /\ ring_unit Q (ring_mul Q a b)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul Q b a = ring_mul Q a (b:A->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `ring_mul Q a b = ring_mul Q c (ring_mul Q b (a:A->bool))`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Q:(A->bool)ring`; `ring_mul Q a (b:A->bool)`;
                   `c:A->bool`; `ring_1 Q:A->bool`] RING_MUL_RCANCEL_EQ) THEN
    ASM_SIMP_TAC[RING_UNIT_IMP_REGULAR; RING_1; RING_MUL_LID; RING_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(ACCEPT_TAC o SYM o check (fun th -> concl th =
      `ring_mul Q a b = ring_mul Q c (ring_mul Q a (b:A->bool))`));
    ALL_TAC] THEN
  USE_THEN "tcu" (MP_TAC o C MATCH_MP
    (ASSUME `((f:A->A) o g o inverse f o inverse g) IN group_carrier IV`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated k v) m
      (ring_div k (((f:A->A) o g o inverse f o inverse g) z) z) =
    ring_coset (subring_generated k v) m (ring_1 k)`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
      `tame_character (k,v,m) z ((f:A->A) o g o inverse f o inverse g) =
       ring_coset (subring_generated k v) m
         (ring_div k (((f:A->A) o g o inverse f o inverse g) z) z)`)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_1; CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 k IN (v:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_SUB_SUBRING_GENERATED]);;
