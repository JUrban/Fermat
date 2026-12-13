(* ========================================================================= *)
(* Tame inertia weights of flat modules on the p-adic side (Raynaud's        *)
(* exponents at e = 1).                                                      *)
(*                                                                           *)
(* Throughout c is an algebraically closed field, algebraic over Q_p through *)
(* h, with a nonarchimedean absolute value av whose closed unit ball v is    *)
(* the integral closure of Z_p; m is the open unit ball, the maximal ideal   *)
(* of v, and v/m the residue field, of characteristic p. The inertia group   *)
(* consists of the t in Gal(c/Q_p) with av(t y - y) < 1 on v; its fixed      *)
(* elements in v form a discrete valuation ring O in which p is irreducible, *)
(* and the inertia group is the Galois group of c over O (hopfkummer.ml's    *)
(* PADIC_INERTIA_FIXED_INTEGERS and PADIC_INERTIA_FIXED_INTEGERS_GALOIS).    *)
(* For z in c with z^(p^f - 1) = p the tame character of level f at t is the *)
(* residue of t z / z (tame_character (c,v,m) z t of qbar.ml).               *)
(*                                                                           *)
(* - The place: PADIC_UNIT_BALL_PLACE collects the facts on v, m and v/m;    *)
(*   PADIC_INERTIA_FIXED_DATUM those on O: it holds the roots of unity of    *)
(*   order prime to p, its nonunits are its elements in m, the inertia group *)
(*   preserves av and moves the elements of v by elements of m.              *)
(* - Wild inertia: the t in the inertia group with t z / z - 1 in m for all  *)
(*   z <> 0 form a normal subgroup that contains the commutators and whose   *)
(*   elements have p-power order on finite sets (PADIC_WILD_INERTIA).        *)
(* - PADIC_TEICHMULLER_DATUM_RESIDUE: for a finite field Fq of               *)
(*   characteristic p and a homomorphism io of Fq into v/m, the roots of     *)
(*   unity in O with the residues io(a) form a Teichmueller datum.           *)
(* - PADIC_INERTIA_TAME_UNIT: for t in the inertia group, t z / z is a unit  *)
(*   of v, and the tame characters of z and z' agree when z'/z is a unit.    *)
(* - Raynaud's exponents. FVECT_HOPF_ORDER_PADIC_TAME_CHARACTER: if M is a   *)
(*   module flat over O and a line over a finite field Fq with p^f elements  *)
(*   commuting with the inertia action, then for every homomorphism io of Fq *)
(*   into v/m and z^(p^f - 1) = p the inertia group acts on M by scalars cc  *)
(*   with io(cc) = (tame character of z)^j, j = sum_(i<f) a_i p^i with       *)
(*   digits a_i <= 1 (from ml_p_flatweights.ml's                             *)
(*   FVECT_HOPF_ORDER_EIGEN_POWER). A simple module of exponent p is such a  *)
(*   line over a field of endomorphisms (GROUP_ACTION_SIMPLE_FIELD_LINE with *)
(*   the wild inertia group): FLAT_GALOIS_MODULE_PADIC_SIMPLE_TAME_CHARACTER.*)
(* - PADIC_TAME_CHARACTER_POW_CYCLOTOMIC: the tame character of level f to   *)
(*   the power (p^f - 1)/(p - 1) is the exponent of t on the p-th roots of   *)
(*   unity.                                                                  *)
(* - Exact forms in c: t z / z is a root of unity of order dividing n when   *)
(*   z^n = p, conjugation by s in Gal(c/Q_p) applies s to it, and reduction  *)
(*   modulo m is injective on roots of unity of order prime to p             *)
(*   (PADIC_INERTIA_TAME_RATIO, PADIC_INERTIA_TAME_RATIO_CONJUGATE,          *)
(*   PADIC_UNIT_BALL_ROOT_OF_UNITY_COSET_EQ).                                *)
(*                                                                           *)
(* These are the statements of ml_p_flatweights.ml at a place of Q-bar, on   *)
(* the p-adic side, with the same proofs.                                    *)
(*                                                                           *)
(* The first section holds general lemmas on wild elements of Galois groups  *)
(* at a valuation subring (GALOIS_GROUP_POW_FIXES,                           *)
(* VALUATION_SUBRING_WILD_PRIME_POW_FIXES,                                   *)
(* VALUATION_SUBRING_COMMUTATOR_WILD) and the invariance of av under         *)
(* Gal(c/Q_p) (PADIC_GALOIS_ABSOLUTE_VALUE_INVARIANT), with the names,       *)
(* statements and proofs that they have in raynaud_padic.ml.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

let flat_tame_weights_padic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_p_flatweights.ml";;
type_invention_error := false;;
needs "FLT/hopfkummer.ml";;
type_invention_error := true;;

let flat_tame_weights_padic_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Wild elements of Galois groups at a valuation subring: commutators, and   *)
(* p-power orders on finite sets.                                            *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_POW_FIXES = prove
 (`!(h:A->B) k l f z.
        normal_extension(k,l) h /\
        f IN group_carrier(galois_group(k,l) h) /\
        z IN ring_carrier l
        ==> ?n. ~(n = 0) /\ group_pow (galois_group(k,l) h) f n z = z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) h` THEN
  SUBGOAL_THEN `group_mul G = ((o):(B->B)->(B->B)->(B->B))` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow G (f:B->B) n permutes ring_carrier l`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC GALOIS_GROUP_PERMUTES THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i j. ~(i = j) /\ group_pow G (f:B->B) i z = group_pow G f j z`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `z:B`]
      GALOIS_GROUP_ORBIT_FINITE) THEN
    ASM_SIMP_TAC[NORMAL_IMP_ALGEBRAIC_EXTENSION;
                 GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `\n. group_pow G (f:B->B) n z` INFINITE_IMAGE_INJ) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~b /\ (~a ==> c) ==> (a ==> b) ==> c`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `(:num)` THEN
      REWRITE_TAC[num_INFINITE] THEN REWRITE_TAC[INFINITE] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{(g:B->B) z | g IN group_carrier (G:(B->B)group)}` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
      X_GEN_TAC `n:num` THEN EXISTS_TAC `group_pow G (f:B->B) n` THEN
      ASM_SIMP_TAC[GROUP_POW];
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a < b /\ group_pow G (f:B->B) a z = group_pow G f b z
          ==> ?n. ~(n = 0) /\ group_pow G f n z = z`
  MP_TAC THENL
   [ALL_TAC; DISCH_THEN(fun th -> ASM_MESON_TAC[th; LT_CASES])] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  EXISTS_TAC `b - a:num` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (f:B->B) b z = group_pow G f a (group_pow G f (b - a) z)`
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

let VALUATION_SUBRING_WILD_PRIME_POW_FIXES = prove
 (`!(h:A->B) k l v m q f s.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        prime q /\ (!n. ~(q divides n) ==> ~(ring_of_num l n IN m)) /\
        f IN group_carrier(galois_group(k,l) h) /\
        (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
             ==> ring_sub l (ring_div l (f z) z) (ring_1 l) IN m) /\
        (!x. x IN ring_carrier l
             ==> ?N. ~(N = 0) /\
                     group_pow (galois_group(k,l) h) f N x = x) /\
        FINITE s /\ s SUBSET ring_carrier l
        ==> ?a. !x. x IN s
                    ==> group_pow (galois_group(k,l) h) f (q EXP a) x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) h` THEN
  SUBGOAL_THEN
   `!g y n. g IN group_carrier G /\ (g:B->B) y = y
            ==> group_pow G g n y = y`
  (LABEL_TAC "pfix") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow] THEN EXPAND_TAC "G" THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; I_THM; o_THM] THEN
    UNDISCH_TAC `group_pow G (g:B->B) n y = y` THEN EXPAND_TAC "G" THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b y. group_pow G (f:B->B) (q EXP a) y = y
            ==> group_pow G f (q EXP (a + b)) y = y`
  (LABEL_TAC "mono") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[EXP_ADD] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL] THEN USE_THEN "pfix" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l ==> ?a. group_pow G (f:B->B) (q EXP a) x = x`
  (LABEL_TAC "one") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "group_pow"))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`N:num`; `q:num`] INDEX_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `index q N` THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`;
                   `group_pow G (f:B->B) (q EXP index q N)`; `d:num`; `x:B`]
      VALUATION_SUBRING_WILD_FIXED_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GSYM GROUP_POW_MUL] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`;
                   `f:B->B`; `q EXP index q N`]
      VALUATION_SUBRING_WILD_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `s SUBSET ring_carrier (l:B ring)` THEN
  UNDISCH_TAC `FINITE (s:B->bool)` THEN
  SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `0` THEN REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `t:B->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  USE_THEN "one" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(x:B) IN ring_carrier l`))) THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
  EXISTS_TAC `a + b:num` THEN REWRITE_TAC[IN_INSERT] THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
    USE_THEN "mono" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "mono" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

let VALUATION_SUBRING_COMMUTATOR_WILD = prove
 (`!(h:A->B) k l v m f g.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        f IN group_carrier(galois_group(k,l) h) /\
        g IN group_carrier(galois_group(k,l) h) /\
        (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
             ==> ring_div l (f z) z IN v /\ ring_div l z (f z) IN v /\
                 ring_div l (g z) z IN v /\ ring_div l z (g z) IN v) /\
        (!a. a IN v ==> ring_sub l (f a) a IN m /\ ring_sub l (g a) a IN m)
        ==> !z. z IN ring_carrier l /\ ~(z = ring_0 l)
                ==> ring_sub l
                     (ring_div l ((f o g o inverse f o inverse g) z) z)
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
    (!x y. x IN v /\ y IN v ==> ring_mul l x y IN v) /\
    (!x. x IN m ==> ring_neg l x IN m) /\
    (!x:B. x IN v ==> x IN ring_carrier l)`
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
      ASM_MESON_TAC[IN_SUBRING_MUL];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        IN_RING_IDEAL_NEG) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      UNDISCH_TAC `(v:B->bool) subring_of l` THEN
      SIMP_TAC[subring_of; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:B->B. s IN group_carrier(galois_group(k,l) (h:A->B)) /\
             (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
                  ==> ring_div l (s z) z IN v /\ ring_div l z (s z) IN v) /\
             (!a. a IN v ==> ring_sub l (s a) a IN m)
             ==> inverse s IN group_carrier(galois_group(k,l) h) /\
                 (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
                      ==> ring_div l (inverse s z) z IN v /\
                          ring_div l z (inverse s z) IN v) /\
                 (!a. a IN v ==> ring_sub l (inverse s a) a IN m)`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `s:B->B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GALOIS_GROUP_INVERSE] THEN
    SUBGOAL_THEN
     `ring_homomorphism(l,l) (s:B->B) /\
      (!x. x IN ring_carrier l ==> inverse s x IN ring_carrier l) /\
      (!x. s(inverse s x) = x) /\ (!x. inverse s (s x) = x)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
        ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER; GALOIS_GROUP_INVERSE];
        ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES];
        ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier l /\ ~(z = ring_0 l)
          ==> ring_div l (inverse s z) z IN v /\
              ring_div l z (inverse (s:B->B) z) IN v`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:B` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `inverse (s:B->B) z IN ring_carrier l /\ s(inverse s z) = z`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SPEC_TAC(`inverse (s:B->B) z`,`y:B`) THEN
      X_GEN_TAC `y:B` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        concl th = `(s:B->B) y = z`)) THEN
      SUBGOAL_THEN `~(y = ring_0(l:B ring))` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((s:B->B) y = ring_0 l)` THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_0];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_div"))
            (concl th) &&
        not(can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "inverse")) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `a = ring_0(l:B ring)` THENL
     [SUBGOAL_THEN `inverse (s:B->B) a = ring_0 l` SUBST1_TAC THENL
       [FIRST_X_ASSUM SUBST1_TAC THEN
        FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
          [SYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) o check (fun th ->
          concl th = `ring_homomorphism(l,l) (s:B->B)`)) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_SUB_REFL; RING_0]];
      ALL_TAC] THEN
    ABBREV_TAC `b = inverse (s:B->B) a` THEN
    SUBGOAL_THEN `(b:B) IN ring_carrier l /\ (s:B->B) b = a` STRIP_ASSUME_TAC
    THENL [EXPAND_TAC "b" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(b:B) IN v` ASSUME_TAC THENL
     [SUBGOAL_THEN `b = ring_mul l (ring_div l b a) (a:B)` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                     ~(b = ring_0 r)
                     ==> ring_mul r (ring_div r a b) b = a`,
          FIELD_TAC))) THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
          `!x y. x IN v /\ y IN v ==> ring_mul l x y IN (v:B->bool)`)) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `a:B` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                           fst(dest_const t) = "inverse")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                           fst(dest_const t) = "ring_div")) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `(s:B->B) b = a`)) THEN
    SUBGOAL_THEN
     `ring_sub l b ((s:B->B) b) = ring_neg l (ring_sub l (s b) b)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r x y:B. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> ring_sub r x y = ring_neg r (ring_sub r y x)`,
        RING_TAC))) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
        `!x. x IN m ==> ring_neg l x IN (m:B->bool)`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s u z:B. ring_homomorphism(l,l) s /\
              (!a. a IN v ==> ring_sub l (s a) a IN m) /\
              (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
                   ==> ring_div l (s z) z IN v) /\
              u IN v /\ ring_inv l u IN v /\ ~(u = ring_0 l) /\
              z IN ring_carrier l /\ ~(z = ring_0 l)
              ==> ring_sub l (ring_div l (s (ring_mul l u z)) (ring_mul l u z))
                             (ring_div l (s z) z) IN m`
  (LABEL_TAC "K0") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) o
      check (fun th -> concl th = `ring_homomorphism(l,l) (s:B->B)`)) THEN
    SUBGOAL_THEN `(s:B->B) u IN ring_carrier l /\ s z IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_div l (ring_mul l ((s:B->B) u) (s z)) (ring_mul l u z))
                 (ring_div l (s z) z) =
      ring_mul l (ring_div l (s z) z)
                 (ring_mul l (ring_inv l u) (ring_sub l (s u) u))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b u z:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                       u IN ring_carrier r /\ z IN ring_carrier r /\
                       ~(u = ring_0 r) /\ ~(z = ring_0 r)
                       ==> ring_sub r (ring_div r (ring_mul r a b)
                                                  (ring_mul r u z))
                                      (ring_div r b z) =
                           ring_mul r (ring_div r b z)
                             (ring_mul r (ring_inv r u) (ring_sub r a u))`,
        FIELD_TAC))) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
        `!x y. x IN v /\ y IN m ==> ring_mul l x y IN (m:B->bool)`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s y z:B. ring_homomorphism(l,l) s /\
              (!a. a IN v ==> ring_sub l (s a) a IN m) /\
              (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
                   ==> ring_div l (s z) z IN v) /\
              y IN ring_carrier l /\ ~(y = ring_0 l) /\
              z IN ring_carrier l /\ ~(z = ring_0 l) /\
              ring_div l y z IN v /\ ring_div l z y IN v
              ==> ring_sub l (ring_div l (s y) y) (ring_div l (s z) z) IN m`
  (LABEL_TAC "K") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "K0" (MP_TAC o SPECL [`s:B->B`; `ring_div l y (z:B)`; `z:B`]) THEN
    SUBGOAL_THEN `ring_mul l (ring_div l y z) z = (y:B)` SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                   ~(b = ring_0 r)
                   ==> ring_mul r (ring_div r a b) b = a`,
        FIELD_TAC))) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv l (ring_div l y z) = ring_div l z (y:B)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                   ~(a = ring_0 r) /\ ~(b = ring_0 r)
                   ==> ring_div r b a = ring_inv r (ring_div r a b)`,
        FIELD_TAC))) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(y = ring_0(l:B ring))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `y = ring_mul l (ring_div l y z) (z:B)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                   ~(b = ring_0 r)
                   ==> ring_mul r (ring_div r a b) b = a`,
        FIELD_TAC))) THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_LZERO]];
    ALL_TAC] THEN
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
  USE_THEN "inv" (MP_TAC o SPEC `f:B->B`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  USE_THEN "inv" (MP_TAC o SPEC `g:B->B`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  REMOVE_THEN "inv" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!s:B->B. s IN group_carrier(galois_group(k,l) (h:A->B))
             ==> ring_homomorphism(l,l) s /\
                 (!x. x IN ring_carrier l ==> s x IN ring_carrier l) /\
                 (!x. x IN ring_carrier l /\ ~(x = ring_0 l)
                      ==> ~(s x = ring_0 l))`
  (LABEL_TAC "galfacts") THENL
   [GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER];
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
      DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INJECTIVE) THEN
      DISCH_THEN(MP_TAC o SPECL [`x:B`; `ring_0 l:B`]) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; GALOIS_GROUP_RING_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,l) (f:B->B) /\ ring_homomorphism(l,l) (g:B->B) /\
    ring_homomorphism(l,l) (inverse f) /\ ring_homomorphism(l,l) (inverse g) /\
    (!x. x IN ring_carrier l ==> f x IN ring_carrier l) /\
    (!x. x IN ring_carrier l ==> g x IN ring_carrier l) /\
    (!x. x IN ring_carrier l ==> inverse f x IN ring_carrier l) /\
    (!x. x IN ring_carrier l ==> inverse g x IN ring_carrier l) /\
    (!x. x IN ring_carrier l /\ ~(x = ring_0 l) ==> ~(f x = ring_0 l)) /\
    (!x. x IN ring_carrier l /\ ~(x = ring_0 l) ==> ~(g x = ring_0 l)) /\
    (!x. x IN ring_carrier l /\ ~(x = ring_0 l)
         ==> ~(inverse f x = ring_0 l)) /\
    (!x. x IN ring_carrier l /\ ~(x = ring_0 l)
         ==> ~(inverse g x = ring_0 l)) /\
    (!x. f(inverse f x) = x) /\ (!x. g(inverse g x) = x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(FIRST_X_ASSUM(fun th -> MATCH_ACCEPT_TAC th) THEN NO_TAC) THEN
    TRY(USE_THEN "galfacts" (fun th ->
      MP_TAC(MATCH_MP th
             (ASSUME `(f:B->B) IN
                      group_carrier(galois_group(k,l) (h:A->B))`))) THEN
      SIMP_TAC[] THEN NO_TAC) THEN
    TRY(USE_THEN "galfacts" (fun th ->
      MP_TAC(MATCH_MP th
             (ASSUME `(g:B->B) IN
                      group_carrier(galois_group(k,l) (h:A->B))`))) THEN
      SIMP_TAC[] THEN NO_TAC) THEN
    TRY(USE_THEN "galfacts" (fun th ->
      MP_TAC(MATCH_MP th
             (ASSUME `inverse (f:B->B) IN
                      group_carrier(galois_group(k,l) (h:A->B))`))) THEN
      SIMP_TAC[] THEN NO_TAC) THEN
    TRY(USE_THEN "galfacts" (fun th ->
      MP_TAC(MATCH_MP th
             (ASSUME `inverse (g:B->B) IN
                      group_carrier(galois_group(k,l) (h:A->B))`))) THEN
      SIMP_TAC[] THEN NO_TAC) THEN
    ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inverse (g:B->B) z IN ring_carrier l /\ ~(inverse g z = ring_0 l) /\
    inverse (f:B->B) (inverse g z) IN ring_carrier l /\
    ~(inverse f (inverse g z) = ring_0 l) /\
    g (inverse f (inverse g z)) IN ring_carrier l /\
    ~(g (inverse f (inverse g z)) = ring_0 l) /\
    inverse f z IN ring_carrier l /\ ~(inverse f z = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div l (inverse g z) z IN v /\
    ring_div l z (inverse (g:B->B) z) IN v /\
    ring_div l (inverse f (inverse g z)) (inverse g z) IN v /\
    ring_div l (inverse g z) (inverse (f:B->B) (inverse g z)) IN v /\
    ring_div l (g (inverse f (inverse g z))) (inverse f (inverse g z)) IN v /\
    ring_div l (inverse f (inverse g z)) (g (inverse f (inverse g z))) IN v /\
    ring_div l (f (g (inverse f (inverse g z)))) (g (inverse f (inverse g z)))
      IN v /\
    ring_div l (inverse f z) z IN v /\ ring_div l z (inverse f z) IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div l (inverse f (inverse g z)) z IN v /\
    ring_div l z (inverse (f:B->B) (inverse (g:B->B) z)) IN v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_div l (inverse f (inverse g z)) z =
        ring_mul l (ring_div l (inverse f (inverse g z)) (inverse g z))
                   (ring_div l (inverse (g:B->B) z) (z:B))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!r a b c:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                       c IN ring_carrier r /\ ~(b = ring_0 r) /\
                       ~(c = ring_0 r)
                       ==> ring_div r a c =
                           ring_mul r (ring_div r a b) (ring_div r b c)`,
          FIELD_TAC))) THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      SUBGOAL_THEN
       `ring_div l z (inverse f (inverse g z)) =
        ring_mul l (ring_div l z (inverse g z))
                   (ring_div l (inverse (g:B->B) z)
                               (inverse (f:B->B) (inverse g z)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!r a b c:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                       c IN ring_carrier r /\ ~(b = ring_0 r) /\
                       ~(c = ring_0 r)
                       ==> ring_div r a c =
                           ring_mul r (ring_div r a b) (ring_div r b c)`,
          FIELD_TAC))) THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div l (g (inverse f (inverse g z))) z IN v /\
    ring_div l z ((g:B->B) (inverse (f:B->B) (inverse g z))) IN v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_div l (g (inverse f (inverse g z))) z =
        ring_mul l (ring_div l (g (inverse f (inverse g z)))
                               (inverse f (inverse g z)))
                   (ring_div l (inverse (f:B->B) (inverse (g:B->B) z)) (z:B))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!r a b c:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                       c IN ring_carrier r /\ ~(b = ring_0 r) /\
                       ~(c = ring_0 r)
                       ==> ring_div r a c =
                           ring_mul r (ring_div r a b) (ring_div r b c)`,
          FIELD_TAC))) THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      SUBGOAL_THEN
       `ring_div l z (g (inverse f (inverse g z))) =
        ring_mul l (ring_div l z (inverse f (inverse g z)))
                   (ring_div l (inverse (f:B->B) (inverse (g:B->B) z))
                               (g (inverse f (inverse g z))))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!r a b c:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                       c IN ring_carrier r /\ ~(b = ring_0 r) /\
                       ~(c = ring_0 r)
                       ==> ring_div r a c =
                           ring_mul r (ring_div r a b) (ring_div r b c)`,
          FIELD_TAC))) THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "K" (MP_TAC o SPECL
    [`f:B->B`; `(g:B->B) (inverse f (inverse g (z:B)))`; `z:B`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  USE_THEN "K" (MP_TAC o SPECL
    [`g:B->B`; `inverse (f:B->B) (inverse (g:B->B) z)`; `z:B`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  USE_THEN "K" (MP_TAC o SPECL
    [`inverse (f:B->B)`; `inverse (g:B->B) z`; `z:B`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  USE_THEN "K" (MP_TAC o SPECL [`f:B->B`; `inverse (f:B->B) z`; `z:B`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o
             REWRITE_RULE[ASSUME `!x:B. (f:B->B)(inverse f x) = x`]) THEN
  USE_THEN "K" (MP_TAC o SPECL [`g:B->B`; `inverse (g:B->B) z`; `z:B`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o
             REWRITE_RULE[ASSUME `!x:B. (g:B->B)(inverse g x) = x`]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated l v,
                      quotient_ring (subring_generated l v) m)
                     (ring_coset (subring_generated l v) (m:B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B. x IN v /\ y IN v
            ==> (ring_coset (subring_generated l v) m x =
                 ring_coset (subring_generated l v) m y <=>
                 ring_sub l x y IN m)`
  (LABEL_TAC "Peq") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`;
                   `x:B`; `y:B`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B. x IN v /\ y IN v
            ==> ring_coset (subring_generated l v) m (ring_mul l x y) =
                ring_mul (quotient_ring (subring_generated l v) m)
                  (ring_coset (subring_generated l v) m x)
                  (ring_coset (subring_generated l v) m y)`
  (LABEL_TAC "Pmul") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o
      MATCH_MP RING_HOMOMORPHISM_MUL o check (fun th ->
        is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism" &&
        can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "quotient_ring"))
         (concl th))) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN v
          ==> ring_coset (subring_generated l v) m x IN
              ring_carrier(quotient_ring (subring_generated l v) m)`
  (LABEL_TAC "Pin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated l (v:B->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div l (f z) z IN v /\ ring_div l (g z) z IN v /\
    ring_div l (inverse f z) z IN v /\ ring_div l (inverse g z) z IN v /\
    ring_div l z (inverse (f:B->B) z) IN v /\
    ring_div l z (inverse (g:B->B) z) IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated l v) m
      (ring_div l (f (g (inverse f (inverse g z))))
                  (g (inverse f (inverse g z)))) =
    ring_coset (subring_generated l v) m (ring_div l (f z) z) /\
    ring_coset (subring_generated l v) m
      (ring_div l (g (inverse f (inverse g z))) (inverse f (inverse g z))) =
    ring_coset (subring_generated l v) m (ring_div l (g z) z) /\
    ring_coset (subring_generated l v) m
      (ring_div l (inverse f (inverse g z)) (inverse g z)) =
    ring_coset (subring_generated l v) m (ring_div l (inverse f z) z) /\
    ring_coset (subring_generated l v) m (ring_div l z (inverse f z)) =
    ring_coset (subring_generated l v) m (ring_div l (f z) z) /\
    ring_coset (subring_generated l v) (m:B->bool)
      (ring_div l z (inverse g z)) =
    ring_coset (subring_generated l v) m (ring_div l ((g:B->B) z) z)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "Peq" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div l ((f:B->B) (g (inverse f (inverse (g:B->B) z)))) z IN
    (v:B->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div l (f (g (inverse f (inverse g z)))) z =
      ring_mul l (ring_div l (f (g (inverse f (inverse g z))))
                             (g (inverse f (inverse g z))))
                 (ring_div l ((g:B->B) (inverse (f:B->B) (inverse g z))) z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b c:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                     c IN ring_carrier r /\ ~(b = ring_0 r) /\
                     ~(c = ring_0 r)
                     ==> ring_div r a c =
                         ring_mul r (ring_div r a b) (ring_div r b c)`,
        FIELD_TAC))) THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "Peq" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
    (ASSUME `ring_div l ((f:B->B) (g (inverse f (inverse (g:B->B) z)))) z IN
             (v:B->bool)`)
    (ASSUME `ring_1 l IN (v:B->bool)`)))]) THEN
  SUBGOAL_THEN
   `ring_div l (f (g (inverse f (inverse g z)))) z =
    ring_mul l
     (ring_mul l
       (ring_mul l (ring_div l (f (g (inverse f (inverse g z))))
                               (g (inverse f (inverse g z))))
                   (ring_div l (g (inverse f (inverse g z)))
                               (inverse f (inverse g z))))
       (ring_div l (inverse f (inverse g z)) (inverse g z)))
     (ring_div l (inverse (g:B->B) z) (z:B))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!r a b c d z:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                       c IN ring_carrier r /\ d IN ring_carrier r /\
                       z IN ring_carrier r /\ ~(b = ring_0 r) /\
                       ~(c = ring_0 r) /\ ~(d = ring_0 r) /\ ~(z = ring_0 r)
                       ==> ring_div r a z =
                           ring_mul r (ring_mul r (ring_mul r (ring_div r a b)
                                                             (ring_div r b c))
                                                  (ring_div r c d))
                                      (ring_div r d z)`,
      FIELD_TAC))) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "Pmul" (fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated l v) m (ring_1 l) =
    ring_1(quotient_ring (subring_generated l v) (m:B->bool))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o check (fun th ->
      is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism" &&
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "quotient_ring")) (concl th))) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
   (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        d IN ring_carrier r /\
        ring_mul r a c = ring_1 r /\ ring_mul r b d = ring_1 r
        ==> ring_mul r (ring_mul r (ring_mul r a b) c) d = ring_1 r`,
    RING_TAC))) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) =
      `ring_coset (subring_generated l v) m (ring_div l ((f:B->B) z) z)` &&
      can (find_term ((=) `inverse (f:B->B) z`)) (lhs(concl th)) &&
      not(can (find_term ((=) `inverse (g:B->B) z`)) (lhs(concl th))))) THEN
    USE_THEN "Pmul" (fun th -> REWRITE_TAC[GSYM(MATCH_MP
      (SPECL [`ring_div l z (inverse (f:B->B) z)`;
              `ring_div l (inverse (f:B->B) z) z`] th)
      (CONJ (ASSUME `ring_div l z (inverse (f:B->B) z) IN (v:B->bool)`)
            (ASSUME `ring_div l (inverse (f:B->B) z) z IN (v:B->bool)`)))])
    THEN
    SUBGOAL_THEN
     `ring_mul l (ring_div l z (inverse f z)) (ring_div l (inverse f z) z) =
      ring_1 (l:B ring)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                   ~(a = ring_0 r) /\ ~(b = ring_0 r)
                   ==> ring_mul r (ring_div r a b) (ring_div r b a) =
                       ring_1 r`,
        FIELD_TAC))) THEN ASM_SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o check (fun th ->
        is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism" &&
        can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "quotient_ring"))
         (concl th))) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) =
      `ring_coset (subring_generated l v) m (ring_div l ((g:B->B) z) z)` &&
      can (find_term ((=) `inverse (g:B->B) z`)) (lhs(concl th)) &&
      not(can (find_term ((=) `inverse (f:B->B) (inverse (g:B->B) z)`))
              (lhs(concl th))))) THEN
    USE_THEN "Pmul" (fun th -> REWRITE_TAC[GSYM(MATCH_MP
      (SPECL [`ring_div l z (inverse (g:B->B) z)`;
              `ring_div l (inverse (g:B->B) z) z`] th)
      (CONJ (ASSUME `ring_div l z (inverse (g:B->B) z) IN (v:B->bool)`)
            (ASSUME `ring_div l (inverse (g:B->B) z) z IN (v:B->bool)`)))])
    THEN
    SUBGOAL_THEN
     `ring_mul l (ring_div l z (inverse g z)) (ring_div l (inverse g z) z) =
      ring_1 (l:B ring)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                   ~(a = ring_0 r) /\ ~(b = ring_0 r)
                   ==> ring_mul r (ring_div r a b) (ring_div r b a) =
                       ring_1 r`,
        FIELD_TAC))) THEN ASM_SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o check (fun th ->
        is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism" &&
        can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "quotient_ring"))
         (concl th))) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]]]);;

let PADIC_GALOIS_ABSOLUTE_VALUE_INVARIANT = prove
 (`!p (c:C ring) h g s x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        s IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p)) /\
        x IN ring_carrier c
        ==> g(s x) = g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`;
    `{x | x IN ring_carrier c /\ (g:C->real) x <= &1 /\
          !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
              (!y. y IN ring_carrier c /\ g y <= &1
                   ==> g(ring_sub c (t y) y) < &1)
              ==> t x = x}`]
    PADIC_INERTIA_FIXED_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `O = {x | x IN ring_carrier c /\ (g:C->real) x <= &1 /\
             !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1)
                 ==> t x = x}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "irr")
    (CONJUNCTS_THEN2 (LABEL_TAC "units") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism c (s:C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (s:C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(c,c) (s:C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_MONOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field p` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                  RING_MONOMORPHISM_FRACTIONATE];
      ASM_SMT_TAC[algebraic_extension; field_extension;
                    FIELD_EXTENSION_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(padic_integer_ring p)
        ==> (s:C->C)
             (((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p) a) =
            (h o padic_integer_inclusion p) a`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_FIXES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num c p IN O /\ ~(ring_of_num c p = ring_0 (c:C ring)) /\
    ~ring_unit (subring_generated c O) (ring_of_num c p)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "irr" (MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_OF_NUM_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real)(ring_of_num c p) < &1` ASSUME_TAC THENL
   [USE_THEN "units" (MP_TAC o SPEC `ring_of_num c p:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:C->real)(ring_of_num c p) <= &1` MP_TAC THENL
     [UNDISCH_TAC `ring_of_num c p IN (O:C->bool)` THEN EXPAND_TAC "O" THEN
      SIMP_TAC[IN_ELIM_THM];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `absolute_value c (g:C->real) /\ absolute_value c (g o (s:C->C))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[nonarchimedean_absolute_value];
      MATCH_MP_TAC(MESON[nonarchimedean_absolute_value]
       `nonarchimedean_absolute_value c (f:C->real)
        ==> absolute_value c f`) THEN
      MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_MONOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier c ==>
    ((g:C->real) y <= &1 <=> (g o (s:C->C)) y <= &1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(s:C->C) y IN ring_carrier c` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_AUTOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((g:C->real) o (s:C->C)) (ring_of_num c p) = g(ring_of_num c p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    FIRST_ASSUM((fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) o
      check (fun th -> concl th = `ring_homomorphism(c,c) (s:C->C)`));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(g:C->real) o (s:C->C)`;
                 `ring_of_num c p:C`] ABSOLUTE_VALUE_UNIT_BALL_UNIQUE) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The place: the unit ball v of av, its maximal ideal m and the residue     *)
(* field v/m, of characteristic p.                                           *)
(* ------------------------------------------------------------------------- *)

(* In the proofs v and m are abbreviations of the two balls; this unfolds    *)
(* the abbreviation named s in the goal (EXPAND_TAC would take the equation  *)
(* ring_carrier(subring_generated c v) = v).                                 *)

let PADIC_BALL_UNFOLD_TAC s : tactic =
  fun (asl,w) ->
    let th = snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && is_var(rand c) && fst(dest_var(rand c)) = s &&
      (try fst(dest_const(rator(lhand c))) = "GSPEC"
       with Failure _ -> false)) asl) in
    (SUBST1_TAC(SYM th) THEN BETA_TAC) (asl,w);;

let PADIC_UNIT_BALL_PLACE = prove
 (`!p (c:C ring) h av.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x))
        ==> field c /\ ring_char c = 0 /\
            valuation_subring c {x | x IN ring_carrier c /\ av x <= &1} /\
            maximal_ideal
             (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
             {x | x IN ring_carrier c /\ av x < &1} /\
            {x | x IN ring_carrier c /\ av x <= &1} subring_of c /\
            ring_carrier
             (subring_generated c {x | x IN ring_carrier c /\ av x <= &1}) =
            {x | x IN ring_carrier c /\ av x <= &1} /\
            ring_ideal
             (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
             {x | x IN ring_carrier c /\ av x < &1} /\
            {x | x IN ring_carrier c /\ av x < &1} SUBSET
            {x | x IN ring_carrier c /\ av x <= &1} /\
            ~(ring_1 c IN {x | x IN ring_carrier c /\ av x < &1}) /\
            field(quotient_ring
              (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
              {x | x IN ring_carrier c /\ av x < &1}) /\
            ring_char(quotient_ring
              (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
              {x | x IN ring_carrier c /\ av x < &1}) = p /\
            (!n. ring_of_num c n IN {x | x IN ring_carrier c /\ av x < &1} <=>
                 p divides n) /\
            ring_of_num c p IN {x | x IN ring_carrier c /\ av x < &1} /\
            ~(ring_of_num c p = ring_0 c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `av:C->real`]
    NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
  MP_TAC(ISPECL [`c:C ring`; `av:C->real`]
    NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `v = {x | x IN ring_carrier c /\ (av:C->real) x <= &1}` THEN
  ABBREV_TAC `m = {x | x IN ring_carrier c /\ (av:C->real) x < &1}` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(v:C->bool) subring_of c /\
    ring_carrier(subring_generated c v) = v /\
    ring_ideal (subring_generated c v) (m:C->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:C->bool) SUBSET v /\ ~(ring_1 c IN m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `m:C->bool`]
        RING_IDEAL_IMP_SUBSET) THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
      SIMP_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_num c n IN (m:C->bool) <=> p divides n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `m:C->bool`; `n:num`]
      PADIC_INTEGRAL_CLOSURE_RING_OF_NUM) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{x | integral_element (padic_integer_ring p,c)
            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p) x} = v`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    PADIC_BALL_UNFOLD_TAC "v" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:C` THEN
    ASM_CASES_TAC `(x:C) IN ring_carrier c` THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring (subring_generated c v) (m:C->bool)) = p`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_CHAR_UNIQUE] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`subring_generated c (v:C->bool)`;
                   `quotient_ring (subring_generated c v) (m:C->bool)`;
                   `ring_coset (subring_generated c v) (m:C->bool)`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_OF_NUM] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; DIVIDES_REFL] THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
  DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
  REWRITE_TAC[PRIME_0]);;

(* ------------------------------------------------------------------------- *)
(* The inertia-fixed integers O, in one statement: a DVR in v in which p is  *)
(* irreducible, whose nonunits are its elements in m, with Galois descent    *)
(* and the roots of unity of order prime to p; the Galois group of c over O  *)
(* is the inertia group, and it preserves av.                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_INERTIA_FIXED_DATUM = prove
 (`!p (c:C ring) h av O.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        O = {x | x IN ring_carrier c /\ av x <= &1 /\
                 !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ av y <= &1
                          ==> av(ring_sub c (t y) y) < &1)
                     ==> t x = x}
        ==> O subring_of c /\
            O SUBSET {x | x IN ring_carrier c /\ av x <= &1} /\
            ring_carrier(subring_generated c O) = O /\
            DVR(subring_generated c O) /\ PID(subring_generated c O) /\
            ring_irreducible (subring_generated c O) (ring_of_num c p) /\
            (!x. x IN O /\ x IN {x | x IN ring_carrier c /\ av x < &1}
                 ==> ~ring_unit (subring_generated c O) x) /\
            (!y. y IN ring_carrier c /\
                 (!t. t IN group_carrier
                            (galois_group(subring_generated c O,c) (\x. x))
                      ==> t y = y)
                 ==> ?a b. a IN O /\ b IN O /\ ~(b = ring_0 c) /\
                           ring_mul c b y = a) /\
            (!x n. x IN ring_carrier c /\ ring_pow c x n = ring_1 c /\
                   ~(p divides n)
                   ==> x IN O) /\
            (!t. t IN group_carrier
                       (galois_group(subring_generated c O,c) (\x. x)) <=>
                 t IN group_carrier(galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ av y <= &1
                      ==> av(ring_sub c (t y) y) < &1)) /\
            (!t x. t IN group_carrier
                         (galois_group(subring_generated c O,c) (\x. x)) /\
                   x IN ring_carrier c
                   ==> av(t x) = av x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP PADIC_INERTIA_FIXED_INTEGERS_GALOIS th) THEN
    MP_TAC(MATCH_MP PADIC_INERTIA_FIXED_INTEGERS th) THEN MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ballint") (LABEL_TAC "Oeq")))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
   (LABEL_TAC "dvr") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (LABEL_TAC "irr") (CONJUNCTS_THEN2 (LABEL_TAC "units")
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ff"))))))) THEN
  DISCH_THEN(LABEL_TAC "galO") THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `(!x:C. x IN O ==> x IN ring_carrier c /\ (av:C->real) x <= &1) /\
    (!x:C. x IN ring_carrier c /\ (av:C->real) x <= &1 /\
           (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ av y <= &1
                     ==> av(ring_sub c (t y) y) < &1)
                ==> t x = x)
           ==> x IN O)`
  (CONJUNCTS_THEN2 (LABEL_TAC "Oball") (LABEL_TAC "Oin")) THENL
   [USE_THEN "Oeq" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "Oeq" (K ALL_TAC) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sub" ACCEPT_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN USE_THEN "Oball" ACCEPT_TAC;
    USE_THEN "sub" (fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]);
    USE_THEN "dvr" ACCEPT_TAC;
    USE_THEN "dvr" (MP_TAC o GEN_REWRITE_RULE I [DVR]) THEN SIMP_TAC[];
    USE_THEN "irr" ACCEPT_TAC;
    X_GEN_TAC `x:C` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "units" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:C) IN O`)]) THEN
    ASM_REAL_ARITH_TAC;
    USE_THEN "ff" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:C`; `n:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(p divides 0)` THEN
      REWRITE_TAC[DIVIDES_0];
      ALL_TAC] THEN
    USE_THEN "Oin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `(x:real) = &1 ==> x <= &1`) THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_ROOT_OF_UNITY THEN
      MAP_EVERY EXISTS_TAC [`c:C ring`; `n:num`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      MATCH_MP_TAC PADIC_INERTIA_ROOT_OF_UNITY_FIXED THEN
      MAP_EVERY EXISTS_TAC
       [`p:num`; `c:C ring`;
        `h:((num->int->bool)#(num->int->bool)->bool)->C`;
        `av:C->real`; `n:num`] THEN
      ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]];
    USE_THEN "galO" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`t:C->C`; `x:C`] THEN
    USE_THEN "galO" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MATCH_MP_TAC PADIC_GALOIS_ABSOLUTE_VALUE_INVARIANT THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Wild inertia: the t in the inertia group with t z / z - 1 in m for every  *)
(* nonzero z form a normal subgroup P that contains the commutators and      *)
(* whose elements have p-power order on finite sets.                         *)
(* ------------------------------------------------------------------------- *)

let PADIC_WILD_INERTIA = prove
 (`!p (c:C ring) h av O P.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        O = {x | x IN ring_carrier c /\ av x <= &1 /\
                 !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ av y <= &1
                          ==> av(ring_sub c (t y) y) < &1)
                     ==> t x = x} /\
        P = {f | f IN group_carrier
                       (galois_group(subring_generated c O,c) (\x. x)) /\
                 !z. z IN ring_carrier c /\ ~(z = ring_0 c)
                     ==> ring_sub c (ring_div c (f z) z) (ring_1 c) IN
                         {x | x IN ring_carrier c /\ av x < &1}}
        ==> P subgroup_of galois_group(subring_generated c O,c) (\x. x) /\
            (!t f. t IN group_carrier
                         (galois_group(subring_generated c O,c) (\x. x)) /\
                   f IN P
                   ==> group_mul
                        (galois_group(subring_generated c O,c) (\x. x))
                        (group_mul
                          (galois_group(subring_generated c O,c) (\x. x))
                          t f)
                        (group_inv
                          (galois_group(subring_generated c O,c) (\x. x))
                          t) IN P) /\
            (!f t. f IN group_carrier
                         (galois_group(subring_generated c O,c) (\x. x)) /\
                   t IN group_carrier
                         (galois_group(subring_generated c O,c) (\x. x))
                   ==> group_mul
                        (galois_group(subring_generated c O,c) (\x. x))
                        (group_mul
                          (galois_group(subring_generated c O,c) (\x. x))
                          f t)
                        (group_mul
                          (galois_group(subring_generated c O,c) (\x. x))
                          (group_inv
                            (galois_group(subring_generated c O,c) (\x. x))
                            f)
                          (group_inv
                            (galois_group(subring_generated c O,c) (\x. x))
                            t)) IN P) /\
            (!f s. f IN P /\ FINITE s /\ s SUBSET ring_carrier c
                   ==> ?a. !y. y IN s
                               ==> group_pow
                                    (galois_group
                                      (subring_generated c O,c) (\x. x))
                                    f (p EXP a) y = y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp = butlast(butlast ths) in
    MP_TAC(MATCH_MP PADIC_INERTIA_FIXED_DATUM
            (end_itlist CONJ (butlast ths))) THEN
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp)) THEN
    MAP_EVERY ASSUME_TAC (butlast hp) THEN ASSUME_TAC(SYM(last ths))) THEN
  ABBREV_TAC `v = {x | x IN ring_carrier c /\ (av:C->real) x <= &1}` THEN
  ABBREV_TAC `m = {x | x IN ring_carrier c /\ (av:C->real) x < &1}` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
        (fun th ->
           let t = fst(dest_forall(concl th)) in
           LABEL_TAC "galc" (GEN t (fst(EQ_IMP_RULE(SPEC t th)))))
        (LABEL_TAC "inv"))))))))))) THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:C->C. t IN group_carrier(galois_group(subring_generated c O,c) (\x. x))
             ==> t IN group_carrier(galois_group(padic_number_field p,c) h)`
  (LABEL_TAC "galQ") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`; `c:C ring`;
                   `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      GALOIS_GROUP_FIELD_OF_FRACTIONS) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "galc" (MP_TAC o SPEC `t:C->C`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:C. x IN ring_carrier c /\ y IN ring_carrier c /\ ~(y = ring_0 c)
            ==> (av:C->real)(ring_div c x y) * av y = av x`
  (LABEL_TAC "absdiv") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [absolute_value] o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_div c x (y:C)`; `y:C`]) THEN
    ASM_SIMP_TAC[RING_DIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!r a b:C. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                 ~(b = ring_0 r)
                 ==> ring_mul r (ring_div r a b) b = a`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN ring_carrier c ==> (&0 <= (av:C->real) x /\
                                   (av x = &0 <=> x = ring_0 c))`
  (LABEL_TAC "abspos") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [absolute_value] o CONJUNCT1 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t z:C.
      t IN group_carrier(galois_group(subring_generated c O,c) (\x. x)) /\
            z IN ring_carrier c /\ ~(z = ring_0 c)
            ==> ring_div c (t z) z IN v /\ ring_div c z (t z) IN v`
  (LABEL_TAC "ratio") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(t:C->C) z IN ring_carrier c /\ ~(t z = ring_0 c) /\
      (av:C->real)(t z) = av z`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER];
        DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
          concl th = `(t:C->C) IN group_carrier
                        (galois_group(subring_generated c O,c) (\x. x))`)) THEN
        DISCH_THEN(MP_TAC o SPECL [`z:C`; `ring_0 c:C`] o
          MATCH_MP PERMUTES_INJECTIVE) THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_0; GALOIS_GROUP_RING_HOMOMORPHISM];
        USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((av:C->real) z = &0)` ASSUME_TAC THENL
     [USE_THEN "abspos" (MP_TAC o SPEC `z:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(av:C->real)(ring_div c ((t:C->C) z) z) = &1` ASSUME_TAC
    THENL
     [MATCH_MP_TAC(REAL_FIELD `!a x:real. ~(x = &0) /\ a * x = x ==> a = &1`)
      THEN EXISTS_TAC `(av:C->real) z` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "absdiv" (MP_TAC o SPECL [`(t:C->C) z`; `z:C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(av:C->real)(ring_div c z ((t:C->C) z)) = &1` ASSUME_TAC
    THENL
     [MATCH_MP_TAC(REAL_FIELD `!a x:real. ~(x = &0) /\ a * x = x ==> a = &1`)
      THEN EXISTS_TAC `(av:C->real) z` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "absdiv" (MP_TAC o SPECL [`z:C`; `(t:C->C) z`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    PADIC_BALL_UNFOLD_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN ASM_SIMP_TAC[RING_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x:C.
      t IN group_carrier(galois_group(subring_generated c O,c) (\x. x)) /\
            x IN m ==> t x IN m`
  (LABEL_TAC "tm") THENL
   [REPEAT GEN_TAC THEN PADIC_BALL_UNFOLD_TAC "m" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER];
      SUBGOAL_THEN `(av:C->real)((t:C->C) x) = av x`
        (fun th -> ASM_REWRITE_TAC[th])
      THEN USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `P subgroup_of galois_group(subring_generated c O,c) (\x:C. x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; CONJUNCT2 GALOIS_GROUP] THEN
    SIMP_TAC[GALOIS_GROUP_I; I_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:C` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_div c z z = ring_1 (c:C ring)` SUBST1_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!r a:C. field r /\ a IN ring_carrier r /\ ~(a = ring_0 r)
                   ==> ring_div r a a = ring_1 r`,
          FIELD_TAC))) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_SUB_REFL; RING_1] THEN
        MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `m:C->bool`]
          IN_RING_IDEAL_0) THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CONJUNCT2 SUBRING_GENERATED]];
      X_GEN_TAC `f:C->C` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GALOIS_GROUP_INVERSE] THEN
      MATCH_MP_TAC(INST_TYPE [`:C`,`:A`] VALUATION_SUBRING_WILD_INVERSE) THEN
      MAP_EVERY EXISTS_TAC
       [`\x:C. x`; `subring_generated c (O:C->bool)`; `v:C->bool`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`f:C->C`; `t:C->C`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE] THEN
      MATCH_MP_TAC(INST_TYPE [`:C`,`:A`] VALUATION_SUBRING_WILD_COMPOSE) THEN
      MAP_EVERY EXISTS_TAC
       [`\x:C. x`; `subring_generated c (O:C->bool)`; `v:C->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t f. t IN group_carrier(galois_group(subring_generated c O,c) (\x. x)) /\
          f IN P
          ==> group_mul (galois_group(subring_generated c O,c) (\x. x))
                (group_mul (galois_group(subring_generated c O,c) (\x. x)) t f)
                (group_inv (galois_group(subring_generated c O,c) (\x. x)) t)
              IN (P:(C->C)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_THM; CONJUNCT2 GALOIS_GROUP; GSYM o_ASSOC] THEN
    MAP_EVERY X_GEN_TAC [`t:C->C`; `f:C->C`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[GALOIS_GROUP_INVERSE];
      MATCH_MP_TAC(INST_TYPE [`:C`,`:A`] VALUATION_SUBRING_WILD_CONJUGATE) THEN
      MAP_EVERY EXISTS_TAC
       [`\x:C. x`; `subring_generated c (O:C->bool)`; `v:C->bool`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      USE_THEN "tm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f t. f IN group_carrier(galois_group(subring_generated c O,c) (\x. x)) /\
          t IN group_carrier(galois_group(subring_generated c O,c) (\x. x))
          ==> group_mul (galois_group(subring_generated c O,c) (\x. x))
                (group_mul (galois_group(subring_generated c O,c) (\x. x)) f t)
                (group_mul (galois_group(subring_generated c O,c) (\x. x))
                  (group_inv (galois_group(subring_generated c O,c) (\x. x)) f)
                  (group_inv (galois_group(subring_generated c O,c) (\x. x))
                    t))
              IN (P:(C->C)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_THM; CONJUNCT2 GALOIS_GROUP; GSYM o_ASSOC] THEN
    MAP_EVERY X_GEN_TAC [`f:C->C`; `t:C->C`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[GALOIS_GROUP_INVERSE];
      MATCH_MP_TAC(INST_TYPE [`:C`,`:A`]
        VALUATION_SUBRING_COMMUTATOR_WILD) THEN
      MAP_EVERY EXISTS_TAC
       [`\x:C. x`; `subring_generated c (O:C->bool)`; `v:C->bool`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `z:C` THEN STRIP_TAC THEN
        USE_THEN "ratio" (MP_TAC o SPECL [`f:C->C`; `z:C`]) THEN
        USE_THEN "ratio" (MP_TAC o SPECL [`t:C->C`; `z:C`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `a:C` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(a:C) IN ring_carrier c /\ (av:C->real) a <= &1`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `(a:C) IN v` THEN PADIC_BALL_UNFOLD_TAC "v" THEN
          SIMP_TAC[IN_ELIM_THM];
          ALL_TAC] THEN
        PADIC_BALL_UNFOLD_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        USE_THEN "galc" (MP_TAC o SPEC `f:C->C`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        USE_THEN "galc" (MP_TAC o SPEC `t:C->C`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        ASM_SIMP_TAC[RING_SUB; GALOIS_GROUP_IN_CARRIER] THEN
        ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER; RING_SUB]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f s. f IN P /\ FINITE s /\ s SUBSET ring_carrier c
          ==> ?a. !y. y IN s
                      ==> group_pow
                           (galois_group(subring_generated c O,c) (\x. x))
                           f (p EXP a) y = (y:C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`f:C->C`; `s:C->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_WILD_PRIME_POW_FIXES THEN
    MAP_EVERY EXISTS_TAC [`v:C->bool`; `m:C->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `f:C->C`; `x:C`]
      GALOIS_GROUP_POW_FIXES) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
      USE_THEN "galQ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    SUBGOAL_THEN
     `!n. group_pow (galois_group(padic_number_field p,c) h) (f:C->C) n =
          group_pow (galois_group(subring_generated c O,c) (\x. x)) f n`
    (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; CONJUNCT2 GALOIS_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tame characters on the inertia group. For t in the inertia group and z    *)
(* nonzero, t z / z is a unit of v, and the tame characters of z and z'      *)
(* agree when z' / z is a unit of v: t z' / z' - t z / z is t z / z times    *)
(* (t u - u) / u for u = z' / z, and t u - u lies in m.                      *)
(* ------------------------------------------------------------------------- *)

let PADIC_INERTIA_TAME_DIV = prove
 (`!p (c:C ring) h av t z z'.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ av y <= &1
             ==> av(ring_sub c (t y) y) < &1) /\
        z IN ring_carrier c /\ z' IN ring_carrier c /\
        ~(z = ring_0 c) /\ ~(z' = ring_0 c) /\
        ring_div c z' z IN {x | x IN ring_carrier c /\ av x <= &1} /\
        ring_div c z z' IN {x | x IN ring_carrier c /\ av x <= &1}
        ==> tame_character
             (c,{x | x IN ring_carrier c /\ av x <= &1},
                {x | x IN ring_carrier c /\ av x < &1}) z' t =
            tame_character
             (c,{x | x IN ring_carrier c /\ av x <= &1},
                {x | x IN ring_carrier c /\ av x < &1}) z t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp,rest = chop_list 5 ths in
    MP_TAC(REWRITE_RULE (hd rest :: hp)
      (ISPECL [`p:num`; `c:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->C`;
               `av:C->real`; `t:C->C`]
        PADIC_GALOIS_ABSOLUTE_VALUE_INVARIANT)) THEN
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp)) THEN
    MAP_EVERY ASSUME_TAC (el 3 hp :: rest)) THEN
  ABBREV_TAC `v = {x | x IN ring_carrier c /\ (av:C->real) x <= &1}` THEN
  ABBREV_TAC `m = {x | x IN ring_carrier c /\ (av:C->real) x < &1}` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN(LABEL_TAC "inv") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c /\ ~(x = ring_0 c)
        ==> (t:C->C) x IN ring_carrier c /\ ~(t x = ring_0 c) /\
            ring_div c (t x) x IN v`
  (LABEL_TAC "rat") THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:C->C) x IN ring_carrier c` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(av:C->real)((t:C->C) x) = av x /\ &0 < av x`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `(av:C->real)((t:C->C) x) = av x` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:C ring`; `av:C->real`] ABSOLUTE_VALUE_0) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      PADIC_BALL_UNFOLD_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_DIV; ABSOLUTE_VALUE_DIV] THEN
      ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ; REAL_LE_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[tame_character] THEN
  USE_THEN "rat" (MP_TAC o SPEC `z:C`) THEN
  USE_THEN "rat" (MP_TAC o SPEC `z':C`) THEN
  MLFW_ASM_REWRITE_TAC "rat" [] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `m:C->bool`;
                 `ring_div c ((t:C->C) z') z'`; `ring_div c ((t:C->C) z) z`]
    RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sub c (ring_div c ((t:C->C) z') z') (ring_div c (t z) z) =
    ring_mul c (ring_div c (t z) z)
      (ring_mul c (ring_sub c (t(ring_div c z' z)) (ring_div c z' z))
                  (ring_div c z z'))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      FIELD_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!r a b x y:C.
          field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
          x IN ring_carrier r /\ y IN ring_carrier r /\
          ~(a = ring_0 r) /\ ~(b = ring_0 r) /\ ~(x = ring_0 r)
          ==> ring_sub r (ring_div r y b) (ring_div r x a) =
              ring_mul r (ring_div r x a)
                (ring_mul r (ring_sub r (ring_div r y x) (ring_div r b a))
                            (ring_div r a b))`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated c (v:C->bool)`; `m:C->bool`;
    `ring_div c ((t:C->C) z) z`;
    `ring_mul c (ring_sub c ((t:C->C)(ring_div c z' z)) (ring_div c z' z))
                (ring_div c z z')`] IN_RING_IDEAL_LMUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated c (v:C->bool)`; `m:C->bool`;
    `ring_sub c ((t:C->C)(ring_div c z' z)) (ring_div c z' z)`;
    `ring_div c (z:C) z'`] IN_RING_IDEAL_RMUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `ring_div c z' z IN ring_carrier c /\
    (av:C->real)(ring_div c z' z) <= &1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_div c z' z IN (v:C->bool)` THEN
    PADIC_BALL_UNFOLD_TAC "v" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  PADIC_BALL_UNFOLD_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Teichmueller datum of a finite field Fq of characteristic p with the  *)
(* residues prescribed by a homomorphism io of Fq into v/m: chi(a) is the    *)
(* root of unity of order prime to p with residue io(a); it lies in O.       *)
(* ------------------------------------------------------------------------- *)

let PADIC_TEICHMULLER_DATUM_RESIDUE = prove
 (`!p (c:C ring) h av O (Fq:K ring) io.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        O = {x | x IN ring_carrier c /\ av x <= &1 /\
                 !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ av y <= &1
                          ==> av(ring_sub c (t y) y) < &1)
                     ==> t x = x} /\
        field Fq /\ FINITE(ring_carrier Fq) /\ ring_char Fq = p /\
        ring_homomorphism
         (Fq,quotient_ring
              (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
              {x | x IN ring_carrier c /\ av x < &1}) io
        ==> ?chi:K->C.
              (!a. a IN ring_carrier Fq
                   ==> chi a IN ring_carrier(subring_generated c O)) /\
              (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
                     ==> chi(ring_mul Fq a b) =
                         ring_mul (subring_generated c O) (chi a) (chi b)) /\
              chi(ring_1 Fq) = ring_1 (subring_generated c O) /\
              chi(ring_0 Fq) = ring_0 (subring_generated c O) /\
              (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                     ~(a = ring_0 Fq) /\ ~(b = ring_0 Fq) /\ chi a = chi b
                     ==> a = b) /\
              (!a b. a IN ring_carrier Fq /\ b IN ring_carrier Fq
                     ==> ring_divides (subring_generated c O)
                           (ring_of_num (subring_generated c O)
                                        (ring_char Fq))
                           (ring_sub (subring_generated c O)
                              (chi(ring_add Fq a b))
                              (ring_add (subring_generated c O)
                                 (chi a) (chi b)))) /\
              (!a. a IN ring_carrier Fq
                   ==> ring_coset
                        (subring_generated c
                          {x | x IN ring_carrier c /\ av x <= &1})
                        {x | x IN ring_carrier c /\ av x < &1} (chi a) =
                       io a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp,rest = chop_list 5 ths in
    MP_TAC(MATCH_MP PADIC_INERTIA_FIXED_DATUM
            (end_itlist CONJ (hp @ [hd rest]))) THEN
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp)) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list 2 hp) @ tl rest)) THEN
  ABBREV_TAC `v = {x | x IN ring_carrier c /\ (av:C->real) x <= &1}` THEN
  ABBREV_TAC `m = {x | x IN ring_carrier c /\ (av:C->real) x < &1}` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (fst(chop_list 9 (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `m:C->bool`]
    MLFW_COSET_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `RK = quotient_ring (subring_generated c v) (m:C->bool)` THEN
  ABBREV_TAC `cs = ring_coset (subring_generated c v) (m:C->bool)` THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c O) = (O:C->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPEC `Fq:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(p EXP e - 1 = 0) /\ ~(p divides (p EXP e - 1)) /\ 2 <= p`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `2 <= q ==> ~(q - 1 = 0)`) THEN
      MATCH_MP_TAC(ARITH_RULE `~(x = 0) /\ ~(x = 1) ==> 2 <= x`) THEN
      REWRITE_TAC[EXP_EQ_0; EXP_EQ_1] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      UNDISCH_TAC `~(e = 0)` THEN ARITH_TAC;
      DISCH_TAC THEN
      MP_TAC(SPECL [`p:num`; `p EXP e - 1`; `1`] DIVIDES_ADD_REVR) THEN
      ASM_REWRITE_TAC[DIVIDES_ONE] THEN
      SUBGOAL_THEN `p EXP e - 1 + 1 = p EXP e` SUBST1_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n - 1 + 1 = n`) THEN
        ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
        ASM_SIMP_TAC[DIVIDES_REXP; DIVIDES_REFL] THEN
        ASM_SMT_TAC[PRIME_1]];
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p EXP e - 1`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `zr:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow c (zr:C) (p EXP e - 1) = ring_1 c`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(zr:C) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_ROOT_OF_UNITY THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `p EXP e - 1`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_domain(subring_generated c (v:C->bool)) /\
    prime_ideal (subring_generated c v) (m:C->bool) /\
    ring_order (subring_generated c v) (zr:C) = p EXP e - 1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; MAXIMAL_IMP_PRIME_IDEAL;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_ORDER_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier Fq
        ==> (io:K->C->bool) a IN ring_carrier RK`
  (LABEL_TAC "ioc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `Fq:K ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN v /\ y IN v /\
          ring_pow c x (p EXP e - 1) = ring_1 c /\
          ring_pow c y (p EXP e - 1) = ring_1 c /\
          (cs:C->C->bool) x = cs y
          ==> x = y`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_ROOT_OF_UNITY_COSET_INJ THEN
    MAP_EVERY EXISTS_TAC
     [`subring_generated c (v:C->bool)`; `m:C->bool`; `p EXP e - 1`] THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED;
                    CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN v /\ (cs:C->C->bool) x = ring_0 RK ==> x IN m`
  (LABEL_TAC "csm") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `m:C->bool`; `x:C`]
      RING_COSET_EQ_IDEAL) THEN
    MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `m:C->bool`]
      QUOTIENT_RING_0) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. ?y. a IN ring_carrier Fq
            ==> y IN O /\ (cs:C->C->bool) y = (io:K->C->bool) a /\
                (a = ring_0 Fq ==> y = ring_0 c) /\
                (~(a = ring_0 Fq)
                 ==> ring_pow c y (p EXP e - 1) = ring_1 c)`
  MP_TAC THENL
   [X_GEN_TAC `a:K` THEN
    ASM_CASES_TAC `(a:K) IN ring_carrier Fq` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `a:K = ring_0 Fq` THENL
     [EXISTS_TAC `ring_0 c:C` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[IN_SUBRING_0; RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `m:C->bool`;
                   `p EXP e - 1`; `zr:C`; `(io:K->C->bool) a`]
      RING_ROOT_OF_UNITY_COSET_LIFT) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`Fq:K ring`; `RK:(C->bool) ring`; `io:K->C->bool`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`a:K`; `p EXP e - 1`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`Fq:K ring`; `a:K`] FINITE_FIELD_POW_CARD_SUB_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_pow c (zr:C) j` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_pow c (ring_pow c (zr:C) j) (p EXP e - 1) = ring_1 c`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC th THEN EXISTS_TAC `p EXP e - 1`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `chi:K->C` THEN DISCH_THEN(LABEL_TAC "chi") THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier Fq
        ==> (chi:K->C) a IN O /\ chi a IN v /\ chi a IN ring_carrier c /\
            (cs:C->C->bool) (chi a) = (io:K->C->bool) a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "chi" (MP_TAC o SPEC `a:K`) THEN
    MLFW_ASM_REWRITE_TAC "chi" [] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET; subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier Fq /\ ~(a = ring_0 Fq)
         ==> ring_pow c ((chi:K->C) a) (p EXP e - 1) = ring_1 c) /\
    chi (ring_0 Fq) = ring_0 c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `a:K` THEN STRIP_TAC THEN
      USE_THEN "chi" (MP_TAC o SPEC `a:K`) THEN
      MLFW_ASM_REWRITE_TAC "chi" [] THEN
      SIMP_TAC[];
      USE_THEN "chi" (MP_TAC o SPEC `ring_0 Fq:K`) THEN
      REWRITE_TAC[RING_0] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `chi:K->C` THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `a:K = ring_0 Fq` THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
    ASM_CASES_TAC `b:K = ring_0 Fq` THENL
     [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; IN_SUBRING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL_POW; RING_MUL_LID;
                 RING_1;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(Fq,RK) (io:K->C->bool)`)];
    USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_1; IN_SUBRING_1; RING_POW_ONE; FIELD_NONTRIVIAL;
                 MATCH_MP RING_HOMOMORPHISM_1
                  (ASSUME `ring_homomorphism(Fq,RK) (io:K->C->bool)`)];
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Fq:K ring`; `RK:(C->bool) ring`; `io:K->C->bool`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub c ((chi:K->C) (ring_add Fq a b))
                 (ring_add c (chi a) (chi b)) IN O`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_ADD; RING_ADD]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    USE_THEN "csm" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_ADD; RING_ADD; RING_SUB_REFL;
                 MATCH_MP RING_HOMOMORPHISM_ADD
                  (ASSUME `ring_homomorphism(Fq,RK) (io:K->C->bool)`)];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Raynaud's exponents at e = 1 for a line. Let M be a module flat over O    *)
(* (p odd) and a line over a finite field Fq with p^f elements, commuting    *)
(* with the inertia action. For every homomorphism io of Fq into v/m and     *)
(* z^(p^f - 1) = p there are digits a_i <= 1 such that t in the inertia      *)
(* group acts on M by scalars sc with io(sc) = (tame character of z at       *)
(* t)^j, j = sum a_i p^i. Proof: Y1(e0)^(q - 1) = unit * p^j                 *)
(* (FVECT_HOPF_ORDER_EIGEN_POWER with the Teichmueller datum of io), so      *)
(* Y1(e0) / z^j is a unit of v, and t(Y1(e0)) = chi(sc) Y1(e0) by            *)
(* equivariance.                                                             *)
(* ------------------------------------------------------------------------- *)

let FVECT_HOPF_ORDER_PADIC_TAME_CHARACTER = prove
 (`!p (c:C ring) h av O (M:V group) act (Fq:K ring) s e0 io z f.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        O = {x | x IN ring_carrier c /\ av x <= &1 /\
                 !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ av y <= &1
                          ==> av(ring_sub c (t y) y) < &1)
                     ==> t x = x} /\
        ~(p = 2) /\
        flat_galois_module (subring_generated c O,c) (\x. x) M act /\
        field Fq /\ FINITE(ring_carrier Fq) /\ ring_char Fq = p /\
        CARD(ring_carrier Fq) = p EXP f /\
        (!a x. a IN ring_carrier Fq /\ x IN group_carrier M
               ==> s a x IN group_carrier M) /\
        (!a x y. a IN ring_carrier Fq /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> s a (group_mul M x y) = group_mul M (s a x) (s a y)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_add Fq a b) x = group_mul M (s a x) (s b x)) /\
        (!a b x. a IN ring_carrier Fq /\ b IN ring_carrier Fq /\
                 x IN group_carrier M
                 ==> s (ring_mul Fq a b) x = s a (s b x)) /\
        (!x. x IN group_carrier M ==> s (ring_1 Fq) x = x) /\
        e0 IN group_carrier M /\ ~(e0 = group_id M) /\
        (!x. x IN group_carrier M
             ==> ?sc. sc IN ring_carrier Fq /\ x = s sc e0) /\
        (!t a x. t IN group_carrier
                       (galois_group(subring_generated c O,c) (\x. x)) /\
                 a IN ring_carrier Fq /\ x IN group_carrier M
                 ==> act t (s a x) = s a (act t x)) /\
        ring_homomorphism
         (Fq,quotient_ring
              (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
              {x | x IN ring_carrier c /\ av x < &1}) io /\
        z IN ring_carrier c /\
        ring_pow c z (p EXP f - 1) = ring_of_num c p
        ==> ?a. (!i. a i <= 1) /\
                !t sc. t IN group_carrier
                             (galois_group(subring_generated c O,c) (\x. x)) /\
                       sc IN ring_carrier Fq /\ act t e0 = s sc e0
                       ==> io sc =
                           ring_pow
                            (quotient_ring
                              (subring_generated c
                                {x | x IN ring_carrier c /\ av x <= &1})
                              {x | x IN ring_carrier c /\ av x < &1})
                            (tame_character
                              (c,{x | x IN ring_carrier c /\ av x <= &1},
                                 {x | x IN ring_carrier c /\ av x < &1}) z t)
                            (nsum {i | i < f} (\i. a i * p EXP i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp,rest = chop_list 5 ths in
    let hpo = end_itlist CONJ (hp @ [hd rest]) in
    MP_TAC(MATCH_MP PADIC_TEICHMULLER_DATUM_RESIDUE
            (end_itlist CONJ
              (hp @ [el 0 rest; el 3 rest; el 4 rest; el 5 rest;
                     el 16 rest]))) THEN
    MP_TAC(MATCH_MP PADIC_INERTIA_FIXED_DATUM hpo) THEN
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp)) THEN
    LABEL_TAC "tdiv"
     (REWRITE_RULE hp
       (ISPECL [`p:num`; `c:C ring`;
                `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                `av:C->real`] PADIC_INERTIA_TAME_DIV)) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list 2 hp) @ tl rest)) THEN
  ABBREV_TAC `v = {x | x IN ring_carrier c /\ (av:C->real) x <= &1}` THEN
  ABBREV_TAC `m = {x | x IN ring_carrier c /\ (av:C->real) x < &1}` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let gth = el 9 ths in
    let tv = fst(dest_forall(concl gth)) in
    MAP_EVERY ASSUME_TAC (fst(chop_list 9 ths)) THEN
    LABEL_TAC "galc" (GEN tv (fst(EQ_IMP_RULE(SPEC tv gth))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:K->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier c /\
         (!t. t IN group_carrier
                    (galois_group(subring_generated c O,c) (\x. x))
              ==> t y = y)
         ==> ?a b. a IN ring_carrier(subring_generated c O) /\
                   b IN ring_carrier(subring_generated c O) /\
                   ~(b = ring_0(subring_generated c O)) /\
                   ring_mul c b y = (a:C)) /\
    ring_irreducible (subring_generated c O)
      (ring_of_num (subring_generated c (O:C->bool)) p)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED;
                    RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `?zw:C. zw IN ring_carrier c /\ ring_order c zw = p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(subring_generated c O,c) (\x:C. x) /\
    ring_homomorphism(subring_generated c O,c) (\x:C. x) /\
    ring_carrier(subring_generated c O) = (O:C->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_INCLUSION;
                 CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(M:V group)) /\ abelian_group M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated c (O:C->bool)`; `c:C ring`; `\x:C. x`;
      `M:V group`; `act:(C->C)->V->V`]
     FLAT_GALOIS_MODULE_FINITE_ABELIAN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier
              (galois_group(subring_generated c O,c) (\x. x))
        ==> group_homomorphism (M,M) ((act:(C->C)->V->V) t) /\
            IMAGE (act t) (group_carrier M) = group_carrier M`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated c (O:C->bool)`; `c:C ring`; `\x:C. x`;
      `M:V group`; `act:(C->C)->V->V`; `t:C->C`]
     FLAT_GALOIS_MODULE_ACTION_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated c (O:C->bool)`; `c:C ring`; `\x:C. x`;
                 `M:V group`; `act:(C->C)->V->V`]
    HOPF_ORDER_FLAT_GALOIS_MODULE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `H:(V->C)->bool`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `zw:C` STRIP_ASSUME_TAC o check
    (is_exists o concl)) THEN
  MP_TAC(ISPECL
   [`subring_generated c (O:C->bool)`; `c:C ring`; `\x:C. x`; `M:V group`;
    `act:(C->C)->V->V`; `H:(V->C)->bool`; `Fq:K ring`; `s:K->V->V`;
    `e0:V`; `chi:K->C`; `zw:C`; `f:num`] FVECT_HOPF_ORDER_EIGEN_POWER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y1:V->C` (X_CHOOSE_THEN `a:num->num`
   (X_CHOOSE_THEN `un:C` (CONJUNCTS_THEN2 (LABEL_TAC "eqv")
     (CONJUNCTS_THEN2 (LABEL_TAC "eig") STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `a:num->num` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `j = nsum {i | i < f} (\i. (a:num->num) i * p EXP i)` THEN
  SUBGOAL_THEN `~(f = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPEC `Fq:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
    ASM_REWRITE_TAC[EXP] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SYM))) THEN
    ASM_REWRITE_TAC[EXP_EQ_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p EXP f - 1 = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `2 <= q ==> ~(q - 1 = 0)`) THEN
    MATCH_MP_TAC(ARITH_RULE `~(x = 0) /\ ~(x = 1) ==> 2 <= x`) THEN
    REWRITE_TAC[EXP_EQ_0; EXP_EQ_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(f = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated c v) (un:C) /\ un IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (subring_generated c O) (un:C)` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
    ASM_SMT_TAC[SUBSET; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_pow c (z:C) (p EXP f - 1) = ring_of_num c p` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (ring_pow c (z:C) j) (p EXP f - 1) =
    ring_pow c (ring_of_num c p) j`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (z:C) j IN ring_carrier c /\ ~(ring_pow c z j = ring_0 c) /\
    ring_pow c (ring_of_num c p:C) j IN ring_carrier c /\
    ~(ring_pow c (ring_of_num c p:C) j = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_OF_NUM; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated c v)
     (ring_div c ((Y1:V->C) e0) (ring_pow c (z:C) j))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_POW_UNIT THEN
    EXISTS_TAC `p EXP f - 1` THEN ASM_SIMP_TAC[RING_DIV] THEN
    SUBGOAL_THEN
     `ring_pow c (ring_div c ((Y1:V->C) e0) (ring_pow c (z:C) j))
                 (p EXP f - 1) = un`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
    MATCH_MP_TAC MLFW_FIELD_MUL_INV_CANCEL2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div c ((Y1:V->C) e0) (ring_pow c (z:C) j) IN v /\
    ring_div c (ring_pow c z j) (Y1 e0) IN v`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (subring_generated c v)
       (ring_div c ((Y1:V->C) e0) (ring_pow c (z:C) j))` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`c:C ring`; `(Y1:V->C) e0`; `ring_pow c (z:C) j`]
      MLFW_FIELD_INV_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `sc:K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:C->C) IN group_carrier(galois_group(subring_generated c O,c) (\x. x))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "galc" (MP_TAC o SPEC `t:C->C`) THEN
  MLFW_ASM_REWRITE_TAC "galc" [] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(c,c) (t:C->C) /\ t permutes ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      UNDISCH_TAC
       `(t:C->C) IN
        group_carrier(galois_group(subring_generated c O,c) (\x. x))` THEN
      SIMP_TAC[IN_GALOIS_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(sc:K = ring_0 Fq)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`Fq:K ring`; `M:V group`; `s:K->V->V`; `e0:V`]
      FVECT_LINE_COORDINATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `e0:V` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:C->C) ((Y1:V->C) e0) = ring_0 c` ASSUME_TAC THENL
     [USE_THEN "eqv" (MP_TAC o SPECL [`t:C->C`; `e0:V`]) THEN
      MLFW_ASM_REWRITE_TAC "eqv" [] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`(Y1:V->C) e0`; `ring_0 c:C`] o
      MATCH_MP PERMUTES_INJECTIVE) THEN
    ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism(c,c) (t:C->C)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C->C) ((Y1:V->C) e0) = ring_mul c ((chi:K->C) sc) (Y1 e0)`
  ASSUME_TAC THENL
   [USE_THEN "eqv" (MP_TAC o SPECL [`t:C->C`; `e0:V`]) THEN
    MLFW_ASM_REWRITE_TAC "eqv" [] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "eig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(chi:K->C) sc IN v /\ chi sc IN ring_carrier c /\
    ring_coset (subring_generated c v) m (chi sc) = (io:K->C->bool) sc`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(chi:K->C) sc IN O` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[SUBSET; subring_of];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `tame_character (c,v,m) ((Y1:V->C) e0) (t:C->C)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tame_character] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_div c (ring_mul c ((chi:K->C) sc) ((Y1:V->C) e0)) (Y1 e0) = chi sc`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MLFW_FIELD_MUL_DIV_CANCEL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `tame_character (c,v,m) (ring_pow c (z:C) j) (t:C->C)` THEN
  CONJ_TAC THENL
   [USE_THEN "tdiv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TAME_CHARACTER_POW_LEFT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Raynaud's exponents at e = 1 for a simple module. Let M be a module with  *)
(* an action of the inertia group, flat over O (p odd), of exponent p and    *)
(* simple. Then (a) M is a line over a finite field Fe of endomorphisms, and *)
(* every t in the inertia group acts as a scalar of Fe; (b) for EVERY        *)
(* homomorphism io of Fe into v/m and z^(q - 1) = p, q = p^f = CARD Fe,      *)
(* there are digits a_i <= 1 with io(scalar of t) = (tame character of z at  *)
(* t)^(sum a_i p^i). Subquotients of a module flat over Z_p are flat over O  *)
(* (FLAT_GALOIS_MODULE_BASE_CHANGE, _MONOMORPHIC_PREIMAGE and                *)
(* _EPIMORPHIC_IMAGE of finflat.ml), so this is the statement for simple     *)
(* subquotients.                                                             *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_PADIC_SIMPLE_TAME_CHARACTER = prove
 (`!p (c:C ring) h av O (M:V group) act.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        O = {x | x IN ring_carrier c /\ av x <= &1 /\
                 !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ av y <= &1
                          ==> av(ring_sub c (t y) y) < &1)
                     ==> t x = x} /\
        ~(p = 2) /\
        flat_galois_module (subring_generated c O,c) (\x. x) M act /\
        ~(group_carrier M = {group_id M}) /\
        (!x. x IN group_carrier M ==> group_pow M x p = group_id M) /\
        (!U. U subgroup_of M /\
             (!t x. t IN group_carrier
                          (galois_group(subring_generated c O,c) (\x. x)) /\
                    x IN U ==> act t x IN U)
             ==> U = {group_id M} \/ U = group_carrier M)
        ==> ?Fe:(V->V) ring.
              field Fe /\ FINITE(ring_carrier Fe) /\ ring_char Fe = p /\
              (!a x. a IN ring_carrier Fe /\ x IN group_carrier M
                     ==> a x IN group_carrier M) /\
              (!a x y. a IN ring_carrier Fe /\ x IN group_carrier M /\
                       y IN group_carrier M
                       ==> a(group_mul M x y) = group_mul M (a x) (a y)) /\
              (!a b x. a IN ring_carrier Fe /\ b IN ring_carrier Fe /\
                       x IN group_carrier M
                       ==> ring_add Fe a b x = group_mul M (a x) (b x)) /\
              (!a b x. a IN ring_carrier Fe /\ b IN ring_carrier Fe /\
                       x IN group_carrier M
                       ==> ring_mul Fe a b x = a(b x)) /\
              (!x. x IN group_carrier M ==> ring_1 Fe x = x) /\
              (!e0 x. e0 IN group_carrier M /\ ~(e0 = group_id M) /\
                      x IN group_carrier M
                      ==> ?sc. sc IN ring_carrier Fe /\ x = sc e0) /\
              (!t a x. t IN group_carrier
                             (galois_group(subring_generated c O,c)
                               (\x. x)) /\
                       a IN ring_carrier Fe /\ x IN group_carrier M
                       ==> act t (a x) = a (act t x)) /\
              (!t. t IN group_carrier
                         (galois_group(subring_generated c O,c) (\x. x))
                   ==> ?sc. sc IN ring_carrier Fe /\
                            !x. x IN group_carrier M ==> act t x = sc x) /\
              (!io z f.
                   ring_homomorphism
                    (Fe,quotient_ring
                         (subring_generated c
                           {x | x IN ring_carrier c /\ av x <= &1})
                         {x | x IN ring_carrier c /\ av x < &1}) io /\
                   CARD(ring_carrier Fe) = p EXP f /\
                   z IN ring_carrier c /\
                   ring_pow c z (p EXP f - 1) = ring_of_num c p
                   ==> ?a. (!i. a i <= 1) /\
                           !t sc. t IN group_carrier
                                        (galois_group
                                          (subring_generated c O,c)
                                          (\x. x)) /\
                                  sc IN ring_carrier Fe /\
                                  (!x. x IN group_carrier M
                                       ==> act t x = sc x)
                                  ==> io sc =
                                      ring_pow
                                       (quotient_ring
                                         (subring_generated c
                                           {x | x IN ring_carrier c /\
                                                av x <= &1})
                                         {x | x IN ring_carrier c /\
                                              av x < &1})
                                       (tame_character
                                         (c,{x | x IN ring_carrier c /\
                                                 av x <= &1},
                                            {x | x IN ring_carrier c /\
                                                 av x < &1}) z t)
                                       (nsum {i | i < f}
                                             (\i. a i * p EXP i)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
   let ths = CONJUNCTS th in
   let hp,rest = chop_list 5 ths in
   let hpo = end_itlist CONJ (hp @ [hd rest]) in
   let wtm =
    `{f:C->C | f IN group_carrier
                     (galois_group(subring_generated c O,c) (\x. x)) /\
               !z. z IN ring_carrier c /\ ~(z = ring_0 c)
                   ==> ring_sub c (ring_div c (f z) z) (ring_1 c) IN
                       {x | x IN ring_carrier c /\ (av:C->real) x < &1}}` in
   MAP_EVERY ASSUME_TAC (fst(chop_list 2 hp) @ tl rest) THEN
   ASSUME_TAC(CONJUNCT1(MATCH_MP PADIC_UNIT_BALL_PLACE
     (end_itlist CONJ hp))) THEN
   MP_TAC(MATCH_MP PADIC_WILD_INERTIA
     (end_itlist CONJ (hp @ [hd rest; REFL wtm]))) THEN
   SPEC_TAC(wtm,`P:(C->C)->bool`) THEN GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(MATCH_MP PADIC_INERTIA_FIXED_DATUM hpo) THEN
   DISCH_THEN(fun th ->
     MAP_EVERY ASSUME_TAC (fst(chop_list 9 (CONJUNCTS th)))) THEN
   SUBGOAL_THEN
    `!y. y IN ring_carrier c /\
         (!t. t IN group_carrier
                    (galois_group(subring_generated c O,c) (\x. x))
              ==> t y = y)
         ==> ?a b. a IN ring_carrier(subring_generated c O) /\
                   b IN ring_carrier(subring_generated c O) /\
                   ~(b = ring_0(subring_generated c O)) /\
                   ring_mul c b y = (a:C)`
   ASSUME_TAC THENL
    [ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(subring_generated c O,c) (\x:C. x) /\
    ring_homomorphism(subring_generated c O,c) (\x:C. x)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RING_MONOMORPHISM_INCLUSION;
             RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(M:V group)) /\ abelian_group M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated c (O:C->bool)`; `c:C ring`; `\x:C. x`;
      `M:V group`; `act:(C->C)->V->V`]
     FLAT_GALOIS_MODULE_FINITE_ABELIAN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier
              (galois_group(subring_generated c O,c) (\x. x))
        ==> group_homomorphism (M,M) ((act:(C->C)->V->V) t) /\
            IMAGE (act t) (group_carrier M) = group_carrier M`
  (LABEL_TAC "aut") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated c (O:C->bool)`; `c:C ring`; `\x:C. x`;
      `M:V group`; `act:(C->C)->V->V`; `t:C->C`]
     FLAT_GALOIS_MODULE_ACTION_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier
                (galois_group(subring_generated c O,c) (\x. x)) /\
          x IN group_carrier M
          ==> (act:(C->C)->V->V) t x IN group_carrier M`
  (LABEL_TAC "mem") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "aut" (MP_TAC o SPEC `t:C->C`) THEN
    MLFW_ASM_REWRITE_TAC "aut" [] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated c (O:C->bool)`; `c:C ring`; `\x:C. x`;
                 `M:V group`; `act:(C->C)->V->V`]
    HOPF_ORDER_FLAT_GALOIS_MODULE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `H:(V->C)->bool`) THEN
  SUBGOAL_THEN
   `group_action (galois_group(subring_generated c O,c) (\x:C. x))
                 (group_carrier M) (act:(C->C)->V->V)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOPF_ORDER_GALOIS_ACTION THEN
    EXISTS_TAC `H:(V->C)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN P
        ==> h IN group_carrier
                  (galois_group(subring_generated (c:C ring) O,c) (\x. x))`
  (LABEL_TAC "PG") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN P
        ==> ?a. !x. x IN group_carrier M
                    ==> (act:(C->C)->V->V)
                          (group_pow
                            (galois_group(subring_generated c O,c) (\x. x))
                            h (p EXP a)) x = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated c (O:C->bool)`; `c:C ring`; `\x:C. x`;
      `M:V group`; `act:(C->C)->V->V`; `H:(V->C)->bool`; `h:C->C`; `p:num`]
     HOPF_ORDER_PRIME_POWER_ACTION) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(subring_generated c (O:C->bool),c) (\x:C. x)`;
    `M:V group`; `act:(C->C)->V->V`; `P:(C->C)->bool`; `p:num`]
   GROUP_ACTION_SIMPLE_FIELD_LINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fe:(V->V) ring`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
     (CONJUNCTS_THEN2 (LABEL_TAC "addv") (CONJUNCTS_THEN2 (LABEL_TAC "adds")
      (CONJUNCTS_THEN2 (LABEL_TAC "muls") (CONJUNCTS_THEN2 (LABEL_TAC "one")
       (CONJUNCTS_THEN2 (LABEL_TAC "gen") (LABEL_TAC "comm"))))))))))) THEN
  SUBGOAL_THEN
   `!t a x. t IN group_carrier
                  (galois_group(subring_generated c O,c) (\x. x)) /\
            a IN ring_carrier Fe /\ x IN group_carrier M
            ==> (act:(C->C)->V->V) t (a x) = a (act t x)`
  (LABEL_TAC "icomm") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "comm" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?e0:V. e0 IN group_carrier M /\ ~(e0 = group_id M)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `M:V group` GROUP_ID) THEN
    UNDISCH_TAC `~(group_carrier M = {group_id (M:V group)})` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> ?sc:V->V. sc IN ring_carrier Fe /\ x = sc (e0:V)`
  (LABEL_TAC "gene") THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN USE_THEN "gen" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier
              (galois_group(subring_generated c O,c) (\x. x))
        ==> ?sc. sc IN ring_carrier Fe /\
                !x. x IN group_carrier M ==> (act:(C->C)->V->V) t x = sc x`
  (LABEL_TAC "scal") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "gene" (MP_TAC o SPEC `(act:(C->C)->V->V) t e0`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `sc:V->V` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    USE_THEN "gene" (MP_TAC o SPEC `x:V`) THEN
    MLFW_ASM_REWRITE_TAC "gene" [] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:V->V`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    TRANS_TAC EQ_TRANS `(b:V->V) ((act:(C->C)->V->V) t e0)` THEN
    CONJ_TAC THENL
     [USE_THEN "icomm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `ring_mul Fe (b:V->V) sc (e0:V)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "muls" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_mul Fe (sc:V->V) b (e0:V)` THEN CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      USE_THEN "muls" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `Fe:(V->V) ring` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`io:(V->V)->C->bool`; `z:C`; `f:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `av:C->real`; `O:C->bool`;
    `M:V group`; `act:(C->C)->V->V`; `Fe:(V->V) ring`;
    `\(a:V->V) (x:V). a x`; `e0:V`; `io:(V->V)->C->bool`; `z:C`; `f:num`]
   FVECT_HOPF_ORDER_PADIC_TAME_CHARACTER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT(CONJ_TAC THENL
     [FIRST(map ACCEPT_TAC (CONJUNCTS hpo)); ALL_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:num->num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dig")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `sc:V->V`] THEN STRIP_TAC THEN
  USE_THEN "dig" MATCH_MP_TAC THEN ASM_SIMP_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic character on tame inertia. For z^(p^f - 1) = p the element *)
(* y = z^((p^f - 1)/(p - 1)) has y^(p - 1) = p, and for a p-th root of unity *)
(* ze <> 1 also (ze - 1)^(p - 1) = p * (a unit of v): so the tame characters *)
(* of y and of ze - 1 agree, and the latter is the cyclotomic exponent       *)
(* (TAME_CHARACTER_SUB_ONE_EQ_OF_NUM).                                       *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_CHARACTER_POW_CYCLOTOMIC = prove
 (`!p (c:C ring) h av f z sg n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        1 <= f /\
        z IN ring_carrier c /\
        ring_pow c z (p EXP f - 1) = ring_of_num c p /\
        sg IN group_carrier(galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ av y <= &1
             ==> av(ring_sub c (sg y) y) < &1) /\
        (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
             ==> sg y = ring_pow c y n)
        ==> ring_pow
             (quotient_ring
               (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
               {x | x IN ring_carrier c /\ av x < &1})
             (tame_character
               (c,{x | x IN ring_carrier c /\ av x <= &1},
                  {x | x IN ring_carrier c /\ av x < &1}) z sg)
             ((p EXP f - 1) DIV (p - 1)) =
            ring_of_num
             (quotient_ring
               (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
               {x | x IN ring_carrier c /\ av x < &1}) n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp,rest = chop_list 5 ths in
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp)) THEN
    LABEL_TAC "tdiv"
     (REWRITE_RULE hp
       (ISPECL [`p:num`; `c:C ring`;
                `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                `av:C->real`] PADIC_INERTIA_TAME_DIV)) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list 2 hp) @ rest)) THEN
  ABBREV_TAC `v = {x | x IN ring_carrier c /\ (av:C->real) x <= &1}` THEN
  ABBREV_TAC `m = {x | x IN ring_carrier c /\ (av:C->real) x < &1}` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `2 <= p /\ ~(p = 0) /\ ~(p - 1 = 0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (sg:C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `ze:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow c (ze:C) p = ring_1 c /\ ~(ze = ring_1 c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_order c (ring_1 c:C) = p` THEN
      REWRITE_TAC[RING_ORDER_1] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ze:C) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_ROOT_OF_UNITY THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `p:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c ze (ring_1 c:C) IN ring_carrier c /\
    ring_sub c ze (ring_1 c:C) IN v /\
    ~(ring_sub c ze (ring_1 c:C) = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0; IN_SUBRING_SUB;
                 IN_SUBRING_1];
    ALL_TAC] THEN
  ABBREV_TAC `la = ring_sub c ze (ring_1 c:C)` THEN
  MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `ze:C`; `p:num`]
    MLFW_CYCLOTOMIC_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`uu:num->C`; `uu':num->C`] THEN
  DISCH_THEN(LABEL_TAC "uu") THEN
  SUBGOAL_THEN
   `FINITE {j:num | j < p /\ coprime(j,p)} /\
    CARD {j:num | j < p /\ coprime(j,p)} = p - 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < p}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      ASM_SIMP_TAC[GSYM PHI_PRIME] THEN REWRITE_TAC[PHI_ALT] THEN
      AP_TERM_TAC THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c (ring_pow c la (p - 1))
               (ring_product c {j | j < p /\ coprime(j,p)} (uu:num->C)) =
    ring_of_num c p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `ze:C`; `p:num`]
      RING_PRODUCT_ONE_SUB_PRIMITIVE_ROOTS_PRIME) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_product c {j | j < p /\ coprime(j,p)}
        (\j. ring_mul c (la:C) (uu j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "uu" (MP_TAC o SPEC `j:num`) THEN
      MLFW_ASM_REWRITE_TAC "uu" [] THEN
      SIMP_TAC[];
      W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_MUL o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN
        DISCH_TAC THEN USE_THEN "uu" (MP_TAC o SPEC `j:num`) THEN
        MLFW_ASM_REWRITE_TAC "uu" [] THEN ASM_SMT_TAC[subring_of; SUBSET];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_PRODUCT_CONST; ETA_AX]];
    ALL_TAC] THEN
  ABBREV_TAC
   `U = ring_product c {j | j < p /\ coprime(j,p)} (uu:num->C)` THEN
  ABBREV_TAC
   `U' = ring_product c {j | j < p /\ coprime(j,p)} (uu':num->C)` THEN
  SUBGOAL_THEN `(U:C) IN v /\ (U':C) IN v /\ ring_mul c U U' = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "U'"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_MUL o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[subring_of; SUBSET];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      TRANS_TAC EQ_TRANS
       `ring_product c {j | j < p /\ coprime(j,p)}
          (\j:num. ring_1 c:C)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        ASM_SIMP_TAC[RING_PRODUCT_CONST; RING_1; RING_POW_ONE]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:C) IN ring_carrier c /\ (U':C) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c (ring_pow c la (p - 1)) U = ring_of_num c p:C`
  (LABEL_TAC "prodU") THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(la:C) IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `v:C->bool`; `m:C->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_1 c IN (m:C->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 c:C =
      ring_mul c (ring_of_num c p)
        (ring_mul c (ring_pow c (ring_inv c la) (p - 1)) U')`
    SUBST1_TAC THENL
     [USE_THEN "prodU" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MLFW_RING_PROD_UNITS THEN
      ASM_SIMP_TAC[RING_POW; RING_INV; GSYM RING_MUL_POW; FIELD_MUL_RINV;
                   RING_POW_ONE];
      MP_TAC(ISPECL
       [`subring_generated c (v:C->bool)`; `m:C->bool`;
        `ring_of_num c p:C`;
        `ring_mul c (ring_pow c (ring_inv c la) (p - 1)) (U':C)`]
       IN_RING_IDEAL_RMUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated c v) m (ze:C) =
    ring_1 (quotient_ring (subring_generated c v) m)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_1] THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`subring_generated c (v:C->bool)`; `m:C->bool`;
                   `ze:C`; `ring_1 c:C`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_1]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (z:C) ((p EXP f - 1) DIV (p - 1)) IN ring_carrier c /\
    ring_pow c (ring_pow c z ((p EXP f - 1) DIV (p - 1))) (p - 1) =
    ring_of_num c p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_POW_POW; MLFW_EXP_SUB_1]; ALL_TAC] THEN
  ABBREV_TAC `y = ring_pow c (z:C) ((p EXP f - 1) DIV (p - 1))` THEN
  SUBGOAL_THEN `~(y:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_pow c (y:C) (p - 1) = ring_of_num c p` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (subring_generated c v) (U:C)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    EXISTS_TAC `U':C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (subring_generated c v) (ring_div c y (la:C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_POW_UNIT THEN EXISTS_TAC `p - 1` THEN
    ASM_SIMP_TAC[RING_DIV] THEN
    SUBGOAL_THEN `ring_pow c (ring_div c y (la:C)) (p - 1) = U`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
    USE_THEN "prodU" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MLFW_FIELD_MUL_INV_CANCEL THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_div c y (la:C) IN v /\ ring_div c la y IN v`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (subring_generated c v) (ring_div c y (la:C))` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`c:C ring`; `y:C`; `la:C`] MLFW_FIELD_INV_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `tame_character (c,v,m) (y:C) sg` THEN CONJ_TAC THENL
   [EXPAND_TAC "y" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TAME_CHARACTER_POW_LEFT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `tame_character (c,v,m) (la:C) sg` THEN CONJ_TAC THENL
   [USE_THEN "tdiv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "la" THEN MATCH_MP_TAC TAME_CHARACTER_SUB_ONE_EQ_OF_NUM THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Exact forms in c. For t in the Galois group and z nonzero the ratio       *)
(* t z / z has absolute value 1, its residue is the tame character, and it   *)
(* is an n-th root of unity when t fixes z^n (PADIC_INERTIA_TAME_RATIO). If  *)
(* t' s = s t for s in the Galois group and t in the inertia group, then t'  *)
(* is in the inertia group and, for z^n = p with n prime to p, t' z / z =    *)
(* s(t z / z) (PADIC_INERTIA_TAME_RATIO_CONJUGATE): s z / z is an n-th root  *)
(* of unity, which t' fixes. Roots of unity of order prime to p with the     *)
(* same residue are equal (PADIC_UNIT_BALL_ROOT_OF_UNITY_COSET_EQ).          *)
(* ------------------------------------------------------------------------- *)

let PADIC_INERTIA_TAME_RATIO = prove
 (`!p (c:C ring) h av t z.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p)) /\
        z IN ring_carrier c /\ ~(z = ring_0 c)
        ==> ring_div c (t z) z IN ring_carrier c /\
            av(ring_div c (t z) z) = &1 /\
            tame_character
             (c,{x | x IN ring_carrier c /\ av x <= &1},
                {x | x IN ring_carrier c /\ av x < &1}) z t =
            ring_coset
             (subring_generated c {x | x IN ring_carrier c /\ av x <= &1})
             {x | x IN ring_carrier c /\ av x < &1} (ring_div c (t z) z) /\
            (!n. t(ring_pow c z n) = ring_pow c z n
                 ==> ring_pow c (ring_div c (t z) z) n = ring_1 c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp,rest = chop_list 5 ths in
    MP_TAC(REWRITE_RULE (hd rest :: hp)
      (ISPECL [`p:num`; `c:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->C`;
               `av:C->real`; `t:C->C`]
        PADIC_GALOIS_ABSOLUTE_VALUE_INVARIANT)) THEN
    MAP_EVERY ASSUME_TAC (el 1 hp :: el 3 hp :: rest)) THEN
  DISCH_THEN(LABEL_TAC "inv") THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:C->C) z IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(av:C->real)((t:C->C) z) = av z /\ &0 < av z`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div c ((t:C->C) z) z IN ring_carrier c /\
    (av:C->real)(ring_div c (t z) z) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; ABSOLUTE_VALUE_DIV] THEN
    ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tame_character; IN_ELIM_THM; REAL_LE_REFL] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_pow c ((t:C->C) z) n = ring_pow c z n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && free_in `n:num` (concl th))) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(c,c) (t:C->C)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
  MATCH_MP_TAC FIELD_MUL_RINV THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]);;

let PADIC_INERTIA_TAME_RATIO_CONJUGATE = prove
 (`!p (c:C ring) h av s t t' z n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        s IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p)) /\
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ av y <= &1
             ==> av(ring_sub c (t y) y) < &1) /\
        t' IN group_carrier(galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p)) /\
        (!x. x IN ring_carrier c ==> t'(s x) = s(t x)) /\
        z IN ring_carrier c /\ ~(p divides n) /\
        ring_pow c z n = ring_of_num c p
        ==> (!y. y IN ring_carrier c /\ av y <= &1
                 ==> av(ring_sub c (t' y) y) < &1) /\
            ring_div c (t' z) z = s(ring_div c (t z) z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let hp,rest = chop_list 5 ths in
    MP_TAC(REWRITE_RULE (hd rest :: hp)
      (ISPECL [`p:num`; `c:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->C`;
               `av:C->real`; `s:C->C`]
        PADIC_GALOIS_ABSOLUTE_VALUE_INVARIANT)) THEN
    MP_TAC(MATCH_MP PADIC_UNIT_BALL_PLACE (end_itlist CONJ hp)) THEN
    LABEL_TAC "fix"
     (REWRITE_RULE hp
       (ISPECL [`p:num`; `c:C ring`;
                `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                `av:C->real`] PADIC_INERTIA_ROOT_OF_UNITY_FIXED)) THEN
    MAP_EVERY ASSUME_TAC (el 0 hp :: el 3 hp :: rest)) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(last(CONJUNCTS th))) THEN
  DISCH_THEN(LABEL_TAC "inv") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `ring_homomorphism(c,c) (s:C->C) /\ ring_homomorphism(c,c) (t:C->C) /\
    ring_homomorphism(c,c) (t':C->C) /\ s permutes ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC(ISPECL
     [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`] GALOIS_GROUP_RING_HOMOMORPHISM) THEN
     EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[]) THEN
    UNDISCH_TAC
     `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
        ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p))` THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c
        ==> (s:C->C) x IN ring_carrier c /\ (t:C->C) x IN ring_carrier c /\
            (t':C->C) x IN ring_carrier c`
  (LABEL_TAC "car") THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:C` o MATCH_MP PERMUTES_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:C` (SUBST_ALL_TAC o SYM)) THEN
    SUBGOAL_THEN `(y1:C) IN ring_carrier c` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `y1:C` o MATCH_MP PERMUTES_IN_IMAGE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(av:C->real) y1 <= &1` ASSUME_TAC THENL
     [USE_THEN "inv" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(y1:C) IN ring_carrier c`))) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub c ((s:C->C)((t:C->C) y1)) (s y1) = s(ring_sub c (t y1) y1)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB
        (ASSUME `ring_homomorphism(c,c) (s:C->C)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "inv" (fun th -> ASM_SIMP_TAC[th; RING_SUB]);
    DISCH_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(p divides 0)` THEN
    REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_pow c (z:C) n = ring_of_num c p` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  ABBREV_TAC `z1 = (s:C->C) z` THEN
  SUBGOAL_THEN
   `(z1:C) IN ring_carrier c /\ ring_pow c z1 n = ring_of_num c p`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z1" THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `s:C->C`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`z:C`; `n:num`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism(c,c) (s:C->C)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z1:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_pow c (z1:C) n = ring_of_num c p` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div c z1 z IN ring_carrier c /\
    ring_pow c (ring_div c z1 (z:C)) n = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && free_in `z:C` (lhs(concl th)) &&
      rand(concl th) = `ring_of_num c p:C`)) THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t':C->C)(ring_div c z1 z) = ring_div c z1 z` ASSUME_TAC THENL
   [USE_THEN "fix" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c (ring_div c z1 z) ((t':C->C) z) = (s:C->C)((t:C->C) z)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(t':C->C)(ring_mul c (ring_div c z1 z) z)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t':C->C`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      SUBGOAL_THEN `ring_mul c (ring_div c z1 z) z = (z1:C)` SUBST1_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!r a b:C. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                     ~(b = ring_0 r)
                     ==> ring_mul r (ring_div r a b) b = a`,
          FIELD_TAC))) THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "z1" THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `s:C->C`] FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `(s:C->C)((t:C->C) z)`)) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
   (`!r a b x:C.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ ~(a = ring_0 r) /\ ~(b = ring_0 r)
        ==> ring_div r x a = ring_div r (ring_mul r (ring_div r b a) x) b`,
    FIELD_TAC))) THEN
  ASM_SIMP_TAC[]);;

the_interface := flat_tame_weights_padic_saved_interface;;
type_invention_error := flat_tame_weights_padic_saved_tie;;
