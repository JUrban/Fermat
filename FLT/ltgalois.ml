(* ========================================================================= *)
(* Langlands-Tunnell, Galois side: the three Galois statements of the        *)
(* Langlands-Tunnell step and the Galois-side constants.                     *)
(*                                                                           *)
(* k is an algebraic closure of Q (qbar_setting) and Q0 its prime subfield.  *)
(* LT_TOWER: a residual representation rho of Gal(k/Q0) onto GL2(F3) factors *)
(* through Gal(L/Q0) for the number field L fixed by its kernel, and         *)
(* Gal(L/Q0) is isomorphic to GL2(F3). The kernel is open                    *)
(* (GALOIS_REP_FINITE_LEVEL_OPEN), so its fixed field is a finite Galois     *)
(* subfield (GALOIS_GROUP_OPEN_NORMAL_LEVEL); the restriction to it is an    *)
(* epimorphism with the same kernel                                          *)
(* (GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL), and two homomorphisms     *)
(* with equal kernels have the same fibres                                   *)
(* (GROUP_HOMOMORPHISM_KERNEL_EQ_FIBRES).                                    *)
(*                                                                           *)
(* LT_INERTIA_FIN: for a number field L, the inertia groups of Aut(L/Q) are  *)
(* trivial outside a finite set of primes, by a route without ramification   *)
(* theory or a Galois hypothesis: each automorphism g <> 1 moves an integer  *)
(* of L, so a nonzero integer c_g lies in every ideal containing all the g   *)
(* x - x (NUMBER_FIELD_GALOIS_INT_WITNESS), and g can lie in an inertia      *)
(* group above l only if l divides c_g.                                      *)
(*                                                                           *)
(* LT_FROB_LIFT: for a finite Galois subfield L of k and a prime Q of its    *)
(* integers over l with finite residue field                                 *)
(* (IN_FINITE_GALOIS_SUBFIELDS_NUMBER_FIELD;                                 *)
(* QBAR_VALUATION_OVER_PRIME_IDEAL gives a valuation (v,m) of k over Q),     *)
(* some Frobenius element of Gal(k/Q0) at (v,m) restricts to                 *)
(* frobenius_element at Q, ramified Q included. A Frobenius g0 at (v,m)      *)
(* (IS_FROBENIUS_AT_EXISTS) restricts into the decomposition group of Q with *)
(* the congruence of frobenius_element                                       *)
(* (FROBENIUS_ELEMENT_IN_DECOMPOSITION_GROUP,                                *)
(* QBAR_RESIDUE_PRIME_FIELD_CARD), so the two differ by an inertia element   *)
(* (DECOMPOSITION_GROUP_COSET_INERTIA, with                                  *)
(* PRIME_IDEAL_FINITE_QUOTIENT_IMP_MAXIMAL); that element lifts to the       *)
(* inertia group at m (QBAR_INERTIA_GROUP_RESTRICTION), and g0 times the     *)
(* lift is a Frobenius element at (v,m) (QBAR_FROBENIUS_COSET) with the      *)
(* required restriction.                                                     *)
(*                                                                           *)
(* The constants come with sanity lemmas, for a homomorphism e where needed: *)
(* lt_det_ker L e is a normal subgroup (LT_DET_KER_NORMAL_SUBGROUP);         *)
(* lt_sylow_h L e and lt_quat_h L e contain I (LT_SYLOW_H_ID, LT_QUAT_H_ID); *)
(* the value of the determinant dictionary lt_det_dictionary_row at a prime  *)
(* l <> 3 is a unit of F3 (LT_DET_DICTIONARY_ROW_UNIT); lt_rel_deg is the    *)
(* least positive exponent into H (LT_REL_DEG); lt_prime_over chooses a      *)
(* maximal ideal over w when there is one (LT_PRIME_OVER); lt_seed_frob, a   *)
(* power of the chosen Frobenius element, lies in the Galois group with it   *)
(* (LT_SEED_FROB_IN_GALOIS); the determinants of lt_lift_trace_seed are +/-1 *)
(* when e takes values in GL2(F3) (LT_LIFT_TRACE_SEED_DET); lt_rat_prime k p *)
(* is an ideal containing p (LT_RAT_PRIME); chi_neg_three is periodic and    *)
(* multiplicative (CHI_NEG_THREE_VALUES, CHI_NEG_THREE_MUL); lt_chi3_weight  *)
(* evaluates chi_neg_three at the unique prime under v (LT_CHI3_WEIGHT);     *)
(* lt_iota is a ring homomorphism Z[sqrt -2] -> C (LT_IOTA_HOMOMORPHISM).    *)
(*                                                                           *)
(* The file needs FLT/galrep.ml, FLT/qbarminkowski.ml, FLT/qbarclosure.ml    *)
(* and FLT/ltlift.ml.                                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 19 theorems of this file are kept.  *)

needs "FLT/galrep.ml";;
needs "FLT/qbarminkowski.ml";;
needs "FLT/qbarclosure.ml";;
needs "FLT/ltlift.ml";;

(* ------------------------------------------------------------------------- *)
(* Number fields: integer witnesses, Galois subfields, Frobenius cosets.     *)
(* ------------------------------------------------------------------------- *)

let IN_FINITE_GALOIS_SUBFIELDS_NUMBER_FIELD = prove
 (`!(k:A ring) L.
        field k /\ L = subfield_generated k (ring_carrier L) /\
        number_field L /\
        galois_extension(subfield_generated L {},L) I
        ==> ring_carrier L IN
            finite_galois_subfields(subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `fe = ring_carrier(L:A ring)` THEN
  ASM_CASES_TAC `L = subfield_generated k (fe:A->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[number_field; PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS; IMAGE_I] THEN
  SUBGOAL_THEN `(fe:A->bool) subfield_of k` ASSUME_TAC THENL
   [EXPAND_TAC "fe" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN EXPAND_TAC "fe" THEN
  MP_TAC(ISPEC `subfield_generated k (fe:A->bool)` RING_0) THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED]);;

let DECOMPOSITION_GROUP_COSET_INERTIA = prove
 (`!(h:A->B) k l Q f g n.
        ring_ideal (ring_of_integers l) Q /\
        f IN group_carrier(decomposition_group(k,l) h Q) /\
        g IN group_carrier(decomposition_group(k,l) h Q) /\
        (!x. x IN ring_carrier(ring_of_integers l)
             ==> ring_sub l (f x) (ring_pow l x n) IN Q) /\
        (!x. x IN ring_carrier(ring_of_integers l)
             ==> ring_sub l (g x) (ring_pow l x n) IN Q)
        ==> inverse f o g IN
            group_carrier(inertia_group(k,l) h (ring_of_integers l) Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:B->B. f IN group_carrier(galois_group(k,l) (h:A->B))
         ==> IMAGE f (ring_carrier(ring_of_integers l))
             SUBSET ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL [REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  UNDISCH_TAC
   `(f:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)` THEN
  UNDISCH_TAC
   `(g:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)` THEN
  ASM_SIMP_TAC[INERTIA_GROUP; DECOMPOSITION_GROUP; RING_OF_INTEGERS_SUBRING;
               IN_ELIM_THM] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `inverse(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B)) /\
    inverse f o (g:B->B) IN group_carrier(galois_group(k,l) h) /\
    IMAGE (inverse f) Q = Q`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE; GALOIS_GROUP_COMPOSE] THEN
    MATCH_MP_TAC GALOIS_GROUP_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `l:B ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IMAGE_o] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES o
    MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      concl th = `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
  STRIP_TAC THEN
  ABBREV_TAC `y = inverse (f:B->B) ((g:B->B) x)` THEN
  SUBGOAL_THEN
   `(g:B->B) x IN ring_carrier(ring_of_integers l) /\
    (f:B->B) x IN ring_carrier(ring_of_integers l) /\
    (y:B) IN ring_carrier(ring_of_integers l) /\ f y = g x`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_SUBSET) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l /\
    (f:B->B) x IN ring_carrier l /\ (g:B->B) x IN ring_carrier l /\
    ring_pow l x n IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `x:B`; `n:num`] RING_POW) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->B)(ring_sub l y x) IN Q` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN
     `ring_sub l ((g:B->B) x) ((f:B->B) x) =
      ring_sub (ring_of_integers l) (ring_sub l (g x) (ring_pow l x n))
                                    (ring_sub l (f x) (ring_pow l x n))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a b c:B. a IN ring_carrier r /\ b IN ring_carrier r /\
                    c IN ring_carrier r
                    ==> ring_sub r a b =
                        ring_sub r (ring_sub r a c) (ring_sub r b c)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l y x = inverse (f:B->B) (f (ring_sub l y x))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois tower of a residual representation onto GL2(F3).               *)
(* ------------------------------------------------------------------------- *)

let LT_TOWER = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2).
        qbar_setting k /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rho /\
        IMAGE rho (group_carrier
                    (galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group(integer_mod_ring 3))
        ==> ?L (e:(A->A)->int^2^2).
              L = subfield_generated k (ring_carrier L) /\ number_field L /\
              galois_extension(subfield_generated L {},L) I /\
              group_isomorphism
                (galois_group(subfield_generated L {},L) I,
                 general_linear_group(integer_mod_ring 3)) e /\
              !g. g IN group_carrier
                         (galois_group(subfield_generated k {},k) I)
                  ==> rho g =
                      e(\x. if x IN ring_carrier L then g x else x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[qbar_setting; residual_galois_rep] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `open_in (krull_topology(subfield_generated k {},k) I)
      (group_kernel (galois_group(subfield_generated k {},k) I,
                     general_linear_group(integer_mod_ring 3))
                    (rho:(A->A)->int^2^2)) /\
    group_kernel (galois_group(subfield_generated k {},k) I,
                  general_linear_group(integer_mod_ring 3)) rho
    normal_subgroup_of galois_group(subfield_generated k {},k) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
        `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
        `rho:(A->A)->int^2^2`] GALOIS_REP_FINITE_LEVEL_OPEN) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
    `group_kernel (galois_group(subfield_generated k {},k) I,
                   general_linear_group(integer_mod_ring 3))
                  (rho:(A->A)->int^2^2)`]
   GALOIS_GROUP_OPEN_NORMAL_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fe = fixed_field k
          (group_kernel (galois_group(subfield_generated k {},k) I,
                         general_linear_group(integer_mod_ring 3))
                        (rho:(A->A)->int^2^2))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `fe:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
    `fe:A->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f1 f2. f1 IN group_carrier
                    (galois_group(subfield_generated k {},k) I) /\
            f2 IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
            ==> ((\x:A. if x IN fe then f1 x else x) =
                 (\x. if x IN fe then f2 x else x) <=>
                 (rho:(A->A)->int^2^2) f1 = rho f2)`
  (LABEL_TAC "F") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated k {},k) (I:A->A)`;
      `galois_group(subfield_generated k {},
                    subfield_generated k fe) (I:A->A)`;
      `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
      `\(f:A->A) (x:A). if x IN fe then f x else x`;
      `rho:(A->A)->int^2^2`; `f1:A->A`; `f2:A->A`]
     GROUP_HOMOMORPHISM_KERNEL_EQ_FIBRES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
               (galois_group(subfield_generated k {},k) I)
        ==> (rho:(A->A)->int^2^2)
              (@f. f IN group_carrier
                          (galois_group(subfield_generated k {},k) I) /\
                   (\x:A. if x IN fe then f x else x) =
                   (\x. if x IN fe then g x else x)) =
            rho g`
  (LABEL_TAC "W") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    ABBREV_TAC
     `f0 = @f. f IN group_carrier
                      (galois_group(subfield_generated k {},k) I) /\
               (\x:A. if x IN fe then f x else x) =
               (\x. if x IN fe then g x else x)` THEN
    SUBGOAL_THEN
     `f0 IN group_carrier
              (galois_group(subfield_generated k {},k) I) /\
      (\x:A. if x IN fe then f0 x else x) =
      (\x. if x IN fe then g x else x)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "f0" THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "F" (MP_TAC o SPECL [`f0:A->A`; `g:A->A`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `subfield_generated k fe:A ring` THEN
  EXISTS_TAC
   `\s:A->A. (rho:(A->A)->int^2^2)
               (@f. f IN group_carrier
                          (galois_group(subfield_generated k {},k) I) /\
                    (\x:A. if x IN fe then f x else x) = s)` THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; USE_THEN "W" (fun th -> SIMP_TAC[th])] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC
      `galois_group(subfield_generated k {},k) (I:A->A)`
      GROUP_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
    MAP_EVERY EXISTS_TAC
     [`\(f:A->A) (x:A). if x IN fe then f x else x`;
      `rho:(A->A)->int^2^2`] THEN
    ASM_REWRITE_TAC[group_epimorphism] THEN
    USE_THEN "W" (fun th -> SIMP_TAC[th]);
    MATCH_MP_TAC(SET_RULE
     `!(r:(A->A)->(A->A)) (p:(A->A)->int^2^2) (e:(A->A)->int^2^2) s t u.
        IMAGE r s = t /\ IMAGE p s = u /\ (!g. g IN s ==> e(r g) = p g)
        ==> IMAGE e t = u`) THEN
    MAP_EVERY EXISTS_TAC
     [`\(f:A->A) (x:A). if x IN fe then f x else x`;
      `rho:(A->A)->int^2^2`;
      `group_carrier(galois_group(subfield_generated k {},k)
                      (I:A->A))`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "W" (fun th -> SIMP_TAC[th]);
    SUBGOAL_THEN
     `group_carrier(galois_group(subfield_generated k {},
                                 subfield_generated k fe) (I:A->A)) =
      IMAGE (\(f:A->A) (x:A). if x IN fe then f x else x)
            (group_carrier
              (galois_group(subfield_generated k {},k) I))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `f1:A->A` THEN DISCH_TAC THEN
    X_GEN_TAC `f2:A->A` THEN DISCH_TAC THEN
    USE_THEN "W" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "F" (fun th -> ASM_SIMP_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius elements of finite Galois subfields lift to Qbar.               *)
(* ------------------------------------------------------------------------- *)

let LT_FROB_LIFT = prove
 (`!(k:A ring) L l Q.
        qbar_setting k /\ L = subfield_generated k (ring_carrier L) /\
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
        FINITE(ring_carrier(quotient_ring (ring_of_integers L) Q))
        ==> ?v m g. valuation_lies_over k (v,m) l /\
                    m INTER ring_carrier(ring_of_integers L) = Q /\
                    is_frobenius_at (subfield_generated k {},k) I
                      (v,m) l g /\
                    (\x. if x IN ring_carrier L then g x else x) =
                    frobenius_element(subfield_generated L {},L) I
                      (ring_of_integers L) Q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `L:A ring`]
    IN_FINITE_GALOIS_SUBFIELDS_NUMBER_FIELD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field] o
    check (fun th -> concl th = `number_field(L:A ring)`)) THEN
  ABBREV_TAC `fe = ring_carrier(L:A ring)` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `L:A ring`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PRIME_SUBFIELD_SUBFIELD_GENERATED;
                              RING_OF_NUM_SUBFIELD_GENERATED]) THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(fe:A->bool) subfield_of k` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `fe:A->bool`; `Q:A->bool`; `l:num`]
    QBAR_VALUATION_OVER_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) l` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[valuation_lies_over; INT_DIVIDES_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A->A` MP_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`; `l:num`]
    IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers (k:A ring))
               (m INTER ring_carrier(ring_of_integers k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `fr = frobenius_element(subfield_generated k {},
                           subfield_generated k fe) I
           (ring_of_integers(subfield_generated k fe)) (Q:A->bool)` THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k fe:A ring`;
                 `ring_of_integers(subfield_generated k fe):A ring`;
                 `Q:A->bool`] FROBENIUS_ELEMENT_IN_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC PRIME_IDEAL_FINITE_QUOTIENT_IMP_MAXIMAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`; `fe:A->bool`]
    QBAR_RESIDUE_PRIME_FIELD_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:A. if x IN fe then g0 x else x) IN
    group_carrier(decomposition_group(subfield_generated k {},
                                      subfield_generated k fe) I Q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`;
                   `fe:A->bool`] QBAR_DECOMPOSITION_GROUP_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `g0:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ring_of_integers(subfield_generated k fe))
        ==> ring_sub (subfield_generated k fe)
              (if x IN fe then (g0:A->A) x else x)
              (ring_pow (subfield_generated k fe) x l) IN Q`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN fe /\ x IN ring_carrier(ring_of_integers k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[QBAR_RING_OF_INTEGERS_SUBFIELD; IN_INTER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(g0:A->A) x IN ring_carrier(ring_of_integers(subfield_generated k fe))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP DECOMPOSITION_GROUP_RING_OF_INTEGERS o
        check (fun th -> free_in `g0:A->A` (concl th) &&
                         free_in `fe:A->bool` (concl th))) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED;
                    RING_POW_SUBFIELD_GENERATED] THEN
    EXPAND_TAC "Q" THEN REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k ((g0:A->A) x) (ring_pow k x l) =
      ring_sub (ring_of_integers(subfield_generated k fe)) (g0 x)
        (ring_pow (ring_of_integers(subfield_generated k fe)) x l)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS; RING_SUB_SUBFIELD_GENERATED;
                  RING_POW_SUBFIELD_GENERATED];
      ASM_SIMP_TAC[RING_SUB; RING_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k fe:A ring`; `Q:A->bool`;
                 `\x:A. if x IN fe then g0 x else x`; `fr:A->A`; `l:num`]
    DECOMPOSITION_GROUP_COSET_INERTIA) THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`; `fe:A->bool`]
    QBAR_INERTIA_GROUP_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `inverse(\x:A. if x IN fe then g0 x else x) o (fr:A->A)` o
    REWRITE_RULE[EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `ti:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(g0:A->A) IN group_carrier
      (galois_group(subfield_generated k {},k) I) /\
    (ti:A->A) IN group_carrier
      (decomposition_group(subfield_generated k {},k) I
         (m INTER ring_carrier(ring_of_integers k))) /\
    ti IN group_carrier(galois_group(subfield_generated k {},k) I)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `ring_of_integers k:A ring`;
                   `m INTER ring_carrier(ring_of_integers k):A->bool`]
      INERTIA_GROUP_SUBGROUP_OF_DECOMPOSITION_GROUP) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING;
                    GALOIS_GROUP_RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    UNDISCH_TAC
     `(g0:A->A) IN group_carrier
        (decomposition_group(subfield_generated k {},k) I
           (m INTER ring_carrier(ring_of_integers k)))` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(g0:A->A) o (ti:A->A)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`decomposition_group(subfield_generated k {},k) (I:A->A)
           (m INTER ring_carrier(ring_of_integers k))`;
        `g0:A->A`; `ti:A->A`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[DECOMPOSITION_GROUP];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`;
                   `g0:A->A`; `(g0:A->A) o (ti:A->A)`]
      QBAR_FROBENIUS_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES_o o
      MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
        concl th = `(g0:A->A) IN group_carrier
          (galois_group(subfield_generated k {},k) I)`)) THEN
    SIMP_TAC[o_ASSOC; I_O_ID] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `fe:A->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_epimorphism] o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPECL [`g0:A->A`; `ti:A->A`]) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && free_in `ti:A->A` (concl th) &&
    free_in `fr:A->A` (concl th))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES_o o
    MATCH_MP GALOIS_GROUP_PERMUTES o CONJUNCT1 o
    REWRITE_RULE[DECOMPOSITION_GROUP; IN_ELIM_THM] o check (fun th ->
      free_in `g0:A->A` (concl th) && free_in `fe:A->bool` (concl th) &&
      not (is_forall(concl th)))) THEN
  SIMP_TAC[o_ASSOC; I_O_ID]);;

(* ------------------------------------------------------------------------- *)
(* The Galois-side constants, with sanity lemmas.                            *)
(* ------------------------------------------------------------------------- *)

let lt_det_ker = new_definition
 `lt_det_ker (L:B ring) (e:(B->B)->int^2^2) =
        {g | g IN group_carrier
                    (galois_group(subfield_generated L {},L) I) /\
             ring_matrix_det (integer_mod_ring 3) (e g) =
             ring_1(integer_mod_ring 3)}`;;

let LT_DET_KER_NORMAL_SUBGROUP = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e
        ==> lt_det_ker L e normal_subgroup_of
            galois_group(subfield_generated L {},L) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `lt_det_ker (L:B ring) (e:(B->B)->int^2^2) =
    group_kernel (galois_group(subfield_generated L {},L) I,
                  unit_group(integer_mod_ring 3))
                 (ring_matrix_det (integer_mod_ring 3) o e)`
  SUBST1_TAC THENL
   [REWRITE_TAC[lt_det_ker; group_kernel; o_THM; UNIT_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_DET]);;

let lt_sylow_h = new_definition
 `lt_sylow_h (L:B ring) (e:(B->B)->int^2^2) =
        {g | g IN group_carrier
                    (galois_group(subfield_generated L {},L) I) /\
             ?M. M IN lt_p16 /\ ring_matrix_map lt_red M = e g}`;;

let LT_SYLOW_H_ID = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e
        ==> I IN lt_sylow_h L e /\
            lt_sylow_h L e SUBSET
            group_carrier(galois_group(subfield_generated L {},L) I)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
              CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
  DISCH_TAC THEN
  REWRITE_TAC[lt_sylow_h; SUBSET; IN_ELIM_THM; GALOIS_GROUP_I] THEN
  SIMP_TAC[] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_matrix_1 (zsqrtd_ring(--(&2))):(int#int)^2^2` THEN
  REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_1 LT_RED_HOMOMORPHISM] THEN
  REWRITE_TAC[LT_P16_EXPLICIT; ZSQRTD_RING_MATRIX_1; IN_INSERT]);;

let lt_quat_h = new_definition
 `lt_quat_h (L:B ring) (e:(B->B)->int^2^2) =
        lt_sylow_h L e INTER lt_det_ker L e`;;

let LT_QUAT_H_ID = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e
        ==> I IN lt_quat_h L e /\
            lt_quat_h L e SUBSET lt_sylow_h L e /\
            lt_quat_h L e SUBSET lt_det_ker L e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lt_quat_h; INTER_SUBSET; IN_INTER] THEN
  ASM_SIMP_TAC[LT_SYLOW_H_ID] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
              CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
  SIMP_TAC[lt_det_ker; IN_ELIM_THM; GALOIS_GROUP_I; RING_MATRIX_DET_1]);;

let lt_det_dictionary_row = new_definition
 `lt_det_dictionary_row (L:B ring) (e:(B->B)->int^2^2) <=>
        !l Q. prime l /\ ~(l = 3) /\
              prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
              FINITE(ring_carrier(quotient_ring (ring_of_integers L) Q)) /\
              group_carrier
                (inertia_group(subfield_generated L {},L) I
                   (ring_of_integers L) Q) = {I}
              ==> ring_matrix_det (integer_mod_ring 3)
                    (e(frobenius_element(subfield_generated L {},L) I
                         (ring_of_integers L) Q)) =
                  ring_of_num (integer_mod_ring 3) l`;;

let lt_rel_deg = new_definition
 `lt_rel_deg (G:A group) (H:A->bool) (s:A) =
        minimal n. 0 < n /\ group_pow G s n IN H`;;

let LT_REL_DEG = prove
 (`!(G:A group) H s.
        (?n. 0 < n /\ group_pow G s n IN H)
        ==> 0 < lt_rel_deg G H s /\ group_pow G s (lt_rel_deg G H s) IN H /\
            !m. 0 < m /\ m < lt_rel_deg G H s ==> ~(group_pow G s m IN H)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [MINIMAL] THEN
  REWRITE_TAC[lt_rel_deg] THEN MESON_TAC[]);;

let lt_prime_over = new_definition
 `lt_prime_over (L:B ring) (k:B ring) (w:B->bool) =
        @Q. maximal_ideal (ring_of_integers L) Q /\
            Q INTER ring_carrier(ring_of_integers k) = w`;;

let LT_PRIME_OVER = prove
 (`!(L:B ring) k w.
        (?Q. maximal_ideal (ring_of_integers L) Q /\
             Q INTER ring_carrier(ring_of_integers k) = w)
        ==> maximal_ideal (ring_of_integers L) (lt_prime_over L k w) /\
            lt_prime_over L k w INTER ring_carrier(ring_of_integers k) = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lt_prime_over] THEN
  DISCH_THEN(ACCEPT_TAC o SELECT_RULE));;

let lt_seed_frob = new_definition
 `lt_seed_frob (L:B ring) (H:(B->B)->bool) (w:B->bool) =
        group_pow (galois_group(subfield_generated L {},L) I)
          (frobenius_element(subfield_generated L {},L) I
             (ring_of_integers L)
             (lt_prime_over L (subfield_generated L (fixed_field L H)) w))
          (lt_rel_deg (galois_group(subfield_generated L {},L) I) H
             (frobenius_element(subfield_generated L {},L) I
                (ring_of_integers L)
                (lt_prime_over L (subfield_generated L (fixed_field L H))
                   w)))`;;

let lt_lift_trace_seed = new_definition
 `lt_lift_trace_seed (L:B ring) (e:(B->B)->int^2^2) (H:(B->B)->bool) =
        ring_carrier(ring_of_integers(subfield_generated L (fixed_field L H))),
        (\w. ring_matrix_trace (zsqrtd_ring(--(&2)))
               (lt_lift_of(e(lt_seed_frob L H w)))),
        (\w. ring_matrix_det (zsqrtd_ring(--(&2)))
               (lt_lift_of(e(lt_seed_frob L H w))))`;;

let lt_rat_prime = new_definition
 `lt_rat_prime (k:A ring) p =
        ideal_generated (ring_of_integers(subfield_generated k {}))
                        {ring_of_num k p}`;;

let LT_RAT_PRIME = prove
 (`!(k:A ring) p.
        ring_ideal (ring_of_integers(subfield_generated k {}))
                   (lt_rat_prime k p) /\
        ring_of_num k p IN lt_rat_prime k p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lt_rat_prime; RING_IDEAL_IDEAL_GENERATED] THEN
  MATCH_MP_TAC IDEAL_GENERATED_INC THEN REWRITE_TAC[IN_SING; NOT_IN_EMPTY;
                                                    SING_SUBSET;
                                                    EMPTY_SUBSET] THEN
  MP_TAC(ISPECL [`ring_of_integers(subfield_generated k {}):A ring`;
                 `p:num`] RING_OF_NUM) THEN
  REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED]);;

let chi_neg_three = new_definition
 `chi_neg_three n =
        if n MOD 3 = 1 then &1 else if n MOD 3 = 2 then --(&1) else (&0:int)`;;

let CHI_NEG_THREE_VALUES = prove
 (`chi_neg_three 0 = &0 /\ chi_neg_three 1 = &1 /\
   chi_neg_three 2 = -- &1 /\
   !n. chi_neg_three(n + 3) = chi_neg_three n`,
  REWRITE_TAC[chi_neg_three] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN GEN_TAC THEN
  SUBGOAL_THEN `(n + 3) MOD 3 = (n:num) MOD 3` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ARITH_RULE `(n:num) + 3 = 1 * 3 + n`; MOD_MULT_ADD]);;

let CHI_NEG_THREE_MUL = prove
 (`!m n. chi_neg_three(m * n) = chi_neg_three m * chi_neg_three n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[chi_neg_three] THEN
  ONCE_REWRITE_TAC[GSYM MOD_MULT_MOD2] THEN
  SUBGOAL_THEN `(m:num) MOD 3 < 3 /\ (n:num) MOD 3 < 3` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`(n:num) MOD 3`,`b:num`) THEN
  SPEC_TAC(`(m:num) MOD 3`,`a:num`) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let lt_chi3_weight = new_definition
 `lt_chi3_weight (k:A ring) (v:A->bool) =
        (chi_neg_three (@p. prime p /\ ring_of_num k p IN v),(&0:int))`;;

let LT_CHI3_WEIGHT = prove
 (`!(k:A ring) v p.
        prime p /\ ring_of_num k p IN v /\
        (!q. prime q /\ ring_of_num k q IN v ==> q = p)
        ==> lt_chi3_weight k v = (chi_neg_three p,&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lt_chi3_weight; PAIR_EQ] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[]);;

let lt_iota = new_definition
 `lt_iota (x:int#int) =
        Cx(real_of_int(FST x)) + Cx(real_of_int(SND x)) * (Cx(sqrt(&2)) * ii)`;;

let LT_IOTA_HOMOMORPHISM = prove
 (`(!x y. lt_iota(ring_add (zsqrtd_ring(--(&2))) x y) =
          lt_iota x + lt_iota y) /\
   (!x y. lt_iota(ring_mul (zsqrtd_ring(--(&2))) x y) =
          lt_iota x * lt_iota y) /\
   lt_iota(ring_1 (zsqrtd_ring(--(&2)))) = Cx(&1)`,
  SUBGOAL_THEN `Cx(sqrt(&2)) pow 2 = Cx(&2)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_POW] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SQRT_POW_2 THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ZSQRTD_RING; lt_iota; FORALL_PAIR_THM; FST; SND] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_neg_th; int_of_num_th;
              CX_ADD; CX_MUL; CX_NEG] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC COMPLEX_POW_II_2 THEN
  UNDISCH_TAC `Cx(sqrt(&2)) pow 2 = Cx(&2)` THEN CONV_TAC COMPLEX_RING);;
