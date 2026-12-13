(* ========================================================================== *)
(* Tate's global Euler characteristic formula over Q, the Euler clause of    *)
(* poitou_tate_gw_q and poitoutate's dimension count need. For p odd, S a    *)
(* finite set of primes of Q containing (p), G_S = Gal(Q_S/Q), r a finite    *)
(* field of characteristic p and M a finite discrete r[G_S]-module: h^0 -    *)
(* h^1 + h^2 = dim H^0(<c>, M) - dim M, with c the complex conjugation of an *)
(* embedding iota0 of Qbar into C (iota0 o c = cnj o iota0) and <c> acting   *)
(* through the restriction to Q_S.                                           *)
(* Downstream of gskb.ml (whose closure has gskummer, gssurjm, gsbase,       *)
(* sunitgalois, tatereduction and localfield_eulerp) and of sunit_h3.ml.     *)
(*                                                                            *)
(* Route (Tate's). The defect d(M) = h0 + h2 + dim M - h1 - dim M^<c> is     *)
(* additive, from the long exact sequence (H^3 = 0, proved here from         *)
(* sunit_h3.ml), MODULE_EXACTNESS_DIMENSION_NINE and the exactness of        *)
(* <c>-invariants for p odd. d vanishes on a module coinduced from a         *)
(* subgroup D of order prime to p of Gal(ff/Q), ff a finite Galois level     *)
(* inside Q_S containing mu_p, inflated to G_S: Shapiro to G_S(K), K the     *)
(* fixed field of D (gsbase), the twist M = mu_p (x) N, gskb's level formula *)
(* with sunitgalois's dimension form, h^0, and the real place, counted       *)
(* through the permutation module of the infinite places of ff               *)
(* (GROUP_INVARIANTS_TENSOR_DIMENSION_PERMUTATION_MODULE and                 *)
(* GALOIS_GROUP_INFINITE_PLACES_COMPLEX_CONJUGATION). Tate's reduction       *)
(* (tatereduction's ADDITIVE_ON_GROUP_MODULES_EQ_0_CYCLIC_COINDUCED) gives d *)
(* = 0 on every finite F_p[Gal(ff/Q)]-module inflated to G_S. Every finite   *)
(* discrete M comes from such a level (gskummer's trivializing level);       *)
(* restriction of scalars from r to F_p scales the defect by [r:F_p]; the    *)
(* last form is the Euler clause of poitou_tate_gw_q at the real place <c>.  *)
(*                                                                            *)
(* Exports: GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_ADDITIVE,           *)
(* _EULER_DEFECT_COINDUCED, _EULER_DEFECT_FINITE_LEVEL, _EULER_DEFECT_ZERO   *)
(* (in defect form) and GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_CHARACTERISTIC *)
(* (its conclusion is the Euler clause of greenbergwiles.ml's                *)
(* poitou_tate_gw_q at Gv vinf = <c>, topv vinf = the discrete topology and  *)
(* iv vinf = res_S, beta-reduced), the pair                                  *)
(* TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3 and _CHAR (by               *)
(* S_UNIT_H3_NO_P_TORSION) and the finiteness of H^2,                         *)
(* FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_2 and _CHAR (by                *)
(* CFT_BRAUER_RECIPROCITY).                                                   *)
(*                                                                            *)
(* Notes. gsbase's GROUP_COINDUCED_INVOLUTION_INVARIANTS_DIMENSION is not    *)
(* used in the induced case: the real place goes through the permutation     *)
(* module instead.                                                           *)
(* ========================================================================== *)
(* Pruned for this repository: 30 of the 31 theorems of this file are kept.  *)

(* The exports (their names are too long for the box above):

  GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_ADDITIVE
  GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_COINDUCED
  GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_FINITE_LEVEL
  GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_ZERO            (defect form)
  GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_CHARACTERISTIC         (clause form)
  TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3
  TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3_CHAR
  FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_2
  FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_2_CHAR *)

needs "FLT/gskb.ml";;
needs "FLT/sunit_h3.ml";;

(* ------------------------------------------------------------------------- *)
(* H^3(G_S, M) = 0 for p odd and M finite of exponent p, by                  *)
(* S_UNIT_H3_NO_P_TORSION.                                                   *)
(* First H^3(G_S(L), mu_p) = 0 for the levels L containing mu_p, then        *)
(* gskummer's levelwise reduction.                                           *)
(* ------------------------------------------------------------------------- *)

let TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_3 = prove
 (`!p (k:A ring) (S:(A->bool)->bool).
  prime p /\ ~(p = 2) /\ FINITE S /\ ring_char k = 0 /\
      algebraically_closed_field k /\
  galois_extension(subfield_generated k {},k) I /\
  (!s. s IN S ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\ ~(s = {ring_0 k})) /\
  ideal_generated (ring_of_integers(subfield_generated k {}))
      {ring_of_num k p} IN S
  ==> !e. e subfield_of k /\ number_field(subfield_generated k e) /\
          e SUBSET maximal_unramified_outside
                     (subfield_generated k {},k) I S /\
          (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k ==> z IN e)
          ==> trivial_group(FST(group_continuous_cohomology
                (galois_group(subfield_generated k e,subfield_generated k
                  (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) I)
                (krull_topology(subfield_generated k e,subfield_generated k
                  (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) I)
                (kummer_roots
                  (unit_group(subfield_generated k
                     (maximal_unramified_outside
                       (subfield_generated k {},k) I S)),
                   \n x. group_zpow (unit_group(subfield_generated k
                     (maximal_unramified_outside
                       (subfield_generated k {},k) I S))) x n) p)
                (\f x. f x) 3))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJ S_UNIT_H3_NO_P_TORSION) THEN
  STRIP_TAC THEN X_GEN_TAC `e:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  (* a primitive p-th root of unity, in e (the last antecedent of *)
  (* S_UNIT_H3_NO_P_TORSION) *)
  SUBGOAL_THEN `?z. z IN e /\ ring_order (k:A ring) z = p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`]
       ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
      `!z. z IN ring_carrier (k:A ring) /\ ring_pow k z p = ring_1 k ==> z IN
          e`)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_order (k:A ring) z = p` THEN DISCH_THEN(SUBST1_TAC o
        SYM) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  (* the S-units of Q_S form a subgroup of its unit group *)
  MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
      `maximal_unramified_outside (subfield_generated (k:A ring) {},k)
          I (S:(A->bool)->bool)`; `{x | ?e'. e' IN
              finite_galois_subfields((subfield_generated (k:A ring) {}),k) I /\
                 e' SUBSET maximal_unramified_outside ((subfield_generated k
                     {}),k) I (S:(A->bool)->bool) /\
                 x IN group_carrier(s_unit_group (subfield_generated k e') {P
                     | prime_ideal (ring_of_integers(subfield_generated k e'))
                         P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}`;
                      `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  (* H3b at K = Q_S, with div
      (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_COHOMOLOGY_2_DIVISIBLE) and G1 *)
  MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
      `maximal_unramified_outside (subfield_generated (k:A ring) {},k)
          I (S:(A->bool)->bool)`; `{x | ?e'. e' IN
              finite_galois_subfields((subfield_generated (k:A ring) {}),k) I /\
                 e' SUBSET maximal_unramified_outside ((subfield_generated k
                     {}),k) I (S:(A->bool)->bool) /\
                 x IN group_carrier(s_unit_group (subfield_generated k e') {P
                     | prime_ideal (ring_of_integers(subfield_generated k e'))
                         P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}`;
                      `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_3_TRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
         `maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)`; `{x | ?e'. e' IN
                 finite_galois_subfields((subfield_generated (k:A ring)
                     {}),k) I /\
                 e' SUBSET maximal_unramified_outside ((subfield_generated k
                     {}),k) I (S:(A->bool)->bool) /\
                 x IN group_carrier(s_unit_group (subfield_generated k e') {P
                     | prime_ideal (ring_of_integers(subfield_generated k e'))
                         P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}`;
                      `e:A->bool`]
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_S_UNITS_COHOMOLOGY_2_DIVISIBLE) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE
          REFL_TAC); DISCH_THEN ACCEPT_TAC];
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
          `e:A->bool`] o
        check (fun th -> is_forall(concl th) && length(fst(strip_forall(concl
            th))) = 4)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  (* mu_p of the S-units is mu_p of Q_S *)
  SUBGOAL_THEN `!x. x IN group_carrier(unit_group(subfield_generated (k:A
      ring) (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) /\ group_pow
              (unit_group(subfield_generated (k:A ring)
                  (maximal_unramified_outside (subfield_generated (k:A ring)
                      {},k) I (S:(A->bool)->bool)))) x p =
                          group_id(unit_group(subfield_generated (k:A ring)
                              (maximal_unramified_outside (subfield_generated
                                  (k:A ring) {},k) I
                                      (S:(A->bool)->bool)))) ==> x IN {x |
        ?e'. e' IN finite_galois_subfields((subfield_generated (k:A ring)
            {}),k) I /\
                 e' SUBSET maximal_unramified_outside ((subfield_generated k
                     {}),k) I (S:(A->bool)->bool) /\
                 x IN group_carrier(s_unit_group (subfield_generated k e') {P
                     | prime_ideal (ring_of_integers(subfield_generated k e'))
                         P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_id(unit_group(subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) IN {x | ?e'. e' IN
                finite_galois_subfields((subfield_generated (k:A ring) {}),k) I /\
                 e' SUBSET maximal_unramified_outside ((subfield_generated k
                     {}),k) I (S:(A->bool)->bool) /\
                 x IN group_carrier(s_unit_group (subfield_generated k e') {P
                     | prime_ideal (ring_of_integers(subfield_generated k e'))
                         P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}` MP_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
         [subgroup_of] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
            "subgroup_of" with Failure _ -> false));
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP; CONJUNCT2 SUBFIELD_GENERATED] THEN
        DISCH_TAC THEN
    MATCH_MP_TAC MAXIMAL_UNRAMIFIED_OUTSIDE_S_UNITS_ROOT THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `ring_1 (k:A ring)`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_pow (unit_group(subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) x p =
                group_id(unit_group(subfield_generated (k:A ring)
                    (maximal_unramified_outside (subfield_generated (k:A ring)
                        {},k) I (S:(A->bool)->bool))))` THEN
    UNDISCH_TAC `(x:A) IN group_carrier(unit_group(subfield_generated (k:A
        ring) (maximal_unramified_outside (subfield_generated (k:A ring)
            {},k) I (S:(A->bool)->bool))))` THEN
    REWRITE_TAC[UNIT_GROUP; UNIT_GROUP_POW; RING_POW_SUBFIELD_GENERATED;
        IN_ELIM_THM;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER; RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
        SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `kummer_roots (subgroup_generated
      (unit_group(subfield_generated (k:A ring) (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I
              (S:(A->bool)->bool)))) {x | ?e'. e' IN
                  finite_galois_subfields((subfield_generated (k:A ring)
                      {}),k) I /\
                 e' SUBSET maximal_unramified_outside ((subfield_generated k
                     {}),k) I (S:(A->bool)->bool) /\
                 x IN group_carrier(s_unit_group (subfield_generated k e') {P
                     | prime_ideal (ring_of_integers(subfield_generated k e'))
                         P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})},\n x.
                      group_zpow (unit_group(subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool)))) x
                                  n) p = kummer_roots
                                      (unit_group(subfield_generated (k:A
        ring) (maximal_unramified_outside (subfield_generated (k:A ring)
            {},k) I (S:(A->bool)->bool))),\n x. group_zpow
                (unit_group(subfield_generated (k:A ring)
                    (maximal_unramified_outside (subfield_generated (k:A ring)
                        {},k) I (S:(A->bool)->bool)))) x n) p`
  SUBST1_TAC THENL
   [REWRITE_TAC[kummer_roots; FST; SND; PAIR_EQ] THEN
    SUBGOAL_THEN `group_kernel (subgroup_generated
        (unit_group(subfield_generated (k:A ring) (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool)))) {x | ?e'. e' IN
                    finite_galois_subfields((subfield_generated (k:A ring)
                        {}),k) I /\
                 e' SUBSET maximal_unramified_outside ((subfield_generated k
                     {}),k) I (S:(A->bool)->bool) /\
                 x IN group_carrier(s_unit_group (subfield_generated k e') {P
                     | prime_ideal (ring_of_integers(subfield_generated k e'))
                         P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET
                      P})},subgroup_generated (unit_group(subfield_generated
                          (k:A ring) (maximal_unramified_outside
                              (subfield_generated (k:A ring) {},k) I
                                  (S:(A->bool)->bool)))) {x | ?e'. e' IN
        finite_galois_subfields((subfield_generated (k:A ring) {}),k)
            I /\
                 e' SUBSET maximal_unramified_outside ((subfield_generated k
                     {}),k) I (S:(A->bool)->bool) /\
                 x IN group_carrier(s_unit_group (subfield_generated k e') {P
                     | prime_ideal (ring_of_integers(subfield_generated k e'))
                         P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})})
                    (\x. group_pow (subgroup_generated
                        (unit_group(subfield_generated (k:A ring)
                            (maximal_unramified_outside (subfield_generated
                                (k:A ring) {},k) I
                                    (S:(A->bool)->bool)))) {x | ?e'. e' IN
        finite_galois_subfields((subfield_generated (k:A ring) {}),k)
            I /\
                 e' SUBSET maximal_unramified_outside ((subfield_generated k
                     {}),k) I (S:(A->bool)->bool) /\
                 x IN group_carrier(s_unit_group (subfield_generated k e') {P
                     | prime_ideal (ring_of_integers(subfield_generated k e'))
                         P /\
                  ~(P = {ring_0 k}) /\ ?s. s IN S /\ s SUBSET P})}) x p) =
                  group_kernel (unit_group(subfield_generated (k:A ring)
                      (maximal_unramified_outside (subfield_generated (k:A
                          ring) {},k) I
                              (S:(A->bool)
                                  ->bool))),unit_group(subfield_generated (k:A
                                      ring) (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))))
            (\x. group_pow (unit_group(subfield_generated (k:A ring)
                (maximal_unramified_outside (subfield_generated (k:A ring)
                    {},k) I (S:(A->bool)->bool)))) x p)` SUBST1_TAC
                        THENL
     [REWRITE_TAC[group_kernel; GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2
         SUBGROUP_GENERATED] THEN
      FIRST_ASSUM(fun th -> if (try fst(dest_const(fst(strip_comb(concl th))))
          = "subgroup_of" with Failure _ -> false)
                            then REWRITE_TAC[MATCH_MP
                                CARRIER_SUBGROUP_GENERATED_SUBGROUP th] else
                                    NO_TAC) THEN
      MATCH_MP_TAC(SET_RULE `(!x. P x ==> ((x:A) IN s <=> x IN t))
                             ==> {x | x IN s /\ P x} = {x | x IN t /\ P x}`)
                                 THEN
      REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN EQ_TAC THEN
          DISCH_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET] o MATCH_MP
           SUBGROUP_OF_IMP_SUBSET o
          check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
              "subgroup_of" with Failure _ -> false)) THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN REWRITE_TAC[group_kernel] THEN
    MATCH_MP_TAC(SET_RULE `(!x. x IN s /\ P x ==> (x:A) IN t) ==> {x | x IN s
        /\ P x} SUBSET t`) THEN
    REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

let TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3_CHAR = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (r:R ring) (M:X group#(R->X->X)) act.
     prime p /\ ~(p = 2) /\ FINITE S /\ ring_char k = 0 /\
         algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k
                                            {})) s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers(subfield_generated k {}))
                     {ring_of_num k p} IN S /\
     ring_char r = p /\ discrete_group_module r
       (galois_group(subfield_generated k {},subfield_generated k
          (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
       (krull_topology(subfield_generated k {},subfield_generated k
          (maximal_unramified_outside
           (subfield_generated k {},k) I S)) I)
       M act /\
     FINITE(group_carrier(FST M))
     ==> trivial_group(FST(group_continuous_cohomology
           (galois_group(subfield_generated k {},subfield_generated k
              (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},subfield_generated k
              (maximal_unramified_outside
               (subfield_generated k {},k) I S)) I)
           M act 3))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC
      TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3_LEVELWISE_CHAR THEN
          MAP_EVERY EXISTS_TAC [`p:num`; `r:R ring`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`]
      TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_3) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
      ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* H^2(G_S(L), mu_p) is finite for L = subfield_generated k e inside Q_S, S  *)
(* finite, (p) in S and p odd: inflation to G_L has a finite kernel and, by  *)
(* the injectivity conjunct of CFT_BRAUER_RECIPROCITY, a finite image (the   *)
(* lemmas are gskummer's). Then H^2(G_S, M) is finite for M a finite         *)
(* discrete G_S-module of exponent p, by a trivializing level, devissage and *)
(* coinduction.                                                              *)
(* ------------------------------------------------------------------------- *)

let FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_2 =
  let fQS = `maximal_unramified_outside
             (subfield_generated (k:A ring) {},k) I
               (S:(A->bool)->bool)` in
  let fQ = mk_icomb(`subfield_generated (k:A ring)`, fQS) in
  let fL = `subfield_generated (k:A ring) e` in
  let fGSL =
    mk_icomb(mk_icomb(`galois_group:A ring#A ring->(A->A)->(A->A)group`,
                      mk_pair(fL,fQ)), `I:A->A`) in
  let fTSL =
    mk_icomb(mk_icomb(`krull_topology:A ring#A ring->(A->A)->(A->A)topology`,
                      mk_pair(fL,fQ)), `I:A->A`) in
  let fGL = `galois_group(subfield_generated (k:A ring) e,k) I` in
  let fTL = `krull_topology(subfield_generated (k:A ring) e,k) I` in
  let fUQ = mk_pair(mk_icomb(`unit_group:A ring->A group`, fQ),
                    vsubst [fQ, `Q:A ring`]
                      `\n x. group_zpow (unit_group (Q:A ring)) x n`) in
  let fUK = `(unit_group (k:A ring),\n x. group_zpow (unit_group k) x n)` in
  let fMUQ = list_mk_icomb "kummer_roots" [fUQ; `p:num`] in
  let fMUK = list_mk_icomb "kummer_roots" [fUK; `p:num`] in
  let fACT = `\f:A->A x:A. f x` in
  let fRES = vsubst [fQS, `qs:A->bool`]
    `\f:A->A x. if x IN (qs:A->bool) then f x else x` in
  let has_var s tm = can
    (find_term (fun t -> is_var t && fst(dest_var t) = s)) tm in
  let mentions s tm = can
    (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let is_app s th = is_comb(concl th) &&
    (try fst(dest_const(fst(strip_comb(concl th)))) = s with Failure
     _ -> false) in
  let fKW = `subfield_generated (c:C ring)
               (IMAGE (hq:((num->int->bool)#(num->int->bool)->bool)->C)
                  (ring_carrier(padic_number_field q)) UNION IMAGE
                    (j:A->C) e)` in
  let fGW = mk_icomb(mk_icomb(`galois_group:C ring#C ring->(C->C)->(C->C)group`,
                              mk_pair(fKW,`c:C ring`)), `I:C->C`) in
  let fTW =
    mk_icomb(mk_icomb(`krull_topology:C ring#C ring->(C->C)->(C->C)topology`,
                      mk_pair(fKW,`c:C ring`)), `I:C->C`) in
  let fUC = `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)` in
  let fMUW = list_mk_icomb "kummer_roots" [fUC; `p:num`] in
  let fACTC = `\f:C->C x:C. f x` in
  let fL2G = `local_galois_to_global (k:A ring,c:C ring) (j:A->C)` in
  let p1_h = `\z:((num->A->A)->A)->bool.
    RESTRICTION (SL:(A->bool)->bool)
     (\W. (f:(A->bool)->(((num->(C->C))->C)->bool)->int) W
      ((group_continuous_compatible_cohomology_map
        (galois_group((subfield_generated ((c:(A->bool)->C ring) W)
           (IMAGE ((hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->C)
                   W)
                  (ring_carrier(padic_number_field
                                ((q:(A->bool)->num) W))) UNION
            IMAGE ((j:(A->bool)->A->C) W) e)),c W) I)
        (krull_topology((subfield_generated (c W)
           (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
            IMAGE (j W) e)),c W) I)
        (kummer_roots (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                      p) (\f x. f x) 2
        (local_galois_to_global (k,c W) (j W)) (j W)) z))` in
  let p1_infl = `group_continuous_compatible_cohomology_map
                 (galois_group(subfield_generated (k:A ring) e,k) I)
                 (krull_topology(subfield_generated k e,k) I)
                 (kummer_roots (unit_group k,\n x. group_zpow
                                (unit_group k) x n) p)
                 (\f x. f x) 2
                 (\f x. if x IN maximal_unramified_outside
                  (subfield_generated k {},k) I S then f x else
                  x) (\x. x)` in
  let p1_H2Q = `FST(group_continuous_cohomology
                    (galois_group(subfield_generated (k:A ring) e,
                                  subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I
                     (S:(A->bool)->bool))) I)
                        (krull_topology(subfield_generated k e,
                                        subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I S)) I)
                      (kummer_roots (unit_group(subfield_generated k
                                                (maximal_unramified_outside
                                                 (subfield_generated k
                                                  {},k) I S)),
                  \n x. group_zpow
                    (unit_group(subfield_generated k
                                (maximal_unramified_outside
                                 (subfield_generated k {},k) I S))) x n)
                    p) (\f x. f x) 2)` in
  let p1_H2L = `FST(group_continuous_cohomology
                    (galois_group(subfield_generated (k:A ring) e,k) I)
                 (krull_topology(subfield_generated k e,k) I)
                 (kummer_roots (unit_group k,\n x. group_zpow
                                (unit_group k) x n) p)
                 (\f x. f x) 2)` in
  let p1_H2Qg = p1_H2Q in
  let is_infl_hom th = let c = concl th in is_comb c && is_comb(rator c) &&
    (try fst(dest_const(rator(rator c))) = "group_homomorphism" with Failure
     _ -> false) &&
    rand c = p1_infl in
  let is_divinfl th = let c = concl th in is_eq c &&
     (try rator(lhs c) = p1_infl with Failure _ -> false) &&
     (try fst(dest_const(fst(strip_comb(rand(lhs c))))) = "group_div" with
      Failure _ -> false) in
  let is_res_hom th = is_comb(concl th) &&
    (try fst(dest_const(rator(rator(concl th)))) = "group_homomorphism" with
     Failure _ -> false) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) =
                    "local_galois_to_global")) (concl th) in
  let is_restr_eq th = let c = concl th in is_eq c &&
    (try fst(dest_const(fst(strip_comb(lhs c)))) = "RESTRICTION" with Failure
     _ -> false) in
  prove
   (`!p (k:A ring) S e (q:(A->bool)->num) (c:(A->bool)->C ring) hq j f.
          prime p /\ ~(p = 2) /\ ring_char k = 0 /\
            algebraically_closed_field k /\
          galois_extension(subfield_generated k {},k) I /\ FINITE S /\
          (!s. s IN S
               ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
                   ~(s = {ring_0 k})) /\
          ideal_generated (ring_of_integers(subfield_generated k {}))
            {ring_of_num k p} IN S /\
          e subfield_of k /\ number_field(subfield_generated k e) /\
          e SUBSET maximal_unramified_outside
            (subfield_generated k {},k) I S /\
      (!W. W IN {W | prime_ideal (ring_of_integers (subfield_generated k e))
                 W /\ ~(W = {ring_0 (subfield_generated k e)})}
           ==> prime (q W) /\ ring_of_num k (q W) IN W /\
               algebraic_extension(padic_number_field (q W),c W) (hq W) /\
               algebraically_closed_field (c W) /\
               ring_monomorphism(k,c W) (j W) /\
               W = {x | x IN ring_carrier(ring_of_integers
                                          (subfield_generated k e)) /\
                        (x = ring_0 k \/
                         ~integral_element (padic_integer_ring (q W),c W)
                           (hq W o padic_integer_inclusion (q W))
                           (ring_inv (c W) (j W x)))} /\
               group_isomorphism((FST(group_continuous_cohomology
                                      (galois_group((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (krull_topology((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (kummer_roots (unit_group (c W),\n x. group_zpow
                                  (unit_group (c W)) x n) p) (\f x. f x) 2)),
                 integer_mod_group p) (f W) /\
               (!N t s z.
                   0 < N /\ extension_degree((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),(subfield_generated (c W)
                (ring_carrier (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)) UNION
                 {x | x IN ring_carrier (c W) /\
                      ring_pow (c W) x (q W EXP N - 1) = ring_1
                        (c W)}))) I = p /\
                   t IN ring_carrier
                     (subring_generated (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e))
                {x | integral_element
                 (padic_integer_ring (q W),(subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)))
                      (hq W o padic_integer_inclusion (q W)) x}) /\
                   maximal_ideal (subring_generated (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e))
                {x | integral_element
                 (padic_integer_ring (q W),(subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)))
                      (hq W o padic_integer_inclusion (q W)) x})
                        (ideal_generated
                         (subring_generated (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e))
                {x | integral_element
                 (padic_integer_ring (q W),(subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)))
                      (hq W o padic_integer_inclusion (q W)) x}) {t}) /\
                   s IN group_carrier
                     (quotient_group (galois_group((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (group_carrier(galois_group((subfield_generated (c W)
                (ring_carrier (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)) UNION
                 {x | x IN ring_carrier (c W) /\
                      ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),
                      c W) I))) /\
                   (!g x. g IN s /\ x IN ring_carrier (c W) /\
                          ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)
                          ==> g x = ring_pow (c W) x
                                     (CARD(ring_carrier(quotient_ring
                                                        (subring_generated
                                                         (subfield_generated
                                                          (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e))
                {x | integral_element
                 (padic_integer_ring (q W),(subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)))
                      (hq W o padic_integer_inclusion (q W)) x})
                                            (ideal_generated
                                             (subring_generated
                                              (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e))
                {x | integral_element
                 (padic_integer_ring (q W),(subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)))
                      (hq W o padic_integer_inclusion (q W)) x}) {t}))))) /\
                   z IN group_carrier
                     (FST(group_continuous_cohomology
                          (galois_group((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (krull_topology((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (kummer_roots (unit_group (c W),\n x. group_zpow
                                  (unit_group (c W)) x n) p) (\f x. f x) 2)) /\
                   group_continuous_cohomology_map
                     (galois_group((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (krull_topology((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                   (\f x. f x) 2
                     (\x:C. x) z =
                   group_continuous_inflation
                     (galois_group((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (krull_topology((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                     (group_carrier(galois_group((subfield_generated (c W)
                (ring_carrier (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)) UNION
                 {x | x IN ring_carrier (c W) /\
                      ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W)
                        I)) (unit_group (c W),\n x. group_zpow
                             (unit_group (c W)) x n) (\f x. f x) 2
                     (right_coset
                       (subgroup_generated
                        (FST(group_cochains
                             (quotient_group (galois_group((subfield_generated
                                                            (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (group_carrier(galois_group((subfield_generated (c W)
                (ring_carrier (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)) UNION
                 {x | x IN ring_carrier (c W) /\
                      ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W)
                        I))) (subgroup_generated (unit_group (c W))
                  (group_invariants
                    (subgroup_generated (galois_group((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (group_carrier(galois_group((subfield_generated (c W)
                (ring_carrier (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)) UNION
                 {x | x IN ring_carrier (c W) /\
                      ring_pow (c W) x (q W EXP N - 1) = ring_1
                        (c W)})),c W) I)))
                    (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                      (\f x. f x)),
                \n x. group_zpow (unit_group (c W)) x n) 2))
                         (group_cocycles (quotient_group
                                          (galois_group((subfield_generated
                                                         (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (group_carrier(galois_group((subfield_generated (c W)
                (ring_carrier (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)) UNION
                 {x | x IN ring_carrier (c W) /\
                      ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W)
                        I))) (subgroup_generated (unit_group (c W))
                  (group_invariants
                    (subgroup_generated (galois_group((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (group_carrier(galois_group((subfield_generated (c W)
                (ring_carrier (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)) UNION
                 {x | x IN ring_carrier (c W) /\
                      ring_pow (c W) x (q W EXP N - 1) = ring_1
                        (c W)})),c W) I)))
                    (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                      (\f x. f x)),
                \n x. group_zpow (unit_group (c W)) x n)
                           (group_quotient_action (\f x. f x)) 2))
                       (group_coboundaries
                        (quotient_group (galois_group((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (group_carrier(galois_group((subfield_generated (c W)
                (ring_carrier (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)) UNION
                 {x | x IN ring_carrier (c W) /\
                      ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W)
                        I))) (subgroup_generated (unit_group (c W))
                  (group_invariants
                    (subgroup_generated (galois_group((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (group_carrier(galois_group((subfield_generated (c W)
                (ring_carrier (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)) UNION
                 {x | x IN ring_carrier (c W) /\
                      ring_pow (c W) x (q W EXP N - 1) = ring_1
                        (c W)})),c W) I)))
                    (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                      (\f x. f x)),
                \n x. group_zpow (unit_group (c W)) x n)
                         (group_quotient_action (\f x. f x)) 2)
                       (group_carry_cocycle
                        (quotient_group (galois_group((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (group_carrier(galois_group((subfield_generated (c W)
                (ring_carrier (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)) UNION
                 {x | x IN ring_carrier (c W) /\
                      ring_pow (c W) x (q W EXP N - 1) = ring_1 (c W)})),c W)
                        I))) (subgroup_generated (unit_group (c W))
                  (group_invariants
                    (subgroup_generated (galois_group((subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)),c W) I)
                   (group_carrier(galois_group((subfield_generated (c W)
                (ring_carrier (subfield_generated (c W)
                (IMAGE (hq W) (ring_carrier(padic_number_field (q W))) UNION
                 IMAGE (j W) e)) UNION
                 {x | x IN ring_carrier (c W) /\
                      ring_pow (c W) x (q W EXP N - 1) = ring_1
                        (c W)})),c W) I)))
                    (unit_group (c W),\n x. group_zpow (unit_group (c W)) x n)
                      (\f x. f x)),
                \n x. group_zpow (unit_group (c W)) x n) s t))
                   ==> f W z = &1))
          ==> FINITE(group_carrier(FST(group_continuous_cohomology
                                       (galois_group(subfield_generated k e,
                                                     subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I S)) I)
                     (krull_topology(subfield_generated k e,subfield_generated k
                    (maximal_unramified_outside
                     (subfield_generated k {},k) I S)) I)
                      (kummer_roots (unit_group(subfield_generated k
                                                (maximal_unramified_outside
                                                 (subfield_generated k
                                                  {},k) I S)),
                  \n x. group_zpow
                    (unit_group(subfield_generated k
                                (maximal_unramified_outside
                                 (subfield_generated k {},k) I S))) x n)
                    p) (\f x. f x) 2)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o CONJ CFT_BRAUER_RECIPROCITY) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cbr") STRIP_ASSUME_TAC) THEN
    USE_THEN "cbr" (MP_TAC o SPECL
      [`p:num`; `k:A ring`; `e:A->bool`; `q:(A->bool)->num`;
       `c:(A->bool)->C ring`;
       `hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->C`;
       `j:(A->bool)->A->C`;
       `f:(A->bool)->(((num->(C->C))->C)->bool)->int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    REMOVE_THEN "cbr" (K ALL_TAC) THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `number_field(subfield_generated (k:A ring) {})`
     ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`;
                   `subfield_generated (k:A ring) {}`; `k:A ring`;
                    `S:(A->bool)->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
     MP_TAC(ISPECL [`I:A->A`;
                    `subfield_generated (k:A ring) {}`; `k:A ring`;
                    `S:(A->bool)->bool`] GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
     ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE I
                  (ring_carrier(subfield_generated (k:A ring) {}))
                   SUBSET e` ASSUME_TAC THENL
     [REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SUBFIELD_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_conj(`galois_extension(subfield_generated (k:A ring) e,k) I`,
              mk_icomb(`galois_extension:A ring#A ring->(A->A)->bool`,
                       mk_pair(fL,fQ)) |> fun t -> mk_comb(t, `I:A->A`)))
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
        MAP_EVERY EXISTS_TAC
          [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; fQ;
                       `e:A->bool`] GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
        ASM_SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN;
                     CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
      ALL_TAC] THEN
    SUBGOAL_THEN (list_mk_conj
      [mk_icomb(mk_icomb(`profinite_group:(A->A)group->(A->A)topology->bool`,
                         fGSL), fTSL);
       mk_icomb(mk_icomb(`profinite_group:(A->A)group->(A->A)topology->bool`,
                         fGL), fTL)])
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fTSL; fUQ; fACT; `p:num`]
       KUMMER_DISCRETE_GROUP_MODULE) THEN
     MP_TAC(ISPECL [`integer_ring`; fGL; fTL; fUK; fACT; `p:num`]
       KUMMER_DISCRETE_GROUP_MODULE) THEN
     REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
     REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fUQ; fACT; `p:num`]
       KUMMER_SHORT_EXACT_SEQUENCE) THEN
     MP_TAC(ISPECL [`integer_ring`; fGL; fUK; fACT; `p:num`]
       KUMMER_SHORT_EXACT_SEQUENCE) THEN
     REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
     DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
     DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`; `k:A ring`; fQS]
       GALOIS_GROUP_RESTRICTION) THEN
     MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) e`;
                    `k:A ring`; fQS]
       CONTINUOUS_MAP_KRULL_TOPOLOGY_INTERMEDIATE_RESTRICTION) THEN
     ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; IMAGE_I;
                  CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
     REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (list_mk_icomb "module_homomorphism"
                  [`integer_ring`; mk_pair(fMUQ,fMUK); `\x:A. x`])
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [fQ; `k:A ring`; `I:A->A`; `p:num`]
             MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [fQS, `qs:A->bool`; fQ, `Q:A ring`]
       `!g x. g IN group_carrier(galois_group(subfield_generated
                                              (k:A ring) e,k) I) /\
              x IN group_carrier(unit_group (Q:A ring))
              ==> (if x IN (qs:A->bool) then g x else x) = g x`)
     ASSUME_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [fQS, `qs:A->bool`; fMUQ, `MU:A group#(int->A->A)`]
       `!g x. g IN group_carrier(galois_group(subfield_generated
                                              (k:A ring) e,k) I) /\
              x IN group_carrier(FST(MU:A group#(int->A->A)))
              ==> (if x IN (qs:A->bool) then g x else x) = g x`)
     ASSUME_TAC THENL
     [REWRITE_TAC[kummer_roots; FST] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(fun th -> if is_app "group_module_homomorphism" th
       then REWRITE_RULE[group_module_homomorphism] th else th) THEN
     RULE_ASSUM_TAC(fun th -> if is_app "group_epimorphism" th
       then REWRITE_RULE[group_epimorphism] th else th) THEN
     REPEAT(FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
       (mentions "group_homomorphism" (concl th) ||
        mentions "module_homomorphism" (concl th))
       then STRIP_ASSUME_TAC th else failwith "")) THEN
    MP_TAC(ISPECL [`integer_ring`; fGSL; fTSL; fGL; fTL; fMUQ; fACT; fMUK; fACT;
                   fRES; `\x:A. x`; `2`]
                     GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
               CONJUNCT1) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [p1_H2Qg; p1_H2L; p1_infl] FINITE_GROUP_KERNEL_IMAGE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_kernel] THEN
      MP_TAC(SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
        FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_INFLATION_2_KERNEL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC
      FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_INFLATION_2_IMAGE THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`q:(A->bool)->num`; `c:(A->bool)->C ring`;
      `hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->C`;
      `j:(A->bool)->A->C`; `f:(A->bool)->(((num->(C->C))->C)->bool)->int`] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `W:A->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `W:A->bool` o check
                  (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) =
                        "group_isomorphism")) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `z:((num->A->A)->A)->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:((num->A->A)->A)->bool` o check
                    (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "isum"))
          (concl th))) THEN
      ASM_SIMP_TAC[]]);;

let FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_2 =
  let miso = prove
   (`!r (A:X group#(R->X->X)) (B:Y group#(R->Y->Y)) f.
        module_isomorphism r (A,B) f ==> group_isomorphism (FST A,FST B) f`,
    REWRITE_TAC[FORALL_PAIR_THM; module_isomorphism; FST] THEN SIMP_TAC[]) in
  prove
   (`!p (k:A ring) S (r:R ring) (M:X group#(R->X->X)) act.
     prime p /\ ~(p = 2) /\ ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\ FINITE S /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers(subfield_generated k {}))
       {ring_of_num k p} IN S /\
     discrete_group_module r
       (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
       (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M act /\
     FINITE(group_carrier(FST M)) /\
     (!x. x IN group_carrier(FST M) ==> group_pow (FST M) x p = group_id(FST M))
     ==> FINITE(group_carrier(FST(group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M act 2)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `r:R ring`;
                   `M:X group#(R->X->X)`;
                     `act:(A->A)->X->X`; `p:num`]
                       MAXIMAL_UNRAMIFIED_OUTSIDE_TRIVIALIZING_LEVEL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
       `field(k:A ring) /\
        number_field(subfield_generated (k:A ring) {}) /\
        e subfield_of k /\
        finite_extension(subfield_generated k {},
                         subfield_generated k e) I /\
        number_field(subfield_generated k e)`
       STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(e:A->bool) IN finite_galois_subfields
                       (subfield_generated (k:A ring) {},k) I` THEN
        REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
         [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
        MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
        MAP_EVERY EXISTS_TAC
          [`subfield_generated (k:A ring) {}`; `I:A->A`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `k:A ring`; `e:A->bool`]
           QBAR_PADIC_EMBEDDING_LOCAL_BRAUER_INVARIANTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:(A->bool)->num` (X_CHOOSE_THEN
        `c:(A->bool)->(((num->int->bool)#(num->int->bool)->bool)#num) ring`
          (X_CHOOSE_THEN
        `hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->
            (((num->int->bool)#(num->int->bool)->bool)#num)` (X_CHOOSE_THEN
        `j:(A->bool)->A->((num->int->bool)#(num->int->bool)->bool)#num`
          (X_CHOOSE_THEN
        `f:(A->bool)->
            (((num->((((num->int->bool)#(num->int->bool)->bool)#num)->
                  (((num->int->bool)#(num->int->bool)->bool)#num)))->
               (((num->int->bool)#(num->int->bool)->bool)#num))->bool)->int`
                 ASSUME_TAC))))) THEN
    MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `e:A->bool`;
        `q:(A->bool)->num`;
        `c:(A->bool)->(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
        `hq:(A->bool)->((num->int->bool)#(num->int->bool)->bool)->
            (((num->int->bool)#(num->int->bool)->bool)#num)`;
        `j:(A->bool)->A->((num->int->bool)#(num->int->bool)->bool)#num`;
        `f:(A->bool)->
            (((num->((((num->int->bool)#(num->int->bool)->bool)#num)->
                  (((num->int->bool)#(num->int->bool)->bool)#num)))->
               (((num->int->bool)#(num->int->bool)->bool)#num))->bool)->int`]
        FINITE_GALOIS_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_COHOMOLOGY_2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                     `k:A ring`; `S:(A->bool)->bool`]
                       MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
      ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; IMAGE_I] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_carrier(subfield_generated k
           (maximal_unramified_outside
            (subfield_generated k {},k) I S)) =
          maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I S /\
        field(subfield_generated k
           (maximal_unramified_outside
            (subfield_generated k {},k) I S))`
       STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                     FIELD_SUBFIELD_GENERATED];
        ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        can (find_term (fun t -> is_const t &&
          (fst(dest_const t) = "local_galois_to_global" ||
           fst(dest_const t) = "padic_number_field"))) (concl th)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`]
        GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
       `!g x. g IN group_carrier(galois_group(subfield_generated k e,
                                              subfield_generated k
                 (maximal_unramified_outside
                  (subfield_generated (k:A ring) {},k) I S)) I) /\
              x IN ring_carrier k /\ ring_pow k x p = ring_1 k
              ==> (g:A->A) x = x`
       ASSUME_TAC THENL
       [MAP_EVERY X_GEN_TAC [`g:A->A`; `x:A`] THEN
        REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `e:A->bool`]
               SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
        MATCH_MP_TAC(SET_RULE
                     `(x:A) IN k /\ x IN e ==> k INTER e SUBSET s ==>
                      x IN s`) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `{z | z IN ring_carrier k /\ ring_pow k z p =
                      ring_1 k} SUBSET
                     (e:A->bool)` THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `p:num`]
           MAXIMAL_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_UNIT_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`;
            `galois_group(subfield_generated k e,subfield_generated k
               (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I S)) I`;
            `krull_topology(subfield_generated k e,subfield_generated k
               (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I S)) I`;
            `(unit_group(subfield_generated k
              (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I S)),
              \n x. group_zpow (unit_group(subfield_generated k
              (maximal_unramified_outside (subfield_generated k {},k)
               I S))) x n)`;
            `\f:A->A x:A. f x`; `p:num`] KUMMER_DISCRETE_GROUP_MODULE) THEN
      REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`]
           ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
      ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
                 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`; `r:R ring`;
                     `M:X group#(R->X->X)`; `act:(A->A)->X->X`]
        DISCRETE_GROUP_MODULE_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `r:R ring`; `ring_of_int (r:R ring)`;
       `galois_group(subfield_generated k e,subfield_generated k
          (maximal_unramified_outside
           (subfield_generated (k:A ring) {},k) I S)) I`;
       `krull_topology(subfield_generated k e,subfield_generated k
          (maximal_unramified_outside
           (subfield_generated (k:A ring) {},k) I S)) I`;
       `M:X group#(R->X->X)`; `act:(A->A)->X->X`]
         DISCRETE_GROUP_MODULE_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN DISCH_TAC THEN
    SUBGOAL_THEN
       `FINITE(group_carrier(FST(group_continuous_cohomology
          (galois_group(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I S)) I)
          (krull_topology(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
              (subfield_generated k {},k) I S)) I)
          (M:X group#(R->X->X)) (act:(A->A)->X->X) 2)))`
       ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`galois_group(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I S)) I`;
          `krull_topology(subfield_generated k e,subfield_generated k
             (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I S)) I`;
          `(FST(M:X group#(R->X->X)),\a. SND M (ring_of_int (r:R ring) a))`;
          `act:(A->A)->X->X`;
          `kummer_roots
            (unit_group(subfield_generated k
               (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I S)),
             \n x. group_zpow (unit_group(subfield_generated k
               (maximal_unramified_outside
                (subfield_generated k {},k) I S))) x n)
            p`;
          `\f:A->A x:A. f x`; `p:num`; `2`]
            FINITE_GROUP_CONTINUOUS_COHOMOLOGY_TRIVIAL_DEVISSAGE) THEN
        REWRITE_TAC[FST] THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
          MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_SCALARS THEN
          REWRITE_TAC[FST]];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`;
                   `subfield_generated (k:A ring) {}`; `k:A ring`;
                     `S:(A->bool)->bool`; `p:num`; `z:A`]
        P_FINITENESS_CONDITION_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`;
       `galois_group(subfield_generated k {},subfield_generated k
          (maximal_unramified_outside
           (subfield_generated (k:A ring) {},k) I S)) I`;
       `krull_topology(subfield_generated k {},subfield_generated k
          (maximal_unramified_outside
           (subfield_generated (k:A ring) {},k) I S)) I`;
       `M:X group#(R->X->X)`; `act:(A->A)->X->X`;
       `group_carrier(galois_group(subfield_generated k e,subfield_generated k
          (maximal_unramified_outside
           (subfield_generated (k:A ring) {},k) I S)) I)`;
       `p:num`] FINITE_GROUP_CONTINUOUS_COHOMOLOGY_2_COINDUCED) THEN
      ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `e:A->bool`; `r:R ring`;
                     `M:X group#(R->X->X)`; `act:(A->A)->X->X`; `2`]
        GROUP_CONTINUOUS_SHAPIRO_UNRAMIFIED_OUTSIDE_SUBFIELD) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP miso) THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC) THEN
      DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
      ASM_REWRITE_TAC[]);;

let FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_2_CHAR = prove
 (`!p (k:A ring) S (r:R ring) (M:X group#(R->X->X)) act.
     prime p /\ ~(p = 2) /\ ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\ FINITE S /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k {})) s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers(subfield_generated k {}))
       {ring_of_num k p} IN S /\
     ring_char r = p /\ discrete_group_module r
       (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
       (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M act /\
     FINITE(group_carrier(FST M))
     ==> FINITE(group_carrier(FST(group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M act 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC
    FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_2 THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `r:R ring`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN `module (r:R ring) (FST(M:X group#(R->X->X)),SND M)`
    ASSUME_TAC THENL
   [REWRITE_TAC[PAIR] THEN ASM_SMT_TAC[discrete_group_module; group_module];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `x:X`] (MATCH_MP MODULE_OF_NUM_SMUL
    (ASSUME `module (r:R ring) (FST(M:X group#(R->X->X)),SND M)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_of_num (r:R ring) p = ring_0 r` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
    (ASSUME `module (r:R ring) (FST(M:X group#(R->X->X)),SND M)`)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Euler defect d(M) = h0 + h2 + dim                                     *)
(* M - h1 - dim M^<c> of a finite discrete r[G_S]-module (r a field of       *)
(* characteristic p, p odd) is additive on short exact sequences.            *)
(* ------------------------------------------------------------------------- *)

let GROUP_INVARIANTS_INVOLUTION_SHORT_EXACT = prove
 (`!(r:R ring) (G:K group) (M1:X group#(R->X->X)) act1 (M2:Y group#(R->Y->Y))
     act2
    (M3:Z group#(R->Z->Z)) act3 u v c.
     field r /\ ~(ring_char r = 2) /\
     group_module r G M1 act1 /\ group_module r G M2 act2 /\ group_module r G
         M3 act3 /\
     group_module_homomorphism r G (M1,M2) (act1,act2) u /\
     group_module_homomorphism r G (M2,M3) (act2,act3) v /\
     short_exact_module_sequence r (M1,M2,M3) (u,v) /\
     c IN group_carrier G /\ group_mul G c c = group_id G
     ==> short_exact_module_sequence r
          ((subgroup_generated (FST M1) (group_invariants (subgroup_generated
              G {c}) M1 act1),SND M1),
           (subgroup_generated (FST M2) (group_invariants (subgroup_generated
               G {c}) M2 act2),SND M2),
           (subgroup_generated (FST M3) (group_invariants (subgroup_generated
               G {c}) M3 act3),SND M3))
          (u,v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `subgroup_generated (G:K group) {c}`; `M1:X
      group#(R->X->X)`; `act1:K->X->X`;
                 `M2:Y group#(R->Y->Y)`; `act2:K->Y->Y`; `M3:Z
                     group#(R->Z->Z)`; `act3:K->Z->Z`;
                 `u:X->Y`; `v:Y->Z`; `group_carrier(subgroup_generated (G:K
                     group) {c})`]
    GROUP_INVARIANTS_SHORT_EXACT) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; CARRIER_NORMAL_SUBGROUP_OF] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
       GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_UNIT_CARD THEN
    EXISTS_TAC `r:R ring` THEN ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
        ARITH_EQ] THEN
    SUBGOAL_THEN `group_element_order (G:K group) c divides 2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID; GROUP_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `~(group_element_order (G:K group) c = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `group_element_order (G:K group) c divides 2`
         THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated (G:K group) {c}))`
        ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CYCLIC_SUBGROUP_ORDER; FIELD_UNIT; RING_OF_NUM;
        RING_OF_NUM_EQ_0] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_char (r:R ring)`; `group_element_order (G:K group)
        c`; `2`] DIVIDES_TRANS) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC PRIME_2 THEN REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_char (r:R ring)` o CONJUNCT2) THEN
    DISCH_THEN(fun th -> DISCH_THEN(DISJ_CASES_TAC o MATCH_MP th)) THENL
     [UNDISCH_TAC `field (r:R ring)` THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_CHAR_EQ_1]) THEN
      REWRITE_TAC[TRIVIAL_RING_10] THEN SIMP_TAC[field];
      UNDISCH_TAC `~(ring_char (r:R ring) = 2)` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)]);;

let FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_0_1_2 =
  let isomod_grp = prove
   (`!r (M:B group#(R->B->B)) (N:C group#(R->C->C)).
       isomorphic_module r (M,N) ==> FST M isomorphic_group FST N`,
    REWRITE_TAC[FORALL_PAIR_THM; isomorphic_module; module_isomorphism;
        isomorphic_group; FST] THEN
    MESON_TAC[]) in
  prove
 (`!p (k:A ring) (S:(A->bool)->bool) (r:R ring) (M:X group#(R->X->X)) act.
     prime p /\ ~(p = 2) /\ FINITE S /\ ring_char k = 0 /\
         algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k
                                            {})) s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers(subfield_generated k {}))
                     {ring_of_num k p} IN S /\
     field r /\ ring_char r = p /\
     discrete_group_module r
       (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
       (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
       M act /\
     FINITE(group_carrier(FST M))
     ==> FINITE(group_carrier(FST(group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M act 0))) /\
         FINITE(group_carrier(FST(group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M act 1))) /\
         FINITE(group_carrier(FST(group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M act 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [discrete_group_module] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
        "discrete_group_module" with Failure _ -> false)) THEN
  REPEAT CONJ_TAC THENL
   [(* H^0 *)
    MP_TAC(ISPECL [`r:R ring`;
      `galois_group(subfield_generated (k:A ring) {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
      `krull_topology(subfield_generated (k:A ring) {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
      `M:X group#(R->X->X)`; `act:(A->A)->X->X`]
          GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS o MATCH_MP
        isomod_grp o CONJUNCT2) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(FST(M:X
        group#(R->X->X)))` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    (* H^1 *)
    MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_EXPONENT THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `p:num`] THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE THEN
         ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `p:num`]
          ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
      ANTS_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC P_FINITENESS_CONDITION_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
      EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      SUBGOAL_THEN `module (r:R ring) (FST(M:X group#(R->X->X)),SND M)`
          ASSUME_TAC THENL
       [REWRITE_TAC[PAIR] THEN ASM_SMT_TAC[group_module]; ALL_TAC] THEN
      MP_TAC(SPECL [`p:num`; `x:X`] (MATCH_MP MODULE_OF_NUM_SMUL
        (ASSUME `module (r:R ring) (FST(M:X group#(R->X->X)),SND M)`))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `ring_of_num (r:R ring) p = ring_0 r` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
      MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
        (ASSUME `module (r:R ring) (FST(M:X group#(R->X->X)),SND M)`)) THEN
      ASM_REWRITE_TAC[]];
    (* H^2 *)
    MATCH_MP_TAC FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_2_CHAR THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `r:R ring`] THEN
        ASM_REWRITE_TAC[]]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_ADDITIVE =
  let inv_mod = prove
   (`!r (G:K group) (M:B group#(R->B->B)) act.
       group_module r G M act /\ FINITE(group_carrier(FST M))
       ==> module r (subgroup_generated (FST M) (group_invariants G M act),SND
           M) /\
           finitely_generated_module r (subgroup_generated (FST M)
               (group_invariants G M act),SND M)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module r (subgroup_generated (FST(M:B group#(R->B->B)))
                    (group_invariants (G:K group) M act),SND M)` ASSUME_TAC
                        THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN REWRITE_TAC[PAIR] THEN
      ASM_SMT_TAC[group_module; SUBMODULE_GROUP_INVARIANTS];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE
          THEN ASM_REWRITE_TAC[FST] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(FST(M:B
          group#(R->B->B)))` THEN
      ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]]) in
  prove
 (`!p (k:A ring) (S:(A->bool)->bool) (r:R ring) (M1:X group#(R->X->X)) act1
     (M2:Y group#(R->Y->Y)) act2
    (M3:Z group#(R->Z->Z)) act3 u v (c:A->A).
     prime p /\ ~(p = 2) /\ FINITE S /\ ring_char k = 0 /\
         algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     (!s. s IN S
          ==> prime_ideal (ring_of_integers(subfield_generated k
                                            {})) s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers(subfield_generated k {}))
                     {ring_of_num k p} IN S /\
     field r /\ ring_char r = p /\
     c IN group_carrier(galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) /\
     group_mul (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) c c =
     group_id (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) /\
     discrete_group_module r
       (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
       (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
       M1 act1 /\
     FINITE(group_carrier(FST M1)) /\
     discrete_group_module r
       (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
       (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
       M2 act2 /\
     FINITE(group_carrier(FST M2)) /\
     discrete_group_module r
       (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
       (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
       M3 act3 /\
     FINITE(group_carrier(FST M3)) /\
     group_module_homomorphism r (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) (M1,M2) (act1,act2) u
                /\
     group_module_homomorphism r (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) (M2,M3) (act2,act3) v
                /\
     short_exact_module_sequence r (M1,M2,M3) (u,v)
     ==> (&(module_dimension r (group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M2 act2 0)) +
      &(module_dimension r (group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M2 act2 2)) +
      &(module_dimension r M2) -
      &(module_dimension r (group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M2 act2 1)) -
      &(module_dimension r (subgroup_generated (FST M2)
            (group_invariants (subgroup_generated
                (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) {c}) M2 act2),SND
                M2)):int) =
         (&(module_dimension r (group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M1 act1 0)) +
      &(module_dimension r (group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M1 act1 2)) +
      &(module_dimension r M1) -
      &(module_dimension r (group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M1 act1 1)) -
      &(module_dimension r (subgroup_generated (FST M1)
            (group_invariants (subgroup_generated
                (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) {c}) M1 act1),SND
                M1)):int) +
         (&(module_dimension r (group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M3 act3 0)) +
      &(module_dimension r (group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M3 act3 2)) +
      &(module_dimension r M3) -
      &(module_dimension r (group_continuous_cohomology
           (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I)
           (krull_topology(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) M3 act3 1)) -
      &(module_dimension r (subgroup_generated (FST M3)
            (group_invariants (subgroup_generated
                (galois_group(subfield_generated k {},
          subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I S)) I) {c}) M3 act3),SND
                M3)):int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `profinite_group (galois_group(subfield_generated (k:A ring)
      {},subfield_generated k (maximal_unramified_outside
          (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
              (krull_topology(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                      (subfield_generated k {},k) I
                          (S:(A->bool)->bool))) I)` ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_module (r:R ring) (galois_group(subfield_generated (k:A
      ring) {},subfield_generated k (maximal_unramified_outside
          (subfield_generated k {},k) I (S:(A->bool)->bool))) I) (M1:X
              group#(R->X->X)) (act1:(A->A)->X->X)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
       [discrete_group_module] th))); ALL_TAC] THEN
  SUBGOAL_THEN `module (r:R ring) (M1:X group#(R->X->X))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
       [group_module] th))); ALL_TAC] THEN
  SUBGOAL_THEN `group_module (r:R ring) (galois_group(subfield_generated (k:A
      ring) {},subfield_generated k (maximal_unramified_outside
          (subfield_generated k {},k) I (S:(A->bool)->bool))) I) (M2:Y
              group#(R->Y->Y)) (act2:(A->A)->Y->Y)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
       [discrete_group_module] th))); ALL_TAC] THEN
  SUBGOAL_THEN `module (r:R ring) (M2:Y group#(R->Y->Y))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
       [group_module] th))); ALL_TAC] THEN
  SUBGOAL_THEN `group_module (r:R ring) (galois_group(subfield_generated (k:A
      ring) {},subfield_generated k (maximal_unramified_outside
          (subfield_generated k {},k) I (S:(A->bool)->bool))) I) (M3:Z
              group#(R->Z->Z)) (act3:(A->A)->Z->Z)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
       [discrete_group_module] th))); ALL_TAC] THEN
  SUBGOAL_THEN `module (r:R ring) (M3:Z group#(R->Z->Z))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
       [group_module] th))); ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `r:R ring`; `M1:X
      group#(R->X->X)`; `act1:(A->A)->X->X`]
          FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_0_1_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `r:R ring`; `M2:Y
      group#(R->Y->Y)`; `act2:(A->A)->Y->Y`]
          FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_0_1_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `r:R ring`; `M3:Z
      group#(R->Z->Z)`; `act3:(A->A)->Z->Z`]
          FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_0_1_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `r:R ring`; `M1:X
      group#(R->X->X)`; `act1:(A->A)->X->X`]
    TRIVIAL_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_3_CHAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) >= 4))) THEN
  MP_TAC(ISPECL [`r:R ring`; `galois_group(subfield_generated (k:A ring)
      {},subfield_generated k (maximal_unramified_outside
          (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
              `krull_topology(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                      (subfield_generated k {},k) I
                          (S:(A->bool)->bool))) I`; `(M1:X group#(R->X->X))`;
                              `(act1:(A->A)->X->X)`; `(M2:Y group#(R->Y->Y))`;
                                  `(act2:(A->A)->Y->Y)`; `(M3:Z
                                      group#(R->Z->Z))`;
        `(act3:(A->A)->Z->Z)`; `(u:X->Y)`; `(v:Y->Z)`]
    GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let es = CONJUNCTS th in
    MAP_EVERY (fun (e,n) -> ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV (SPEC n e)))
      [el 0 es,`0`; el 0 es,`1`; el 0 es,`2`; el 1 es,`0`; el 1 es,`1`; el 1
          es,`2`; el 2 es,`0`; el 2 es,`1`] THEN
    ASSUME_TAC (el 3 es)) THEN
  MP_TAC(ISPECL [`r:R ring`; `group_continuous_cohomology
      (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
              (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                  (krull_topology(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                          (subfield_generated k {},k) I
                              (S:(A->bool)->bool))) I) (M2:Y group#(R->Y->Y))
                                  (act2:(A->A)->Y->Y) 2`;
                                      `group_continuous_cohomology
        (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                    (krull_topology(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                            (subfield_generated k {},k) I
                                (S:(A->bool)->bool))) I) (M3:Z
                                    group#(R->Z->Z)) (act3:(A->A)->Z->Z) 2`;
                                        `group_continuous_cohomology
        (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                    (krull_topology(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                            (subfield_generated k {},k) I
                                (S:(A->bool)->bool))) I) (M1:X
                                    group#(R->X->X)) (act1:(A->A)->X->X) 3`;
                                        `group_continuous_cohomology_map
        (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                    (krull_topology(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                            (subfield_generated k {},k) I
                                (S:(A->bool)->bool))) I) (M3:Z
                                    group#(R->Z->Z)) (act3:(A->A)->Z->Z) 2
                                        (v:Y->Z)`;
        `group_continuous_connecting_map (galois_group(subfield_generated (k:A
            ring) {},subfield_generated k (maximal_unramified_outside
                (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                    (krull_topology(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                            (subfield_generated k {},k) I
                                (S:(A->bool)->bool))) I) ((M1:X
                                    group#(R->X->X)),(M2:Y group#(R->Y->Y)))
                                        ((act1:(A->A)->X->X),(act2:(A->A)->Y
        ->Y)) ((u:X->Y),(v:Y->Z)) 2`] MODULE_EXACTNESS_TRIVIAL_SURJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `group_continuous_cohomology
      (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
              (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                  (krull_topology(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                          (subfield_generated k {},k) I
                              (S:(A->bool)->bool))) I) (M1:X group#(R->X->X))
                                  (act1:(A->A)->X->X) 0`;
                 `group_continuous_cohomology (galois_group(subfield_generated
                     (k:A ring) {},subfield_generated k
                         (maximal_unramified_outside (subfield_generated k
                             {},k) I (S:(A->bool)->bool))) I)
                                 (krull_topology(subfield_generated (k:A ring)
                                     {},subfield_generated k
        (maximal_unramified_outside (subfield_generated k {},k) I
            (S:(A->bool)->bool))) I) (M2:Y group#(R->Y->Y))
                (act2:(A->A)->Y->Y) 0`;
                 `group_continuous_cohomology (galois_group(subfield_generated
                     (k:A ring) {},subfield_generated k
                         (maximal_unramified_outside (subfield_generated k
                             {},k) I (S:(A->bool)->bool))) I)
                                 (krull_topology(subfield_generated (k:A ring)
                                     {},subfield_generated k
        (maximal_unramified_outside (subfield_generated k {},k) I
            (S:(A->bool)->bool))) I) (M3:Z group#(R->Z->Z))
                (act3:(A->A)->Z->Z) 0`;
                 `group_continuous_cohomology (galois_group(subfield_generated
                     (k:A ring) {},subfield_generated k
                         (maximal_unramified_outside (subfield_generated k
                             {},k) I (S:(A->bool)->bool))) I)
                                 (krull_topology(subfield_generated (k:A ring)
                                     {},subfield_generated k
        (maximal_unramified_outside (subfield_generated k {},k) I
            (S:(A->bool)->bool))) I) (M1:X group#(R->X->X))
                (act1:(A->A)->X->X) 1`;
                 `group_continuous_cohomology (galois_group(subfield_generated
                     (k:A ring) {},subfield_generated k
                         (maximal_unramified_outside (subfield_generated k
                             {},k) I (S:(A->bool)->bool))) I)
                                 (krull_topology(subfield_generated (k:A ring)
                                     {},subfield_generated k
        (maximal_unramified_outside (subfield_generated k {},k) I
            (S:(A->bool)->bool))) I) (M2:Y group#(R->Y->Y))
                (act2:(A->A)->Y->Y) 1`;
                 `group_continuous_cohomology (galois_group(subfield_generated
                     (k:A ring) {},subfield_generated k
                         (maximal_unramified_outside (subfield_generated k
                             {},k) I (S:(A->bool)->bool))) I)
                                 (krull_topology(subfield_generated (k:A ring)
                                     {},subfield_generated k
        (maximal_unramified_outside (subfield_generated k {},k) I
            (S:(A->bool)->bool))) I) (M3:Z group#(R->Z->Z))
                (act3:(A->A)->Z->Z) 1`;
                 `group_continuous_cohomology (galois_group(subfield_generated
                     (k:A ring) {},subfield_generated k
                         (maximal_unramified_outside (subfield_generated k
                             {},k) I (S:(A->bool)->bool))) I)
                                 (krull_topology(subfield_generated (k:A ring)
                                     {},subfield_generated k
        (maximal_unramified_outside (subfield_generated k {},k) I
            (S:(A->bool)->bool))) I) (M1:X group#(R->X->X))
                (act1:(A->A)->X->X) 2`;
                 `group_continuous_cohomology (galois_group(subfield_generated
                     (k:A ring) {},subfield_generated k
                         (maximal_unramified_outside (subfield_generated k
                             {},k) I (S:(A->bool)->bool))) I)
                                 (krull_topology(subfield_generated (k:A ring)
                                     {},subfield_generated k
        (maximal_unramified_outside (subfield_generated k {},k) I
            (S:(A->bool)->bool))) I) (M2:Y group#(R->Y->Y))
                (act2:(A->A)->Y->Y) 2`;
                 `group_continuous_cohomology (galois_group(subfield_generated
                     (k:A ring) {},subfield_generated k
                         (maximal_unramified_outside (subfield_generated k
                             {},k) I (S:(A->bool)->bool))) I)
                                 (krull_topology(subfield_generated (k:A ring)
                                     {},subfield_generated k
        (maximal_unramified_outside (subfield_generated k {},k) I
            (S:(A->bool)->bool))) I) (M3:Z group#(R->Z->Z))
                (act3:(A->A)->Z->Z) 2`;
                 `group_continuous_cohomology_map
                     (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                             (subfield_generated k {},k) I
                                 (S:(A->bool)->bool))) I)
                                     (krull_topology(subfield_generated (k:A
        ring) {},subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                (M2:Y group#(R->Y->Y)) (act2:(A->A)->Y->Y) 0 (u:X->Y)`;
                 `group_continuous_cohomology_map
                     (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                             (subfield_generated k {},k) I
                                 (S:(A->bool)->bool))) I)
                                     (krull_topology(subfield_generated (k:A
        ring) {},subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                (M3:Z group#(R->Z->Z)) (act3:(A->A)->Z->Z) 0 (v:Y->Z)`;
                 `group_continuous_connecting_map
                     (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                             (subfield_generated k {},k) I
                                 (S:(A->bool)->bool))) I)
                                     (krull_topology(subfield_generated (k:A
        ring) {},subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                ((M1:X group#(R->X->X)),(M2:Y group#(R->Y->Y)))
                    ((act1:(A->A)->X->X),(act2:(A->A)->Y->Y))
                        ((u:X->Y),(v:Y->Z)) 0`;
                 `group_continuous_cohomology_map
                     (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                             (subfield_generated k {},k) I
                                 (S:(A->bool)->bool))) I)
                                     (krull_topology(subfield_generated (k:A
        ring) {},subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                (M2:Y group#(R->Y->Y)) (act2:(A->A)->Y->Y) 1 (u:X->Y)`;
                 `group_continuous_cohomology_map
                     (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                             (subfield_generated k {},k) I
                                 (S:(A->bool)->bool))) I)
                                     (krull_topology(subfield_generated (k:A
        ring) {},subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                (M3:Z group#(R->Z->Z)) (act3:(A->A)->Z->Z) 1 (v:Y->Z)`;
                 `group_continuous_connecting_map
                     (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                             (subfield_generated k {},k) I
                                 (S:(A->bool)->bool))) I)
                                     (krull_topology(subfield_generated (k:A
        ring) {},subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                ((M1:X group#(R->X->X)),(M2:Y group#(R->Y->Y)))
                    ((act1:(A->A)->X->X),(act2:(A->A)->Y->Y))
                        ((u:X->Y),(v:Y->Z)) 1`;
                 `group_continuous_cohomology_map
                     (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                             (subfield_generated k {},k) I
                                 (S:(A->bool)->bool))) I)
                                     (krull_topology(subfield_generated (k:A
        ring) {},subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                (M2:Y group#(R->Y->Y)) (act2:(A->A)->Y->Y) 2 (u:X->Y)`;
                 `group_continuous_cohomology_map
                     (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                             (subfield_generated k {},k) I
                                 (S:(A->bool)->bool))) I)
                                     (krull_topology(subfield_generated (k:A
        ring) {},subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                (M3:Z group#(R->Z->Z)) (act3:(A->A)->Z->Z) 2 (v:Y->Z)`]
                    MODULE_EXACTNESS_DIMENSION_NINE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY;
       FINITE_IMP_FINITELY_GENERATED_MODULE]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `(M1:X group#(R->X->X))`; `(M2:Y
      group#(R->Y->Y))`; `(M3:Z group#(R->Z->Z))`; `(u:X->Y)`; `(v:Y->Z)`]
          SHORT_EXACT_MODULE_SEQUENCE_DIMENSION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE];
      STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `galois_group(subfield_generated (k:A ring)
      {},subfield_generated k (maximal_unramified_outside
          (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
              `(M1:X group#(R->X->X))`; `(act1:(A->A)->X->X)`; `(M2:Y
                  group#(R->Y->Y))`; `(act2:(A->A)->Y->Y)`; `(M3:Z
                      group#(R->Z->Z))`; `(act3:(A->A)->Z->Z)`; `(u:X->Y)`;
                          `(v:Y->Z)`; `c:A->A`]
                              GROUP_INVARIANTS_INVOLUTION_SHORT_EXACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `subgroup_generated
      (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
              (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                  {(c:A->A)}`; `(M1:X group#(R->X->X))`;
                      `(act1:(A->A)->X->X)`] inv_mod) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `subgroup_generated
      (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
              (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                  {(c:A->A)}`; `(M2:Y group#(R->Y->Y))`;
                      `(act2:(A->A)->Y->Y)`] inv_mod) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `subgroup_generated
      (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
              (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                  {(c:A->A)}`; `(M3:Z group#(R->Z->Z))`;
                      `(act3:(A->A)->Z->Z)`] inv_mod) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `(subgroup_generated (FST (M1:X group#(R->X->X)))
      (group_invariants (subgroup_generated (galois_group(subfield_generated
          (k:A ring) {},subfield_generated k
              (maximal_unramified_outside (subfield_generated k {},k)
                  I (S:(A->bool)->bool))) I) {(c:A->A)}) (M1:X
                      group#(R->X->X)) (act1:(A->A)->X->X)),SND (M1:X
                          group#(R->X->X)))`; `(subgroup_generated (FST (M2:Y
                              group#(R->Y->Y))) (group_invariants
                                  (subgroup_generated
                                      (galois_group(subfield_generated (k:A
        ring) {},subfield_generated k (maximal_unramified_outside
            (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                {(c:A->A)}) (M2:Y group#(R->Y->Y)) (act2:(A->A)->Y->Y)),SND
                    (M2:Y group#(R->Y->Y)))`; `(subgroup_generated (FST (M3:Z
                        group#(R->Z->Z))) (group_invariants
                            (subgroup_generated
                                (galois_group(subfield_generated (k:A ring)
                                    {},subfield_generated k
                                        (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
            {(c:A->A)}) (M3:Z group#(R->Z->Z)) (act3:(A->A)->Z->Z)),SND (M3:Z
                group#(R->Z->Z)))`; `(u:X->Y)`; `(v:Y->Z)`]
                    SHORT_EXACT_MODULE_SEQUENCE_DIMENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) && rhs(concl th) =
      `&0:int`)) THEN
  INT_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The real place: involutions, twists and coinduced modules, the            *)
(* permutation module of a G-set, the infinite places of a finite Galois     *)
(* level and complex conjugation, the fixed field of a subgroup at a level,  *)
(* and the count of the real place in the induced case.                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_INVOLUTION_EIGENSPACES = prove
 (`!r (V:B group#(A->B->B)) s.
        field r /\ ~(ring_char r = 2) /\ module r V /\
        FINITE(group_carrier(FST V)) /\
        module_homomorphism r (V,V) s /\
        (!x. x IN group_carrier(FST V) ==> s(s x) = x)
        ==> module_dimension r
              (subgroup_generated (FST V)
                 {x | x IN group_carrier(FST V) /\ s x = x},SND V) +
            module_dimension r
              (subgroup_generated (FST V)
                 {x | x IN group_carrier(FST V) /\
                      s x = group_inv (FST V) x},SND V) =
            module_dimension r V`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o MATCH_MP
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_neg r (ring_1 r) IN ring_carrier (r:A ring)` ASSUME_TAC
      THENL
   [SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `module_homomorphism (r:A ring) ((G,e:A->B->B),(G,e)) (\x:B.
      group_mul G x (group_inv G (s x)))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
       `e:A->B->B`; `\x:B. x`;
                   `\x:B. group_inv G ((s:B->B) x)`]
                       MODULE_HOMOMORPHISM_GROUP_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(e:A->B->B) (ring_neg r (ring_1 r)) o (s:B->B)` THEN
        ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `(G:B
         group,e:A->B->B)` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_NEG_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_1]) THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_1_SMUL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
                 `\x:B. group_mul G x (group_inv G (s x))`]
                     MODULE_DIMENSION_KERNEL_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE
       THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  (BINOP_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN
   REWRITE_TAC[group_kernel; group_image; EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
   X_GEN_TAC `y:B`) THENL
   [ASM_CASES_TAC `(y:B) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM group_div] THEN ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN
        MESON_TAC[];
    EQ_TAC THENL
     [STRIP_TAC THEN
      ABBREV_TAC `i = ring_inv r (ring_of_num r 2):A` THEN
      SUBGOAL_THEN `(i:A) IN ring_carrier r /\ ring_add r i i = ring_1 r`
          STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "i" THEN
        SUBGOAL_THEN `ring_unit r (ring_of_num r 2:A)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
          MP_TAC(ISPECL [`r:A ring`; `2`] RING_CHAR_DIVIDES_PRIME) THEN
          ASM_REWRITE_TAC[PRIME_2];
          ALL_TAC] THEN
        CONJ_TAC THENL [MATCH_MP_TAC RING_INV THEN REWRITE_TAC[RING_OF_NUM];
            ALL_TAC] THEN
        SIMP_TAC[RING_RULE `x IN ring_carrier r ==> ring_add r (x:A) x =
            ring_mul r (ring_of_num r 2) x`;
                 RING_INV; RING_OF_NUM] THEN
        ASM_SIMP_TAC[RING_MUL_RINV];
        ALL_TAC] THEN
      EXISTS_TAC `(e:A->B->B) i y` THEN
      SUBGOAL_THEN `(e:A->B->B) i y IN group_carrier G` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
           ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(s:B->B) ((e:A->B->B) i y) = group_inv G (e i y)`
          SUBST1_TAC THENL
       [UNDISCH_TAC `module_homomorphism (r:A ring) ((G,e:A->B->B),(G,e))
           (s:B->B)` THEN
        REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th]) THEN
        MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL_INV)
            THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV_INV] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_ADD_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`i:A`; `i:A`; `y:B`])
          THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_1_SMUL) THEN
          ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
          THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      UNDISCH_TAC `module_homomorphism (r:A ring) ((G,e:A->B->B),(G,e))
          (s:B->B)` THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                                         MATCH_MP GROUP_HOMOMORPHISM_INV th;
        GROUP_INV]) THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV]]]);;

let GROUP_MODULE_INVERSE_CHARACTER_TWIST = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) chi.
        field r /\ group_module r G M act /\
        group_homomorphism(G,unit_group r) chi
        ==> group_module r G M (\g x. SND M (ring_inv r (chi g)) (act g x))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`;
      `act:K->B->B`;
                       `chi:K->A`] THEN
  REWRITE_TAC[group_module; group_action; FST] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g:K. g IN group_carrier G ==> ring_unit r ((chi:K->A) g)`
      ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G:K group,unit_group r) (chi:K->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
        IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:K. g IN group_carrier G ==> (chi:K->A) g IN ring_carrier r /\
                                            ring_inv r (chi g) IN ring_carrier
        r`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV; ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN `(chi:K->A) (group_id G) = ring_1 r /\
                !g h. g IN group_carrier G /\ h IN group_carrier G
                      ==> chi(group_mul G g h) = ring_mul r (chi g) (chi h)`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G:K group,unit_group r) (chi:K->A)` THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`] MODULE_MUL_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`] MODULE_1_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!g:K a y:B. g IN group_carrier G /\ a IN ring_carrier r /\ y
      IN group_carrier V
                            ==> (act:K->B->B) g ((e:A->B->B) a y) = e a (act g
                                y)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th -> try
        fst(dest_const(fst(strip_comb(snd(dest_imp(snd(dest_forall(concl
            th)))))))) = "module_homomorphism" with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th]);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_INV_1];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_INV_MUL];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(e:A->B->B) (ring_inv r ((chi:K->A) g)) o (act:K->B->B) g` THEN
    ASM_REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `(V:B
        group,e:A->B->B)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR]]);;

let MODULE_ISOMORPHISM_ANTICOMMUTING_EIGENSPACES = prove
 (`!r G (e:A->B->B) H (f:A->C->C) s t h.
        field r /\ module r (G,e) /\ module r (H,f) /\ FINITE(group_carrier G)
            /\
        module_homomorphism r ((G,e),(G,e)) s /\
        module_homomorphism r ((H,f),(H,f)) t /\
        module_isomorphism r ((G,e),(H,f)) h /\
        (!x. x IN group_carrier G ==> h(s x) = group_inv H (t(h x)))
        ==> module_dimension r
              (subgroup_generated H {y | y IN group_carrier H /\ t y = y},f) =
            module_dimension r
              (subgroup_generated G
                 {x | x IN group_carrier G /\ s x = group_inv G x},e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC "hs") THEN
  ABBREV_TAC `u = {x | x IN group_carrier G /\ (s:B->B) x = group_inv G x}` THEN
  ABBREV_TAC `v = {y | y IN group_carrier H /\ (t:C->C) y = y}` THEN
  SUBGOAL_THEN `ring_neg r (ring_1 r) IN ring_carrier (r:A ring)` ASSUME_TAC
      THENL
   [SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `module_homomorphism (r:A ring) ((G,e:A->B->B),(G,e))
      (group_inv G)` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(e:A->B->B) (ring_neg r (ring_1 r))` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_NEG_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_1]) THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_1_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule (r:A ring) (G,e:A->B->B) u /\ submodule r
      (H,f:A->C->C) v`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B
         group,e:A->B->B)`;
                     `s:B->B`; `group_inv (G:B group)`] SUBMODULE_EQUALIZER);
      MP_TAC(ISPECL [`r:A ring`; `(H:C group,f:A->C->C)`; `(H:C
          group,f:A->C->C)`;
                     `t:C->C`; `\y:C. y`] SUBMODULE_EQUALIZER)] THEN
    ASM_REWRITE_TAC[FST; MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_isomorphism]) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC
      "inj") THEN
  SUBGOAL_THEN `!x:B. x IN group_carrier G ==> (h:B->C) x IN group_carrier H`
      ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN group_carrier G ==> (s:B->B) x IN group_carrier G`
      ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[FST] o MATCH_MP
       MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> try rand(concl th) = `s:B->B` with Failure _ -> false))
          THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. y IN group_carrier H ==> (t:C->C) y IN group_carrier H`
      ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[FST] o MATCH_MP
       MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> try rand(concl th) = `t:C->C` with Failure _ -> false))
          THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN group_carrier G ==> (h:B->C) (group_inv G x) =
      group_inv H (h x)`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:B->C) u = v` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:C` THEN
        EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 SUBST1_TAC
         STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(h:B->C) x IN group_carrier H /\ (t:C->C)(h x) IN
          group_carrier H`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_inv H ((h:B->C) x) = group_inv H ((t:C->C)(h x))`
          ASSUME_TAC THENL
       [USE_THEN "hs" (MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[GROUP_INV_INV];
      STRIP_TAC THEN
      SUBGOAL_THEN `?x:B. x IN group_carrier G /\ (h:B->C) x = y`
          (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THENL
       [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
      USE_THEN "hs" (MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated (G:B group) u,(e:A->B->B))`;
                 `(subgroup_generated (H:C group) v,(f:A->C->C))`]
                     MODULE_DIMENSION_ISOMORPHIC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE] THEN CONJ_TAC THENL
     [REWRITE_TAC[isomorphic_module] THEN EXISTS_TAC `h:B->C` THEN
      MATCH_MP_TAC MODULE_ISOMORPHISM_BETWEEN_SUBMODULES THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
          ASM_SIMP_TAC[MODULE_SUBMODULE; FST] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(G:B group)` THEN
      ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
    SIMP_TAC[]]);;

let GROUP_COINDUCED_CHARACTER_TWIST_ISOMORPHISM = prove
 (`!r (G:K group) D c (V:B group) (e:A->B->B) (act:K->B->B) chi.
        field r /\ D subgroup_of G /\ c IN group_carrier G /\
        group_module r G (V,e) act /\ group_homomorphism(G,unit_group r) chi /\
        chi c = ring_neg r (ring_1 r)
        ==> module_isomorphism r
             (group_coinduced G D (V,e) act,
              group_coinduced G D (V,e) (\g x. e (ring_inv r (chi g)) (act g
                  x)))
             (\f. RESTRICTION (group_carrier G) (\x. e (ring_inv r (chi x)) (f
                 x))) /\
            !f. f IN group_carrier(FST(group_coinduced G D (V,e) act))
                ==> RESTRICTION (group_carrier G)
                      (\x. e (ring_inv r (chi x)) (group_coinduced_action G c
                          f x)) =
                    group_inv (FST(group_coinduced G D (V,e)
                                     (\g x. e (ring_inv r (chi g)) (act g x))))
                      (group_coinduced_action G c
                        (RESTRICTION (group_carrier G)
                           (\x. e (ring_inv r (chi x)) (f x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `actN = \g:K. \x:B. (e:A->B->B) (ring_inv r ((chi:K->A) g))
      ((act:K->B->B) g x)` THEN
  SUBGOAL_THEN `group_module (r:A ring) (G:K group) (V:B group,e:A->B->B)
      actN` ASSUME_TAC THENL
   [EXPAND_TAC "actN" THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
        `act:K->B->B`; `chi:K->A`]
      GROUP_MODULE_INVERSE_CHARACTER_TWIST) THEN ASM_REWRITE_TAC[SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module (r:A ring) (subgroup_generated (G:K group) D)
      (V:B group,e:A->B->B) (act:K->B->B) /\
                group_module r (subgroup_generated G D) (V,e) (actN:K->B->B)`
                    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
      `actN:K->B->B`; `D:K->bool`]
    GROUP_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
      `act:K->B->B`; `D:K->bool`]
    GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ABBREV_TAC `X0 = group_coinduced (G:K group) D (V:B group,e:A->B->B) act` THEN
  ABBREV_TAC `Y0 = group_coinduced (G:K group) D (V:B group,e:A->B->B) actN`
      THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> try
      fst(dest_const(fst(strip_comb(concl th)))) = "group_module" &&
                                          rand(concl th) = `act:K->B->B` &&
                                          rand(rator(rator(concl th))) = `G:K
        group` with Failure _ -> false)) THEN
  REWRITE_TAC[group_module; group_action; FST] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g:K a v:B. g IN group_carrier G /\ a IN ring_carrier r /\ v
      IN group_carrier V
                            ==> (act:K->B->B) g ((e:A->B->B) a v) = e a (act g
                                v)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th -> try
        fst(dest_const(fst(strip_comb(snd(dest_imp(snd(dest_forall(concl
            th)))))))) = "module_homomorphism" with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:K. g IN group_carrier G ==> (chi:K->A) g IN ring_carrier r /\
                  ring_inv r (chi g) IN ring_carrier r /\
                  ring_mul r (chi g) (ring_inv r (chi g)) = ring_1 r /\
                  ring_mul r (ring_inv r (chi g)) (chi g) = ring_1 r`
                      ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G:K group,unit_group r) (chi:K->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
        IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN MATCH_MP_TAC MONO_FORALL THEN
        X_GEN_TAC `g:K` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC(MATCH_MP th (ASSUME `(g:K) IN
        group_carrier G`))) THEN
    SIMP_TAC[RING_MUL_RINV; RING_MUL_LINV] THEN MESON_TAC[RING_INV; ring_unit];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g h. g IN group_carrier G /\ h IN group_carrier G
                      ==> (chi:K->A)(group_mul G g h) = ring_mul r (chi g)
                          (chi h)` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G:K group,unit_group r) (chi:K->A)` THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:K. x IN D ==> x IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(D:K->bool) subgroup_of (G:K group)` THEN
       SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a b v:B. a IN ring_carrier r /\ b IN ring_carrier r /\ v IN
      group_carrier V
                         ==> (e:A->B->B) a (e b v) = e (ring_mul r a b) v`
                             ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`] MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv r (ring_neg r (ring_1 r)) = ring_neg r (ring_1 (r:A
      ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN SIMP_TAC[RING_NEG; RING_1] THEN
    REWRITE_TAC[RING_RULE `ring_mul r (ring_neg r (ring_1 r)) (ring_neg r
        (ring_1 r)) = ring_1 (r:A ring)`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`] MODULE_1_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`] MODULE_SMUL_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`] MODULE_SMUL_INV) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`] MODULE_NEG_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `ph = \f:K->B. RESTRICTION (group_carrier G) (\x. (e:A->B->B)
      (ring_inv r ((chi:K->A) x)) (f x))` THEN
  ABBREV_TAC `ps = \f:K->B. RESTRICTION (group_carrier G) (\x. (e:A->B->B)
      ((chi:K->A) x) (f x))` THEN
  SUBGOAL_THEN `!f:K->B. f IN group_carrier(FST(X0:(K->B)
      group#(A->(K->B)->(K->B)))) ==>
                  ph f IN group_carrier(FST(Y0:(K->B)
                      group#(A->(K->B)->(K->B)))) /\ ps(ph f) = f`
    (LABEL_TAC "phX") THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN MAP_EVERY
       EXPAND_TAC ["ph"; "ps"; "actN"] THEN
    X_GEN_TAC `f:K->B` THEN STRIP_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
        RESTRICTION_UNIQUE; RESTRICTION] THEN
    ASM_SIMP_TAC[GROUP_MUL; RING_INV_MUL; RING_INV; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:K->B. f IN group_carrier(FST(Y0:(K->B)
      group#(A->(K->B)->(K->B)))) ==>
                  ps f IN group_carrier(FST(X0:(K->B)
                      group#(A->(K->B)->(K->B)))) /\ ph(ps f) = f`
    (LABEL_TAC "psY") THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN MAP_EVERY
       EXPAND_TAC ["ph"; "ps"; "actN"] THEN
    X_GEN_TAC `f:K->B` THEN STRIP_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
        RESTRICTION_UNIQUE; RESTRICTION] THEN
    ASM_SIMP_TAC[GROUP_MUL; RING_INV; RING_MUL] THEN
    MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL [ASM_SIMP_TAC[];
        ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; RING_INV; RING_MUL] THEN AP_THM_TAC THEN
        AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_RULE `ring_mul (r:A ring) (ring_mul r a b) c = ring_mul
        r b (ring_mul r a c)`;
                 RING_MUL_RID; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!f g. f IN group_carrier(FST(X0:(K->B)
      group#(A->(K->B)->(K->B)))) /\
                       g IN group_carrier(FST X0)
                       ==> ph(group_mul (FST X0) f g) = group_mul
                           (FST(Y0:(K->B) group#(A->(K->B)->(K->B)))) (ph f)
                               (ph g)) /\
                (!a f. a IN ring_carrier r /\ f IN group_carrier(FST X0)
                       ==> ph(SND X0 a f) = SND Y0 a (ph f))`
    (CONJUNCTS_THEN2 (LABEL_TAC "mulX") (LABEL_TAC "smulX")) THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN EXPAND_TAC "ph" THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION; RESTRICTION] THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_isomorphism r (X0:(K->B)
      group#(A->(K->B)->(K->B)),(Y0:(K->B) group#(A->(K->B)->(K->B))))
          (ph:(K->B)->(K->B))` (LABEL_TAC "iso") THENL
   [REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
       GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM;
                SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "phX" (fun phx -> USE_THEN "psY" (fun psy -> USE_THEN "mulX" (fun
        mx -> USE_THEN "smulX" (fun sx ->
      SIMP_TAC[phx; mx; sx] THEN CONJ_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `g:K->B` THEN EQ_TAC
           THENL
         [DISCH_THEN(X_CHOOSE_THEN `f:K->B` (CONJUNCTS_THEN2 SUBST1_TAC
             ASSUME_TAC)) THEN
          FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP phx th)));
          DISCH_TAC THEN EXISTS_TAC `(ps:(K->B)->(K->B)) g` THEN
              ASM_SMT_TAC[psy]];
        MAP_EVERY X_GEN_TAC [`f:K->B`; `g:K->B`] THEN STRIP_TAC THEN
            ASM_SMT_TAC[phx]]))));
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "iso" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!g:K. g IN group_carrier G
                      ==> ring_inv r (ring_neg r ((chi:K->A) g)) = ring_neg r
                          (ring_inv r (chi g))`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_SIMP_TAC[RING_NEG; RING_INV; RING_RULE `ring_mul (r:A ring) (ring_neg
        r a) (ring_neg r b) = ring_mul r a b`];
    ALL_TAC] THEN
  X_GEN_TAC `f:K->B` THEN ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT]
      THEN STRIP_TAC THEN
  REWRITE_TAC[group_coinduced_action; RESTRICTION_EXTENSION; RESTRICTION] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; RING_INV_MUL; RING_INV; RING_NEG; RING_1;
               RING_RULE `ring_mul (r:A ring) a (ring_neg r (ring_1 r)) =
                   ring_neg r a`] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_INV_INV THEN
      ASM_SIMP_TAC[GROUP_MUL]);;

let GROUP_COINDUCED_INVOLUTION_TWIST_DIMENSION = prove
 (`!r (G:K group) D c (V:B group) (e:A->B->B) (act:K->B->B) chi.
        field r /\ ~(ring_char r = 2) /\ FINITE(group_carrier G) /\
        D subgroup_of G /\ c IN group_carrier G /\ group_mul G c c = group_id
            G /\
        group_module r G (V,e) act /\ FINITE(group_carrier V) /\
        group_homomorphism(G,unit_group r) chi /\ chi c = ring_neg r (ring_1 r)
        ==> module_dimension r
              (subgroup_generated (FST(group_coinduced G D (V,e) act))
                 {f | f IN group_carrier(FST(group_coinduced G D (V,e) act)) /\
                      group_coinduced_action G c f = f},
               SND(group_coinduced G D (V,e) act)) +
            module_dimension r
              (subgroup_generated
                 (FST(group_coinduced G D (V,e) (\g x. e (ring_inv r (chi g))
                     (act g x))))
                 {f | f IN group_carrier(FST(group_coinduced G D (V,e)
                                              (\g x. e (ring_inv r (chi g))
        (act g x)))) /\
                      group_coinduced_action G c f = f},
               SND(group_coinduced G D (V,e) (\g x. e (ring_inv r (chi g))
                   (act g x)))) =
            module_dimension r (group_coinduced G D (V,e) act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `D:K->bool`; `c:K`; `V:B group`;
      `e:A->B->B`; `act:K->B->B`;
                 `chi:K->A`] GROUP_COINDUCED_CHARACTER_TWIST_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `actN = \g:K. \x:B. (e:A->B->B) (ring_inv r ((chi:K->A) g))
      ((act:K->B->B) g x)` THEN
  SUBGOAL_THEN `group_module (r:A ring) (G:K group) (V:B group,e:A->B->B)
      actN` ASSUME_TAC THENL
   [EXPAND_TAC "actN" THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
        `act:K->B->B`; `chi:K->A`]
      GROUP_MODULE_INVERSE_CHARACTER_TWIST) THEN ASM_REWRITE_TAC[SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(FST(group_coinduced (G:K group) D (V:B
      group,e:A->B->B) act)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GROUP_COINDUCED THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; FST] THEN
    ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[SET_RULE `{x:Z | x IN s} = s`];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module (r:A ring) (G:K group) (group_coinduced G D (V:B
      group,e:A->B->B) act)
                  (group_coinduced_action G) /\
                group_module r G (group_coinduced G D (V,e) actN)
                    (group_coinduced_action G)` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `X0 = group_coinduced (G:K group) D (V:B group,e:A->B->B) act` THEN
  ABBREV_TAC `Y0 = group_coinduced (G:K group) D (V:B group,e:A->B->B) actN`
      THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN MP_TAC th)
      ASSUME_TAC) THEN
  REWRITE_TAC[group_module; group_action] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (r:A ring) (Y0:(K->B) group#(A->(K->B)->(K->B))) /\
                module_homomorphism r (Y0,Y0) (group_coinduced_action (G:K
                    group) (c:K))`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_module (r:A ring) (G:K group) (Y0:(K->B)
       group#(A->(K->B)->(K->B)))
                   (group_coinduced_action G)` THEN
    REWRITE_TAC[group_module] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f. f IN group_carrier(FST(X0:(K->B) group#(A->(K->B)->(K->B))))
                    ==> group_coinduced_action G c (group_coinduced_action
                        (G:K group) c f) = f`
    ASSUME_TAC THENL
   [X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `X0:(K->B) group#(A->(K->B)->(K->B))`;
                 `group_coinduced_action (G:K group) c:(K->B)->(K->B)`]
                     MODULE_DIMENSION_INVOLUTION_EIGENSPACES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(X0:(K->B) group#(A->(K->B)->(K->B)))`;
                 `SND(X0:(K->B) group#(A->(K->B)->(K->B)))`;
                 `FST(Y0:(K->B) group#(A->(K->B)->(K->B)))`;
                 `SND(Y0:(K->B) group#(A->(K->B)->(K->B)))`;
                 `group_coinduced_action (G:K group) c:(K->B)->(K->B)`;
                 `group_coinduced_action (G:K group) c:(K->B)->(K->B)`;
                 `\f:K->B. RESTRICTION (group_carrier G) (\x. (e:A->B->B)
                     (ring_inv r ((chi:K->A) x)) (f x))`]
    MODULE_ISOMORPHISM_ANTICOMMUTING_EIGENSPACES) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]]);;

let GROUP_COINDUCED_INVOLUTION_PERMUTATION_DIMENSION = prove
 (`!r (G:K group) D c (V:B group) (e:A->B->B) (actN:K->B->B) (Y:P->bool)
     (a:K->P->P) w.
        field r /\ FINITE(group_carrier G) /\ D subgroup_of G /\ c IN
            group_carrier G /\
        group_module r (subgroup_generated G D) (V,e) actN /\
            FINITE(group_carrier V) /\
        group_action (subgroup_generated G D) Y a /\
        (!x. x IN group_carrier G ==> w x IN Y) /\
        (!y. y IN Y ==> ?x. x IN group_carrier G /\ w x = y) /\
        (!x z. x IN group_carrier G /\ z IN group_carrier G
               ==> (w x = w z <=> z = x \/ z = group_mul G x c)) /\
        (!d x. d IN D /\ x IN group_carrier G ==> w(group_mul G d x) = a d (w
            x))
        ==> module_dimension r
              (subgroup_generated (FST(group_coinduced G D (V,e) actN))
                 {f | f IN group_carrier(FST(group_coinduced G D (V,e) actN)) /\
                      group_coinduced_action G c f = f},
               SND(group_coinduced G D (V,e) actN)) =
            module_dimension r
              (subgroup_generated (FST(product_module Y (\y. (V,e))))
                 (group_invariants (subgroup_generated G D) (product_module Y
                     (\y. (V,e)))
                    (\g f. RESTRICTION Y (\y. actN g (f (a (group_inv G g)
                        y))))),
               SND(product_module Y (\y. (V,e))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in let n = length ths in
    MAP_EVERY ASSUME_TAC (fst(chop_list (n-4) ths)) THEN
    EVERY (map2 LABEL_TAC ["win"; "wsurj"; "weq"; "wd"] (snd(chop_list (n-4)
        ths)))) THEN
  SUBGOAL_THEN `!x:K. x IN D ==> x IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(D:K->bool) subgroup_of (G:K group)` THEN
       SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONJUNCT2
      SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) D`; `Y:P->bool`;
      `a:K->P->P`;
                 `(V:B group,e:A->B->B)`; `actN:K->B->B`]
                     GROUP_MODULE_PERMUTATION_MODULE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
      `actN:K->B->B`; `D:K->bool`]
    GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_module (r:A ring) (G:K group) (group_coinduced G D (V:B
      group,e:A->B->B) actN)
                  (group_coinduced_action G)` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(FST(group_coinduced (G:K group) D (V:B
      group,e:A->B->B) actN)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GROUP_COINDUCED THEN EXISTS_TAC `r:A ring` THEN
       ASM_REWRITE_TAC[FST] THEN
    ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[SET_RULE `{x:Z | x IN s} = s`];
    ALL_TAC] THEN
  ABBREV_TAC `C = group_coinduced (G:K group) D (V:B group,e:A->B->B) actN` THEN
  ABBREV_TAC `P = product_module (Y:P->bool) (\y. (V:B group,e:A->B->B))` THEN
  ABBREV_TAC `S2 = {f | f IN group_carrier(FST(C:(K->B)
      group#(A->(K->B)->(K->B)))) /\
                        group_coinduced_action (G:K group) c f = f}` THEN
  ABBREV_TAC `S1 = group_invariants (subgroup_generated (G:K group) D)
      (P:(P->B) group#(A->(P->B)->(P->B)))
                     (\g f. RESTRICTION Y (\y. (actN:K->B->B) g (f
                         ((a:K->P->P) (group_inv G g) y))))` THEN
  SUBGOAL_THEN `submodule (r:A ring) (C:(K->B) group#(A->(K->B)->(K->B))) S2 /\
                submodule r (P:(P->B) group#(A->(P->B)->(P->B))) S1`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S1"; "S2"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_EQUALIZER THEN EXISTS_TAC `C:(K->B)
         group#(A->(K->B)->(K->B))` THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; ETA_AX] THEN
      UNDISCH_TAC `group_module (r:A ring) (G:K group) (C:(K->B)
          group#(A->(K->B)->(K->B)))
                     (group_coinduced_action G)` THEN
      REWRITE_TAC[group_module] THEN DISCH_THEN(MATCH_MP_TAC o last o
          CONJUNCTS) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f z. f IN S2 /\ z IN group_carrier G
                ==> (f:K->B)(@x. x IN group_carrier G /\ (w:K->P) x = w z) = f
                    z` (LABEL_TAC "key") THENL
   [EXPAND_TAC "S2" THEN ASM_REWRITE_TAC[IN_ELIM_THM; group_coinduced_action;
       IN_CARTESIAN_PRODUCT] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\x:K. x IN group_carrier G /\ (w:K->P) x = w z`; `z:K`]
        SELECT_AX) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `x0 = @x:K. x IN group_carrier G /\ (w:K->P) x = w z` THEN
        STRIP_TAC THEN
    SUBGOAL_THEN `(f:K->B)(group_mul G x0 c) = f x0` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o C AP_THM `x0:K` o check (fun th -> try
         fst(dest_const(fst(strip_comb(lhs(concl th))))) = "RESTRICTION" with
             Failure _ -> false)) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    USE_THEN "weq" (MP_TAC o SPECL [`x0:K`; `z:K`]) THEN ASM_REWRITE_TAC[]
        THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (r:A ring) (P:(P->B) group#(A->(P->B)->(P->B)))`
      ASSUME_TAC THENL
   [UNDISCH_TAC `group_module (r:A ring) (subgroup_generated (G:K group) D)
                   (P:(P->B) group#(A->(P->B)->(P->B)))
                   (\g f. RESTRICTION Y (\x. (actN:K->B->B) g (f ((a:K->P->P)
                       (group_inv G g) x))))` THEN
    SIMP_TAC[group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(P:(P->B) group#(A->(P->B)->(P->B)))) = cartesian_product
       Y (\y. group_carrier(V:B group)) /\
    group_mul(FST P) = (\x y. RESTRICTION Y (\i. group_mul V (x i) (y i))) /\
    SND P = (\a x. RESTRICTION Y (\i. (e:A->B->B) a (x i)))`
   STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[product_module; PRODUCT_GROUP; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `S2 subgroup_of FST(C:(K->B) group#(A->(K->B)->(K->B))) /\
                S1 subgroup_of FST(P:(P->B) group#(A->(P->B)->(P->B)))`
                    STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_GEN]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN Y ==> (@x. x IN group_carrier G /\ (w:K->P) x = y) IN
      group_carrier G /\
                             w(@x. x IN group_carrier G /\ w x = y) = y`
                                 (LABEL_TAC "sel") THENL
   [X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?x. x IN group_carrier G /\ (w:K->P) x = y` MP_TAC THENL
     [USE_THEN "wsurj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
         DISCH_THEN(ACCEPT_TAC o SELECT_RULE)];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g u. g IN D /\ u IN Y ==> (a:K->P->P) (group_inv G g) (a g u)
      = u` (LABEL_TAC "ainv") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated (G:K group) D`; `Y:P->bool`;
        `a:K->P->P`; `g:K`; `u:P`]
      GROUP_ACTION_LINV) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONJUNCT2
        SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:K->B. f IN S2 <=>
        f IN cartesian_product (group_carrier G) (\x. group_carrier(V:B
            group)) /\
        (!y x. y IN D /\ x IN group_carrier G ==> f(group_mul G y x) =
            (actN:K->B->B) y (f x)) /\
        (!x. x IN group_carrier G ==> f(group_mul G x c) = f x)`
   (LABEL_TAC "s2m") THENL
   [EXPAND_TAC "S2" THEN REWRITE_TAC[IN_ELIM_THM; group_coinduced_action] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[RESTRICTION_UNIQUE; IN_CARTESIAN_PRODUCT] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:P->B. f IN S1 <=>
        f IN cartesian_product Y (\y. group_carrier(V:B group)) /\
        (!g y. g IN D /\ y IN Y ==> (actN:K->B->B) g (f((a:K->P->P) (group_inv
            G g) y)) = f y)`
   (LABEL_TAC "s1m") THENL
   [EXPAND_TAC "S1" THEN REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[RESTRICTION_UNIQUE; IN_CARTESIAN_PRODUCT] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `dsc = \f:K->B. RESTRICTION (Y:P->bool) (\y. f(@x. x IN
      group_carrier G /\ (w:K->P) x = y))` THEN
  SUBGOAL_THEN `!f g. (dsc:(K->B)->(P->B)) (group_mul (FST(C:(K->B)
      group#(A->(K->B)->(K->B)))) f g) =
                      group_mul (FST(P:(P->B) group#(A->(P->B)->(P->B)))) (dsc
                          f) (dsc g)`
   (LABEL_TAC "dmul") THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "dsc" THEN
       REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b f. (dsc:(K->B)->(P->B)) (SND(C:(K->B)
      group#(A->(K->B)->(K->B))) b f) =
                      SND(P:(P->B) group#(A->(P->B)->(P->B))) b (dsc f)`
   (LABEL_TAC "dsmul") THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "dsc" THEN
       REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f. f IN S2 ==> (dsc:(K->B)->(P->B)) f IN S1` (LABEL_TAC
      "din") THENL
   [X_GEN_TAC `f:K->B` THEN
    DISCH_THEN(fun fin ->
      USE_THEN "key" (LABEL_TAC "keyf" o REWRITE_RULE[fin] o SPEC `f:K->B`) THEN
      USE_THEN "s2m" (fun s2m -> MP_TAC(GEN_REWRITE_RULE I [s2m] fin))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fcp") (CONJUNCTS_THEN2 (LABEL_TAC
        "fco") (LABEL_TAC "fc"))) THEN
    USE_THEN "s1m" (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "dsc" THEN REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        CONJ_TAC THENL
     [X_GEN_TAC `y:P` THEN DISCH_TAC THEN
      USE_THEN "fcp" (MATCH_MP_TAC o CONJUNCT2 o
          REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`g:K`; `y:P`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?z:K. z IN group_carrier G /\ (w:K->P) z = y` MP_TAC THENL
       [USE_THEN "wsurj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:K` (CONJUNCTS_THEN2 ASSUME_TAC
          (SUBST_ALL_TAC o SYM))) THEN
      SUBGOAL_THEN `group_inv G (g:K) IN D /\ (g:K) IN group_carrier G /\
                    group_mul G (group_inv G g) (z:K) IN group_carrier G`
                        STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_SUBGROUP_INV; GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN `(a:K->P->P) (group_inv G g) ((w:K->P) z) = w(group_mul G
          (group_inv G g) z)`
        SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "wd" MATCH_MP_TAC THEN
           ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `(w:K->P) z IN Y /\ w(group_mul G (group_inv G g) z) IN Y`
          (fun th -> REWRITE_TAC[th]) THENL
       [CONJ_TAC THEN USE_THEN "win" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
           ALL_TAC] THEN
      USE_THEN "keyf" (fun th -> MP_TAC(SPEC `z:K` th) THEN MP_TAC(SPEC
          `group_mul G (group_inv G g) (z:K)` th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "fco" (MP_TAC o SPECL [`g:K`; `group_mul G (group_inv G g)
          (z:K)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `group_mul G g (group_mul G (group_inv G g) z) = (z:K)`
          SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
           GROUP_MUL_LID]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN `!yps. yps IN S1 ==> ?f. yps = (dsc:(K->B)->(P->B)) f /\ f IN
      S2` (LABEL_TAC "dsurj") THENL
   [X_GEN_TAC `yps:P->B` THEN USE_THEN "s1m" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pcp") (LABEL_TAC "pinv")) THEN
    EXISTS_TAC `RESTRICTION (group_carrier G) (\x:K. (yps:P->B) ((w:K->P) x))`
        THEN CONJ_TAC THENL
     [EXPAND_TAC "dsc" THEN CONV_TAC SYM_CONV THEN
         REWRITE_TAC[RESTRICTION_UNIQUE] THEN
      USE_THEN "pcp" (fun th ->
          REWRITE_TAC[CONJUNCT1(REWRITE_RULE[IN_CARTESIAN_PRODUCT] th)]) THEN
      X_GEN_TAC `y:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      USE_THEN "s2m" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION] THEN REPEAT
          CONJ_TAC THENL
       [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
        USE_THEN "pcp" (MATCH_MP_TAC o CONJUNCT2 o
            REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
        USE_THEN "win" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`d:K`; `x:K`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(d:K) IN group_carrier G /\ group_mul G d (x:K) IN
            group_carrier G /\
                      (w:K->P) x IN Y /\ (a:K->P->P) d (w x) IN Y`
          STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(w:K->P)(group_mul G d x) = a d (w x)` SUBST1_TAC THENL
         [USE_THEN "wd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "pinv" (MP_TAC o SPECL [`d:K`; `(a:K->P->P) d (w(x:K))`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(a:K->P->P) (group_inv G d) (a d (w(x:K))) = w x`
            SUBST1_TAC THENL
         [USE_THEN "ainv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(ACCEPT_TAC o SYM);
        X_GEN_TAC `x:K` THEN DISCH_TAC THEN
        SUBGOAL_THEN `group_mul G (x:K) c IN group_carrier G` ASSUME_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
        USE_THEN "weq" (MP_TAC o SPECL [`x:K`; `group_mul G (x:K) c`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f h. f IN S2 /\ h IN S2 /\ (dsc:(K->B)->(P->B)) f = dsc h ==>
      f = h` (LABEL_TAC "dinj") THENL
   [MAP_EVERY X_GEN_TAC [`f:K->B`; `h:K->B`] THEN
    DISCH_THEN(fun th ->
      let fin = CONJUNCT1 th and hin = CONJUNCT1(CONJUNCT2 th) and eq =
          CONJUNCT2(CONJUNCT2 th) in
      USE_THEN "key" (fun key -> USE_THEN "s2m" (fun s2m ->
        MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
        MAP_EVERY EXISTS_TAC [`group_carrier(G:K group)`; `\x:K.
            group_carrier(V:B group)`] THEN
        REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I [s2m] fin);
            CONJUNCT1(GEN_REWRITE_RULE I [s2m] hin)] THEN
        X_GEN_TAC `z:K` THEN DISCH_TAC THEN
        MP_TAC(REWRITE_RULE[fin] (SPECL [`f:K->B`; `z:K`] key)) THEN
        MP_TAC(REWRITE_RULE[hin] (SPECL [`h:K->B`; `z:K`] key)) THEN
        MP_TAC(AP_THM eq `(w:K->P) z`)))) THEN
    EXPAND_TAC "dsc" THEN REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(w:K->P) z IN Y` (fun th -> REWRITE_TAC[th]) THENL
     [USE_THEN "win" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(z:K) IN group_carrier G`] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (FST(C:(K->B)
      group#(A->(K->B)->(K->B)))) S2) = S2 /\
                group_carrier(subgroup_generated (FST(P:(P->B)
                    group#(A->(P->B)->(P->B)))) S1) = S1`
    (LABEL_TAC "cars") THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
       FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
     `(subgroup_generated (FST(C:(K->B) group#(A->(K->B)->(K->B)))) S2, SND C)`;
     `(subgroup_generated (FST(P:(P->B) group#(A->(P->B)->(P->B)))) S1, SND P)`]
    MODULE_DIMENSION_ISOMORPHIC) THEN
   ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT2)] THEN
  SUBGOAL_THEN `module (r:A ring) (subgroup_generated (FST(C:(K->B)
      group#(A->(K->B)->(K->B)))) S2, SND C) /\
                module r (subgroup_generated (FST(P:(P->B)
                    group#(A->(P->B)->(P->B)))) S1, SND P)`
    (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC(CONJUNCT1 th)) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE THEN REWRITE_TAC[PAIR] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[isomorphic_module; module_isomorphism; module_homomorphism;
        GROUP_ISOMORPHISM;
                GROUP_HOMOMORPHISM; CONJUNCT2 SUBGROUP_GENERATED] THEN
    EXISTS_TAC `dsc:(K->B)->(P->B)` THEN
    USE_THEN "cars" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EXTENSION; IN_IMAGE] THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th])) ["din";
        "dinj"; "dmul"; "dsmul"] THEN
    USE_THEN "din" (fun din -> USE_THEN "dsurj" (fun dsurj -> MESON_TAC[din;
        dsurj]));
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN REWRITE_TAC[FST] THEN
    USE_THEN "cars" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(C:(K->B) group#(A->(K->B)->(K->B))))` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC
          SUBGROUP_OF_IMP_SUBSET THEN FIRST_ASSUM ACCEPT_TAC]]]);;

let GROUP_INVARIANTS_TENSOR_DIMENSION_PERMUTATION_MODULE = prove
 (`!r (H:K group) (Y:P->bool) (a:K->P->P) (V:B group) (e:A->B->B)
    (actN:K->B->B).
     field r /\ FINITE Y /\ group_action H Y a /\
     group_module r H (V,e) actN /\ FINITE(group_carrier V)
     ==> module_dimension r
          (subgroup_generated
            (FST(tensor_module r (product_module Y (\v. ring_module r),(V,e))))
            (group_invariants H
              (tensor_module r (product_module Y (\v. ring_module r),(V,e)))
              (\g. tensor_module_map r
                     (product_module Y (\v. ring_module r),(V,e))
                     (product_module Y (\v. ring_module r),(V,e))
                     (\z. RESTRICTION Y (\v. z (a (group_inv H g) v)))
                     (actN g))),
           SND(tensor_module r (product_module Y (\v. ring_module r),(V,e)))) =
         module_dimension r
          (subgroup_generated (FST(product_module Y (\y. (V,e))))
            (group_invariants H (product_module Y (\y. (V,e)))
              (\g f. RESTRICTION Y (\y. actN g (f (a (group_inv H g) y))))),
           SND(product_module Y (\y. (V,e))))`,
  let e3_g1a = prove
   (`!k (G:K group) (X:L->bool) a (N:C group#(A->C->C)) (actN:K->C->C).
   field k /\ FINITE X /\ group_action G X a /\ group_module k G N actN
   ==> ?f. group_module_homomorphism k G
            (tensor_module k (product_module X (\p. ring_module k),N),
             product_module X (\p. N))
            ((\g. tensor_module_map k (product_module X (\p. ring_module k),N)
                    (product_module X (\p. ring_module k),N)
                    (\u. RESTRICTION X (\p. u(a (group_inv G g) p)))
                    (actN g)),
             (\g v. RESTRICTION X (\p. actN g (v(a (group_inv G g) p))))) f /\
           module_isomorphism k
            (tensor_module k (product_module X (\p. ring_module k),N),
             product_module X (\p. N)) f`,
    let has_const n t = can (find_term (fun u -> try fst(dest_const u) = n
                                         with Failure _ -> false)) t in
    let is_mh t = try fst(dest_const(repeat rator t)) = "module_homomorphism"
                  with Failure _ -> false in
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module k (N:C group#(A->C->C))` ASSUME_TAC THENL
     [ASM_MESON_TAC[group_module]; ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[free_module; MATCH_MP SUM_MODULE_EQ_PRODUCT_MODULE
       (ASSUME `FINITE(X:L->bool)`)]
      (ISPECL [`k:A ring`; `N:C group#(A->C->C)`; `X:L->bool`]
        MODULE_MONOMORPHISM_TENSOR_FREE_MODULE)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mono") THEN
    MP_TAC(REWRITE_RULE[free_module; MATCH_MP SUM_MODULE_EQ_PRODUCT_MODULE
       (ASSUME `FINITE(X:L->bool)`)]
      (ISPECL [`k:A ring`; `N:C group#(A->C->C)`; `X:L->bool`]
        MODULE_BILINEAR_FREE_MODULE_SUM_MODULE)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "bil") THEN
    SUBGOAL_THEN `module k (product_module (X:L->bool) (\p. ring_module(k:A
        ring)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `module k (product_module (X:L->bool) (\p. N:C
        group#(A->C->C)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `product_module (X:L->bool) (\p. ring_module(k:A
        ring))`;
                   `N:C group#(A->C->C)`] MODULE_ISOMORPHISM_TENSOR_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "swap") THEN
    W(fun (asl,w) ->
      let mono = concl(snd(find (fun (l,_) -> l = "mono") asl))
      and swap = concl(snd(find (fun (l,_) -> l = "swap") asl)) in
      let t2 = rand mono and t1 = rand swap in
      EXISTS_TAC (list_mk_icomb "o" [t2; t1]) THEN
      ABBREV_TAC (mk_eq(mk_var("t1",type_of t1),t1)) THEN
      ABBREV_TAC (mk_eq(mk_var("t2",type_of t2),t2)))) THEN
    (SUBGOAL_THEN `(!x. x IN group_carrier(FST(N:C group#(A->C->C))) ==> SND N
        (ring_1 k) x = x) /\
      (!x. x IN group_carrier(FST N) ==> SND N (ring_0 k) x = group_id(FST N))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[MODULE_1_SMUL_GEN];
        MP_TAC(ISPECL [`k:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C
            group#(A->C->C))`]
          MODULE_0_SMUL) THEN ASM_REWRITE_TAC[PAIR]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `N:C group#(A->C->C)`;
                   `product_module (X:L->bool) (\i. ring_module(k:A ring))`;
                   `product_module (X:L->bool) (\i. N:C group#(A->C->C))`;
                   `\x:C y:L->A. RESTRICTION (X:L->bool) (\i. SND (N:C
                       group#(A->C->C)) (y i) x)`]
      TENSOR_LIFT_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h2") (LABEL_TAC "v2")) THEN
    MP_TAC(ISPECL [`k:A ring`; `product_module (X:L->bool) (\p. ring_module(k:A
        ring))`;
                   `N:C group#(A->C->C)`;
                   `tensor_module k (N:C group#(A->C->C),product_module
                       (X:L->bool) (\p. ring_module(k:A ring)))`;
                   `\x:L->A y:C. module_tensor k (N:C
                       group#(A->C->C),product_module (X:L->bool) (\p.
                       ring_module(k:A ring))) y x`]
      TENSOR_LIFT_GEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
      MP_TAC(ISPECL [`k:A ring`; `N:C group#(A->C->C)`;
                     `product_module (X:L->bool) (\p. ring_module(k:A ring))`;
                     `tensor_module k (N:C group#(A->C->C),product_module
                         (X:L->bool) (\p. ring_module(k:A ring)))`;
                     `module_tensor k (N:C group#(A->C->C),product_module
                         (X:L->bool) (\p. ring_module(k:A ring)))`]
        MODULE_BILINEAR_SWAP) THEN
      ASM_SIMP_TAC[MODULE_BILINEAR_MODULE_TENSOR];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "v1"))) THEN
    CONJ_TAC THENL
     [(SUBGOAL_THEN
     `group_module k G (product_module (X:L->bool) (\p. ring_module(k:A ring)))
        (\g u. RESTRICTION X (\p. u(a (group_inv G g) p))) /\
      group_module k G (product_module X (\p. N:C group#(A->C->C)))
        (\g v. RESTRICTION X (\p. (actN:K->C->C) g (v(a (group_inv G g) p))))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `G:K group`; `X:L->bool`; `a:K->L->L`;
                       `ring_module(k:A ring)`; `\g:K x:A. x`]
          GROUP_MODULE_PERMUTATION_MODULE) THEN
        ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; MODULE_RING_MODULE];
        MATCH_MP_TAC GROUP_MODULE_PERMUTATION_MODULE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                   `product_module (X:L->bool) (\p. ring_module(k:A ring))`;
                   `N:C group#(A->C->C)`;
                   `\g u. RESTRICTION (X:L->bool) (\p. (u:L->A)(a (group_inv
                       (G:K group) g) p))`;
                   `actN:K->C->C`] GROUP_MODULE_TENSOR_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [group_module_homomorphism] THEN
    USE_THEN "h1" (fun h1 -> USE_THEN "h2" (fun h2 ->
      let hc = MATCH_MP MODULE_HOMOMORPHISM_COMPOSE (CONJ h1 h2) in
      REWRITE_TAC[hc] THEN ASSUME_TAC hc)) THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN X_GEN_TAC `g:K` THEN
        DISCH_TAC) THEN
      (SUBGOAL_THEN
     `module_homomorphism k (product_module (X:L->bool) (\p. ring_module(k:A
         ring)),product_module X (\p. ring_module k))
        (\u. RESTRICTION X (\p. u(a (group_inv G g) p))) /\
      module_homomorphism k (N,N) ((actN:K->C->C) g) /\
      module_homomorphism k (product_module X (\p. N:C
          group#(A->C->C)),product_module X (\p. N))
        (\v. RESTRICTION X (\p. (actN:K->C->C) g (v(a (group_inv G g) p))))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `g:K`
          (CONJUNCT2(CONJUNCT2(GEN_REWRITE_RULE I [group_module] th)))) THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
      ASM_MESON_TAC[group_module];
      ALL_TAC]) THEN
      (MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`k:A ring`; `FST(product_module (X:L->bool) (\p. ring_module(k:A ring)))`;
      `SND(product_module (X:L->bool) (\p. ring_module(k:A ring)))`;
      `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `FST(product_module (X:L->bool) (\p. N:C group#(A->C->C)))`;
      `SND(product_module (X:L->bool) (\p. N:C group#(A->C->C)))`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ)) THEN
    ASM_REWRITE_TAC[]) THEN
      (FIRST_ASSUM(fun th ->
      let th1 = GEN_REWRITE_RULE I [group_module] th in
      let c3 = CONJUNCT2(CONJUNCT2 th1) in
      if has_const "tensor_module" (concl th)
      then LABEL_TAC "tmm" (BETA_RULE(MP (SPEC `g:K` c3) (ASSUME `(g:K) IN
          group_carrier G`)))
      else failwith "no") THEN
    USE_THEN "h1" (fun h1 -> USE_THEN "h2" (fun h2 ->
      LABEL_TAC "hc" (MATCH_MP MODULE_HOMOMORPHISM_COMPOSE (CONJ h1 h2)))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "tmm" (fun tm -> USE_THEN "hc" (fun hc ->
        MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_COMPOSE (CONJ tm hc)))) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN ACCEPT_TAC;
      FIRST_ASSUM(fun aq ->
        if is_mh (concl aq) && has_const "RESTRICTION" (concl aq) &&
           not (has_const "tensor_module" (concl aq)) &&
           can (find_term ((=) `actN:K->C->C`)) (concl aq)
        then USE_THEN "hc" (fun hc -> MP_TAC(MATCH_MP
            MODULE_HOMOMORPHISM_COMPOSE (CONJ hc aq)))
        else failwith "no") THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN ACCEPT_TAC;
      ALL_TAC]) THEN
      (MAP_EVERY X_GEN_TAC [`x:L->A`; `y:C`] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun aP ->
      if is_mh (concl aP) && has_const "RESTRICTION" (concl aP) &&
         not (has_const "tensor_module" (concl aP)) &&
         not (can (find_term ((=) `actN:K->C->C`)) (concl aP))
      then LABEL_TAC "aP" aP else failwith "no") THEN
    FIRST_ASSUM(fun aN ->
      if is_mh (concl aN) && not (has_const "RESTRICTION" (concl aN)) && can
          (find_term ((=) `actN:K->C->C`)) (concl aN) then LABEL_TAC "aN" aN
          else failwith "no") THEN
    USE_THEN "aP" (fun aP -> USE_THEN "aN" (fun aN ->
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`k:A ring`; `FST(product_module (X:L->bool) (\p. ring_module(k:A
           ring)))`;
        `SND(product_module (X:L->bool) (\p. ring_module(k:A ring)))`;
        `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
        `FST(product_module (X:L->bool) (\p. ring_module(k:A ring)))`;
        `SND(product_module (X:L->bool) (\p. ring_module(k:A ring)))`;
        `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
        rand(concl aP); rand(concl aN)] TENSOR_MODULE_MAP)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MP_TAC(SPEC `x:L->A` (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER aP)) THEN
      MP_TAC(SPEC `y:C` (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER aN)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC)) THEN
    REWRITE_TAC[o_THM] THEN
    USE_THEN "v1" (fun v1 -> ASM_SIMP_TAC[v1]) THEN
    USE_THEN "v2" (fun v2 -> ASM_SIMP_TAC[v2])) THEN
      (REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `p:L` THEN DISCH_TAC
          THEN
    SUBGOAL_THEN `(a:K->L->L) (group_inv G g) p IN X` ASSUME_TAC THENL
     [UNDISCH_TAC `group_action (G:K group) (X:L->bool) a` THEN
      REWRITE_TAC[group_action] THEN ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(x:L->A) ((a:K->L->L) (group_inv G g) p) IN ring_carrier k`
        ASSUME_TAC THENL
     [UNDISCH_TAC `(x:L->A) IN group_carrier(FST(product_module (X:L->bool) (\p.
         ring_module(k:A ring))))` THEN
      REWRITE_TAC[product_module; FST; PRODUCT_GROUP; cartesian_product;
          IN_ELIM_THM;
                  ring_module; RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "aN" (fun aN -> MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I
        [MODULE_HOMOMORPHISM_GEN] aN))) THEN
    ASM_SIMP_TAC[]);
      (REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
    USE_THEN "swap" (STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_ISOMORPHISM_GEN;
        GROUP_ISOMORPHISM]) THEN
    USE_THEN "mono" (STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_MONOMORPHISM_GEN])
        THEN
    USE_THEN "h1" (fun h1 -> USE_THEN "h2" (fun h2 ->
      ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_COMPOSE (CONJ h1 h2)))) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_SMT_TAC[MODULE_HOMOMORPHISM_GEN];
      ALL_TAC;
      REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "h1" (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SMT_TAC[]]) THEN
      (REWRITE_TAC[IMAGE_o] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "h2" (fun h2 -> MESON_TAC[MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
          h2]);
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `v:L->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_sum (FST(product_module (X:L->bool) (\i. N:C group#(A->C->C)))) X
        (\j. RESTRICTION X (\l. if l = j then (v:L->C) j else group_id(FST N)))
            = v`
    (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THENL
     [REWRITE_TAC[product_module; FST] THEN
      MP_TAC(ISPECL [`X:L->bool`; `\i:L. FST(N:C group#(A->C->C))`; `v:L->C`]
        GROUP_SUM_SUM_GROUP_INJECTIONS) THEN
      ASM_SIMP_TAC[SUM_GROUP_EQ_PRODUCT_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C
          group#(A->C->C))`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(v:L->C) IN group_carrier(FST(product_module (X:L->bool) (\p.
          N:C group#(A->C->C))))` THEN
      REWRITE_TAC[product_module; FST];
      ALL_TAC]) THEN
      (W(fun (asl,w) ->
      let s = rand w in
      let y = genvar (type_of (lhand w)) in
      MATCH_MP_TAC(BETA_RULE(ISPEC (mk_abs(y, list_mk_icomb "IN" [y; s]))
          GROUP_SUM_CLOSED))) THEN
    USE_THEN "h2" (fun h2 ->
      let gh = CONJUNCT1(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] h2) in
      let idth = MATCH_MP GROUP_HOMOMORPHISM_OF_ID gh in
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC (rand(lhs(concl idth))) THEN
        REWRITE_TAC[idth; GROUP_ID];
        MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL gh) THEN
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[GROUP_MUL];
        ALL_TAC])) THEN
      (X_GEN_TAC `i:L` THEN BETA_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_IMAGE]
          THEN
    SUBGOAL_THEN
     `RESTRICTION (X:L->bool) (\l. if l = i then ring_1 k else ring_0 (k:A
         ring)) IN
        group_carrier(FST(product_module X (\i. ring_module k))) /\
      (v:L->C) i IN group_carrier(FST(N:C group#(A->C->C)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[product_module; FST; PRODUCT_GROUP;
           RESTRICTION_IN_CARTESIAN_PRODUCT;
                    ring_module; RING_ADDITIVE_GROUP] THEN
        GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        UNDISCH_TAC `(v:L->C) IN group_carrier(FST(product_module (X:L->bool)
            (\p. N:C group#(A->C->C))))` THEN
        REWRITE_TAC[product_module; FST; PRODUCT_GROUP; cartesian_product;
            IN_ELIM_THM] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `module_tensor k (N:C group#(A->C->C), product_module (X:L->bool)
        (\i. ring_module (k:A ring)))
                  ((v:L->C) i) (RESTRICTION X (\l. if l = i then ring_1 k else
                      ring_0 k))` THEN
    CONJ_TAC THENL
     [USE_THEN "v2" (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `l:L` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C
          group#(A->C->C))`;
                     `FST(product_module (X:L->bool) (\i. ring_module (k:A
                         ring)))`;
                     `SND(product_module (X:L->bool) (\i. ring_module (k:A
                         ring)))`]
        MODULE_TENSOR_BILINEAR) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]])]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_INVARIANTS_DIMENSION_ISOMORPHIC THEN
  MP_TAC(ISPECL [`r:A ring`; `H:K group`; `Y:P->bool`; `a:K->P->P`;
                 `(V:B group,e:A->B->B)`; `actN:K->B->B`] e3_g1a) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `H:K group`;
                   `product_module (Y:P->bool) (\v. ring_module(r:A ring))`;
                   `(V:B group,e:A->B->B)`;
                   `\g:K z:P->A. RESTRICTION (Y:P->bool) (\v. z (a (group_inv H
                       g) v))`;
                   `actN:K->B->B`] GROUP_MODULE_TENSOR_MODULE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `H:K group`; `Y:P->bool`; `a:K->P->P`;
                   `ring_module(r:A ring)`; `\g:K x:A. x`]
      GROUP_MODULE_PERMUTATION_MODULE) THEN
    ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; MODULE_RING_MODULE];
    MATCH_MP_TAC GROUP_MODULE_PERMUTATION_MODULE THEN ASM_REWRITE_TAC[]]);;

let GALOIS_GROUP_INFINITE_PLACES_COMPLEX_CONJUGATION = prove
 (`!(k:A ring) (ff:A->bool) (iota0:A->complex) (cb:A->A).
     field k /\ ring_monomorphism(k,complex_ring) iota0 /\
     ff IN finite_galois_subfields(subfield_generated k {},k) I /\
     cb IN group_carrier(galois_group(subfield_generated k {},
                                      subfield_generated k ff) I) /\
     (!x. x IN ff ==> iota0(cb x) = cnj(iota0 x))
     ==> group_mul (galois_group(subfield_generated k {},
                                 subfield_generated k ff) I) cb cb =
         group_id (galois_group(subfield_generated k {},
                                subfield_generated k ff) I) /\
         (\x. norm(RESTRICTION ff iota0 x)) IN
         infinite_places(subfield_generated k ff) /\
         (!s. s IN group_carrier(galois_group(subfield_generated k {},
                                              subfield_generated k ff) I)
              ==> (\x. norm(RESTRICTION ff iota0 x)) o inverse s IN
                  infinite_places(subfield_generated k ff)) /\
         (!y. y IN infinite_places(subfield_generated k ff)
              ==> ?s. s IN group_carrier
                            (galois_group(subfield_generated k {},
                                          subfield_generated k ff) I) /\
                      (\x. norm(RESTRICTION ff iota0 x)) o inverse s = y) /\
         (!s t. s IN group_carrier(galois_group(subfield_generated k {},
                                                subfield_generated k ff) I) /\
                t IN group_carrier(galois_group(subfield_generated k {},
                                                subfield_generated k ff) I)
                ==> ((\x. norm(RESTRICTION ff iota0 x)) o inverse s =
                     (\x. norm(RESTRICTION ff iota0 x)) o inverse t <=>
                     t = s \/
                     t = group_mul (galois_group(subfield_generated k {},
                                                 subfield_generated k ff) I)
                           s cb)) /\
         (!d s. d IN group_carrier(galois_group(subfield_generated k {},
                                                subfield_generated k ff) I) /\
                s IN group_carrier(galois_group(subfield_generated k {},
                                                subfield_generated k ff) I)
                ==> (\x. norm(RESTRICTION ff iota0 x)) o
                    inverse(group_mul (galois_group(subfield_generated k
                        {},
                                                    subfield_generated k ff) I)
                              d s) =
                    ((\x. norm(RESTRICTION ff iota0 x)) o inverse s) o inverse
                        d) /\
         (!z n. z IN ff /\ ~(n = 0) /\ ring_pow k z n = ring_1 k
                ==> cb z = ring_inv k z)`,
  let e3_invcomp = prove
   (`!(s:A->A) t (S:A->bool) (w:A->real).
          s permutes S /\ t permutes S
          ==> (w o inverse s = w o inverse t <=> w o (inverse s o t) = w)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES o
      check (fun th -> rand(concl th) = `S:A->bool` &&
                       rand(rator(concl th)) = `t:A->A`)) THEN
    EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:A` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `(t:A->A) x`) THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `inverse(t:A->A) x`) THEN ASM_REWRITE_TAC[]])
          in
  let e3_invo = prove
   (`!(s:A->A) (S:A->bool) (t:A->A) (v:A->A).
          s permutes S ==> (inverse s o t = v <=> t = s o v)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES_o) THEN
    EQ_TAC THENL [DISCH_THEN(SUBST1_TAC o SYM); DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[o_ASSOC; I_O_ID]) in
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated k (ff:A->bool)) = ff` ASSUME_TAC
      THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `field(subfield_generated k (ff:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(ff:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(subfield_generated k {},
                                        subfield_generated k ff) I)
        ==> (f:A->A) permutes ff`
  (LABEL_TAC "perm") THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cb:A->A) permutes ff` ASSUME_TAC THENL
   [USE_THEN "perm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (iota0:A->complex)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
          (iota0:A->complex) x = iota0 y ==> x = y`
  (LABEL_TAC "inj") THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION ff (iota0:A->complex) IN
    complex_embeddings(subfield_generated k ff)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL]
       THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `iota0:A->complex` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. norm(RESTRICTION ff (iota0:A->complex) x)) IN
    infinite_places(subfield_generated k ff)`
  ASSUME_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION ff (iota0:A->complex)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`;
                 `subfield_generated k (ff:A->bool)`; `I:A->A`]
    GALOIS_GROUP_ACTION_INFINITE_PLACES) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[group_action] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "act1")
    (CONJUNCTS_THEN2 (LABEL_TAC "act2") (LABEL_TAC "act3"))) THEN
  REPEAT CONJ_TAC) THENL
  [(REWRITE_TAC[GALOIS_GROUP; FUN_EQ_THM; o_THM; I_THM] THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ff` THENL
   [SUBGOAL_THEN `(cb:A->A) x IN ff /\ cb(cb x) IN ff` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]; ASM_SIMP_TAC[CNJ_CNJ]];
    ASM_SMT_TAC[permutes]]);
   (ASM_REWRITE_TAC[]);
   (X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  USE_THEN "act1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);
   (X_GEN_TAC `y:A->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`;
                 `subfield_generated k (ff:A->bool)`; `I:A->A`;
                 `\x. norm(RESTRICTION ff (iota0:A->complex) x)`; `y:A->real`]
    GALOIS_GROUP_TRANSITIVE_INFINITE_PLACES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; I_THM] THEN
    UNDISCH_TAC `(y:A->real) IN infinite_places(subfield_generated k ff)` THEN
    REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->complex`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier(subfield_generated k {})
          ==> (g:A->complex) x = RESTRICTION ff iota0 x`
    (fun th -> SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`g:A->complex`; `RESTRICTION ff (iota0:A->complex)`;
                   `subfield_generated k (ff:A->bool)`; `complex_ring`;
                   `{}:A->bool`]
      RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    MESON_TAC[]]);
   (SUBGOAL_THEN
   `!u. u IN group_carrier(galois_group(subfield_generated k {},
                                        subfield_generated k ff) I)
        ==> ((\x. norm(RESTRICTION ff (iota0:A->complex) x)) o u =
             (\x. norm(RESTRICTION ff iota0 x)) <=>
             u = I \/ u = cb)`
  (LABEL_TAC "stab") THENL
   [X_GEN_TAC `u:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:A->A) permutes ff` ASSUME_TAC THENL
     [USE_THEN "perm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `subfield_generated k (ff:A->bool)`;
                   `\x. norm(RESTRICTION ff (iota0:A->complex) x)`; `u:A->A`]
      IN_INFINITE_DECOMPOSITION_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`;
                   `subfield_generated k (ff:A->bool)`; `I:A->A`;
                   `RESTRICTION ff (iota0:A->complex)`; `u:A->A`]
      INFINITE_DECOMPOSITION_GROUP_EMBEDDING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN AP_TERM_TAC THEN
    EQ_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN ff` THENL
       [SUBGOAL_THEN `(u:A->A) x IN ff /\ (cb:A->A) x IN ff` STRIP_ASSUME_TAC
        THENL [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
        USE_THEN "inj" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o GEN_REWRITE_RULE I [FUN_EQ_THM] o
          check (fun th -> is_eq(concl th) &&
                           can (find_term ((=) `cnj`)) (concl th))) THEN
        ASM_SIMP_TAC[RESTRICTION; o_THM];
        ASM_SMT_TAC[permutes]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM]
          THEN
      X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ff` THEN ASM_REWRITE_TAC[]
          THEN
      SUBGOAL_THEN `(cb:A->A) x IN ff` ASSUME_TAC THENL
       [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:A->A`; `t:A->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->A) permutes ff /\ (t:A->A) permutes ff`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "perm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GALOIS_GROUP] THEN
  MP_TAC(ISPECL [`s:A->A`; `t:A->A`; `ff:A->bool`;
                 `\x. norm(RESTRICTION ff (iota0:A->complex) x)`] e3_invcomp)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "stab" (MP_TAC o SPEC `inverse(s:A->A) o (t:A->A)`) THEN ANTS_TAC
      THENL
   [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_SIMP_TAC[GALOIS_GROUP_INVERSE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MATCH_MP e3_invo (ASSUME `(s:A->A) permutes ff`); I_O_ID]);
   (REPEAT STRIP_TAC THEN USE_THEN "act3" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);
   (MAP_EVERY X_GEN_TAC [`z:A`; `n:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(cb:A->A) z IN ff` ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier k /\ (cb:A->A) z IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(iota0:A->complex)(ring_1 k) = Cx(&1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `iota0:A->complex`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm((iota0:A->complex) z) = &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(iota0:A->complex) z pow n = Cx(&1)` MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `iota0:A->complex`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z:A`; `n:num`]) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_POW] THEN MESON_TAC[];
      DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
      REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      ASM_REWRITE_TAC[REAL_POW_EQ_1; REAL_ABS_NORM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k ((cb:A->A) z) z = ring_1 k` ASSUME_TAC THENL
   [USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `iota0:A->complex`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_CNJ] THEN
    REWRITE_TAC[COMPLEX_POW_ONE];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_LINV_UNIQUE THEN
  ASM_REWRITE_TAC[])]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FIXED_FIELD_LEVEL = prove
 (`!(k:A ring) (S:(A->bool)->bool) (ff:A->bool) D.
  ring_char k = 0 /\ algebraically_closed_field k /\
      galois_extension(subfield_generated (k:A ring) {},k) I /\
  ff IN finite_galois_subfields(subfield_generated (k:A ring) {},k) I
      /\ ff SUBSET maximal_unramified_outside (subfield_generated (k:A ring)
          {},k) I (S:(A->bool)->bool) /\
  D subgroup_of galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) ff) I
  ==> (fixed_field (subfield_generated (k:A ring) ff) D) subfield_of k /\
      (fixed_field (subfield_generated (k:A ring) ff) D) SUBSET ff /\
      number_field(subfield_generated k (fixed_field (subfield_generated (k:A
          ring) ff) D)) /\
      ff IN finite_galois_subfields(subfield_generated k (fixed_field
          (subfield_generated (k:A ring) ff) D),k) I /\
      group_carrier(galois_group(subfield_generated (k:A ring) (fixed_field
          (subfield_generated (k:A ring) ff) D),subfield_generated (k:A ring)
              ff) I) = D /\
      {g | g IN group_carrier(galois_group(subfield_generated (k:A ring)
          {},subfield_generated k (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I) /\ (\x. if x IN ff then g x else x)
                      IN D} =
      group_carrier(galois_group(subfield_generated (k:A ring) (fixed_field
          (subfield_generated (k:A ring) ff) D),subfield_generated k
              (maximal_unramified_outside (subfield_generated (k:A ring)
                  {},k) I (S:(A->bool)->bool))) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IMAGE_I] o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> try rand(rator(concl th)) = `ff:A->bool` &&
        fst(dest_const(rator(rator(concl th)))) = "IN"
                     with Failure _ -> false)) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (k:A ring) ff) = ff`
      (LABEL_TAC "cf") THENL
   [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN FIRST_ASSUM
       ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
      `subfield_generated (k:A ring) ff`; `D:(A->A)->bool`]
          GALOIS_GROUP_FIXED_FIELD) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ksub") (CONJUNCTS_THEN2 (LABEL_TAC
      "kq0") (LABEL_TAC "gal"))) THEN
  SUBGOAL_THEN `(fixed_field (subfield_generated (k:A ring) ff) D) SUBSET ff`
      (LABEL_TAC "kf") THENL
   [USE_THEN "cf" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
       REWRITE_TAC[FIXED_FIELD_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(fixed_field (subfield_generated (k:A ring) ff) D) subfield_of
      k` (LABEL_TAC "kk") THENL
   [USE_THEN "ksub" (MP_TAC o GEN_REWRITE_RULE I
       [SUBFIELD_OF_SUBFIELD_GENERATED_EQ]) THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `subfield_generated (subfield_generated (k:A ring) ff)
      (fixed_field (subfield_generated (k:A ring) ff) D) = subfield_generated
          k (fixed_field (subfield_generated (k:A ring) ff) D)` (LABEL_TAC
              "sgk") THENL
   [MP_TAC(ISPECL [`k:A ring`; `ff:A->bool`; `fixed_field (subfield_generated
       (k:A ring) ff) D`] SUBFIELD_GENERATED_SUBFIELD_GENERATED) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
        SUBST1_TAC] THEN
    AP_TERM_TAC THEN USE_THEN "kf" (fun th -> REWRITE_TAC[SET_RULE
        `(s:A->bool) SUBSET t ==> t INTER s = s`] THEN
      MP_TAC th) THEN SET_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "sgk" (fun th -> RULE_ASSUM_TAC(PURE_REWRITE_RULE[th]) THEN
      LABEL_TAC "sgk" th) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
      `subfield_generated (k:A ring) ff`; `fixed_field (subfield_generated
          (k:A ring) ff) D`] FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IMAGE_I]; USE_THEN "sgk" (fun th ->
      PURE_REWRITE_TAC[th]) THEN STRIP_TAC] THEN
  SUBGOAL_THEN `number_field(subfield_generated (k:A ring) (fixed_field
      (subfield_generated (k:A ring) ff) D))` (LABEL_TAC "nfk") THENL
   [MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`subfield_generated (k:A ring) {}`;
        `I:A->A`] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ff IN finite_galois_subfields(subfield_generated (k:A ring)
      (fixed_field (subfield_generated (k:A ring) ff) D),k) I` (LABEL_TAC
          "fgk") THENL
   [REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS; IMAGE_I] THEN
    USE_THEN "kk" (fun th -> REWRITE_TAC[MATCH_MP
        CARRIER_SUBFIELD_GENERATED_SUBFIELD th]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`I:A->A`; `I:A->A`; `subfield_generated (k:A ring)
        {}`; `subfield_generated (k:A ring) (fixed_field
            (subfield_generated (k:A ring) ff) D)`; `subfield_generated (k:A
                ring) ff`]
      GALOIS_EXTENSION_INTERMEDIATE) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; I_O_ID]; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "kk" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "kf" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "nfk" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "fgk" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "gal" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `fixed_field
      (subfield_generated (k:A ring) ff) D`; `ff:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o hd o filter (fun th -> try
      fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"
                                             with Failure _ -> false) o
        CONJUNCTS) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      CONJUNCT1 o
    GEN_REWRITE_RULE I [group_epimorphism]) THEN
  USE_THEN "gal" (fun th -> REWRITE_TAC[th; SUBSET; FORALL_IN_IMAGE]) THEN
  DISCH_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `g:A->A` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC `(\x. if x IN ff then (g:A->A) x else x) IN D` THEN
    USE_THEN "gal" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM
        th]) THEN
    UNDISCH_TAC `(g:A->A) IN group_carrier(galois_group(subfield_generated
        (k:A ring) {},subfield_generated k (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool))) I)` THEN
    USE_THEN "kk" (fun th -> REWRITE_TAC[IN_GALOIS_GROUP; I_THM; MATCH_MP
        CARRIER_SUBFIELD_GENERATED_SUBFIELD th]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "kf" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_TAC THEN MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN fixed_field (subfield_generated (k:A ring) ff) D`
        THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(g:A->A) IN group_carrier(galois_group(subfield_generated
         (k:A ring) (fixed_field (subfield_generated (k:A ring) ff)
             D),subfield_generated k (maximal_unramified_outside
                 (subfield_generated (k:A ring) {},k) I
                     (S:(A->bool)->bool))) I)` THEN
      USE_THEN "kk" (fun th -> REWRITE_TAC[IN_GALOIS_GROUP; I_THM; MATCH_MP
          CARRIER_SUBFIELD_GENERATED_SUBFIELD th]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      USE_THEN "kq0" (fun th -> MATCH_MP_TAC(REWRITE_RULE[SUBSET] th)) THEN
          FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_REAL_PLACE = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (ff:A->bool) (D:(A->A)->bool) (V:B group)
     (e:int->B->B)
    (act:(A->A)->B->B) (iota0:A->complex) (c:A->A).
    prime p /\
    ~(p = 2) /\
    ring_char k = 0 /\
    algebraically_closed_field k /\
    galois_extension (subfield_generated k {},k) I /\
    ff IN finite_galois_subfields (subfield_generated k {},k) I /\
    ff SUBSET
    maximal_unramified_outside (subfield_generated k {},k) I S /\
    {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} SUBSET ff /\
    D subgroup_of
    galois_group (subfield_generated k {},subfield_generated k ff) I /\
    group_module (integer_mod_ring p)
    (galois_group (subfield_generated k {},subfield_generated k ff)
    I)
    (V,e)
    act /\
    FINITE (group_carrier V) /\
    ring_monomorphism (k,complex_ring) iota0 /\
    c IN
    group_carrier
    (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I) /\
    (forall x.
         x IN
         maximal_unramified_outside (subfield_generated k {},k) I S
         ==> iota0 (c x) = cnj (iota0 x))
    ==> (&(module_dimension (integer_mod_ring p)
         (group_coinduced
          (galois_group
           (subfield_generated k {},subfield_generated k ff)
          I)
          D
          (V,e)
         act)):int) -
        &(module_dimension (integer_mod_ring p)
         (subgroup_generated
          (FST
          (group_coinduced
           (galois_group
            (subfield_generated k {},subfield_generated k ff)
           I)
           D
           (V,e)
          act))
          (group_invariants
           (subgroup_generated
            (galois_group
             (subfield_generated k {},
              subfield_generated k
              (maximal_unramified_outside (subfield_generated k {},k)
               I
              S))
            I)
           {c})
           (group_coinduced
            (galois_group
             (subfield_generated k {},subfield_generated k ff)
            I)
            D
            (V,e)
           act)
          (\s.
               group_coinduced_action
               (galois_group
                (subfield_generated k {},subfield_generated k ff)
               I)
               (\x. if x IN ff then s x else x))),
          SND
          (group_coinduced
           (galois_group
            (subfield_generated k {},subfield_generated k ff)
           I)
           D
           (V,e)
          act))) =
        &(module_dimension (integer_mod_ring p)
         (subgroup_generated
          (FST
          (tensor_module (integer_mod_ring p)
          (product_module (infinite_places (subfield_generated k ff))
           (\v. ring_module (integer_mod_ring p)),
           V,
           e)))
          (group_invariants
           (galois_group
            (subfield_generated k (fixed_field (subfield_generated k ff) D),
             subfield_generated k ff)
           I)
           (tensor_module (integer_mod_ring p)
           (product_module (infinite_places (subfield_generated k ff))
            (\v. ring_module (integer_mod_ring p)),
            V,
            e))
          (\g.
               tensor_module_map (integer_mod_ring p)
               (product_module (infinite_places (subfield_generated k ff))
                (\v. ring_module (integer_mod_ring p)),
                V,
                e)
               (product_module (infinite_places (subfield_generated k ff))
                (\v. ring_module (integer_mod_ring p)),
                V,
                e)
               (\z.
                    RESTRICTION (infinite_places (subfield_generated k ff))
                    (\v.
                         z
                         (v o
                          inverse
                          (group_inv
                           (galois_group
                            (subfield_generated k
                             (fixed_field (subfield_generated k ff) D),
                             subfield_generated k ff)
                           I)
                          g))))
               (\v.
                    e
                    (ring_inv (integer_mod_ring p)
                    (ring_of_int (integer_mod_ring p)
                    (cyclotomic_character (subfield_generated k ff) p g)))
                    (act g v)))),
          SND
          (tensor_module (integer_mod_ring p)
          (product_module (infinite_places (subfield_generated k ff))
           (\v. ring_module (integer_mod_ring p)),
           V,
           e))))`,
  LABEL_TAC "e3tp" (INST_TYPE [`:int`,`:A`; `:A->A`,`:K`; `:A->real`,`:P`]
      GROUP_INVARIANTS_TENSOR_DIMENSION_PERMUTATION_MODULE) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `field(integer_mod_ring p) /\ ring_char(integer_mod_ring p) =
      p` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR]; ALL_TAC]
       THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IMAGE_I] o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "IN" &&
                         rand(rator(concl th)) = `ff:A->bool` with Failure _
                             -> false)) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (k:A ring) ff) = ff`
      (LABEL_TAC "cff") THENL
   [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN FIRST_ASSUM
       ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `number_field(subfield_generated (k:A ring) ff)` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`subfield_generated (k:A ring) {}`;
        `I:A->A`] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(subfield_generated (k:A
      ring) {},
                                                  subfield_generated k ff)
        I))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `ff:A->bool`;
      `D:(A->A)->bool`] GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FIXED_FIELD_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kfsub") (CONJUNCTS_THEN2 (LABEL_TAC
      "kfff")
    (CONJUNCTS_THEN2 (LABEL_TAC "kfnf") (CONJUNCTS_THEN2 (LABEL_TAC "kffgs")
    (CONJUNCTS_THEN2 (LABEL_TAC "gfk") (LABEL_TAC "pre")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`;
      `ring_carrier(subfield_generated (k:A ring) {})`;
                 `ff:A->bool`]
                     GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_LEVEL) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; NUMBER_FIELD_PRIME_SUBFIELD];
       ALL_TAC] THEN
  DISCH_THEN(MP_TAC o hd o filter (fun th -> try
      fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"
                                             with Failure _ -> false) o
        CONJUNCTS) THEN
  DISCH_THEN(LABEL_TAC "piepi") THEN
  SUBGOAL_THEN `(\x. if x IN ff then (c:A->A) x else x) IN
                group_carrier(galois_group(subfield_generated (k:A ring)
                    {},subfield_generated k ff) I)`
    ASSUME_TAC THENL
   [USE_THEN "piepi" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
       [group_epimorphism]) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `c:A->A` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `ff:A->bool`; `iota0:A->complex`;
                `\x. if x IN ff then (c:A->A) x else x`]
    GALOIS_GROUP_INFINITE_PLACES_COMPLEX_CONJUGATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
       ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cbinv") (CONJUNCTS_THEN2 (LABEL_TAC
      "w0in")
    (CONJUNCTS_THEN2 (LABEL_TAC "win") (CONJUNCTS_THEN2 (LABEL_TAC "wsurj")
    (CONJUNCTS_THEN2 (LABEL_TAC "weq") (CONJUNCTS_THEN2 (LABEL_TAC "wd")
        (LABEL_TAC "roots"))))))) THEN
  SUBGOAL_THEN `?z:A. z IN ff /\ ring_order (k:A ring) z = p` STRIP_ASSUME_TAC
      THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`]
       ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM] o
      check (fun th -> try rand(concl th) = `ff:A->bool` &&
                           fst(dest_const(rator(rator(concl th)))) = "SUBSET" &&
                           is_abs(rand(rand(rator(concl th)))) with Failure _
                               -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_order (k:A ring) z = p` THEN DISCH_THEN(SUBST1_TAC o
        SYM) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(subfield_generated (k:A ring) ff) /\
                ring_order (subfield_generated k ff) z = p /\
                integral_domain(subfield_generated k ff) /\ ~(p = 0)`
                    STRIP_ASSUME_TAC THENL
   [USE_THEN "cff" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; FIELD_SUBFIELD_GENERATED;
        FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `ring_order (k:A ring) z` THEN
        CONJ_TAC THENL
     [MATCH_MP_TAC RING_ORDER_SUBFIELD_GENERATED THEN USE_THEN "cff" (fun th
         -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism(galois_group(subfield_generated (k:A ring)
      {},subfield_generated k ff) I,
                   unit_group(integer_mod_ring p))
                  (\t. ring_of_int (integer_mod_ring p) (cyclotomic_character
                      (subfield_generated k ff) p t))`
    (LABEL_TAC "chihom") THENL
   [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_RING_OF_INT_HOMOMORPHISM THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int (integer_mod_ring p)
                  (cyclotomic_character (subfield_generated (k:A ring) ff) p
                      (\x. if x IN ff then c x else x)) =
                ring_neg (integer_mod_ring p) (ring_1 (integer_mod_ring p))`
                    (LABEL_TAC "chicb") THENL
   [SUBGOAL_THEN `cyclotomic_character (subfield_generated (k:A ring) ff) p
       (\x. if x IN ff then c x else x) =
                  &p - &1` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated (k:A ring) ff`; `p:num`; `z:A`; `\x.
         if x IN ff then (c:A->A) x else x`;
                     `&p - &1:int`] CYCLOTOMIC_CHARACTER_UNIQUE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [UNDISCH_TAC `(\x. if x IN ff then (c:A->A) x else x) IN
             group_carrier(galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I)` THEN
          SIMP_TAC[IN_GALOIS_GROUP];
          REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
              IN_INTEGER_MOD_RING_CARRIER] THEN
          CONJ_TAC THENL
           [DISJ2_TAC THEN UNDISCH_TAC `~(p = 0)` THEN REWRITE_TAC[GSYM
               INT_OF_NUM_EQ] THEN
            MP_TAC(SPEC `p:num` INT_POS) THEN INT_ARITH_TAC;
            MATCH_ACCEPT_TAC(INTEGER_RULE `!x:int. coprime(x - &1,x)`)]];
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      USE_THEN "roots" (MP_TAC o BETA_RULE o SPECL [`z:A`; `p:num`]) THEN
      SUBGOAL_THEN `(z:A) IN ring_carrier k /\ ring_pow k z p = ring_1 k`
          STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
         [UNDISCH_TAC `(ff:A->bool) subfield_of (k:A ring)` THEN
          DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
              REWRITE_TAC[SUBSET] THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `ring_order (k:A ring) z = p` THEN DISCH_THEN(SUBST1_TAC o
            SYM) THEN
        MATCH_MP_TAC RING_POW_RING_ORDER THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN
      SUBGOAL_THEN `num_of_int(&p - &1) = p - 1` SUBST1_TAC THENL
       [ASM_SIMP_TAC[INT_OF_NUM_SUB; LE_1; NUM_OF_INT_OF_NUM]; ALL_TAC] THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
      FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> concl th = `ring_pow (k:A ring) z p = ring_1 k`)) THEN
      SUBGOAL_THEN `p = SUC(p - 1)` (fun th -> GEN_REWRITE_TAC (RAND_CONV o
          RAND_CONV) [th]) THENL
       [UNDISCH_TAC `~(p = 0)` THEN ARITH_TAC; REWRITE_TAC[ring_pow]];
      REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
      SUBGOAL_THEN `ring_of_num (integer_mod_ring p) p = ring_0
          (integer_mod_ring p)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
      SIMP_TAC[RING_SUB_LZERO; RING_1]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
      `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`;
                 `D:(A->A)->bool`; `\x. if x IN ff then (c:A->A) x else x`;
                     `V:B group`; `e:int->B->B`;
                 `act:(A->A)->B->B`;
                 `\t. ring_of_int (integer_mod_ring p) (cyclotomic_character
                     (subfield_generated (k:A ring) ff) p t)`]
       GROUP_COINDUCED_INVOLUTION_TWIST_DIMENSION)) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tw")] THEN
  SUBGOAL_THEN `group_module (integer_mod_ring p) (subgroup_generated
      (galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I) D) (V:B group,e:int->B->B)
                 (\g x. e (ring_inv (integer_mod_ring p) (ring_of_int
                     (integer_mod_ring p) (cyclotomic_character
                         (subfield_generated k ff) p g))) ((act:(A->A)->B->B)
                             g x))` (LABEL_TAC "twm") THENL
   [MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN
   MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`; `(V:B group,e:int->B->B)`;
               `act:(A->A)->B->B`; `\t. ring_of_int (integer_mod_ring p)
                   (cyclotomic_character (subfield_generated (k:A ring) ff) p
                       t)`] GROUP_MODULE_INVERSE_CHARACTER_TWIST)) THEN
   ASM_REWRITE_TAC[SND];
   ALL_TAC] THEN
  SUBGOAL_THEN `group_action (subgroup_generated
      (galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I) D)
              (infinite_places(subfield_generated k ff)) (\f w:A->real. w o
                  inverse f)` (LABEL_TAC "act0") THENL
   [MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN
       REWRITE_TAC[GALOIS_GROUP_ACTION_INFINITE_PLACES];
   ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
      `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`;
   `D:(A->A)->bool`; `\x. if x IN ff then (c:A->A) x else x`; `V:B group`;
       `e:int->B->B`;
   `\g x. (e:int->B->B) (ring_inv (integer_mod_ring p) (ring_of_int
       (integer_mod_ring p) (cyclotomic_character (subfield_generated (k:A
           ring) ff) p g))) ((act:(A->A)->B->B) g x)`;
   `infinite_places(subfield_generated (k:A ring) ff)`; `\f:A->A w:A->real. w
       o inverse f`;
   `\s:A->A. (\x. norm(RESTRICTION ff (iota0:A->complex) x)) o inverse s`]
       GROUP_COINDUCED_INVOLUTION_PERMUTATION_DIMENSION)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "wd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
     UNDISCH_TAC `(D:(A->A)->bool) subgroup_of galois_group(subfield_generated
         (k:A ring) {},subfield_generated k ff) I` THEN
     DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
         REWRITE_TAC[SUBSET] THEN
     DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "fs")] THEN
  SUBGOAL_THEN `group_module (integer_mod_ring p)
    (galois_group(subfield_generated (k:A ring) {},subfield_generated
        k (maximal_unramified_outside (subfield_generated k {},k) I
            (S:(A->bool)->bool))) I)
    (group_coinduced (galois_group(subfield_generated k {},subfield_generated k ff) I) D (V:B group,e:int->B->B)
            (act:(A->A)->B->B))
    (\s. group_coinduced_action (galois_group(subfield_generated k {},subfield_generated k ff) I) (\x. if x IN ff then s x else x))`
   (LABEL_TAC "xmod") THENL
   [MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`;
      `galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
              (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
      `group_coinduced (galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I) D (V:B group,e:int->B->B)
              (act:(A->A)->B->B)`;
      `group_coinduced_action (galois_group(subfield_generated (k:A ring)
          {},subfield_generated k ff)
              I):(A->A)->((A->A)->B)->((A->A)->B)`;
      `\f:A->A x:A. if x IN ff then f x else x`] GROUP_MODULE_PULLBACK)) THEN
   DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
    [MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN
        ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED];
     USE_THEN "piepi" (ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
         [group_epimorphism])];
   ALL_TAC] THEN
  SUBGOAL_THEN `group_invariants
     (subgroup_generated (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
             (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
                 {c:A->A})
     (group_coinduced (galois_group(subfield_generated k {},subfield_generated k ff) I) D (V:B group,e:int->B->B)
             (act:(A->A)->B->B))
     (\s. group_coinduced_action (galois_group(subfield_generated k {},subfield_generated k ff) I) (\x. if x IN ff then s x else x)) =
   {f | f IN group_carrier(FST(group_coinduced
       (galois_group(subfield_generated k {},subfield_generated k ff)
           I) D (V,e) act)) /\
        group_coinduced_action (galois_group(subfield_generated k {},subfield_generated k ff) I) (\x. if x IN ff then c x else x) f
                = f}`
   (LABEL_TAC "xc") THENL
   [REWRITE_TAC[EXTENSION; group_invariants; IN_ELIM_THM] THEN X_GEN_TAC
       `f:(A->A)->B` THEN
   ASM_CASES_TAC `(f:(A->A)->B) IN group_carrier(FST(group_coinduced
       (galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I) D (V:B group,e:int->B->B)
               (act:(A->A)->B->B)))` THEN
   ASM_REWRITE_TAC[] THEN EQ_TAC THENL
    [DISCH_THEN(MP_TAC o SPEC `c:A->A`) THEN REWRITE_TAC[] THEN DISCH_THEN
        MATCH_MP_TAC THEN
     MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM_REWRITE_TAC[SING_SUBSET;
                                                              EMPTY_SUBSET;
         IN_SING; NOT_IN_EMPTY];
     DISCH_TAC THEN
     SUBGOAL_THEN `group_carrier(subgroup_generated
         (galois_group(subfield_generated (k:A ring) {},subfield_generated k (maximal_unramified_outside
                 (subfield_generated k {},k) I (S:(A->bool)->bool)))
                     I) {c:A->A}) SUBSET
         group_stabilizer (galois_group(subfield_generated k {},subfield_generated k (maximal_unramified_outside
                 (subfield_generated k {},k) I S)) I)
           (\s. group_coinduced_action (galois_group(subfield_generated k
               {},subfield_generated k ff) I) (\x. if x IN ff then s x
                   else x)) (f:(A->A)->B)`
       MP_TAC THENL
      [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
        [REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; group_stabilizer;
                     IN_ELIM_THM] THEN
            ASM_REWRITE_TAC[];
         MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
         EXISTS_TAC `group_carrier(FST(group_coinduced
             (galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I) D (V:B group,e:int->B->B)
                     (act:(A->A)->B->B)))` THEN
         ASM_REWRITE_TAC[] THEN
         USE_THEN "xmod" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
             GEN_REWRITE_RULE I [group_module])];
       REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM] THEN MESON_TAC[]]];
   ALL_TAC] THEN
  USE_THEN "e3tp" (MP_TAC o BETA_RULE o SPECL [`integer_mod_ring p`;
    `subgroup_generated (galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I) D`;
    `infinite_places(subfield_generated (k:A ring) ff)`; `\f:A->A w:A->real. w
        o inverse f`; `V:B group`; `e:int->B->B`;
    `\g x. (e:int->B->B) (ring_inv (integer_mod_ring p) (ring_of_int
        (integer_mod_ring p) (cyclotomic_character (subfield_generated (k:A
            ring) ff) p g))) ((act:(A->A)->B->B) g x)`]) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; DISCH_THEN(LABEL_TAC
       "tp")] THEN
  SUBGOAL_THEN `subgroup_generated (galois_group(subfield_generated (k:A ring)
      {},subfield_generated k ff) I) D =
                galois_group(subfield_generated k (fixed_field
                    (subfield_generated k ff) D),subfield_generated k ff) I`
   (LABEL_TAC "heq") THENL
   [REWRITE_TAC[GROUPS_EQ; CONJUNCT2 SUBGROUP_GENERATED; CONJUNCT2
       GALOIS_GROUP] THEN
   USE_THEN "gfk" (fun th -> REWRITE_TAC[th]) THEN
   MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
   ALL_TAC] THEN
  USE_THEN "heq" (fun heq ->
    REMOVE_THEN "tp" (MP_TAC o REWRITE_RULE[heq; CONJUNCT2 GALOIS_GROUP]) THEN
    REMOVE_THEN "fs" (MP_TAC o REWRITE_RULE[heq; CONJUNCT2 GALOIS_GROUP]) THEN
    REMOVE_THEN "tw" MP_TAC THEN
    USE_THEN "xc" (fun xc -> REWRITE_TAC[xc]) THEN
    REWRITE_TAC[CONJUNCT2 GALOIS_GROUP]) THEN
  MATCH_ACCEPT_TAC(prove(`!a b c d e. a + b = c ==> b = d ==> e = d ==> &c -
      &a:int = &e`,
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC)));;


(* ------------------------------------------------------------------------- *)
(* The induced case at a level: cohomology of isomorphic modules, roots of   *)
(* unity in two subfields, the level formula, the twist to mu_p (x) N, h^0,  *)
(* Shapiro, and the assembly: the defect of a module coinduced from a        *)
(* subgroup of order prime to p, inflated to G_S, is 0.                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHIC_DIMENSION = prove
 (`!r (G:K group) (top:K topology) (X:D group#(R->D->D)) (actX:K->D->D)
    (Y:E group#(R->E->E)) (actY:K->E->E) u.
     profinite_group G top /\
     discrete_group_module r G top X actX /\ discrete_group_module r G top Y
         actY /\
     group_module_homomorphism r G (X,Y) (actX,actY) u /\ module_isomorphism r
         (X,Y) u
     ==> !n. module_dimension r (group_continuous_cohomology G top Y actY n) =
             module_dimension r (group_continuous_cohomology G top X actX n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (r:R ring) (X:D group#(R->D->D)) /\ module r (Y:E
      group#(R->E->E))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module; discrete_group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(X:D group#(R->D->D))`; `SND(X:D
      group#(R->D->D))`;
                 `FST(Y:E group#(R->E->E))`; `SND(Y:E group#(R->E->E))`;
                     `u:D->E`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:E->D` STRIP_ASSUME_TAC) THEN
  GEN_TAC THEN MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN
  EXISTS_TAC `group_continuous_compatible_cohomology_map (G:K group) top (Y:E
      group#(R->E->E)) actY n
                (\x:K. x) (u:D->E)` THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM THEN
  EXISTS_TAC `\x:K. x` THEN EXISTS_TAC `w:E->D` THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_ISOMORPHISM_GEN;
      group_module_homomorphism]) THEN
  ASM_REWRITE_TAC[]);;

let KUMMER_ROOTS_SUBFIELD_IDENTITY_ISOMORPHISM = prove
 (`!(k:A ring) l1 l2 p.
     field k /\ l1 subfield_of k /\ l2 subfield_of k /\ ~(p = 0) /\
     {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} SUBSET l1 /\
     {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} SUBSET l2
     ==> module_isomorphism (integer_mod_ring p)
          (kummer_roots (unit_group (subfield_generated k l1),
                         \j x. group_zpow (unit_group (subfield_generated k
                             l1)) x j) p,
           kummer_roots (unit_group (subfield_generated k l2),
                         \j x. group_zpow (unit_group (subfield_generated k
                             l2)) x j) p)
          (\x. x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!l. l subfield_of (k:A ring) /\ {x | x IN ring_carrier k /\
      ring_pow k x p = ring_1 k} SUBSET l
                    ==> group_carrier(FST(kummer_roots (unit_group
                        (subfield_generated k l),
                           \j x. group_zpow (unit_group (subfield_generated k
                               l)) x j) p)) =
                        {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k}
                            /\
                        group_mul(FST(kummer_roots (unit_group
                            (subfield_generated k l),
                           \j x. group_zpow (unit_group (subfield_generated k
                               l)) x j) p)) = ring_mul k /\
                        (!a x. &0 <= a /\ x IN ring_carrier k
                               ==> SND(kummer_roots (unit_group
                                   (subfield_generated k l),
                                     \j x. group_zpow (unit_group
        (subfield_generated k l)) x j) p) a x =
                                   ring_pow k x (num_of_int a))`
    (fun th -> MP_TAC(SPEC `l1:A->bool` th) THEN MP_TAC(SPEC `l2:A->bool` th))
        THENL
   [X_GEN_TAC `l:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) l`; `p:num`]
        KUMMER_ROOTS_UNIT_GROUP) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED;
        group_zpow; UNIT_GROUP_POW] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    UNDISCH_TAC `{x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} SUBSET
        (l:A->bool)` THEN
    UNDISCH_TAC `(l:A->bool) subfield_of (k:A ring)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
      GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM;
                  IMAGE_ID; SUBSET_REFL] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (a:int)` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:int) IN ring_carrier(integer_mod_ring p)` THEN
    ASM_SIMP_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    ASM_SIMP_TAC[]]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LEVEL_COHOMOLOGY_1_DIMENSION = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (K:A->bool) (kk:A->bool) (e:A->bool) (N:D
     group#(int->D->D))
    (actN:(A->A)->D->D).
    prime p /\
    ~(p = 2) /\
    ring_char k = 0 /\
    algebraically_closed_field k /\
    galois_extension (subfield_generated k {},k) I /\
    (forall s.
         s IN S
         ==> prime_ideal (ring_of_integers (subfield_generated k {}))
             s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers (subfield_generated k {}))
    {ring_of_num k p} IN
    S /\
    FINITE S /\
    K = maximal_unramified_outside (subfield_generated k {},k) I S /\
    kk subfield_of k /\
    number_field (subfield_generated k kk) /\
    e subfield_of k /\
    number_field (subfield_generated k e) /\
    e IN finite_galois_subfields (subfield_generated k kk,k) I /\
    e SUBSET K /\
    coprime
    (CARD
     (group_carrier
     (galois_group (subfield_generated k kk,subfield_generated k e) I)),
     p) /\
    group_module (integer_mod_ring p)
    (galois_group (subfield_generated k kk,subfield_generated k e) I)
    N
    actN /\
    FINITE (group_carrier (FST N))
    ==> module_dimension (integer_mod_ring p)
        (group_continuous_cohomology
         (galois_group (subfield_generated k kk,subfield_generated k K) I)
         (krull_topology (subfield_generated k kk,subfield_generated k K) I)
         (tensor_module (integer_mod_ring p)
         (kummer_roots
          (unit_group (subfield_generated k K),
           (\j x. group_zpow (unit_group (subfield_generated k K)) x j))
          p,
          N))
         (\g.
              tensor_module_map (integer_mod_ring p)
              (kummer_roots
               (unit_group (subfield_generated k K),
                (\j x. group_zpow (unit_group (subfield_generated k K)) x j))
               p,
               N)
              (kummer_roots
               (unit_group (subfield_generated k K),
                (\j x. group_zpow (unit_group (subfield_generated k K)) x j))
               p,
               N)
              (\x. g x)
              (actN (\x. if x IN e then g x else x)))
        1) =
        module_dimension (integer_mod_ring p)
        (group_continuous_cohomology
         (galois_group (subfield_generated k kk,subfield_generated k K) I)
         (krull_topology (subfield_generated k kk,subfield_generated k K) I)
         (tensor_module (integer_mod_ring p)
         (kummer_roots
          (unit_group (subfield_generated k K),
           (\j x. group_zpow (unit_group (subfield_generated k K)) x j))
          p,
          N))
         (\g.
              tensor_module_map (integer_mod_ring p)
              (kummer_roots
               (unit_group (subfield_generated k K),
                (\j x. group_zpow (unit_group (subfield_generated k K)) x j))
               p,
               N)
              (kummer_roots
               (unit_group (subfield_generated k K),
                (\j x. group_zpow (unit_group (subfield_generated k K)) x j))
               p,
               N)
              (\x. g x)
              (actN (\x. if x IN e then g x else x)))
        2) +
        module_dimension (integer_mod_ring p)
        (subgroup_generated
         (FST
         (tensor_module (integer_mod_ring p)
         (product_module (infinite_places (subfield_generated k e))
          (\v. ring_module (integer_mod_ring p)),
          N)))
         (group_invariants
          (galois_group (subfield_generated k kk,subfield_generated k e) I)
          (tensor_module (integer_mod_ring p)
          (product_module (infinite_places (subfield_generated k e))
           (\v. ring_module (integer_mod_ring p)),
           N))
         (\g.
              tensor_module_map (integer_mod_ring p)
              (product_module (infinite_places (subfield_generated k e))
               (\v. ring_module (integer_mod_ring p)),
               N)
              (product_module (infinite_places (subfield_generated k e))
               (\v. ring_module (integer_mod_ring p)),
               N)
              (\z.
                   RESTRICTION (infinite_places (subfield_generated k e))
                   (\v.
                        z
                        (v o
                         inverse
                         (group_inv
                          (galois_group
                           (subfield_generated k kk,subfield_generated k e)
                          I)
                         g))))
              (actN g))),
         SND
         (tensor_module (integer_mod_ring p)
         (product_module (infinite_places (subfield_generated k e))
          (\v. ring_module (integer_mod_ring p)),
          N))) +
        module_dimension (integer_mod_ring p)
        (subgroup_generated
         (FST
         (tensor_module (integer_mod_ring p)
         ((subgroup_generated
           (s_unit_group (subfield_generated k e)
           {Q | prime_ideal (ring_of_integers (subfield_generated k e)) Q /\
                (exists q.
                     q IN
                     {P | prime_ideal
                          (ring_of_integers (subfield_generated k kk))
                          P /\
                          ~(P = {ring_0 k}) /\
                          (exists s. s IN S /\ s SUBSET P)} /\
                     IMAGE I q SUBSET Q)})
           {x | x IN ring_carrier (subfield_generated k e) /\
                ring_pow (subfield_generated k e) x p =
                ring_1 (subfield_generated k e)},
           (\n x.
                group_zpow
                (s_unit_group (subfield_generated k e)
                {Q | prime_ideal (ring_of_integers (subfield_generated k e))
                     Q /\
                     (exists q.
                          q IN
                          {P | prime_ideal
                               (ring_of_integers (subfield_generated k kk))
                               P /\
                               ~(P = {ring_0 k}) /\
                               (exists s. s IN S /\ s SUBSET P)} /\
                          IMAGE I q SUBSET Q)})
                x
                n)),
          N)))
         (group_invariants
          (galois_group (subfield_generated k kk,subfield_generated k e) I)
          (tensor_module (integer_mod_ring p)
          ((subgroup_generated
            (s_unit_group (subfield_generated k e)
            {Q | prime_ideal (ring_of_integers (subfield_generated k e)) Q /\
                 (exists q.
                      q IN
                      {P | prime_ideal
                           (ring_of_integers (subfield_generated k kk))
                           P /\
                           ~(P = {ring_0 k}) /\
                           (exists s. s IN S /\ s SUBSET P)} /\
                      IMAGE I q SUBSET Q)})
            {x | x IN ring_carrier (subfield_generated k e) /\
                 ring_pow (subfield_generated k e) x p =
                 ring_1 (subfield_generated k e)},
            (\n x.
                 group_zpow
                 (s_unit_group (subfield_generated k e)
                 {Q | prime_ideal (ring_of_integers (subfield_generated k e))
                      Q /\
                      (exists q.
                           q IN
                           {P | prime_ideal
                                (ring_of_integers (subfield_generated k kk))
                                P /\
                                ~(P = {ring_0 k}) /\
                                (exists s. s IN S /\ s SUBSET P)} /\
                           IMAGE I q SUBSET Q)})
                 x
                 n)),
           N))
         (\g.
              tensor_module_map (integer_mod_ring p)
              ((subgroup_generated
                (s_unit_group (subfield_generated k e)
                {Q | prime_ideal (ring_of_integers (subfield_generated k e))
                     Q /\
                     (exists q.
                          q IN
                          {P | prime_ideal
                               (ring_of_integers (subfield_generated k kk))
                               P /\
                               ~(P = {ring_0 k}) /\
                               (exists s. s IN S /\ s SUBSET P)} /\
                          IMAGE I q SUBSET Q)})
                {x | x IN ring_carrier (subfield_generated k e) /\
                     ring_pow (subfield_generated k e) x p =
                     ring_1 (subfield_generated k e)},
                (\n x.
                     group_zpow
                     (s_unit_group (subfield_generated k e)
                     {Q | prime_ideal
                          (ring_of_integers (subfield_generated k e))
                          Q /\
                          (exists q.
                               q IN
                               {P | prime_ideal
                                    (ring_of_integers
                                    (subfield_generated k kk))
                                    P /\
                                    ~(P = {ring_0 k}) /\
                                    (exists s. s IN S /\ s SUBSET P)} /\
                               IMAGE I q SUBSET Q)})
                     x
                     n)),
               N)
              ((subgroup_generated
                (s_unit_group (subfield_generated k e)
                {Q | prime_ideal (ring_of_integers (subfield_generated k e))
                     Q /\
                     (exists q.
                          q IN
                          {P | prime_ideal
                               (ring_of_integers (subfield_generated k kk))
                               P /\
                               ~(P = {ring_0 k}) /\
                               (exists s. s IN S /\ s SUBSET P)} /\
                          IMAGE I q SUBSET Q)})
                {x | x IN ring_carrier (subfield_generated k e) /\
                     ring_pow (subfield_generated k e) x p =
                     ring_1 (subfield_generated k e)},
                (\n x.
                     group_zpow
                     (s_unit_group (subfield_generated k e)
                     {Q | prime_ideal
                          (ring_of_integers (subfield_generated k e))
                          Q /\
                          (exists q.
                               q IN
                               {P | prime_ideal
                                    (ring_of_integers
                                    (subfield_generated k kk))
                                    P /\
                                    ~(P = {ring_0 k}) /\
                                    (exists s. s IN S /\ s SUBSET P)} /\
                               IMAGE I q SUBSET Q)})
                     x
                     n)),
               N)
              g
              (actN g))),
         SND
         (tensor_module (integer_mod_ring p)
         ((subgroup_generated
           (s_unit_group (subfield_generated k e)
           {Q | prime_ideal (ring_of_integers (subfield_generated k e)) Q /\
                (exists q.
                     q IN
                     {P | prime_ideal
                          (ring_of_integers (subfield_generated k kk))
                          P /\
                          ~(P = {ring_0 k}) /\
                          (exists s. s IN S /\ s SUBSET P)} /\
                     IMAGE I q SUBSET Q)})
           {x | x IN ring_carrier (subfield_generated k e) /\
                ring_pow (subfield_generated k e) x p =
                ring_1 (subfield_generated k e)},
           (\n x.
                group_zpow
                (s_unit_group (subfield_generated k e)
                {Q | prime_ideal (ring_of_integers (subfield_generated k e))
                     Q /\
                     (exists q.
                          q IN
                          {P | prime_ideal
                               (ring_of_integers (subfield_generated k kk))
                               P /\
                               ~(P = {ring_0 k}) /\
                               (exists s. s IN S /\ s SUBSET P)} /\
                          IMAGE I q SUBSET Q)})
                x
                n)),
          N)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   GALOIS_GROUP_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_TENSOR_COHOMOLOGY_1_2_DIMENSION)
    THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IMAGE_I] o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "IN" &&
                         rand(rator(concl th)) = `e:A->bool` with Failure _ ->
                             false)) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (k:A ring) {}) SUBSET
      kk` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN REWRITE_TAC[EMPTY_SUBSET] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subfield_generated (k:A ring) {},subfield_generated k kk) (I:A->A) /\
                ring_homomorphism(subfield_generated (k:A ring)
                    kk,subfield_generated k e) (I:A->A)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC
      o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`;
      `subfield_generated (k:A ring) kk`; `I:A->A`;
                 `S:(A->bool)->bool`] NUMBER_FIELD_PRIMES_ABOVE_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED]; DISCH_THEN(ASSUME_TAC o
       CONJUNCT1)] THEN
  (fun (asl,w as gl) ->
     let sl = rand(find_term (fun t -> try let f,args = strip_comb t in
                     fst(dest_const f) = "s_unit_group" && length args = 2
                         with Failure _ -> false) w) in
     let u = find_term (fun t -> try fst(dest_const(fst(strip_comb t))) =
         "quotient_module"
                                 with Failure _ -> false) w in
     let actu = find_term (fun t -> try let f,args = strip_comb t in
                  fst(dest_const f) = "group_quotient_module_action" && length
                      args = 3
                  with Failure _ -> false) w in
     let mu = subst [sl, `SLv:(A->bool)->bool`]
       `subgroup_generated (s_unit_group (subfield_generated (k:A ring) e) SLv)
          {x | x IN ring_carrier (subfield_generated k e) /\
               ring_pow (subfield_generated k e) x p = ring_1
                   (subfield_generated k e)},
        (\n x. group_zpow (s_unit_group (subfield_generated k e) SLv) x n)` in
     MP_TAC(ISPECL [`subfield_generated (k:A ring) kk`; `subfield_generated
         (k:A ring) e`; `I:A->A`;
       `{P | prime_ideal (ring_of_integers(subfield_generated (k:A ring) kk))
           P /\ ~(P = {ring_0 k}) /\
             ?s. s IN (S:(A->bool)->bool) /\ s SUBSET P}`; sl; `p:num`; u;
                 actu; mu;
       `N:D group#(int->D->D)`; `actN:(A->A)->D->D`]
           NUMBER_FIELD_S_UNITS_MOD_P_INVARIANTS_TENSOR_DIMENSION) gl) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{Q | prime_ideal (ring_of_integers(subfield_generated (k:A
          ring) kk)) Q /\
                       ?p. p IN (S:(A->bool)->bool) /\ IMAGE (I:A->A) p SUBSET
                           Q}` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM;
          IMAGE_I] THEN MESON_TAC[]];
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
    ARITH_TAC]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_TWIST_COHOMOLOGY = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (K:A->bool) (kk:A->bool) (e:A->bool) (V:D
     group) (ev:int->D->D)
    (act:(A->A)->D->D).
    (prime p /\
     ~(p = 2) /\
     ring_char k = 0 /\
     algebraically_closed_field k /\
     galois_extension (subfield_generated k {},k) I /\
     (forall s.
          s IN S
          ==> prime_ideal
              (ring_of_integers (subfield_generated k {}))
              s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers (subfield_generated k {}))
     {ring_of_num k p} IN
     S /\
     FINITE S /\
     K = maximal_unramified_outside (subfield_generated k {},k) I S /\
     kk subfield_of k /\
     number_field (subfield_generated k kk) /\
     e subfield_of k /\
     number_field (subfield_generated k e) /\
     e IN finite_galois_subfields (subfield_generated k kk,k) I /\
     e SUBSET K /\
     coprime
     (CARD
      (group_carrier
      (galois_group (subfield_generated k kk,subfield_generated k e) I)),
      p) /\
     group_module (integer_mod_ring p)
     (galois_group (subfield_generated k kk,subfield_generated k e) I)
     (V,ev)
     act /\
     FINITE (group_carrier (FST (V,ev)))) /\
    {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} SUBSET e
    ==> (forall n.
             module_dimension (integer_mod_ring p)
             (group_continuous_cohomology
              (galois_group (subfield_generated k kk,subfield_generated k K)
              I)
              (krull_topology
               (subfield_generated k kk,subfield_generated k K)
              I)
              (tensor_module (integer_mod_ring p)
              (kummer_roots
               (unit_group (subfield_generated k K),
                (\j x. group_zpow (unit_group (subfield_generated k K)) x j))
               p,
               V,
               ev))
              (\g.
                   tensor_module_map (integer_mod_ring p)
                   (kummer_roots
                    (unit_group (subfield_generated k K),
                     (\j x.
                          group_zpow (unit_group (subfield_generated k K)) x
                          j))
                    p,
                    V,
                    ev)
                   (kummer_roots
                    (unit_group (subfield_generated k K),
                     (\j x.
                          group_zpow (unit_group (subfield_generated k K)) x
                          j))
                    p,
                    V,
                    ev)
                   (\x. g x)
                   (\v.
                        ev
                        (ring_inv (integer_mod_ring p)
                        (ring_of_int (integer_mod_ring p)
                        (cyclotomic_character (subfield_generated k e) p
                        (\x. if x IN e then g x else x))))
                        (act (\x. if x IN e then g x else x) v)))
             n) =
             module_dimension (integer_mod_ring p)
             (group_continuous_cohomology
              (galois_group (subfield_generated k kk,subfield_generated k K)
              I)
              (krull_topology
               (subfield_generated k kk,subfield_generated k K)
              I)
              (V,ev)
              (\g. act (\x. if x IN e then g x else x))
             n))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC
      "mup")) THEN
  X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> try fst(dest_var(lhs(concl
      th))) = "K" with Failure _ -> false)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `field(integer_mod_ring p) /\ ring_char(integer_mod_ring p) = p
      /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_IMP_NZ];
       ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `kk:A->bool`; `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "prof" (el 0 ths) THEN LABEL_TAC "open" (el 3 ths) THEN
    LABEL_TAC "epi" (el 7 ths) THEN LABEL_TAC "ker" (el 8 ths)) THEN
  SUBGOAL_THEN `topological_group
     (galois_group(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
     (krull_topology(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I) /\
   group_homomorphism
     (galois_group(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I,
      galois_group(subfield_generated k kk,subfield_generated k e) I)
     (\f x. if x IN e then f x else x)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "prof" (fun th -> MESON_TAC[th; profinite_group]);
      USE_THEN "epi" (fun th -> MESON_TAC[th; group_epimorphism])];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map
     (krull_topology(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I,
      discrete_topology(group_carrier(galois_group(subfield_generated k
          kk,subfield_generated k e) I)))
     (\f x. if x IN e then f x else x)` (LABEL_TAC "cont") THENL
   [MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring)
       kk,subfield_generated k (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
     `galois_group(subfield_generated (k:A ring) kk,subfield_generated k e)
         I`;
     `krull_topology(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
     `\f x:A. if x IN e then f x else x`]
     CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
     `galois_group(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
     `krull_topology(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
     `galois_group(subfield_generated (k:A ring) kk,subfield_generated k e) I`;
     `\f x:A. if x IN e then f x else x`; `(V:D group,ev:int->D->D)`;
         `act:(A->A)->D->D`]
    DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "infd") THEN
  SUBGOAL_THEN `?z:A. z IN e /\ ring_order (k:A ring) z = p` STRIP_ASSUME_TAC
      THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`]
       ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mup" (MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_order (k:A ring) z = p` THEN DISCH_THEN(SUBST1_TAC o
        SYM) THEN
    MATCH_MP_TAC RING_POW_RING_ORDER THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A
      ring`; `S:(A->bool)->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD;
       FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
   DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (k:A ring)
      (maximal_unramified_outside (subfield_generated k {},k) I
          (S:(A->bool)->bool))) =
                maximal_unramified_outside (subfield_generated k {},k)
                    I S` (LABEL_TAC "cqs") THENL
   [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN FIRST_ASSUM
       ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(subfield_generated (k:A ring)
      (maximal_unramified_outside (subfield_generated k {},k) I
          (S:(A->bool)->bool))) /\
                ring_order (subfield_generated k (maximal_unramified_outside
                    (subfield_generated k {},k) I S)) z = p`
                        STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(z:A) IN ring_carrier(subfield_generated (k:A ring)
       (maximal_unramified_outside (subfield_generated k {},k) I
           (S:(A->bool)->bool)))` ASSUME_TAC THENL
     [USE_THEN "cqs" (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `(e:A->bool) SUBSET maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)`
              THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM
          ACCEPT_TAC;
      ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) (maximal_unramified_outside
      (subfield_generated k {},k) I (S:(A->bool)->bool))`; `p:num`;
                 `galois_group(subfield_generated (k:A ring)
                     kk,subfield_generated k (maximal_unramified_outside
                    (subfield_generated k {},k) I
                        (S:(A->bool)->bool))) I`]
                            KUMMER_ROOTS_CYCLOTOMIC_MODULE_ISOMORPHISM) THEN
   ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; IN_GALOIS_GROUP] THEN EXISTS_TAC
       `z:A` THEN
    USE_THEN "cqs" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
        ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `u:A->int` (CONJUNCTS_THEN2 (LABEL_TAC "uhom")
        (LABEL_TAC "uiso")))] THEN
  SUBGOAL_THEN `!g. g IN group_carrier(galois_group(subfield_generated (k:A
      ring) kk,subfield_generated k (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
     ==> ring_unit (integer_mod_ring p) (ring_of_int (integer_mod_ring p)
           (cyclotomic_character (subfield_generated k
               (maximal_unramified_outside (subfield_generated k {},k)
                   I S)) p g))`
   (LABEL_TAC "chiu") THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) kk`;
                   `subfield_generated (k:A ring) (maximal_unramified_outside
                       (subfield_generated k {},k) I
                           (S:(A->bool)->bool))`;
                   `integer_mod_ring p`; `p:num`; `z:A`]
                       CYCLOTOMIC_CHARACTER_RING_OF_INT_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
        FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
        IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g. cyclotomic_character (subfield_generated (k:A ring) e) p
      (\x. if x IN e then g x else x) =
                    cyclotomic_character (subfield_generated k
                        (maximal_unramified_outside (subfield_generated k
                            {},k) I (S:(A->bool)->bool))) p g`
   (LABEL_TAC "cyceq") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `maximal_unramified_outside (subfield_generated
        (k:A ring) {},k) I (S:(A->bool)->bool)`; `p:num`]
      CYCLOTOMIC_CHARACTER_SUBFIELD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(e:A->bool) SUBSET maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)`
              THEN
      USE_THEN "mup" MP_TAC THEN REWRITE_TAC[IMP_IMP] THEN MATCH_ACCEPT_TAC
          SUBSET_TRANS;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `p:num`]
        CYCLOTOMIC_CHARACTER_SUBFIELD) THEN
    ANTS_TAC THENL [USE_THEN "mup" (fun th -> ASM_REWRITE_TAC[th]); DISCH_THEN
        SUBST1_TAC] THEN
    USE_THEN "mup" (fun th -> SIMP_TAC[cyclotomic_character;
        REWRITE_RULE[SUBSET; IN_ELIM_THM] th]);
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
     `galois_group(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
     `(V:D group,ev:int->D->D)`; `\g. (act:(A->A)->D->D) (\x. if x IN e then g
         x else x)`;
     `\g. ring_of_int (integer_mod_ring p)
            (cyclotomic_character (subfield_generated (k:A ring)
                (maximal_unramified_outside (subfield_generated k {},k) I (S:(A->bool)->bool))) p g)`]
    GROUP_MODULE_TENSOR_RING_MODULE_TWIST)) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "infd" (ACCEPT_TAC o CONJUNCT1 o
       GEN_REWRITE_RULE I [discrete_group_module]);
    REWRITE_TAC[SND] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "thhom")
        (LABEL_TAC "thiso"))] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) kk`;
                 `subfield_generated (k:A ring) (maximal_unramified_outside
                     (subfield_generated k {},k) I
                         (S:(A->bool)->bool))`; `p:num`]
    DISCRETE_GROUP_MODULE_KUMMER_ROOTS_INTEGER_MOD_RING) THEN
   DISCH_THEN(LABEL_TAC "mud") THEN
  SUBGOAL_THEN `group_homomorphism(galois_group(subfield_generated (k:A ring)
      kk,subfield_generated k (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I,
            unit_group(integer_mod_ring p))
     (\g. ring_of_int (integer_mod_ring p)
           (cyclotomic_character (subfield_generated k
               (maximal_unramified_outside (subfield_generated k {},k)
                   I S)) p g))`
   (LABEL_TAC "chih") THENL
   [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_RING_OF_INT_HOMOMORPHISM THEN EXISTS_TAC
       `z:A` THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
     `galois_group(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
     `(V:D group,ev:int->D->D)`; `\g. (act:(A->A)->D->D) (\x. if x IN e then g
         x else x)`;
     `\g. ring_of_int (integer_mod_ring p)
            (cyclotomic_character (subfield_generated (k:A ring)
                (maximal_unramified_outside (subfield_generated k {},k) I (S:(A->bool)->bool))) p g)`]
    GROUP_MODULE_INVERSE_CHARACTER_TWIST)) THEN
   REWRITE_TAC[SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "infd" (ACCEPT_TAC o CONJUNCT1 o
       GEN_REWRITE_RULE I [discrete_group_module]);
    DISCH_THEN(LABEL_TAC "vtw")] THEN
  USE_THEN "mud" (fun mud -> USE_THEN "vtw" (fun vtw ->
    MP_TAC(BETA_RULE(MATCH_MP GROUP_MODULE_TENSOR_MODULE
       (CONJ (CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] mud))
           vtw))))) THEN
   DISCH_THEN(LABEL_TAC "tmud") THEN
  SUBGOAL_THEN `group_module_homomorphism (integer_mod_ring p)
      (galois_group(subfield_generated (k:A ring) kk,subfield_generated (k:A
          ring) (maximal_unramified_outside (subfield_generated (k:A ring)
              {},k) I (S:(A->bool)->bool))) I)
      (tensor_module (integer_mod_ring p) (kummer_roots (unit_group
          (subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                      (subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool)))) x
                                  j)) p,(V:D group,ev:int->D->D)),
                                      tensor_module (integer_mod_ring p)
        ((ring_additive_group (integer_mod_ring p),ring_mul (integer_mod_ring
            p)),(V:D group,ev:int->D->D)))
      ((\g. tensor_module_map (integer_mod_ring p) (kummer_roots (unit_group
          (subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                      (subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool)))) x
                                  j)) p,(V:D group,ev:int->D->D))
                                      (kummer_roots (unit_group
        (subfield_generated (k:A ring) (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool)))) x j)) p,(V:D
                                group,ev:int->D->D)) (\x. g x) (\x.
                                    (ev:int->D->D) (ring_inv (integer_mod_ring
                                        p) (ring_of_int (integer_mod_ring p)
        (cyclotomic_character (subfield_generated (k:A ring)
            (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) p g))) ((act:(A->A)->D->D) (\x.
                    if x IN e then g x else x) x))), (\g. tensor_module_map
                        (integer_mod_ring p) ((ring_additive_group
                            (integer_mod_ring p),ring_mul (integer_mod_ring
                                p)),(V:D group,ev:int->D->D))
                                    ((ring_additive_group (integer_mod_ring
                                        p),ring_mul (integer_mod_ring p)),(V:D
        group,ev:int->D->D)) (\a. ring_mul (integer_mod_ring p) (ring_of_int
            (integer_mod_ring p) (cyclotomic_character (subfield_generated
                (k:A ring) (maximal_unramified_outside (subfield_generated
                    (k:A ring) {},k) I (S:(A->bool)->bool))) p g)) a)
                        (\x. (ev:int->D->D) (ring_inv (integer_mod_ring p)
                            (ring_of_int (integer_mod_ring p)
                                (cyclotomic_character (subfield_generated (k:A
                                    ring) (maximal_unramified_outside
                                        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) p g))) ((act:(A->A)->D->D) (\x. if x IN
            e then g x else x) x)))) (tensor_module_map (integer_mod_ring p)
                (kummer_roots (unit_group (subfield_generated (k:A ring)
                    (maximal_unramified_outside (subfield_generated (k:A ring)
                        {},k) I (S:(A->bool)->bool))),(\j x.
                            group_zpow (unit_group (subfield_generated (k:A
                                ring) (maximal_unramified_outside
                                    (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) x j))
        p,(V:D group,ev:int->D->D)) ((ring_additive_group (integer_mod_ring
            p),ring_mul (integer_mod_ring p)),(V:D group,ev:int->D->D))
                (u:A->int) (\x:D. x))` (LABEL_TAC "phih") THENL
   [SUBGOAL_THEN `module (integer_mod_ring p) (kummer_roots (unit_group
       (subfield_generated (k:A ring) (maximal_unramified_outside
           (subfield_generated (k:A ring) {},k) I
               (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                   (subfield_generated (k:A ring) (maximal_unramified_outside
                       (subfield_generated (k:A ring) {},k) I
                           (S:(A->bool)->bool)))) x j)) p) /\ module
                               (integer_mod_ring p) (V:D group,ev:int->D->D)
                                   /\ module (integer_mod_ring p)
                                       (ring_additive_group (integer_mod_ring
        p),ring_mul (integer_mod_ring p)) /\
                  module_homomorphism (integer_mod_ring p) (kummer_roots
                      (unit_group (subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))),(\j
                                  x. group_zpow (unit_group
                                      (subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) x j)) p,(ring_additive_group
                (integer_mod_ring p),ring_mul (integer_mod_ring p)))
                    (u:A->int)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "mud" (fun th -> ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
           [group_module]
          (CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] th)))));
        USE_THEN "vtw" (fun th -> ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
            [group_module] th)));
        REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
        USE_THEN "uiso" (fun th -> ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
            [MODULE_ISOMORPHISM_GEN] th)))];
      ALL_TAC] THEN
    REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_mod_ring p`; `kummer_roots (unit_group
         (subfield_generated (k:A ring) (maximal_unramified_outside
             (subfield_generated (k:A ring) {},k) I
                 (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                     (subfield_generated (k:A ring)
                         (maximal_unramified_outside (subfield_generated (k:A
                             ring) {},k) I (S:(A->bool)->bool)))) x
                                 j)) p`; `(V:D group,ev:int->D->D)`;
                                     `(ring_additive_group (integer_mod_ring
        p),ring_mul (integer_mod_ring p))`; `(V:D group,ev:int->D->D)`;
            `u:A->int`; `\x:D. x`] TENSOR_MODULE_MAP_GEN) THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:A->A`; `t:((A#D->int)->bool)`] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `module_homomorphism (integer_mod_ring p) (kummer_roots
        (unit_group (subfield_generated (k:A ring) (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool)))) x j)) p,kummer_roots
                                (unit_group (subfield_generated (k:A ring)
                                    (maximal_unramified_outside
                                        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
            (subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I
                    (S:(A->bool)->bool)))) x j)) p) (\x:A. (g:A->A) x) /\
                  module_homomorphism (integer_mod_ring p) ((V:D
                      group,ev:int->D->D),(V:D group,ev:int->D->D)) (\x.
                          (ev:int->D->D) (ring_inv (integer_mod_ring p)
                              (ring_of_int (integer_mod_ring p)
                                  (cyclotomic_character (subfield_generated
                                      (k:A ring) (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) p
            g))) ((act:(A->A)->D->D) (\x. if x IN e then g x else x) x)) /\
                  module_homomorphism (integer_mod_ring p)
                      ((ring_additive_group (integer_mod_ring p),ring_mul
                          (integer_mod_ring p)),(ring_additive_group
                              (integer_mod_ring p),ring_mul (integer_mod_ring
                                  p))) (\a. ring_mul (integer_mod_ring p)
                                      (ring_of_int (integer_mod_ring p)
        (cyclotomic_character (subfield_generated (k:A ring)
            (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) p g)) a)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "mud" (fun th -> MP_TAC(SPEC `g:A->A`
           (CONJUNCT2(CONJUNCT2(GEN_REWRITE_RULE I [group_module]
          (CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] th))))))) THEN
              ASM_REWRITE_TAC[];
        USE_THEN "vtw" (fun th -> MP_TAC(SPEC `g:A->A`
            (CONJUNCT2(CONJUNCT2(GEN_REWRITE_RULE I [group_module] th))))) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`integer_mod_ring p`; `ring_additive_group
            (integer_mod_ring p)`; `ring_mul (integer_mod_ring p)`;
                `ring_of_int (integer_mod_ring p) (cyclotomic_character
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool))) p g)`]
                                MODULE_HOMOMORPHISM_SCALAR) THEN
        REWRITE_TAC[ETA_AX; MODULE_RING_MODULE; GSYM ring_module] THEN
            DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[RING_OF_INT]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `kummer_roots (unit_group
        (subfield_generated (k:A ring) (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool)))) x j)) p`; `(V:D
                                group,ev:int->D->D)`; `kummer_roots
                                    (unit_group (subfield_generated (k:A ring)
                                        (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I
            (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                (subfield_generated (k:A ring) (maximal_unramified_outside
                    (subfield_generated (k:A ring) {},k) I
                        (S:(A->bool)->bool)))) x j)) p`; `(V:D
                            group,ev:int->D->D)`; `(ring_additive_group
                                (integer_mod_ring p),ring_mul
                                    (integer_mod_ring p))`; `(V:D
                                        group,ev:int->D->D)`;
                   `\x:A. (g:A->A) x`; `(\x. (ev:int->D->D) (ring_inv
                       (integer_mod_ring p) (ring_of_int (integer_mod_ring p)
                           (cyclotomic_character (subfield_generated (k:A
                               ring) (maximal_unramified_outside
                                   (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) p g)))
        ((act:(A->A)->D->D) (\x. if x IN e then g x else x) x))`; `u:A->int`;
            `\x:D. x`] TENSOR_MODULE_MAP_COMPOSE) THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `kummer_roots (unit_group
        (subfield_generated (k:A ring) (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool)))) x j)) p`; `(V:D
                                group,ev:int->D->D)`; `(ring_additive_group
                                    (integer_mod_ring p),ring_mul
                                        (integer_mod_ring p))`; `(V:D
        group,ev:int->D->D)`; `(ring_additive_group (integer_mod_ring
            p),ring_mul (integer_mod_ring p))`; `(V:D group,ev:int->D->D)`;
                   `u:A->int`; `\x:D. x`; `\a. ring_mul (integer_mod_ring p)
                       (ring_of_int (integer_mod_ring p) (cyclotomic_character
                           (subfield_generated (k:A ring)
                               (maximal_unramified_outside (subfield_generated
                                   (k:A ring) {},k) I
                                       (S:(A->bool)->bool))) p g)) a`; `(\x.
        (ev:int->D->D) (ring_inv (integer_mod_ring p) (ring_of_int
            (integer_mod_ring p) (cyclotomic_character (subfield_generated
                (k:A ring) (maximal_unramified_outside (subfield_generated
                    (k:A ring) {},k) I (S:(A->bool)->bool))) p g)))
                        ((act:(A->A)->D->D) (\x. if x IN e then g x else x)
                            x))`] TENSOR_MODULE_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN(fun th -> DISCH_THEN(fun th' -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `t IN group_carrier(FST(tensor_module (integer_mod_ring p)
            (kummer_roots (unit_group (subfield_generated (k:A ring)
                (maximal_unramified_outside (subfield_generated (k:A ring)
                    {},k) I (S:(A->bool)->bool))),(\j x. group_zpow
                        (unit_group (subfield_generated (k:A ring)
                            (maximal_unramified_outside (subfield_generated
                                (k:A ring) {},k) I
                                    (S:(A->bool)->bool)))) x j)) p,(V:D
                                        group,ev:int->D->D))))`));
                                                         GSYM(MATCH_MP th'
        (ASSUME `t IN group_carrier(FST(tensor_module (integer_mod_ring p)
            (kummer_roots (unit_group (subfield_generated (k:A ring)
                (maximal_unramified_outside (subfield_generated (k:A ring)
                    {},k) I (S:(A->bool)->bool))),(\j x. group_zpow
                        (unit_group (subfield_generated (k:A ring)
                            (maximal_unramified_outside (subfield_generated
                                (k:A ring) {},k) I
                                    (S:(A->bool)->bool)))) x j)) p,(V:D
                                        group,ev:int->D->D))))`))])) THEN
    AP_THM_TAC THEN MATCH_MP_TAC TENSOR_MODULE_MAP_EQ THEN REWRITE_TAC[o_THM]
        THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "uhom" (MP_TAC o SPECL [`g:A->A`; `x:A`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module_homomorphism (integer_mod_ring p)
      (galois_group(subfield_generated (k:A ring) kk,subfield_generated (k:A
          ring) (maximal_unramified_outside (subfield_generated (k:A ring)
              {},k) I (S:(A->bool)->bool))) I) (tensor_module
                  (integer_mod_ring p) (kummer_roots (unit_group
                      (subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))),(\j
                                  x. group_zpow (unit_group
                                      (subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) x j)) p,(V:D group,ev:int->D->D)),
                (V:D group,ev:int->D->D))
                   ((\g. tensor_module_map (integer_mod_ring p) (kummer_roots
                       (unit_group (subfield_generated (k:A ring)
                           (maximal_unramified_outside (subfield_generated
                               (k:A ring) {},k) I
                                   (S:(A->bool)->bool))),(\j x. group_zpow
                                       (unit_group (subfield_generated (k:A
        ring) (maximal_unramified_outside (subfield_generated (k:A ring)
            {},k) I (S:(A->bool)->bool)))) x j)) p,(V:D
                group,ev:int->D->D)) (kummer_roots (unit_group
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool))),(\j x. group_zpow
                                (unit_group (subfield_generated (k:A ring)
                                    (maximal_unramified_outside
                                        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) x j)) p,(V:D group,ev:int->D->D)) (\x.
            g x) (\x. (ev:int->D->D) (ring_inv (integer_mod_ring p)
                (ring_of_int (integer_mod_ring p) (cyclotomic_character
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool))) p g))) ((act:(A->A)->D->D)
                                (\x. if x IN e then g x else x) x))), (\g.
                                    (act:(A->A)->D->D) (\x. if x IN e then g x
                                        else x))) ((tensor_lift
        (integer_mod_ring p) ((ring_additive_group (integer_mod_ring
            p),ring_mul (integer_mod_ring p)),(V:D group,ev:int->D->D)) (V:D
                group,ev:int->D->D) ev) o (tensor_module_map (integer_mod_ring
                    p) (kummer_roots (unit_group (subfield_generated (k:A
                        ring) (maximal_unramified_outside (subfield_generated
                            (k:A ring) {},k) I
                                (S:(A->bool)->bool))),(\j x. group_zpow
                                    (unit_group (subfield_generated (k:A ring)
                                        (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))))
            x j)) p,(V:D group,ev:int->D->D)) ((ring_additive_group
                (integer_mod_ring p),ring_mul (integer_mod_ring p)),(V:D
                    group,ev:int->D->D)) (u:A->int) (\x:D. x))) /\
                 module_isomorphism (integer_mod_ring p) (tensor_module
                     (integer_mod_ring p) (kummer_roots (unit_group
                         (subfield_generated (k:A ring)
                             (maximal_unramified_outside (subfield_generated
                                 (k:A ring) {},k) I
                                     (S:(A->bool)->bool))),(\j x. group_zpow
        (unit_group (subfield_generated (k:A ring) (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool)))) x j)) p,(V:D group,ev:int->D->D)), (V:D
                    group,ev:int->D->D)) ((tensor_lift (integer_mod_ring p)
                        ((ring_additive_group (integer_mod_ring p),ring_mul
                            (integer_mod_ring p)),(V:D group,ev:int->D->D))
                                (V:D group,ev:int->D->D) ev) o
                                    (tensor_module_map (integer_mod_ring p)
                                        (kummer_roots (unit_group
        (subfield_generated (k:A ring) (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool)))) x j)) p,(V:D
                                group,ev:int->D->D)) ((ring_additive_group
                                    (integer_mod_ring p),ring_mul
                                        (integer_mod_ring p)),(V:D
        group,ev:int->D->D)) (u:A->int) (\x:D. x)))`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
      MAP_EVERY EXISTS_TAC [`tensor_module (integer_mod_ring p)
          ((ring_additive_group (integer_mod_ring p),ring_mul
              (integer_mod_ring p)),(V:D group,ev:int->D->D))`; `(\g.
                  tensor_module_map (integer_mod_ring p) ((ring_additive_group
                      (integer_mod_ring p),ring_mul (integer_mod_ring p)),(V:D
                          group,ev:int->D->D)) ((ring_additive_group
                              (integer_mod_ring p),ring_mul (integer_mod_ring
                                  p)),(V:D group,ev:int->D->D)) (\a. ring_mul
                                      (integer_mod_ring p) (ring_of_int
        (integer_mod_ring p) (cyclotomic_character (subfield_generated (k:A
            ring) (maximal_unramified_outside (subfield_generated (k:A ring)
                {},k) I (S:(A->bool)->bool))) p g)) a) (\x.
                    (ev:int->D->D) (ring_inv (integer_mod_ring p) (ring_of_int
                        (integer_mod_ring p) (cyclotomic_character
                            (subfield_generated (k:A ring)
                                (maximal_unramified_outside
                                    (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) p g)))
        ((act:(A->A)->D->D) (\x. if x IN e then g x else x) x)))`] THEN
      USE_THEN "phih" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "thhom"
          ACCEPT_TAC;
      MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN EXISTS_TAC `tensor_module
          (integer_mod_ring p) ((ring_additive_group (integer_mod_ring
              p),ring_mul (integer_mod_ring p)),(V:D group,ev:int->D->D))` THEN
      USE_THEN "thiso" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC MODULE_ISOMORPHISM_TENSOR_MODULE_MAP THEN
      USE_THEN "uiso" (fun th -> REWRITE_TAC[th; MODULE_ISOMORPHISM_ID]) THEN
      REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
      USE_THEN "mud" (fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
          [group_module]
          (CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] th)))]) THEN
      USE_THEN "vtw" (fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
          [group_module] th)])];
    ALL_TAC] THEN
  SUBGOAL_THEN `discrete_group_module (integer_mod_ring p)
      (galois_group(subfield_generated (k:A ring) kk,subfield_generated (k:A
          ring) (maximal_unramified_outside (subfield_generated (k:A ring)
              {},k) I (S:(A->bool)->bool))) I)
                  (krull_topology(subfield_generated (k:A ring)
                      kk,subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I)
                                  (tensor_module (integer_mod_ring p)
                                      (kummer_roots (unit_group
        (subfield_generated (k:A ring) (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool)))) x j)) p,(V:D
                                group,ev:int->D->D))) (\g. tensor_module_map
                                    (integer_mod_ring p) (kummer_roots
                                        (unit_group (subfield_generated (k:A
        ring) (maximal_unramified_outside (subfield_generated (k:A ring)
            {},k) I (S:(A->bool)->bool))),(\j x. group_zpow
                (unit_group (subfield_generated (k:A ring)
                    (maximal_unramified_outside (subfield_generated (k:A ring)
                        {},k) I (S:(A->bool)->bool)))) x j)) p,(V:D
                            group,ev:int->D->D)) (kummer_roots (unit_group
                                (subfield_generated (k:A ring)
                                    (maximal_unramified_outside
                                        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
            (subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I
                    (S:(A->bool)->bool)))) x j)) p,(V:D group,ev:int->D->D))
                        (\x. g x) (\x. (ev:int->D->D) (ring_inv
                            (integer_mod_ring p) (ring_of_int
                                (integer_mod_ring p) (cyclotomic_character
                                    (subfield_generated (k:A ring)
                                        (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) p
            g))) ((act:(A->A)->D->D) (\x. if x IN e then g x else x) x)))`
   (LABEL_TAC "tmdd") THENL
   [MATCH_MP_TAC(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) kk,subfield_generated (k:A
           ring) (maximal_unramified_outside (subfield_generated (k:A ring)
               {},k) I (S:(A->bool)->bool))) I`;
                   `krull_topology(subfield_generated (k:A ring)
                       kk,subfield_generated (k:A ring)
                           (maximal_unramified_outside (subfield_generated
                               (k:A ring) {},k) I
                                   (S:(A->bool)->bool))) I`; `(V:D
                                       group,ev:int->D->D)`; `(\g.
        (act:(A->A)->D->D) (\x. if x IN e then g x else x))`]
            DISCRETE_GROUP_MODULE_TRANSPORT) THEN
    EXISTS_TAC `(tensor_lift (integer_mod_ring p) ((ring_additive_group
        (integer_mod_ring p),ring_mul (integer_mod_ring p)),(V:D
            group,ev:int->D->D)) (V:D group,ev:int->D->D) ev) o
                (tensor_module_map (integer_mod_ring p) (kummer_roots
                    (unit_group (subfield_generated (k:A ring)
                        (maximal_unramified_outside (subfield_generated (k:A
                            ring) {},k) I (S:(A->bool)->bool))),(\j x.
                                group_zpow (unit_group (subfield_generated
                                    (k:A ring) (maximal_unramified_outside
                                        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) x j)) p,(V:D group,ev:int->D->D))
            ((ring_additive_group (integer_mod_ring p),ring_mul
                (integer_mod_ring p)),(V:D group,ev:int->D->D)) (u:A->int)
                    (\x:D. x))` THEN
    USE_THEN "infd" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
     [USE_THEN "tmud" (fun th -> ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
         [group_module] th)));
      MAP_EVERY X_GEN_TAC [`g:A->A`; `y:((A#D->int)->bool)`] THEN STRIP_TAC
          THEN CONJ_TAC THENL
       [USE_THEN "tmud" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
           [group_action] o CONJUNCT1 o CONJUNCT2 o
                         GEN_REWRITE_RULE I [group_module]) THEN
        DISCH_THEN(MP_TAC o SPECL [`g:A->A`; `y:((A#D->int)->bool)`]) THEN
            ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
            [group_module_homomorphism] o
          check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
              "group_module_homomorphism" &&
                               can (find_term ((=) `tensor_lift:int ring->(int
                                   group#(int->int->int))#(D
                                       group#(int->D->D))->(D
        group#(int->D->D))->(int->D->D)->(((int#D)->int)->bool)->D`)) (concl th)
                           with Failure _ -> false)) THEN
        DISCH_THEN(MP_TAC o SPECL [`g:A->A`; `y:((A#D->int)->bool)`]) THEN
            ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "cyceq" (fun th -> REWRITE_TAC[th]) THEN
   MP_TAC(ISPECL [`integer_mod_ring p`; `galois_group(subfield_generated (k:A
       ring) kk,subfield_generated (k:A ring) (maximal_unramified_outside
           (subfield_generated (k:A ring) {},k) I
               (S:(A->bool)->bool))) I`; `krull_topology(subfield_generated
                   (k:A ring) kk,subfield_generated (k:A ring)
                       (maximal_unramified_outside (subfield_generated (k:A
                           ring) {},k) I (S:(A->bool)->bool))) I`;
                               `tensor_module (integer_mod_ring p)
                                   (kummer_roots (unit_group
                                       (subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                (subfield_generated (k:A ring) (maximal_unramified_outside
                    (subfield_generated (k:A ring) {},k) I
                        (S:(A->bool)->bool)))) x j)) p,(V:D
                            group,ev:int->D->D))`; `(\g. tensor_module_map
                                (integer_mod_ring p) (kummer_roots (unit_group
                                    (subfield_generated (k:A ring)
                                        (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I
            (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                (subfield_generated (k:A ring) (maximal_unramified_outside
                    (subfield_generated (k:A ring) {},k) I
                        (S:(A->bool)->bool)))) x j)) p,(V:D
                            group,ev:int->D->D)) (kummer_roots (unit_group
                                (subfield_generated (k:A ring)
                                    (maximal_unramified_outside
                                        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
            (subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I
                    (S:(A->bool)->bool)))) x j)) p,(V:D group,ev:int->D->D))
                        (\x. g x) (\x. (ev:int->D->D) (ring_inv
                            (integer_mod_ring p) (ring_of_int
                                (integer_mod_ring p) (cyclotomic_character
                                    (subfield_generated (k:A ring)
                                        (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) p
            g))) ((act:(A->A)->D->D) (\x. if x IN e then g x else x) x)))`;
                 `(V:D group,ev:int->D->D)`; `(\g. (act:(A->A)->D->D) (\x. if
                     x IN e then g x else x))`; `(tensor_lift
                         (integer_mod_ring p) ((ring_additive_group
                             (integer_mod_ring p),ring_mul (integer_mod_ring
                                 p)),(V:D group,ev:int->D->D)) (V:D
                                     group,ev:int->D->D) ev) o
        (tensor_module_map (integer_mod_ring p) (kummer_roots (unit_group
            (subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I
                    (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                        (subfield_generated (k:A ring)
                            (maximal_unramified_outside (subfield_generated
                                (k:A ring) {},k) I
                                    (S:(A->bool)->bool)))) x j)) p,(V:D
                                        group,ev:int->D->D))
        ((ring_additive_group (integer_mod_ring p),ring_mul (integer_mod_ring
            p)),(V:D group,ev:int->D->D)) (u:A->int) (\x:D. x))`]
                GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHIC_DIMENSION) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_TENSOR_INVARIANTS = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (K:A->bool) (kk:A->bool) (e:A->bool) (N:D
     group#(int->D->D))
    (actN:(A->A)->D->D).
    (prime p /\
     ~(p = 2) /\
     ring_char k = 0 /\
     algebraically_closed_field k /\
     galois_extension (subfield_generated k {},k) I /\
     (forall s.
          s IN S
          ==> prime_ideal
              (ring_of_integers (subfield_generated k {}))
              s /\
              ~(s = {ring_0 k})) /\
     ideal_generated (ring_of_integers (subfield_generated k {}))
     {ring_of_num k p} IN
     S /\
     FINITE S /\
     K = maximal_unramified_outside (subfield_generated k {},k) I S /\
     kk subfield_of k /\
     number_field (subfield_generated k kk) /\
     e subfield_of k /\
     number_field (subfield_generated k e) /\
     e IN finite_galois_subfields (subfield_generated k kk,k) I /\
     e SUBSET K /\
     coprime
     (CARD
      (group_carrier
      (galois_group (subfield_generated k kk,subfield_generated k e) I)),
      p) /\
     group_module (integer_mod_ring p)
     (galois_group (subfield_generated k kk,subfield_generated k e) I)
     N
     actN /\
     FINITE (group_carrier (FST N))) /\
    {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} SUBSET e
    ==> module_dimension (integer_mod_ring p)
        (group_continuous_cohomology
         (galois_group (subfield_generated k kk,subfield_generated k K) I)
         (krull_topology (subfield_generated k kk,subfield_generated k K) I)
         (tensor_module (integer_mod_ring p)
         (kummer_roots
          (unit_group (subfield_generated k K),
           (\j x. group_zpow (unit_group (subfield_generated k K)) x j))
          p,
          N))
         (\g.
              tensor_module_map (integer_mod_ring p)
              (kummer_roots
               (unit_group (subfield_generated k K),
                (\j x. group_zpow (unit_group (subfield_generated k K)) x j))
               p,
               N)
              (kummer_roots
               (unit_group (subfield_generated k K),
                (\j x. group_zpow (unit_group (subfield_generated k K)) x j))
               p,
               N)
              (\x. g x)
              (actN (\x. if x IN e then g x else x)))
        0) =
        module_dimension (integer_mod_ring p)
        (subgroup_generated
         (FST
         (tensor_module (integer_mod_ring p)
         ((subgroup_generated
           (s_unit_group (subfield_generated k e)
           {Q | prime_ideal (ring_of_integers (subfield_generated k e)) Q /\
                (exists q.
                     q IN
                     {P | prime_ideal
                          (ring_of_integers (subfield_generated k kk))
                          P /\
                          ~(P = {ring_0 k}) /\
                          (exists s. s IN S /\ s SUBSET P)} /\
                     IMAGE I q SUBSET Q)})
           {x | x IN ring_carrier (subfield_generated k e) /\
                ring_pow (subfield_generated k e) x p =
                ring_1 (subfield_generated k e)},
           (\n x.
                group_zpow
                (s_unit_group (subfield_generated k e)
                {Q | prime_ideal (ring_of_integers (subfield_generated k e))
                     Q /\
                     (exists q.
                          q IN
                          {P | prime_ideal
                               (ring_of_integers (subfield_generated k kk))
                               P /\
                               ~(P = {ring_0 k}) /\
                               (exists s. s IN S /\ s SUBSET P)} /\
                          IMAGE I q SUBSET Q)})
                x
                n)),
          N)))
         (group_invariants
          (galois_group (subfield_generated k kk,subfield_generated k e) I)
          (tensor_module (integer_mod_ring p)
          ((subgroup_generated
            (s_unit_group (subfield_generated k e)
            {Q | prime_ideal (ring_of_integers (subfield_generated k e)) Q /\
                 (exists q.
                      q IN
                      {P | prime_ideal
                           (ring_of_integers (subfield_generated k kk))
                           P /\
                           ~(P = {ring_0 k}) /\
                           (exists s. s IN S /\ s SUBSET P)} /\
                      IMAGE I q SUBSET Q)})
            {x | x IN ring_carrier (subfield_generated k e) /\
                 ring_pow (subfield_generated k e) x p =
                 ring_1 (subfield_generated k e)},
            (\n x.
                 group_zpow
                 (s_unit_group (subfield_generated k e)
                 {Q | prime_ideal (ring_of_integers (subfield_generated k e))
                      Q /\
                      (exists q.
                           q IN
                           {P | prime_ideal
                                (ring_of_integers (subfield_generated k kk))
                                P /\
                                ~(P = {ring_0 k}) /\
                                (exists s. s IN S /\ s SUBSET P)} /\
                           IMAGE I q SUBSET Q)})
                 x
                 n)),
           N))
         (\g.
              tensor_module_map (integer_mod_ring p)
              ((subgroup_generated
                (s_unit_group (subfield_generated k e)
                {Q | prime_ideal (ring_of_integers (subfield_generated k e))
                     Q /\
                     (exists q.
                          q IN
                          {P | prime_ideal
                               (ring_of_integers (subfield_generated k kk))
                               P /\
                               ~(P = {ring_0 k}) /\
                               (exists s. s IN S /\ s SUBSET P)} /\
                          IMAGE I q SUBSET Q)})
                {x | x IN ring_carrier (subfield_generated k e) /\
                     ring_pow (subfield_generated k e) x p =
                     ring_1 (subfield_generated k e)},
                (\n x.
                     group_zpow
                     (s_unit_group (subfield_generated k e)
                     {Q | prime_ideal
                          (ring_of_integers (subfield_generated k e))
                          Q /\
                          (exists q.
                               q IN
                               {P | prime_ideal
                                    (ring_of_integers
                                    (subfield_generated k kk))
                                    P /\
                                    ~(P = {ring_0 k}) /\
                                    (exists s. s IN S /\ s SUBSET P)} /\
                               IMAGE I q SUBSET Q)})
                     x
                     n)),
               N)
              ((subgroup_generated
                (s_unit_group (subfield_generated k e)
                {Q | prime_ideal (ring_of_integers (subfield_generated k e))
                     Q /\
                     (exists q.
                          q IN
                          {P | prime_ideal
                               (ring_of_integers (subfield_generated k kk))
                               P /\
                               ~(P = {ring_0 k}) /\
                               (exists s. s IN S /\ s SUBSET P)} /\
                          IMAGE I q SUBSET Q)})
                {x | x IN ring_carrier (subfield_generated k e) /\
                     ring_pow (subfield_generated k e) x p =
                     ring_1 (subfield_generated k e)},
                (\n x.
                     group_zpow
                     (s_unit_group (subfield_generated k e)
                     {Q | prime_ideal
                          (ring_of_integers (subfield_generated k e))
                          Q /\
                          (exists q.
                               q IN
                               {P | prime_ideal
                                    (ring_of_integers
                                    (subfield_generated k kk))
                                    P /\
                                    ~(P = {ring_0 k}) /\
                                    (exists s. s IN S /\ s SUBSET P)} /\
                               IMAGE I q SUBSET Q)})
                     x
                     n)),
               N)
              g
              (actN g))),
         SND
         (tensor_module (integer_mod_ring p)
         ((subgroup_generated
           (s_unit_group (subfield_generated k e)
           {Q | prime_ideal (ring_of_integers (subfield_generated k e)) Q /\
                (exists q.
                     q IN
                     {P | prime_ideal
                          (ring_of_integers (subfield_generated k kk))
                          P /\
                          ~(P = {ring_0 k}) /\
                          (exists s. s IN S /\ s SUBSET P)} /\
                     IMAGE I q SUBSET Q)})
           {x | x IN ring_carrier (subfield_generated k e) /\
                ring_pow (subfield_generated k e) x p =
                ring_1 (subfield_generated k e)},
           (\n x.
                group_zpow
                (s_unit_group (subfield_generated k e)
                {Q | prime_ideal (ring_of_integers (subfield_generated k e))
                     Q /\
                     (exists q.
                          q IN
                          {P | prime_ideal
                               (ring_of_integers (subfield_generated k kk))
                               P /\
                               ~(P = {ring_0 k}) /\
                               (exists s. s IN S /\ s SUBSET P)} /\
                          IMAGE I q SUBSET Q)})
                x
                n)),
          N)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC
      "mup")) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> try fst(dest_var(lhs(concl
      th))) = "K" with Failure _ -> false)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `field(integer_mod_ring p) /\ ring_char(integer_mod_ring p) = p
      /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_IMP_NZ];
       ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `kk:A->bool`; `e:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "prof" (el 0 ths) THEN LABEL_TAC "open" (el 3 ths) THEN
    LABEL_TAC "epi" (el 7 ths) THEN LABEL_TAC "ker" (el 8 ths)) THEN
  SUBGOAL_THEN `topological_group
     (galois_group(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I)
     (krull_topology(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I) /\
   group_homomorphism
     (galois_group(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I,
      galois_group(subfield_generated k kk,subfield_generated k e) I)
     (\f x. if x IN e then f x else x)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "prof" (fun th -> MESON_TAC[th; profinite_group]);
      USE_THEN "epi" (fun th -> MESON_TAC[th; group_epimorphism])];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map
     (krull_topology(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I,
      discrete_topology(group_carrier(galois_group(subfield_generated k
          kk,subfield_generated k e) I)))
     (\f x. if x IN e then f x else x)` (LABEL_TAC "cont") THENL
   [MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring)
       kk,subfield_generated k (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
     `galois_group(subfield_generated (k:A ring) kk,subfield_generated k e)
         I`;
     `krull_topology(subfield_generated (k:A ring) kk,subfield_generated k
         (maximal_unramified_outside
        (subfield_generated k {},k) I (S:(A->bool)->bool))) I`;
     `\f x:A. if x IN e then f x else x`]
     CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(subgroup_generated (s_unit_group (subfield_generated (k:A
      ring) e) {Q | prime_ideal (ring_of_integers (subfield_generated (k:A
          ring) e)) Q /\ (?q. q IN {P | prime_ideal (ring_of_integers
              (subfield_generated k kk)) P /\ ~(P = {ring_0 k}) /\ (?s. s IN S
                  /\ s SUBSET P)} /\ IMAGE I q SUBSET Q)}) {x | x IN
                      ring_carrier (subfield_generated (k:A ring) e) /\
                          ring_pow (subfield_generated (k:A ring) e) x p =
                              ring_1 (subfield_generated (k:A ring) e)},(\n x.
                                  group_zpow (s_unit_group (subfield_generated
                                      (k:A ring) e) {Q | prime_ideal
        (ring_of_integers (subfield_generated (k:A ring) e)) Q /\ (?q. q IN {P
            | prime_ideal (ring_of_integers (subfield_generated k kk)) P /\
                ~(P = {ring_0 k}) /\ (?s. s IN S /\ s SUBSET P)} /\ IMAGE I q
                    SUBSET Q)}) x n)) = kummer_roots (unit_group
                        (subfield_generated (k:A ring) e),(\j x. group_zpow
                            (unit_group (subfield_generated (k:A ring) e)) x
                                j)) p` (LABEL_TAC "mueq") THENL
   [REWRITE_TAC[KUMMER_ROOTS_UNIT_GROUP_EQ; s_unit_group;
       GROUP_ZPOW_SUBGROUP_GENERATED; PAIR_EQ] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT_GEN THEN REWRITE_TAC[GSYM
        s_unit_group] THEN
    GEN_REWRITE_TAC I [SUBSET] THEN X_GEN_TAC `x:A` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) e`; `{Q | prime_ideal
        (ring_of_integers (subfield_generated (k:A ring) e)) Q /\ (?q. q IN {P
            | prime_ideal (ring_of_integers (subfield_generated k kk)) P /\
                ~(P = {ring_0 k}) /\ (?s. s IN S /\ s SUBSET P)} /\ IMAGE I q
                    SUBSET Q)}`; `x:A`; `p:num`]
                        NUMBER_FIELD_ROOT_OF_UNITY_S_UNIT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[LE_1]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  USE_THEN "mueq" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) kk`;
      `subfield_generated (k:A ring) (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I
              (S:(A->bool)->bool))`; `p:num`]
                  DISCRETE_GROUP_MODULE_KUMMER_ROOTS_INTEGER_MOD_RING) THEN
   DISCH_THEN(LABEL_TAC "mud") THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) kk`;
      `subfield_generated (k:A ring) e`; `p:num`]
          DISCRETE_GROUP_MODULE_KUMMER_ROOTS_INTEGER_MOD_RING) THEN
   DISCH_THEN(LABEL_TAC "mued") THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
      `galois_group(subfield_generated (k:A ring) kk,subfield_generated (k:A
          ring) (maximal_unramified_outside (subfield_generated (k:A ring)
              {},k) I (S:(A->bool)->bool))) I`;
                  `krull_topology(subfield_generated (k:A ring)
                      kk,subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I`;
                                  `galois_group(subfield_generated (k:A ring)
                                      kk,subfield_generated k e) I`; `\f x:A.
        if x IN e then f x else x`; `(N:D group#(int->D->D))`;
            `actN:(A->A)->D->D`]
    DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE)) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "npd") THEN
  USE_THEN "mud" (fun mud -> USE_THEN "npd" (fun npd ->
    FIRST_ASSUM((fun tg -> MP_TAC(BETA_RULE(MATCH_MP
        DISCRETE_GROUP_MODULE_TENSOR_MODULE (CONJ tg (CONJ mud npd))))) o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
          "topological_group" with Failure _ -> false)))) THEN
   DISCH_THEN(LABEL_TAC "tmd") THEN
  SUBGOAL_THEN `module_dimension (integer_mod_ring p)
      (group_continuous_cohomology (galois_group(subfield_generated (k:A ring)
          kk,subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I) (krull_topology(subfield_generated
                      (k:A ring) kk,subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I)
                                  (tensor_module (integer_mod_ring p)
                                      (kummer_roots (unit_group
        (subfield_generated (k:A ring) (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool)))) x j)) p,(N:D
                                group#(int->D->D)))) (\g. tensor_module_map
                                    (integer_mod_ring p) (kummer_roots
                                        (unit_group (subfield_generated (k:A
        ring) (maximal_unramified_outside (subfield_generated (k:A ring)
            {},k) I (S:(A->bool)->bool))),(\j x. group_zpow
                (unit_group (subfield_generated (k:A ring)
                    (maximal_unramified_outside (subfield_generated (k:A ring)
                        {},k) I (S:(A->bool)->bool)))) x j)) p,(N:D
                            group#(int->D->D))) (kummer_roots (unit_group
                                (subfield_generated (k:A ring)
                                    (maximal_unramified_outside
                                        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
            (subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I
                    (S:(A->bool)->bool)))) x j)) p,(N:D group#(int->D->D)))
                        (\x. (g:A->A) x) ((actN:(A->A)->D->D) (\x. if x IN e
                            then g x else x))) 0) =
                module_dimension (integer_mod_ring p) (subgroup_generated
                    (FST(tensor_module (integer_mod_ring p) (kummer_roots
                        (unit_group (subfield_generated (k:A ring)
                            (maximal_unramified_outside (subfield_generated
                                (k:A ring) {},k) I
                                    (S:(A->bool)->bool))),(\j x. group_zpow
                                        (unit_group (subfield_generated (k:A
        ring) (maximal_unramified_outside (subfield_generated (k:A ring)
            {},k) I (S:(A->bool)->bool)))) x j)) p,(N:D
                group#(int->D->D))))) (group_invariants
                    (galois_group(subfield_generated (k:A ring)
                        kk,subfield_generated (k:A ring)
                            (maximal_unramified_outside (subfield_generated
                                (k:A ring) {},k) I
                                    (S:(A->bool)->bool))) I) (tensor_module
                                        (integer_mod_ring p) (kummer_roots
        (unit_group (subfield_generated (k:A ring) (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool)))) x j)) p,(N:D
                                group#(int->D->D)))) (\g. tensor_module_map
                                    (integer_mod_ring p) (kummer_roots
                                        (unit_group (subfield_generated (k:A
        ring) (maximal_unramified_outside (subfield_generated (k:A ring)
            {},k) I (S:(A->bool)->bool))),(\j x. group_zpow
                (unit_group (subfield_generated (k:A ring)
                    (maximal_unramified_outside (subfield_generated (k:A ring)
                        {},k) I (S:(A->bool)->bool)))) x j)) p,(N:D
                            group#(int->D->D))) (kummer_roots (unit_group
                                (subfield_generated (k:A ring)
                                    (maximal_unramified_outside
                                        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
            (subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I
                    (S:(A->bool)->bool)))) x j)) p,(N:D group#(int->D->D)))
                        (\x. (g:A->A) x) ((actN:(A->A)->D->D) (\x. if x IN e
                            then g x else x)))), SND(tensor_module
                                (integer_mod_ring p) (kummer_roots (unit_group
                                    (subfield_generated (k:A ring)
                                        (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I
            (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                (subfield_generated (k:A ring) (maximal_unramified_outside
                    (subfield_generated (k:A ring) {},k) I
                        (S:(A->bool)->bool)))) x j)) p,(N:D
                            group#(int->D->D)))))` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN
    REWRITE_TAC[RIGHT_EXISTS_AND_THM; GSYM ISOMORPHIC_MODULE_GEN] THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `galois_group(subfield_generated (k:A
        ring) kk,subfield_generated (k:A ring) (maximal_unramified_outside
            (subfield_generated (k:A ring) {},k) I
                (S:(A->bool)->bool))) I`; `krull_topology(subfield_generated
                    (k:A ring) kk,subfield_generated (k:A ring)
                        (maximal_unramified_outside (subfield_generated (k:A
                            ring) {},k) I (S:(A->bool)->bool))) I`;
                                `tensor_module (integer_mod_ring p)
                                    (kummer_roots (unit_group
                                        (subfield_generated (k:A ring)
        (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                (subfield_generated (k:A ring) (maximal_unramified_outside
                    (subfield_generated (k:A ring) {},k) I
                        (S:(A->bool)->bool)))) x j)) p,(N:D
                            group#(int->D->D)))`; `(\g. tensor_module_map
                                (integer_mod_ring p) (kummer_roots (unit_group
                                    (subfield_generated (k:A ring)
                                        (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I
            (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                (subfield_generated (k:A ring) (maximal_unramified_outside
                    (subfield_generated (k:A ring) {},k) I
                        (S:(A->bool)->bool)))) x j)) p,(N:D
                            group#(int->D->D))) (kummer_roots (unit_group
                                (subfield_generated (k:A ring)
                                    (maximal_unramified_outside
                                        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
            (subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I
                    (S:(A->bool)->bool)))) x j)) p,(N:D group#(int->D->D)))
                        (\x. (g:A->A) x) ((actN:(A->A)->D->D) (\x. if x IN e
                            then g x else x)))`]
                                GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
    ANTS_TAC THENL [USE_THEN "tmd" (ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE
        I [discrete_group_module]); ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN USE_THEN "prof"
         (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "tmd" ACCEPT_TAC;
      MATCH_MP_TAC MODULE_SUBMODULE THEN REWRITE_TAC[PAIR] THEN
      USE_THEN "tmd" (fun th -> let gm = CONJUNCT1(GEN_REWRITE_RULE I
          [discrete_group_module] th) in
        REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I [group_module] gm); MATCH_MP
            SUBMODULE_GROUP_INVARIANTS gm])];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_invariants (galois_group(subfield_generated (k:A ring)
      kk,subfield_generated (k:A ring) (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))
              I) (tensor_module (integer_mod_ring p) (kummer_roots (unit_group
                  (subfield_generated (k:A ring) (maximal_unramified_outside
                      (subfield_generated (k:A ring) {},k) I
                          (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                              (subfield_generated (k:A ring)
                                  (maximal_unramified_outside
                                      (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) x j)) p,(N:D group#(int->D->D)))) (\g.
            tensor_module_map (integer_mod_ring p) (kummer_roots (unit_group
                (subfield_generated (k:A ring) (maximal_unramified_outside
                    (subfield_generated (k:A ring) {},k) I
                        (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                            (subfield_generated (k:A ring)
                                (maximal_unramified_outside
                                    (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) x j))
        p,(N:D group#(int->D->D))) (kummer_roots (unit_group
            (subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I
                    (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                        (subfield_generated (k:A ring)
                            (maximal_unramified_outside (subfield_generated
                                (k:A ring) {},k) I
                                    (S:(A->bool)->bool)))) x j)) p,(N:D
                                        group#(int->D->D))) (\x. (g:A->A) x)
        ((actN:(A->A)->D->D) (\x. if x IN e then g x else x))) =
            group_invariants (galois_group(subfield_generated (k:A ring)
                kk,subfield_generated k e) I) (tensor_module (integer_mod_ring
                    p) (kummer_roots (unit_group (subfield_generated (k:A
                        ring) (maximal_unramified_outside (subfield_generated
                            (k:A ring) {},k) I
                                (S:(A->bool)->bool))),(\j x. group_zpow
                                    (unit_group (subfield_generated (k:A ring)
                                        (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))))
            x j)) p,(N:D group#(int->D->D)))) (\d. tensor_module_map
                (integer_mod_ring p) (kummer_roots (unit_group
                    (subfield_generated (k:A ring) (maximal_unramified_outside
                        (subfield_generated (k:A ring) {},k) I
                            (S:(A->bool)->bool))),(\j x. group_zpow
                                (unit_group (subfield_generated (k:A ring)
                                    (maximal_unramified_outside
                                        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) x j)) p,(N:D group#(int->D->D)))
            (kummer_roots (unit_group (subfield_generated (k:A ring)
                (maximal_unramified_outside (subfield_generated (k:A ring)
                    {},k) I (S:(A->bool)->bool))),(\j x. group_zpow
                        (unit_group (subfield_generated (k:A ring)
                            (maximal_unramified_outside (subfield_generated
                                (k:A ring) {},k) I
                                    (S:(A->bool)->bool)))) x j)) p,(N:D
                                        group#(int->D->D))) (\x. (d:A->A) x)
        ((actN:(A->A)->D->D) d))` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
        `galois_group(subfield_generated (k:A ring) kk,subfield_generated (k:A
            ring) (maximal_unramified_outside (subfield_generated (k:A ring)
                {},k) I (S:(A->bool)->bool))) I`;
                    `galois_group(subfield_generated (k:A ring)
                        kk,subfield_generated k e) I`; `kummer_roots
                            (unit_group (subfield_generated (k:A ring)
                                (maximal_unramified_outside
                                    (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))),(\j x.
        group_zpow (unit_group (subfield_generated (k:A ring)
            (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) x j)) p`; `(N:D
                    group#(int->D->D))`; `\g x:A. (g:A->A) x`;
                             `\g. (actN:(A->A)->D->D) (\x. if x IN e then g x
                                 else x)`; `\d x:A. (d:A->A) x`;
                                     `actN:(A->A)->D->D`;
                             `\f x:A. if x IN e then f x else x`]
                                 GROUP_INVARIANTS_TENSOR_EPIMORPHISM)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `p:num`]
        MAXIMAL_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN e` (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "mup" (MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A
      ring`; `S:(A->bool)->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD;
       FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
   DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `maximal_unramified_outside (subfield_generated
      (k:A ring) {},k) I (S:(A->bool)->bool)`; `e:A->bool`; `p:num`]
          KUMMER_ROOTS_SUBFIELD_IDENTITY_ISOMORPHISM) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "mup" (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `(e:A->bool) SUBSET maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)`
            THEN USE_THEN "mup" MP_TAC THEN
    REWRITE_TAC[IMP_IMP] THEN MATCH_ACCEPT_TAC SUBSET_TRANS;
    DISCH_THEN(LABEL_TAC "muiso")] THEN
  SUBGOAL_THEN `discrete_group_module (integer_mod_ring p)
      (galois_group(subfield_generated (k:A ring) kk,subfield_generated k e)
          I) (krull_topology(subfield_generated (k:A ring)
              kk,subfield_generated k e) I) (kummer_roots (unit_group
                  (subfield_generated (k:A ring) (maximal_unramified_outside
                      (subfield_generated (k:A ring) {},k) I
                          (S:(A->bool)->bool))),(\j x. group_zpow (unit_group
                              (subfield_generated (k:A ring)
                                  (maximal_unramified_outside
                                      (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))) x j)) p) (\h x:A. (h:A->A) x)`
            (LABEL_TAC "mukd") THENL
   [MATCH_MP_TAC(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) kk,subfield_generated k e)
           I`; `krull_topology(subfield_generated (k:A ring)
               kk,subfield_generated k e) I`; `kummer_roots (unit_group
                   (subfield_generated (k:A ring) e),(\j x. group_zpow
                       (unit_group (subfield_generated (k:A ring) e)) x j))
                           p`; `\f x:A. (f:A->A) x`]
                               DISCRETE_GROUP_MODULE_TRANSPORT) THEN
    EXISTS_TAC `\x:A. x` THEN USE_THEN "mued" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "muiso" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [USE_THEN "mud" (fun th -> ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I
         [group_module]
        (CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] th)))));
      ALL_TAC] THEN
    USE_THEN "muiso" (MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
        [GROUP_ISOMORPHISM] o CONJUNCT2 o
                      GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
    REWRITE_TAC[IMAGE_ID] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "mued" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_action] o
        CONJUNCT1 o CONJUNCT2 o
                     GEN_REWRITE_RULE I [group_module] o CONJUNCT1 o
                         GEN_REWRITE_RULE I [discrete_group_module]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
      `galois_group(subfield_generated (k:A ring) kk,subfield_generated k e)
          I`; `kummer_roots (unit_group (subfield_generated (k:A ring)
              (maximal_unramified_outside (subfield_generated (k:A ring)
                  {},k) I (S:(A->bool)->bool))),(\j x. group_zpow
                      (unit_group (subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool)))) x
                                  j)) p`; `kummer_roots (unit_group
                                      (subfield_generated (k:A ring) e),(\j x.
        group_zpow (unit_group (subfield_generated (k:A ring) e)) x j)) p`;
            `(N:D group#(int->D->D))`; `\h x:A. (h:A->A) x`; `\h:A->A. h`;
                           `actN:(A->A)->D->D`; `\x:A. x`]
                               GROUP_INVARIANTS_TENSOR_DIMENSION_ISOMORPHIC))
                                   THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "muiso" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "mukd" (fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
        [discrete_group_module] th)]) THEN
    USE_THEN "mued" (fun th -> REWRITE_TAC[REWRITE_RULE[ETA_AX]
        (CONJUNCT1(GEN_REWRITE_RULE I [discrete_group_module] th))]) THEN
    REWRITE_TAC[group_module_homomorphism] THEN
    USE_THEN "muiso" (fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
        [MODULE_ISOMORPHISM_GEN] th)]);
    DISCH_THEN ACCEPT_TAC]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_SHAPIRO_DIMENSION = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (ff:A->bool) (D:(A->A)->bool) (V:B group)
     (e:int->B->B)
    (act:(A->A)->B->B).
     prime p /\ ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     ff IN finite_galois_subfields(subfield_generated k {},k) I /\
     ff SUBSET maximal_unramified_outside (subfield_generated k {},k)
         I S /\
     D subgroup_of galois_group(subfield_generated k {},subfield_generated k ff) I /\
     group_module (integer_mod_ring p)
       (galois_group(subfield_generated k {},subfield_generated k ff)
           I) (V,e) act /\
     FINITE(group_carrier V)
     ==> !n. module_dimension (integer_mod_ring p)
               (group_continuous_cohomology
                 (galois_group(subfield_generated k {},
                   subfield_generated k (maximal_unramified_outside
                       (subfield_generated k {},k) I S)) I)
                 (krull_topology(subfield_generated k {},
                   subfield_generated k (maximal_unramified_outside
                       (subfield_generated k {},k) I S)) I)
                 (group_coinduced (galois_group(subfield_generated k {},subfield_generated k ff) I) D
                    (V,e) act)
                 (\s. group_coinduced_action
                        (galois_group(subfield_generated k {},subfield_generated k ff) I)
                        (\x. if x IN ff then s x else x)) n) =
             module_dimension (integer_mod_ring p)
               (group_continuous_cohomology
                 (galois_group(subfield_generated k (fixed_field
                     (subfield_generated k ff) D),
                   subfield_generated k (maximal_unramified_outside
                       (subfield_generated k {},k) I S)) I)
                 (krull_topology(subfield_generated k (fixed_field
                     (subfield_generated k ff) D),
                   subfield_generated k (maximal_unramified_outside
                       (subfield_generated k {},k) I S)) I)
                 (V,e) (\g. act (\x. if x IN ff then g x else x)) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `field(integer_mod_ring p) /\ ring_char(integer_mod_ring p) =
      p` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR]; ALL_TAC]
       THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IMAGE_I] o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "IN" &&
                         rand(rator(concl th)) = `ff:A->bool` with Failure _
                             -> false)) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (k:A ring) ff) = ff`
      (LABEL_TAC "cff") THENL
   [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN FIRST_ASSUM
       ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `number_field(subfield_generated (k:A ring) ff)` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`subfield_generated (k:A ring) {}`;
        `I:A->A`] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(subfield_generated (k:A
      ring) {},
                                                  subfield_generated k ff)
        I))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `ff:A->bool`;
      `D:(A->A)->bool`] GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FIXED_FIELD_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kfsub") (CONJUNCTS_THEN2 (LABEL_TAC
      "kfff")
    (CONJUNCTS_THEN2 (LABEL_TAC "kfnf") (CONJUNCTS_THEN2 (LABEL_TAC "kffgs")
    (CONJUNCTS_THEN2 (LABEL_TAC "gfk") (LABEL_TAC "pre")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`;
      `ring_carrier(subfield_generated (k:A ring) {})`;
                 `ff:A->bool`]
                     GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_LEVEL) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; NUMBER_FIELD_PRIME_SUBFIELD];
       ALL_TAC] THEN
  DISCH_THEN(MP_TAC o hd o filter (fun th -> try
      fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"
                                             with Failure _ -> false) o
        CONJUNCTS) THEN
  DISCH_THEN(LABEL_TAC "piepi") THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
      `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I`; `galois_group(subfield_generated
                      (k:A ring) {},subfield_generated k ff) I`; `\f
                          x:A. if x IN ff then f x else x`; `D:(A->A)->bool`;
                              `(V:B group,e:int->B->B)`; `act:(A->A)->B->B`]
    GROUP_COINDUCED_INFLATION_ISOMORPHISM)) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]; ALL_TAC] THEN
   USE_THEN "pre" (fun th -> REWRITE_TAC[th]) THEN
   DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hsub") (CONJUNCTS_THEN2 (LABEL_TAC
       "infm")
    (CONJUNCTS_THEN2 (LABEL_TAC "e4ciso") (LABEL_TAC "e4chom")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `fixed_field
      (subfield_generated (k:A ring) ff) (D:(A->A)->bool)`; `ff:A->bool`]
          GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_LEVEL) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "profk" (el 0 ths) THEN LABEL_TAC "openk" (el 3 ths) THEN
    LABEL_TAC "epik" (el 7 ths) THEN LABEL_TAC "kerk" (el 8 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`;
      `ring_carrier(subfield_generated (k:A ring) {})`; `ff:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_LEVEL) THEN
   REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
       NUMBER_FIELD_PRIME_SUBFIELD]; ALL_TAC] THEN
   DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "prof0" (el 0 ths) THEN LABEL_TAC "open0" (el 3 ths) THEN
        LABEL_TAC "ker0" (el 8 ths)) THEN
  SUBGOAL_THEN `subgroup_generated (galois_group(subfield_generated (k:A ring)
      {},subfield_generated k ff) I) D =
          galois_group(subfield_generated (k:A ring) (fixed_field
              (subfield_generated (k:A ring) ff)
                  (D:(A->A)->bool)),subfield_generated k ff) I` (LABEL_TAC
                      "heq") THENL
   [REWRITE_TAC[GROUPS_EQ; CONJUNCT2 SUBGROUP_GENERATED; CONJUNCT2
       GALOIS_GROUP] THEN
    USE_THEN "gfk" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN FIRST_ASSUM
        ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `discrete_group_module (integer_mod_ring p)
      (galois_group(subfield_generated (k:A ring) (fixed_field
          (subfield_generated (k:A ring) ff)
              (D:(A->A)->bool)),subfield_generated (k:A ring)
                  (maximal_unramified_outside (subfield_generated (k:A ring)
                      {},k) I (S:(A->bool)->bool))) I)
                          (krull_topology(subfield_generated (k:A ring)
                              (fixed_field (subfield_generated (k:A ring) ff)
                                  (D:(A->A)->bool)),subfield_generated (k:A
                                      ring) (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))
            I) (V:B group,e:int->B->B) (\g. (act:(A->A)->B->B) (\x. if x IN ff
                then g x else x))`
   (LABEL_TAC "infd") THENL
   [MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) (fixed_field
           (subfield_generated (k:A ring) ff)
               (D:(A->A)->bool)),subfield_generated (k:A ring)
                   (maximal_unramified_outside (subfield_generated (k:A ring)
                       {},k) I (S:(A->bool)->bool))) I`;
                           `krull_topology(subfield_generated (k:A ring)
                               (fixed_field (subfield_generated (k:A ring) ff)
                                   (D:(A->A)->bool)),subfield_generated (k:A
                                       ring) (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))
            I`; `galois_group(subfield_generated (k:A ring) (fixed_field
                (subfield_generated (k:A ring) ff)
                    (D:(A->A)->bool)),subfield_generated k ff) I`; `\f x:A. if
                        x IN ff then f x else x`; `(V:B group,e:int->B->B)`;
                            `act:(A->A)->B->B`]
      DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "profk" (fun th -> MESON_TAC[th; profinite_group]);
      USE_THEN "epik" (fun th -> MESON_TAC[th; group_epimorphism]);
      MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) (fixed_field
                         (subfield_generated (k:A ring) ff)
                         (D:(A->A)->bool)),subfield_generated (k:A ring)
                         (maximal_unramified_outside (subfield_generated (k:A
                         ring) {},k) I (S:(A->bool)->bool))) I`;
                     `galois_group(subfield_generated (k:A ring) (fixed_field
                         (subfield_generated (k:A ring) ff)
                         (D:(A->A)->bool)),subfield_generated k ff) I`;
                     `krull_topology(subfield_generated (k:A ring) (fixed_field
                         (subfield_generated (k:A ring) ff)
                         (D:(A->A)->bool)),subfield_generated (k:A ring)
                         (maximal_unramified_outside (subfield_generated (k:A
                         ring) {},k) I (S:(A->bool)->bool))) I`;
                     `\f x:A. if x IN ff then f x else x`]
                            CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [USE_THEN "profk" (fun th -> MESON_TAC[th;
           profinite_group]);
                        USE_THEN "epik" (fun th -> MESON_TAC[th;
                            group_epimorphism])];
        DISCH_THEN SUBST1_TAC THEN USE_THEN "kerk" SUBST1_TAC THEN USE_THEN
            "openk" ACCEPT_TAC];
      USE_THEN "heq" (fun th -> REWRITE_TAC[GSYM th]) THEN
          ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `fixed_field
      (subfield_generated (k:A ring) ff) (D:(A->A)->bool)`; `integer_mod_ring
          p`; `(V:B group,e:int->B->B)`;
                 `\g. (act:(A->A)->B->B) (\x. if x IN ff then g x else x)`]
    GROUP_CONTINUOUS_SHAPIRO_UNRAMIFIED_OUTSIDE_SUBFIELD_DIMENSION) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[FST] THEN
    UNDISCH_TAC `(ff:A->bool) SUBSET maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)`
            THEN USE_THEN "kfff" MP_TAC THEN
    REWRITE_TAC[IMP_IMP] THEN MATCH_ACCEPT_TAC SUBSET_TRANS;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xpd") (CONJUNCTS_THEN2 (LABEL_TAC
        "xpf") (LABEL_TAC "e2a")))] THEN
  SUBGOAL_THEN `discrete_group_module (integer_mod_ring p)
      (galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I) (krull_topology(subfield_generated
                      (k:A ring) {},subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I)
                                  (group_coinduced
                                      (galois_group(subfield_generated (k:A
        ring) {},subfield_generated k ff) I) D (V:B group,e:int->B->B)
            (act:(A->A)->B->B))
                  (\s. group_coinduced_action (galois_group(subfield_generated
                      (k:A ring) {},subfield_generated k ff) I) (\x.
                          if x IN ff then s x else x))` (LABEL_TAC "xd") THENL
   [MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))) I`;
                       `krull_topology(subfield_generated (k:A ring) {},subfield_generated (k:A ring)
                               (maximal_unramified_outside (subfield_generated
                                   (k:A ring) {},k) I
                                       (S:(A->bool)->bool))) I`;
        `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`; `\f x:A. if x IN ff then f x else
                x`; `group_coinduced (galois_group(subfield_generated (k:A
                    ring) {},subfield_generated k ff) I) D (V:B
                        group,e:int->B->B) (act:(A->A)->B->B)`;
                            `group_coinduced_action
                                (galois_group(subfield_generated (k:A ring)
                                    {},subfield_generated k ff)
                                        I):(A->A)->((A->A)->B)->((A->A)->B)`]
      DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "prof0" (fun th -> MESON_TAC[th; profinite_group]);
      USE_THEN "piepi" (fun th -> MESON_TAC[th; group_epimorphism]);
      MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I`;
                                  `galois_group(subfield_generated (k:A ring)
                                      {},subfield_generated k ff) I`;
                                  `krull_topology(subfield_generated
                      (k:A ring) {},subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I`;
        `\f x:A. if x IN ff then f x else x`]
            CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [USE_THEN "prof0" (fun th -> MESON_TAC[th;
           profinite_group]);
                        USE_THEN "piepi" (fun th -> MESON_TAC[th;
                            group_epimorphism])];
        DISCH_THEN SUBST1_TAC THEN USE_THEN "ker0" SUBST1_TAC THEN USE_THEN
            "open0" ACCEPT_TAC];
      MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN
          ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  USE_THEN "e4ciso" (fun th -> MP_TAC(ISPECL [`integer_mod_ring p`;
      `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I`; `krull_topology(subfield_generated
                      (k:A ring) {},subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I`;
                                  `group_coinduced
                                      (galois_group(subfield_generated (k:A
        ring) {},subfield_generated k ff) I) D (V:B group,e:int->B->B)
            (act:(A->A)->B->B)`;
      `(\s. group_coinduced_action (galois_group(subfield_generated (k:A ring)
          {},subfield_generated k ff) I) (\x. if x IN ff then s x else
              x)):(A->A)->((A->A)->B)->((A->A)->B)`; `group_coinduced
                  (galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I)
        (group_carrier(galois_group(subfield_generated (k:A ring) (fixed_field
            (subfield_generated (k:A ring) ff)
                (D:(A->A)->bool)),subfield_generated (k:A ring)
                    (maximal_unramified_outside (subfield_generated (k:A ring)
                        {},k) I (S:(A->bool)->bool))) I)) (V:B
                            group,e:int->B->B) (\g:A->A. (act:(A->A)->B->B)
                                (\x. if x IN ff then g x else x))`;
                                    `group_coinduced_action
                                        (galois_group(subfield_generated (k:A
        ring) {},subfield_generated (k:A ring)
            (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))
                    I):(A->A)->((A->A)->B)->((A->A)->B)`; rand(concl th)]
    GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHIC_DIMENSION)) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cohiso")] THEN
  X_GEN_TAC `n:num` THEN USE_THEN "cohiso" (fun th -> REWRITE_TAC[GSYM(SPEC
      `n:num` th)]) THEN
   USE_THEN "e2a" (fun th -> REWRITE_TAC[th]));;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_COINDUCED = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (ff:A->bool) (D:(A->A)->bool) (V:B group)
     (e:int->B->B)
    (act:(A->A)->B->B) (iota0:A->complex) (c:A->A).
    prime p /\
    ~(p = 2) /\
    ring_char k = 0 /\
    algebraically_closed_field k /\
    galois_extension (subfield_generated k {},k) I /\
    FINITE S /\
    (forall s.
         s IN S
         ==> prime_ideal (ring_of_integers (subfield_generated k {}))
             s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers (subfield_generated k {}))
    {ring_of_num k p} IN
    S /\
    ff IN finite_galois_subfields (subfield_generated k {},k) I /\
    ff SUBSET
    maximal_unramified_outside (subfield_generated k {},k) I S /\
    {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} SUBSET ff /\
    D subgroup_of
    galois_group (subfield_generated k {},subfield_generated k ff) I /\
    coprime (CARD D,p) /\
    group_module (integer_mod_ring p)
    (galois_group (subfield_generated k {},subfield_generated k ff)
    I)
    (V,e)
    act /\
    FINITE (group_carrier V) /\
    ring_monomorphism (k,complex_ring) iota0 /\
    c IN
    group_carrier
    (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I) /\
    (forall x.
         x IN
         maximal_unramified_outside (subfield_generated k {},k) I S
         ==> iota0 (c x) = cnj (iota0 x))
    ==> (&(module_dimension (integer_mod_ring p)
         (group_continuous_cohomology
          (galois_group
           (subfield_generated k {},
            subfield_generated k
            (maximal_unramified_outside (subfield_generated k {},k) I
            S))
          I)
          (krull_topology
           (subfield_generated k {},
            subfield_generated k
            (maximal_unramified_outside (subfield_generated k {},k) I
            S))
          I)
          (group_coinduced
           (galois_group
            (subfield_generated k {},subfield_generated k ff)
           I)
           D
           (V,e)
          act)
          (\s.
               group_coinduced_action
               (galois_group
                (subfield_generated k {},subfield_generated k ff)
               I)
               (\x. if x IN ff then s x else x))
         0)):int) +
        &(module_dimension (integer_mod_ring p)
         (group_continuous_cohomology
          (galois_group
           (subfield_generated k {},
            subfield_generated k
            (maximal_unramified_outside (subfield_generated k {},k) I
            S))
          I)
          (krull_topology
           (subfield_generated k {},
            subfield_generated k
            (maximal_unramified_outside (subfield_generated k {},k) I
            S))
          I)
          (group_coinduced
           (galois_group
            (subfield_generated k {},subfield_generated k ff)
           I)
           D
           (V,e)
          act)
          (\s.
               group_coinduced_action
               (galois_group
                (subfield_generated k {},subfield_generated k ff)
               I)
               (\x. if x IN ff then s x else x))
         2)) +
        &(module_dimension (integer_mod_ring p)
         (group_coinduced
          (galois_group
           (subfield_generated k {},subfield_generated k ff)
          I)
          D
          (V,e)
         act)) -
        &(module_dimension (integer_mod_ring p)
         (group_continuous_cohomology
          (galois_group
           (subfield_generated k {},
            subfield_generated k
            (maximal_unramified_outside (subfield_generated k {},k) I
            S))
          I)
          (krull_topology
           (subfield_generated k {},
            subfield_generated k
            (maximal_unramified_outside (subfield_generated k {},k) I
            S))
          I)
          (group_coinduced
           (galois_group
            (subfield_generated k {},subfield_generated k ff)
           I)
           D
           (V,e)
          act)
          (\s.
               group_coinduced_action
               (galois_group
                (subfield_generated k {},subfield_generated k ff)
               I)
               (\x. if x IN ff then s x else x))
         1)) -
        &(module_dimension (integer_mod_ring p)
         (subgroup_generated
          (FST
          (group_coinduced
           (galois_group
            (subfield_generated k {},subfield_generated k ff)
           I)
           D
           (V,e)
          act))
          (group_invariants
           (subgroup_generated
            (galois_group
             (subfield_generated k {},
              subfield_generated k
              (maximal_unramified_outside (subfield_generated k {},k)
               I
              S))
            I)
           {c})
           (group_coinduced
            (galois_group
             (subfield_generated k {},subfield_generated k ff)
            I)
            D
            (V,e)
           act)
          (\s.
               group_coinduced_action
               (galois_group
                (subfield_generated k {},subfield_generated k ff)
               I)
               (\x. if x IN ff then s x else x))),
          SND
          (group_coinduced
           (galois_group
            (subfield_generated k {},subfield_generated k ff)
           I)
           D
           (V,e)
          act))) =
        &0`,
  LABEL_TAC "sh" GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_SHAPIRO_DIMENSION
      THEN LABEL_TAC "twm" (INST_TYPE [`:B`,`:D`]
          GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_TWIST_COHOMOLOGY) THEN
  LABEL_TAC "h0" (INST_TYPE [`:B`,`:D`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_KUMMER_ROOTS_TENSOR_INVARIANTS) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `field(integer_mod_ring p) /\ ring_char(integer_mod_ring p) =
      p` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR]; ALL_TAC]
       THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IMAGE_I] o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "IN" &&
                         rand(rator(concl th)) = `ff:A->bool` with Failure _
                             -> false)) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (k:A ring) ff) = ff`
      (LABEL_TAC "cff") THENL
   [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN FIRST_ASSUM
       ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `number_field(subfield_generated (k:A ring) ff)` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`subfield_generated (k:A ring) {}`;
        `I:A->A`] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(subfield_generated (k:A
      ring) {},
                                                  subfield_generated k ff)
        I))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `ff:A->bool`;
      `D:(A->A)->bool`] GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FIXED_FIELD_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kfsub") (CONJUNCTS_THEN2 (LABEL_TAC
      "kfff")
    (CONJUNCTS_THEN2 (LABEL_TAC "kfnf") (CONJUNCTS_THEN2 (LABEL_TAC "kffgs")
    (CONJUNCTS_THEN2 (LABEL_TAC "gfk") (LABEL_TAC "pre")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`;
      `ring_carrier(subfield_generated (k:A ring) {})`;
                 `ff:A->bool`]
                     GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_LEVEL) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; NUMBER_FIELD_PRIME_SUBFIELD];
       ALL_TAC] THEN
  DISCH_THEN(MP_TAC o hd o filter (fun th -> try
      fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"
                                             with Failure _ -> false) o
        CONJUNCTS) THEN
  DISCH_THEN(LABEL_TAC "piepi") THEN
  SUBGOAL_THEN `(\x. if x IN ff then (c:A->A) x else x) IN
                group_carrier(galois_group(subfield_generated (k:A ring)
                    {},subfield_generated k ff) I)`
    ASSUME_TAC THENL
   [USE_THEN "piepi" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
       [group_epimorphism]) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `c:A->A` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `ff:A->bool`; `iota0:A->complex`;
                `\x. if x IN ff then (c:A->A) x else x`]
    GALOIS_GROUP_INFINITE_PLACES_COMPLEX_CONJUGATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
       ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cbinv") (CONJUNCTS_THEN2 (LABEL_TAC
      "w0in")
    (CONJUNCTS_THEN2 (LABEL_TAC "win") (CONJUNCTS_THEN2 (LABEL_TAC "wsurj")
    (CONJUNCTS_THEN2 (LABEL_TAC "weq") (CONJUNCTS_THEN2 (LABEL_TAC "wd")
        (LABEL_TAC "roots"))))))) THEN
  SUBGOAL_THEN `?z:A. z IN ff /\ ring_order (k:A ring) z = p` STRIP_ASSUME_TAC
      THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`]
       ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM] o
      check (fun th -> try rand(concl th) = `ff:A->bool` &&
                           fst(dest_const(rator(rator(concl th)))) = "SUBSET" &&
                           is_abs(rand(rand(rator(concl th)))) with Failure _
                               -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_order (k:A ring) z = p` THEN DISCH_THEN(SUBST1_TAC o
        SYM) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(subfield_generated (k:A ring) ff) /\
                ring_order (subfield_generated k ff) z = p /\
                integral_domain(subfield_generated k ff) /\ ~(p = 0)`
                    STRIP_ASSUME_TAC THENL
   [USE_THEN "cff" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; FIELD_SUBFIELD_GENERATED;
        FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `ring_order (k:A ring) z` THEN
        CONJ_TAC THENL
     [MATCH_MP_TAC RING_ORDER_SUBFIELD_GENERATED THEN USE_THEN "cff" (fun th
         -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism(galois_group(subfield_generated (k:A ring)
      {},subfield_generated k ff) I,
                   unit_group(integer_mod_ring p))
                  (\t. ring_of_int (integer_mod_ring p) (cyclotomic_character
                      (subfield_generated k ff) p t))`
    (LABEL_TAC "chihom") THENL
   [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_RING_OF_INT_HOMOMORPHISM THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `subgroup_generated (galois_group(subfield_generated (k:A ring)
      {},subfield_generated k ff) I) D =
          galois_group(subfield_generated (k:A ring) (fixed_field
              (subfield_generated k ff) D),subfield_generated k ff) I`
                  (LABEL_TAC "heq") THENL
   [REWRITE_TAC[GROUPS_EQ; CONJUNCT2 SUBGROUP_GENERATED; CONJUNCT2
       GALOIS_GROUP] THEN
    USE_THEN "gfk" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN FIRST_ASSUM
        ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module (integer_mod_ring p)
      (galois_group(subfield_generated (k:A ring) (fixed_field
          (subfield_generated k ff) D),subfield_generated k ff) I) (V:B
              group,e:int->B->B) (act:(A->A)->B->B) /\
                group_module (integer_mod_ring p)
                    (galois_group(subfield_generated (k:A ring) (fixed_field
                        (subfield_generated k ff) D),subfield_generated k ff)
                            I) (V,e) (\g:A->A v:B. (e:int->B->B) (ring_inv
                                (integer_mod_ring p) (ring_of_int
                                    (integer_mod_ring p) (cyclotomic_character
                                        (subfield_generated (k:A ring) ff) p
        g))) ((act:(A->A)->B->B) g v))` STRIP_ASSUME_TAC THENL
   [USE_THEN "heq" (fun th -> REWRITE_TAC[GSYM th]) THEN CONJ_TAC THEN
       MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
          `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`; `(V:B group,e:int->B->B)`;
                  `act:(A->A)->B->B`;
        `\t. ring_of_int (integer_mod_ring p) (cyclotomic_character
            (subfield_generated (k:A ring) ff) p t)`]
                GROUP_MODULE_INVERSE_CHARACTER_TWIST)) THEN
      ASM_REWRITE_TAC[SND]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`; `ff:A->bool`;
      `D:(A->A)->bool`; `V:B group`; `e:int->B->B`;
                  `act:(A->A)->B->B`; `iota0:A->complex`; `c:A->A`]
                      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_COINDUCED_REAL_PLACE) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "rp")] THEN
  USE_THEN "sh" (MP_TAC o SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
      `ff:A->bool`; `D:(A->A)->bool`;
                                 `V:B group`; `e:int->B->B`;
                                     `act:(A->A)->B->B`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "shn")] THEN
  USE_THEN "twm" (MP_TAC o SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
      `maximal_unramified_outside (subfield_generated (k:A ring) {},k)
          I S`; `fixed_field (subfield_generated (k:A ring) ff)
              (D:(A->A)->bool)`; `ff:A->bool`;
                                  `V:B group`; `e:int->B->B`;
                                      `act:(A->A)->B->B`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN USE_THEN "gfk" (fun th ->
       REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "twn")]
           THEN
  MP_TAC(BETA_RULE(ISPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
      `maximal_unramified_outside (subfield_generated (k:A ring) {},k)
          I S`; `fixed_field (subfield_generated (k:A ring) ff)
              (D:(A->A)->bool)`; `ff:A->bool`;
                           `(V:B group,e:int->B->B)`; `\g:A->A v:B.
                               (e:int->B->B) (ring_inv (integer_mod_ring p)
                                   (ring_of_int (integer_mod_ring p)
                                       (cyclotomic_character
        (subfield_generated (k:A ring) ff) p g))) ((act:(A->A)->B->B) g v)`]
            GALOIS_GROUP_UNRAMIFIED_OUTSIDE_LEVEL_COHOMOLOGY_1_DIMENSION)) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN USE_THEN "gfk" (fun th ->
       REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "lev")]
           THEN
  USE_THEN "h0" (MP_TAC o BETA_RULE o SPECL [`p:num`; `k:A ring`;
      `S:(A->bool)->bool`; `maximal_unramified_outside (subfield_generated
          (k:A ring) {},k) I S`; `fixed_field (subfield_generated (k:A
              ring) ff) (D:(A->A)->bool)`; `ff:A->bool`;
                           `(V:B group,e:int->B->B)`; `\g:A->A v:B.
                               (e:int->B->B) (ring_inv (integer_mod_ring p)
                                   (ring_of_int (integer_mod_ring p)
                                       (cyclotomic_character
        (subfield_generated (k:A ring) ff) p g))) ((act:(A->A)->B->B) g v)`])
            THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN USE_THEN "gfk" (fun th ->
       REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "hz")] THEN
  USE_THEN "shn" (fun sh -> USE_THEN "twn" (fun tw -> USE_THEN "lev" (fun lev
      -> USE_THEN "hz" (fun hz ->
   USE_THEN "rp" (fun rp ->
    MP_TAC(end_itlist CONJ [SPEC `0` sh; SPEC `1` sh; SPEC `2` sh; SPEC `0`
        tw; SPEC `1` tw; SPEC `2` tw;
                             lev; hz; rp])))))) THEN
   MATCH_ACCEPT_TAC(prove
   (`!x0 x1 x2 m0 m1 m2 t0 t1 t2 dx dxc dxi dmu.
       x0 = m0 /\ x1 = m1 /\ x2 = m2 /\ t0 = m0 /\ t1 = m1 /\ t2 = m2 /\ t1 =
           t2 + dxi + dmu /\ t0 = dmu /\
       &dx - &dxc = &dxi:int ==> &x0 + &x2 + &dx - &x1 - &dxc = &0:int`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD]
        THEN INT_ARITH_TAC)));;


(* ------------------------------------------------------------------------- *)
(* Tate's reduction: the defect vanishes on every finite                     *)
(* F_p[Gal(ff/Q)]-module inflated to G_S. Tate's global Euler characteristic *)
(* over Q for any finite field of characteristic p, in defect form and in    *)
(* the form of the Euler clause of poitou_tate_gw_q.                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_EULER_DEFECT_ISOMORPHIC = prove
 (`!r (G:K group) (top:K topology) (X:D group#(R->D->D)) (actX:K->D->D)
    (Y:E group#(R->E->E)) (actY:K->E->E) u (c:K).
     profinite_group G top /\
     discrete_group_module r G top X actX /\ discrete_group_module r G top Y
         actY /\
     group_module_homomorphism r G (X,Y) (actX,actY) u /\ module_isomorphism r
         (X,Y) u
     ==> (&(module_dimension r (group_continuous_cohomology G top Y actY 0)) +
          &(module_dimension r (group_continuous_cohomology G top Y actY 2)) +
          &(module_dimension r Y) -
          &(module_dimension r (group_continuous_cohomology G top Y actY 1)) -
          &(module_dimension r (subgroup_generated (FST Y)
              (group_invariants (subgroup_generated G {c}) Y actY),SND
                  Y)):int) =
         &(module_dimension r (group_continuous_cohomology G top X actX 0)) +
         &(module_dimension r (group_continuous_cohomology G top X actX 2)) +
         &(module_dimension r X) -
         &(module_dimension r (group_continuous_cohomology G top X actX 1)) -
         &(module_dimension r (subgroup_generated (FST X)
             (group_invariants (subgroup_generated G {c}) X actX),SND X))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_module (r:R ring) (G:K group) (X:D group#(R->D->D)) actX
      /\
                group_module r G (Y:E group#(R->E->E)) actY` STRIP_ASSUME_TAC
                    THENL
   [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `module (r:R ring) (X:D group#(R->D->D)) /\ module r (Y:E
      group#(R->E->E))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(X:D group#(R->D->D))`; `SND(X:D
      group#(R->D->D))`;
                 `FST(Y:E group#(R->E->E))`; `SND(Y:E group#(R->E->E))`;
                     `u:D->E`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:E->D` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. module_dimension (r:R ring) (group_continuous_cohomology
      (G:K group) top (Y:E group#(R->E->E)) actY n) =
                    module_dimension r (group_continuous_cohomology G top (X:D
                        group#(R->D->D)) actX n)`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN
    EXISTS_TAC `group_continuous_compatible_cohomology_map (G:K group) top
        (Y:E group#(R->E->E)) actY n
                  (\x:K. x) (u:D->E)` THEN
    ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
    MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM THEN
    EXISTS_TAC `\x:K. x` THEN EXISTS_TAC `w:E->D` THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_ISOMORPHISM_GEN;
        group_module_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `X:D group#(R->D->D)`; `Y:E group#(R->E->E)`;
      `u:D->E`]
    MODULE_DIMENSION_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `subgroup_generated (G:K group) {c:K}`; `X:D
      group#(R->D->D)`; `Y:E group#(R->E->E)`;
                 `actX:K->D->D`; `actY:K->E->E`; `u:D->E`]
                     GROUP_INVARIANTS_DIMENSION_ISOMORPHIC) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
      GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_FINITE_LEVEL = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (ff:A->bool) (iota0:A->complex) (c:A->A).
    prime p /\
    ~(p = 2) /\
    ring_char k = 0 /\
    algebraically_closed_field k /\
    galois_extension (subfield_generated k {},k) I /\
    FINITE S /\
    (forall s.
         s IN S
         ==> prime_ideal (ring_of_integers (subfield_generated k {}))
             s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers (subfield_generated k {}))
    {ring_of_num k p} IN
    S /\
    ff IN finite_galois_subfields (subfield_generated k {},k) I /\
    ff SUBSET
    maximal_unramified_outside (subfield_generated k {},k) I S /\
    {x | x IN ring_carrier k /\ ring_pow k x p = ring_1 k} SUBSET ff /\
    ring_monomorphism (k,complex_ring) iota0 /\
    c IN
    group_carrier
    (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I) /\
    (forall x.
         x IN
         maximal_unramified_outside (subfield_generated k {},k) I S
         ==> iota0 (c x) = cnj (iota0 x))
    ==> (!(M:(num->int)group#(int->(num->int)->(num->int)))
        (act:(A->A)->(num->int)->(num->int)).
             group_module (integer_mod_ring p)
             (galois_group
              (subfield_generated k {},subfield_generated k ff)
             I)
             M
             act /\
             FINITE (group_carrier (FST M))
             ==> (&(module_dimension (integer_mod_ring p)
                  (group_continuous_cohomology
                   (galois_group
                    (subfield_generated k {},
                     subfield_generated k
                     (maximal_unramified_outside
                      (subfield_generated k {},k)
                      I
                     S))
                   I)
                   (krull_topology
                    (subfield_generated k {},
                     subfield_generated k
                     (maximal_unramified_outside
                      (subfield_generated k {},k)
                      I
                     S))
                   I)
                   M
                   (\s. act (\x. if x IN ff then s x else x))
                  0)):int) +
                 &(module_dimension (integer_mod_ring p)
                  (group_continuous_cohomology
                   (galois_group
                    (subfield_generated k {},
                     subfield_generated k
                     (maximal_unramified_outside
                      (subfield_generated k {},k)
                      I
                     S))
                   I)
                   (krull_topology
                    (subfield_generated k {},
                     subfield_generated k
                     (maximal_unramified_outside
                      (subfield_generated k {},k)
                      I
                     S))
                   I)
                   M
                   (\s. act (\x. if x IN ff then s x else x))
                  2)) +
                 &(module_dimension (integer_mod_ring p) M) -
                 &(module_dimension (integer_mod_ring p)
                  (group_continuous_cohomology
                   (galois_group
                    (subfield_generated k {},
                     subfield_generated k
                     (maximal_unramified_outside
                      (subfield_generated k {},k)
                      I
                     S))
                   I)
                   (krull_topology
                    (subfield_generated k {},
                     subfield_generated k
                     (maximal_unramified_outside
                      (subfield_generated k {},k)
                      I
                     S))
                   I)
                   M
                   (\s. act (\x. if x IN ff then s x else x))
                  1)) -
                 &(module_dimension (integer_mod_ring p)
                  (subgroup_generated (FST M)
                   (group_invariants
                    (subgroup_generated
                     (galois_group
                      (subfield_generated k {},
                       subfield_generated k
                       (maximal_unramified_outside
                        (subfield_generated k {},k)
                        I
                       S))
                     I)
                    {c})
                    M
                   (\s. act (\x. if x IN ff then s x else x))),
                   SND M)) =
                 &0)`,
  LABEL_TAC "e1r" (INST_TYPE [`:int`,`:R`; `:num->int`,`:X`; `:num->int`,`:Y`;
      `:num->int`,`:Z`] GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_ADDITIVE)
          THEN
  LABEL_TAC "e3" (INST_TYPE [`:num->int`,`:B`]
      GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_COINDUCED) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `field(integer_mod_ring p) /\ ring_char(integer_mod_ring p) = p
      /\ ~(p = 0) /\ FINITE(ring_carrier(integer_mod_ring p))`
          STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_IMP_NZ;
       FINITE_INTEGER_MOD_RING]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IMAGE_I] o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "IN" &&
                         rand(rator(concl th)) = `ff:A->bool` with Failure _
                             -> false)) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(subfield_generated (k:A
      ring) {},subfield_generated k ff) I))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`;
      `ring_carrier(subfield_generated (k:A ring) {})`; `ff:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_LEVEL) THEN
   REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
       NUMBER_FIELD_PRIME_SUBFIELD]; ALL_TAC] THEN
   DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "prof0" (el 0 ths) THEN LABEL_TAC "open0" (el 3 ths) THEN
    LABEL_TAC "epi0" (el 7 ths) THEN LABEL_TAC "ker0" (el 8 ths)) THEN
  SUBGOAL_THEN `topological_group (galois_group(subfield_generated (k:A ring)
      {},subfield_generated (k:A ring) (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))
              I) (krull_topology(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
                      (subfield_generated (k:A ring) {},k) I
                          (S:(A->bool)->bool))) I) /\ group_homomorphism
                              (galois_group(subfield_generated (k:A ring)
                                  {},subfield_generated (k:A ring)
                                      (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))
            I, galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I) (\f x:A. if x IN ff then f x
                    else x)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "prof0" (fun th -> MESON_TAC[th; profinite_group]);
      USE_THEN "epi0" (fun th -> MESON_TAC[th; group_epimorphism])];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (krull_topology(subfield_generated (k:A ring)
      {},subfield_generated (k:A ring) (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))
              I,
        discrete_topology(group_carrier(galois_group(subfield_generated (k:A
            ring) {},subfield_generated k ff) I))) (\f x:A. if x IN ff
                then f x else x)` (LABEL_TAC "cont0") THENL
   [MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
           (subfield_generated (k:A ring) {},k) I
               (S:(A->bool)->bool))) I`;
                               `galois_group(subfield_generated (k:A ring)
                                   {},subfield_generated k ff) I`;
                               `krull_topology(subfield_generated
                   (k:A ring) {},subfield_generated (k:A ring)
                       (maximal_unramified_outside (subfield_generated (k:A
                           ring) {},k) I (S:(A->bool)->bool))) I`; `\f
                                       x:A. if x IN ff then f x else x`]
        CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN USE_THEN "ker0"
        SUBST1_TAC THEN USE_THEN "open0" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A
      ring`; `S:(A->bool)->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD;
       FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
   DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `group_mul (galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))
              I) c c = group_id (galois_group(subfield_generated (k:A ring)
                  {},subfield_generated (k:A ring)
                      (maximal_unramified_outside (subfield_generated (k:A
                          ring) {},k) I (S:(A->bool)->bool))) I)`
                              (LABEL_TAC "cinv") THENL
   [SUBGOAL_THEN `ring_carrier(subfield_generated (k:A ring)
       (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) = maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN FIRST_ASSUM
         ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->A) permutes maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)`
            ASSUME_TAC THENL
     [UNDISCH_TAC `(c:A->A) IN group_carrier(galois_group(subfield_generated
         (k:A ring) {},subfield_generated (k:A ring)
             (maximal_unramified_outside (subfield_generated (k:A ring)
                 {},k) I (S:(A->bool)->bool))) I)` THEN
                     ASM_SIMP_TAC[IN_GALOIS_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `!y:A. y IN maximal_unramified_outside (subfield_generated
        (k:A ring) {},k) I (S:(A->bool)->bool) ==> y IN ring_carrier
            k` ASSUME_TAC THENL
     [UNDISCH_TAC `maximal_unramified_outside (subfield_generated (k:A ring)
         {},k) I (S:(A->bool)->bool) subfield_of (k:A ring)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
          REWRITE_TAC[SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; FUN_EQ_THM; o_THM; I_THM] THEN
        X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN maximal_unramified_outside (subfield_generated
        (k:A ring) {},k) I (S:(A->bool)->bool)` THENL
     [ALL_TAC;
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [permutes] o
        check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
            "permutes" with Failure _ -> false)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th])] THEN
    SUBGOAL_THEN `(c:A->A) x IN maximal_unramified_outside (subfield_generated
        (k:A ring) {},k) I (S:(A->bool)->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->A) (c x) IN maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)`
            ASSUME_TAC THENL
     [ASM_MESON_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `iota0:A->complex`;
        `(c:A->A)((c:A->A) x)`; `x:A`]
      RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_SIMP_TAC[CNJ_CNJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `galois_group(subfield_generated (k:A
      ring) {},subfield_generated k ff) I`]
          ADDITIVE_ON_GROUP_MODULES_EQ_0_CYCLIC_COINDUCED) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(fun th -> W(fun (asl,w) ->
    let vs, body = strip_forall w in
    let dd = lhs(rand body) in
    MP_TAC(BETA_RULE(SPEC (list_mk_abs(vs, dd)) th)))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `module (integer_mod_ring p)
       (M1:(num->int)group#(int->(num->int)->(num->int))) /\ module
           (integer_mod_ring p) (M2:(num->int)group#(int->(num->int)->(num
               ->int))) /\ module (integer_mod_ring p)
                   (M3:(num->int)group#(int->(num->int)->(num->int)))`
                       STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
   MP_TAC(ISPECL [`integer_mod_ring p`; `(M1:(num->int)group#(int->(num->int)
       ->(num->int)))`; `(M2:(num->int)group#(int->(num->int)->(num->int)))`;
           `(M3:(num->int)group#(int->(num->int)->(num->int)))`;
               `(u:(num->int)->(num->int))`; `(v:(num->int)->(num->int))`]
                   SHORT_EXACT_MODULE_SEQUENCE_DIMENSION) THEN
   ANTS_TAC THENL
    [ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_MODULE];
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K
         ALL_TAC)))] THEN
   SUBGOAL_THEN `FINITE(group_carrier(FST
       (M1:(num->int)group#(int->(num->int)->(num->int))))) /\
           FINITE(group_carrier(FST (M3:(num->int)group#(int->(num->int)->(num
               ->int)))))` STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[CARD_MODULE_DIMENSION]; ALL_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))) I`;
                       `krull_topology(subfield_generated (k:A ring) {},subfield_generated (k:A ring)
                               (maximal_unramified_outside (subfield_generated
                                   (k:A ring) {},k) I
                                       (S:(A->bool)->bool))) I`;
        `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`; `\f x:A. if x IN ff then f x else
                x`; `(M1:(num->int)group#(int->(num->int)->(num->int)))`;
                    `(act1:(A->A)->(num->int)->(num->int))`]
      DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE)) THEN ANTS_TAC THENL
          [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))) I`;
                       `krull_topology(subfield_generated (k:A ring) {},subfield_generated (k:A ring)
                               (maximal_unramified_outside (subfield_generated
                                   (k:A ring) {},k) I
                                       (S:(A->bool)->bool))) I`;
        `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`; `\f x:A. if x IN ff then f x else
                x`; `(M2:(num->int)group#(int->(num->int)->(num->int)))`;
                    `(act2:(A->A)->(num->int)->(num->int))`]
      DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE)) THEN ANTS_TAC THENL
          [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))) I`;
                       `krull_topology(subfield_generated (k:A ring) {},subfield_generated (k:A ring)
                               (maximal_unramified_outside (subfield_generated
                                   (k:A ring) {},k) I
                                       (S:(A->bool)->bool))) I`;
        `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`; `\f x:A. if x IN ff then f x else
                x`; `(M3:(num->int)group#(int->(num->int)->(num->int)))`;
                    `(act3:(A->A)->(num->int)->(num->int))`]
      DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE)) THEN ANTS_TAC THENL
          [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`; `galois_group(subfield_generated
               (k:A ring) {},subfield_generated (k:A ring)
                   (maximal_unramified_outside (subfield_generated (k:A ring)
                       {},k) I (S:(A->bool)->bool))) I`;
                           `(M1:(num->int)group#(int->(num->int)->(num
                               ->int)))`;
                                   `(M2:(num->int)group#(int->(num->int)->(num
                                       ->int)))`;
        `(act1:(A->A)->(num->int)->(num->int))`;
            `(act2:(A->A)->(num->int)->(num->int))`; `\f x:A. if x IN ff then
                f x else x`; `(u:(num->int)->(num->int))`]
      GROUP_MODULE_HOMOMORPHISM_PULLBACK)) THEN ANTS_TAC THENL
          [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`; `galois_group(subfield_generated
               (k:A ring) {},subfield_generated (k:A ring)
                   (maximal_unramified_outside (subfield_generated (k:A ring)
                       {},k) I (S:(A->bool)->bool))) I`;
                           `(M2:(num->int)group#(int->(num->int)->(num
                               ->int)))`;
                                   `(M3:(num->int)group#(int->(num->int)->(num
                                       ->int)))`;
        `(act2:(A->A)->(num->int)->(num->int))`;
            `(act3:(A->A)->(num->int)->(num->int))`; `\f x:A. if x IN ff then
                f x else x`; `(v:(num->int)->(num->int))`]
      GROUP_MODULE_HOMOMORPHISM_PULLBACK)) THEN ANTS_TAC THENL
          [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
   USE_THEN "e1r" (MP_TAC o SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
       `integer_mod_ring p`;
     `(M1:(num->int)group#(int->(num->int)->(num->int)))`; `(\s.
         (act1:(A->A)->(num->int)->(num->int)) (\x. if x IN ff then s x else
             x))`; `(M2:(num->int)group#(int->(num->int)->(num->int)))`; `(\s.
                 (act2:(A->A)->(num->int)->(num->int)) (\x. if x IN ff then s
                     x else x))`; `(M3:(num->int)group#(int->(num->int)->(num
                         ->int)))`; `(\s.
                             (act3:(A->A)->(num->int)->(num->int)) (\x. if x
                                 IN ff then s x else x))`;
                                     `(u:(num->int)->(num->int))`;
        `(v:(num->int)->(num->int))`; `c:A->A`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
     REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `group_module (integer_mod_ring p)
       (galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I) (group_coinduced
               (galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I) (D:(A->A)->bool)
                       (M:(num->int)group#(int->(num->int)->(num->int)))
                           (act:(A->A)->(num->int)->(num->int)))
                               (group_coinduced_action
                                   (galois_group(subfield_generated (k:A ring)
                                       {},subfield_generated k ff)
        I):(A->A)->((A->A)->(num->int))->((A->A)->(num->int)))` ASSUME_TAC THENL
    [MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN
        ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]; ALL_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))) I`;
                       `krull_topology(subfield_generated (k:A ring) {},subfield_generated (k:A ring)
                               (maximal_unramified_outside (subfield_generated
                                   (k:A ring) {},k) I
                                       (S:(A->bool)->bool))) I`;
        `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`; `\f x:A. if x IN ff then f x else
                x`; `group_coinduced (galois_group(subfield_generated (k:A
                    ring) {},subfield_generated k ff) I)
                        (D:(A->A)->bool)
                            (M:(num->int)group#(int->(num->int)->(num->int)))
                                (act:(A->A)->(num->int)->(num->int))`;
                                    `(group_coinduced_action
                                        (galois_group(subfield_generated (k:A
        ring) {},subfield_generated k ff)
            I):(A->A)->((A->A)->(num->int))->((A->A)->(num->int)))`]
      DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE)) THEN ANTS_TAC THENL
          [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
               (subfield_generated (k:A ring) {},k) I
                   (S:(A->bool)->bool))) I`;
                       `krull_topology(subfield_generated (k:A ring) {},subfield_generated (k:A ring)
                               (maximal_unramified_outside (subfield_generated
                                   (k:A ring) {},k) I
                                       (S:(A->bool)->bool))) I`;
        `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`; `\f x:A. if x IN ff then f x else
                x`; `(X:(num->int)group#(int->(num->int)->(num->int)))`;
                    `(actX:(A->A)->(num->int)->(num->int))`]
      DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE)) THEN ANTS_TAC THENL
          [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
       `galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I`; `galois_group(subfield_generated
               (k:A ring) {},subfield_generated (k:A ring)
                   (maximal_unramified_outside (subfield_generated (k:A ring)
                       {},k) I (S:(A->bool)->bool))) I`;
                           `group_coinduced (galois_group(subfield_generated
                               (k:A ring) {},subfield_generated k ff)
                                   I) (D:(A->A)->bool)
                                       (M:(num->int)group#(int->(num->int)
        ->(num->int))) (act:(A->A)->(num->int)->(num->int))`;
            `(X:(num->int)group#(int->(num->int)->(num->int)))`;
                `(group_coinduced_action (galois_group(subfield_generated (k:A
                    ring) {},subfield_generated k ff)
                        I):(A->A)->((A->A)->(num->int))->((A->A)->(num
                            ->int)))`; `(actX:(A->A)->(num->int)->(num
                                ->int))`; `\f x:A. if x IN ff then f x else
                                    x`; `(f:((A->A)->(num->int))->(num->int))`]
      GROUP_MODULE_HOMOMORPHISM_PULLBACK)) THEN ANTS_TAC THENL
          [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
   MP_TAC(ISPECL [`integer_mod_ring p`; `galois_group(subfield_generated (k:A
       ring) {},subfield_generated (k:A ring)
           (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) I`;
                   `krull_topology(subfield_generated (k:A ring) {},subfield_generated (k:A ring)
                           (maximal_unramified_outside (subfield_generated
                               (k:A ring) {},k) I
                                   (S:(A->bool)->bool))) I`; `group_coinduced
                                       (galois_group(subfield_generated (k:A
        ring) {},subfield_generated k ff) I) (D:(A->A)->bool)
            (M:(num->int)group#(int->(num->int)->(num->int)))
                (act:(A->A)->(num->int)->(num->int))`; `(\s.
                    (group_coinduced_action (galois_group(subfield_generated
                        (k:A ring) {},subfield_generated k ff)
                            I):(A->A)->((A->A)->(num->int))->((A->A)->(num
                                ->int))) (\x. if x IN ff then s x else x))`;
                                    `(X:(num->int)group#(int->(num->int)->(num
                                        ->int)))`; `(\s.
        (actX:(A->A)->(num->int)->(num->int)) (\x. if x IN ff then s x else
            x))`; `(f:((A->A)->(num->int))->(num->int))`; `c:A->A`]
      GROUP_CONTINUOUS_EULER_DEFECT_ISOMORPHIC) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[INTEGER_MOD_RING_CHAR]) THEN
   USE_THEN "e3" (MP_TAC o REWRITE_RULE[PAIR] o SPECL [`p:num`; `k:A ring`;
       `S:(A->bool)->bool`; `ff:A->bool`;
     `D:(A->A)->bool`; `FST(M:(num->int)group#(int->(num->int)->(num->int)))`;
         `SND(M:(num->int)group#(int->(num->int)->(num->int)))`;
             `(act:(A->A)->(num->int)->(num->int))`; `iota0:A->complex`;
                 `c:A->A`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    DISCH_THEN ACCEPT_TAC]);;

let GROUP_CONTINUOUS_EULER_DEFECT_RESTRICT_SCALARS = prove
 (`!p f (r:K ring) (G:H group) (top:H topology) (M:X group#(K->X->X))
     (act:H->X->X) (c:H).
     prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
     CARD(ring_carrier r) = p EXP f /\
     profinite_group G top /\ discrete_group_module r G top M act /\
     FINITE(group_carrier(FST M)) /\
     FINITE(group_carrier(FST(group_continuous_cohomology G top M act 0))) /\
     FINITE(group_carrier(FST(group_continuous_cohomology G top M act 1))) /\
     FINITE(group_carrier(FST(group_continuous_cohomology G top M act 2)))
     ==> (&(module_dimension (integer_mod_ring p)
             (group_continuous_cohomology G top (FST M,(\a. SND M (ring_of_int
                 r a))) act 0)) +
          &(module_dimension (integer_mod_ring p)
             (group_continuous_cohomology G top (FST M,(\a. SND M (ring_of_int
                 r a))) act 2)) +
          &(module_dimension (integer_mod_ring p) (FST M,(\a. SND M
              (ring_of_int r a)))) -
          &(module_dimension (integer_mod_ring p)
             (group_continuous_cohomology G top (FST M,(\a. SND M (ring_of_int
                 r a))) act 1)) -
          &(module_dimension (integer_mod_ring p)
             (subgroup_generated (FST M)
               (group_invariants (subgroup_generated G {c}) (FST M,(\a. SND M
                   (ring_of_int r a))) act),
              (\a. SND M (ring_of_int r a)))):int) =
         &f * (&(module_dimension r (group_continuous_cohomology G top M act
             0)) +
               &(module_dimension r (group_continuous_cohomology G top M act
                   2)) +
               &(module_dimension r M) -
               &(module_dimension r (group_continuous_cohomology G top M act
                   1)) -
               &(module_dimension r
                  (subgroup_generated (FST M)
                    (group_invariants (subgroup_generated G {c}) M act),
                   SND M)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring p) /\
      FINITE(ring_carrier(integer_mod_ring p)) /\
          CARD(ring_carrier(integer_mod_ring p)) = p /\ 2 <= p`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
       CARD_INTEGER_MOD_RING; PRIME_IMP_NZ;
                 PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (integer_mod_ring p,r) (ring_of_int (r:K
      ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
       ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `r:K ring`; `ring_of_int (r:K ring)`;
      `G:H group`; `top:H topology`;
                  `(M:X group#(K->X->X))`; `act:H->X->X`]
                      DISCRETE_GROUP_MODULE_RESTRICT_SCALARS) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `group_module r (G:H group) (M:X group#(K->X->X)) (act:H->X->X)
      /\ group_module (integer_mod_ring p) G (FST (M:X group#(K->X->X)),(\a.
          SND (M:X group#(K->X->X)) (ring_of_int (r:K ring) a))) act`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `group_invariants (subgroup_generated (G:H group) {c:H}) (FST
      (M:X group#(K->X->X)),(\a. SND (M:X group#(K->X->X)) (ring_of_int (r:K
          ring) a))) (act:H->X->X) = group_invariants (subgroup_generated (G:H
              group) {c:H}) (M:X group#(K->X->X)) (act:H->X->X)` (LABEL_TAC
                  "inveq") THENL
   [REWRITE_TAC[group_invariants; FST]; ALL_TAC] THEN
  USE_THEN "inveq" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `FST(group_continuous_cohomology (G:H group) (top:H topology)
      (FST (M:X group#(K->X->X)),(\a. SND (M:X group#(K->X->X)) (ring_of_int
          (r:K ring) a))) (act:H->X->X) 0) = FST(group_continuous_cohomology
              (G:H group) (top:H topology) (M:X group#(K->X->X)) (act:H->X->X)
                  0)` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_SCALARS THEN REWRITE_TAC[FST];
       ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `r:K ring`;
      `group_continuous_cohomology (G:H group) (top:H topology) (FST (M:X
          group#(K->X->X)),(\a. SND (M:X group#(K->X->X)) (ring_of_int (r:K
              ring) a))) (act:H->X->X) 0`; `group_continuous_cohomology (G:H
                  group) (top:H topology) (M:X group#(K->X->X)) (act:H->X->X)
                      0`; `p:num`; `f:num`]
     MODULE_DIMENSION_FINITE_CARRIER_EXP) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY];
       DISCH_TAC] THEN
  SUBGOAL_THEN `FST(group_continuous_cohomology (G:H group) (top:H topology)
      (FST (M:X group#(K->X->X)),(\a. SND (M:X group#(K->X->X)) (ring_of_int
          (r:K ring) a))) (act:H->X->X) 1) = FST(group_continuous_cohomology
              (G:H group) (top:H topology) (M:X group#(K->X->X)) (act:H->X->X)
                  1)` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_SCALARS THEN REWRITE_TAC[FST];
       ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `r:K ring`;
      `group_continuous_cohomology (G:H group) (top:H topology) (FST (M:X
          group#(K->X->X)),(\a. SND (M:X group#(K->X->X)) (ring_of_int (r:K
              ring) a))) (act:H->X->X) 1`; `group_continuous_cohomology (G:H
                  group) (top:H topology) (M:X group#(K->X->X)) (act:H->X->X)
                      1`; `p:num`; `f:num`]
     MODULE_DIMENSION_FINITE_CARRIER_EXP) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY];
       DISCH_TAC] THEN
  SUBGOAL_THEN `FST(group_continuous_cohomology (G:H group) (top:H topology)
      (FST (M:X group#(K->X->X)),(\a. SND (M:X group#(K->X->X)) (ring_of_int
          (r:K ring) a))) (act:H->X->X) 2) = FST(group_continuous_cohomology
              (G:H group) (top:H topology) (M:X group#(K->X->X)) (act:H->X->X)
                  2)` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_SCALARS THEN REWRITE_TAC[FST];
       ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `r:K ring`;
      `group_continuous_cohomology (G:H group) (top:H topology) (FST (M:X
          group#(K->X->X)),(\a. SND (M:X group#(K->X->X)) (ring_of_int (r:K
              ring) a))) (act:H->X->X) 2`; `group_continuous_cohomology (G:H
                  group) (top:H topology) (M:X group#(K->X->X)) (act:H->X->X)
                      2`; `p:num`; `f:num`]
     MODULE_DIMENSION_FINITE_CARRIER_EXP) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY];
       DISCH_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `r:K ring`; `(FST (M:X
      group#(K->X->X)),(\a. SND (M:X group#(K->X->X)) (ring_of_int (r:K ring)
          a)))`; `(M:X group#(K->X->X))`; `p:num`; `f:num`]
              MODULE_DIMENSION_FINITE_CARRIER_EXP) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[FST] THEN ASM_SMT_TAC[group_module];
       DISCH_TAC] THEN
  SUBGOAL_THEN `module (integer_mod_ring p) (subgroup_generated (FST (M:X
      group#(K->X->X))) (group_invariants (subgroup_generated (G:H group)
          {c:H}) (M:X group#(K->X->X)) (act:H->X->X)),(\a. SND (M:X
              group#(K->X->X)) (ring_of_int (r:K ring) a))) /\ module r
                  (subgroup_generated (FST (M:X group#(K->X->X)))
                      (group_invariants (subgroup_generated (G:H group) {c:H})
                          (M:X group#(K->X->X)) (act:H->X->X)),SND (M:X
                              group#(K->X->X)))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "inveq" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC MODULE_SUBMODULE
         THEN CONJ_TAC THENL
       [ASM_SMT_TAC[group_module];
        MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN MATCH_MP_TAC
            GROUP_MODULE_SUBGROUP_GENERATED THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`r:K ring`; `FST (M:X group#(K->X->X))`; `SND (M:X
          group#(K->X->X))`; `group_invariants (subgroup_generated (G:H group)
              {c:H}) (M:X group#(K->X->X)) (act:H->X->X)`] MODULE_SUBMODULE)
                  THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[group_module];
        MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN MATCH_MP_TAC
            GROUP_MODULE_SUBGROUP_GENERATED THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `r:K ring`; `(subgroup_generated (FST
      (M:X group#(K->X->X))) (group_invariants (subgroup_generated (G:H group)
          {c:H}) (M:X group#(K->X->X)) (act:H->X->X)),(\a. SND (M:X
              group#(K->X->X)) (ring_of_int (r:K ring) a)))`;
                  `(subgroup_generated (FST (M:X group#(K->X->X)))
                      (group_invariants (subgroup_generated (G:H group) {c:H})
                          (M:X group#(K->X->X)) (act:H->X->X)),SND (M:X
                              group#(K->X->X)))`; `p:num`; `f:num`]
                                  MODULE_DIMENSION_FINITE_CARRIER_EXP) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[FST] THEN MATCH_MP_TAC FINITE_SUBSET THEN
     EXISTS_TAC `group_carrier(FST (M:X group#(K->X->X)))` THEN
         ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
     DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
   MATCH_ACCEPT_TAC(INT_ARITH `!f a b c d e:int. f * a + f * b + f * c - f * d
       - f * e =
                                             f * (a + b + c - d - e)`));;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_ZERO = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (r:K ring) (M:X group#(K->X->X))
     (act:(A->A)->X->X)
    (iota0:A->complex) (c:A->A).
    prime p /\
    ~(p = 2) /\
    ring_char k = 0 /\
    algebraically_closed_field k /\
    galois_extension (subfield_generated k {},k) I /\
    FINITE S /\
    (forall s.
         s IN S
         ==> prime_ideal (ring_of_integers (subfield_generated k {}))
             s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers (subfield_generated k {}))
    {ring_of_num k p} IN
    S /\
    field r /\
    FINITE (ring_carrier r) /\
    ring_char r = p /\
    discrete_group_module r
    (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
    (krull_topology
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
    M
    act /\
    FINITE (group_carrier (FST M)) /\
    ring_monomorphism (k,complex_ring) iota0 /\
    c IN group_carrier
    (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I) /\
    (forall x.
         x IN
         maximal_unramified_outside (subfield_generated k {},k) I S
         ==> iota0 (c x) = cnj (iota0 x))
    ==> (&(module_dimension r
         (group_continuous_cohomology
          (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          (krull_topology
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          M
          act
         0)):int) +
        &(module_dimension r
         (group_continuous_cohomology
          (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          (krull_topology
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          M
          act
         2)) +
        &(module_dimension r M) -
        &(module_dimension r
         (group_continuous_cohomology
          (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          (krull_topology
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          M
          act
         1)) -
        &(module_dimension r
         (subgroup_generated (FST M)
          (group_invariants
           (subgroup_generated
            (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
           {c})
           M
          act),
          SND M)) =
        &0`,
  LABEL_TAC "e1br" (INST_TYPE [`:K`,`:R`]
      FINITE_GALOIS_UNRAMIFIED_OUTSIDE_COHOMOLOGY_0_1_2) THEN LABEL_TAC "e4"
          GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_FINITE_LEVEL THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `field(integer_mod_ring p) /\ ring_char(integer_mod_ring p) = p
      /\ ~(p = 0) /\ FINITE(ring_carrier(integer_mod_ring p))`
          STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_IMP_NZ;
       FINITE_INTEGER_MOD_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `r:K ring`; `(M:X
      group#(K->X->X))`; `(act:(A->A)->X->X)`; `p:num`]
    MAXIMAL_UNRAMIFIED_OUTSIDE_TRIVIALIZING_LEVEL) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `ff:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "triv"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IMAGE_I] o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "IN" &&
                         rand(rator(concl th)) = `ff:A->bool` with Failure _
                             -> false)) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(subfield_generated (k:A
      ring) {},subfield_generated k ff) I))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`;
      `ring_carrier(subfield_generated (k:A ring) {})`; `ff:A->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_FINITE_GALOIS_LEVEL) THEN
   REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
       NUMBER_FIELD_PRIME_SUBFIELD]; ALL_TAC] THEN
   DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "prof0" (el 0 ths) THEN LABEL_TAC "open0" (el 3 ths) THEN
    LABEL_TAC "epi0" (el 7 ths) THEN LABEL_TAC "ker0" (el 8 ths)) THEN
  SUBGOAL_THEN `topological_group (galois_group(subfield_generated (k:A ring)
      {},subfield_generated (k:A ring) (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))
              I) (krull_topology(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
                      (subfield_generated (k:A ring) {},k) I
                          (S:(A->bool)->bool))) I) /\ group_homomorphism
                              (galois_group(subfield_generated (k:A ring)
                                  {},subfield_generated (k:A ring)
                                      (maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))
            I, galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I) (\f x:A. if x IN ff then f x
                    else x)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "prof0" (fun th -> MESON_TAC[th; profinite_group]);
      USE_THEN "epi0" (fun th -> MESON_TAC[th; group_epimorphism])];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (krull_topology(subfield_generated (k:A ring)
      {},subfield_generated (k:A ring) (maximal_unramified_outside
          (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)))
              I,
        discrete_topology(group_carrier(galois_group(subfield_generated (k:A
            ring) {},subfield_generated k ff) I))) (\f x:A. if x IN ff
                then f x else x)` (LABEL_TAC "cont0") THENL
   [MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
           (subfield_generated (k:A ring) {},k) I
               (S:(A->bool)->bool))) I`;
                               `galois_group(subfield_generated (k:A ring)
                                   {},subfield_generated k ff) I`;
                               `krull_topology(subfield_generated
                   (k:A ring) {},subfield_generated (k:A ring)
                       (maximal_unramified_outside (subfield_generated (k:A
                           ring) {},k) I (S:(A->bool)->bool))) I`; `\f
                                       x:A. if x IN ff then f x else x`]
        CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN USE_THEN "ker0"
        SUBST1_TAC THEN USE_THEN "open0" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (integer_mod_ring p,r) (ring_of_int (r:K
      ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
       ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `r:K ring`; `ring_of_int (r:K ring)`;
      `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I`; `krull_topology(subfield_generated
                      (k:A ring) {},subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I`;
                                  `(M:X group#(K->X->X))`; `(act:(A->A)->X->X)`]
    DISCRETE_GROUP_MODULE_RESTRICT_SCALARS) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `group_module (integer_mod_ring p)
      (galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I) (FST (M:X group#(K->X->X)),(\a. SND
                      (M:X group#(K->X->X)) (ring_of_int (r:K ring) a)))
                          (act:(A->A)->X->X)` ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
      `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I`; `galois_group(subfield_generated
                      (k:A ring) {},subfield_generated k ff) I`; `(FST
                          (M:X group#(K->X->X)),(\a. SND (M:X group#(K->X->X))
                              (ring_of_int (r:K ring) a)))`;
                                  `(act:(A->A)->X->X)`; `\f x:A. if x IN ff
                                      then f x else x`]
    GROUP_MODULE_EPIMORPHISM_DESCENT)) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[FST]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "desc"))] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `galois_group(subfield_generated (k:A
      ring) {},subfield_generated k ff) I`; `(FST (M:X
          group#(K->X->X)),(\a. SND (M:X group#(K->X->X)) (ring_of_int (r:K
              ring) a)))`; `(\d:A->A. (act:(A->A)->X->X) (@g. g IN
                  group_carrier(galois_group(subfield_generated (k:A ring)
                      {},subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I)
                                  /\ (\x. if x IN ff then g x else x) = d))`]
                                      GROUP_MODULE_ISOMORPHIC_NUM_COPY) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `(N:(num->int)group#(int->(num->int)->(num
       ->int)))` (X_CHOOSE_THEN `(actN:(A->A)->(num->int)->(num->int))`
           (X_CHOOSE_THEN `(u:X->num->int)` STRIP_ASSUME_TAC))) THEN
  USE_THEN "e4" (MP_TAC o SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
      `ff:A->bool`; `iota0:A->complex`;
                                  `c:A->A`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPECL
       [`(N:(num->int)group#(int->(num->int)->(num->int)))`;
           `(actN:(A->A)->(num->int)->(num->int))`])] THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dN")] THEN
  MP_TAC(BETA_RULE(ISPECL [`integer_mod_ring p`;
      `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I`; `krull_topology(subfield_generated
                      (k:A ring) {},subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I`;
                                  `galois_group(subfield_generated (k:A ring)
                                      {},subfield_generated k ff) I`;
        `\f x:A. if x IN ff then f x else x`;
            `(N:(num->int)group#(int->(num->int)->(num->int)))`;
                `(actN:(A->A)->(num->int)->(num->int))`]
    DISCRETE_GROUP_MODULE_PULLBACK_DISCRETE)) THEN ANTS_TAC THENL
        [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `group_module_homomorphism (integer_mod_ring p)
      (galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I) ((FST (M:X group#(K->X->X)),(\a.
                      SND (M:X group#(K->X->X)) (ring_of_int (r:K ring)
                          a))),(N:(num->int)group#(int->(num->int)->(num
                              ->int)))) ((act:(A->A)->X->X),(\s.
                                  (actN:(A->A)->(num->int)->(num->int)) (\x.
                                      if x IN ff then s x else x)))
        (u:X->num->int)` ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
         [group_module_homomorphism] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
            "group_module_homomorphism"
                         with Failure _ -> false));
      MAP_EVERY X_GEN_TAC [`g:A->A`; `x:X`] THEN STRIP_TAC THEN BETA_TAC THEN
      USE_THEN "desc" (MP_TAC o SPECL [`g:A->A`; `x:X`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_ASSUM(MP_TAC o BETA_RULE o SPECL [`\x:A. if x IN ff then (g:A->A)
          x else x`; `x:X`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_module_homomorphism] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
            "group_module_homomorphism"
                         with Failure _ -> false)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `group_homomorphism (galois_group(subfield_generated (k:A
            ring) {},subfield_generated (k:A ring)
                (maximal_unramified_outside (subfield_generated (k:A ring)
                    {},k) I (S:(A->bool)->bool))) I,
                        galois_group(subfield_generated (k:A ring) {},subfield_generated k ff) I) (\f x:A. if x IN ff
                                then f x else x)` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `g:A->A` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `galois_group(subfield_generated (k:A
      ring) {},subfield_generated (k:A ring)
          (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) I`;
                  `krull_topology(subfield_generated (k:A ring) {},subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I`;
                                  `(FST (M:X group#(K->X->X)),(\a. SND (M:X
                                      group#(K->X->X)) (ring_of_int (r:K ring)
        a)))`; `(act:(A->A)->X->X)`; `(N:(num->int)group#(int->(num->int)
            ->(num->int)))`; `(\s. (actN:(A->A)->(num->int)->(num->int)) (\x.
                if x IN ff then s x else x))`; `(u:X->num->int)`; `c:A->A`]
    GROUP_CONTINUOUS_EULER_DEFECT_ISOMORPHIC) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "iso" o
       REWRITE_RULE[FST; SND])] THEN
  USE_THEN "e1br" (MP_TAC o SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
      `r:K ring`; `(M:X group#(K->X->X))`; `(act:(A->A)->X->X)`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `?f. ~(f = 0) /\ CARD(ring_carrier (r:K ring)) = p EXP f`
      (X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPEC `r:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `f:num`; `r:K ring`;
      `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I`; `krull_topology(subfield_generated
                      (k:A ring) {},subfield_generated (k:A ring)
                          (maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool))) I`;
                                  `(M:X group#(K->X->X))`;
                                      `(act:(A->A)->X->X)`; `c:A->A`]
        GROUP_CONTINUOUS_EULER_DEFECT_RESTRICT_SCALARS) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "sc")] THEN
  USE_THEN "iso" (fun iso -> USE_THEN "dN" (fun dn -> USE_THEN "sc" (fun sc ->
    MP_TAC(TRANS (SYM sc) (TRANS (SYM iso) dn))))) THEN
   ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_CHARACTERISTIC = prove
 (`!p (k:A ring) (S:(A->bool)->bool) (r:K ring) (M:X group#(K->X->X))
     (act:(A->A)->X->X)
    (iota0:A->complex) (c:A->A).
    prime p /\
    ~(p = 2) /\
    ring_char k = 0 /\
    algebraically_closed_field k /\
    galois_extension (subfield_generated k {},k) I /\
    FINITE S /\
    (forall s.
         s IN S
         ==> prime_ideal (ring_of_integers (subfield_generated k {}))
             s /\
             ~(s = {ring_0 k})) /\
    ideal_generated (ring_of_integers (subfield_generated k {}))
    {ring_of_num k p} IN
    S /\
    field r /\
    FINITE (ring_carrier r) /\
    ring_char r = p /\
    discrete_group_module r
    (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
    (krull_topology
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
    M
    act /\
    FINITE (group_carrier (FST M)) /\
    ring_monomorphism (k,complex_ring) iota0 /\
    c IN group_carrier (galois_group (subfield_generated k {},k) I) /\
    (forall x. x IN ring_carrier k ==> iota0 (c x) = cnj (iota0 x))
    ==> &(module_dimension r
         (group_continuous_cohomology
          (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          (krull_topology
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          M
          act
         0)) -
        &(module_dimension r
         (group_continuous_cohomology
          (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          (krull_topology
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          M
          act
         1)) +
        &(module_dimension r
         (group_continuous_cohomology
          (galois_group
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          (krull_topology
     (subfield_generated k {},
      subfield_generated k
      (maximal_unramified_outside (subfield_generated k {},k) I S))
    I)
          M
          act
         2)):int =
        &(module_dimension r
         (group_continuous_cohomology
          (subgroup_generated (galois_group (subfield_generated k {},k) I) {c})
          (discrete_topology
            (group_carrier
              (subgroup_generated (galois_group (subfield_generated k {},k) I) {c})))
          M
          (\g. act (\x. if x IN maximal_unramified_outside
                                (subfield_generated k {},k) I S
                         then g x else x))
          0)) -
        &(module_dimension r M)`,
  LABEL_TAC "e5d" GALOIS_GROUP_UNRAMIFIED_OUTSIDE_EULER_DEFECT_ZERO THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A
      ring`; `S:(A->bool)->bool`] GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION)
          THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD];
       DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `group_homomorphism (galois_group(subfield_generated (k:A ring)
      {},k) I, galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
              (subfield_generated (k:A ring) {},k) I
                  (S:(A->bool)->bool))) I) (\f x:A. if x IN
                      maximal_unramified_outside (subfield_generated (k:A
                          ring) {},k) I (S:(A->bool)->bool) then f x
                              else x)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x:A. if x IN maximal_unramified_outside (subfield_generated
      (k:A ring) {},k) I (S:(A->bool)->bool) then (c:A->A) x else x)
          IN group_carrier(galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
                  (subfield_generated (k:A ring) {},k) I
                      (S:(A->bool)->bool))) I)` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (galois_group(subfield_generated (k:A
       ring) {},k) I, galois_group(subfield_generated (k:A ring)
           {},subfield_generated (k:A ring)
               (maximal_unramified_outside (subfield_generated (k:A ring)
                   {},k) I (S:(A->bool)->bool))) I) (\f x:A. if x IN
                       maximal_unramified_outside (subfield_generated (k:A
                           ring) {},k) I (S:(A->bool)->bool) then f x
                               else x)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `c:A->A` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A
      ring`; `S:(A->bool)->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD;
       FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o CONJUNCT1) THEN
       REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  USE_THEN "e5d" (MP_TAC o SPECL [`p:num`; `k:A ring`; `S:(A->bool)->bool`;
      `r:K ring`; `(M:X group#(K->X->X))`; `(act:(A->A)->X->X)`;
                                   `iota0:A->complex`; `(\x:A. if x IN
                                       maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)
            then (c:A->A) x else x)`]) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "d0")] THEN
  SUBGOAL_THEN `group_module r (subgroup_generated
      (galois_group(subfield_generated (k:A ring) {},k) I) {c:A->A})
          (M:X group#(K->X->X)) (\g:A->A. (act:(A->A)->X->X) (\x:A. if x IN
              maximal_unramified_outside (subfield_generated (k:A ring)
                  {},k) I (S:(A->bool)->bool) then g x else x))`
                      ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN
    MP_TAC(BETA_RULE(ISPECL [`r:K ring`; `galois_group(subfield_generated (k:A
        ring) {},subfield_generated (k:A ring)
            (maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) I`;
                    `galois_group(subfield_generated (k:A ring) {},k)
                        I`; `(M:X group#(K->X->X))`; `(act:(A->A)->X->X)`; `\f
                            x:A. if x IN maximal_unramified_outside
                                (subfield_generated (k:A ring) {},k) I
                                    (S:(A->bool)->bool) then f x else x`]
                                        GROUP_MODULE_PULLBACK)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[discrete_group_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `subgroup_generated
      (galois_group(subfield_generated (k:A ring) {},k) I) {c:A->A}`;
          `discrete_topology(group_carrier(subgroup_generated
              (galois_group(subfield_generated (k:A ring) {},k) I)
                  {c:A->A}))`; `(M:X group#(K->X->X))`; `(\g:A->A.
                      (act:(A->A)->X->X) (\x:A. if x IN
                          maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool) then g
                                  x else x))`]
    GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
   ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN2
       (LABEL_TAC "h0eq") (LABEL_TAC "h0iso"))] THEN
  SUBGOAL_THEN `module r (group_continuous_cohomology (subgroup_generated
      (galois_group(subfield_generated (k:A ring) {},k) I) {c:A->A})
          (discrete_topology(group_carrier(subgroup_generated
              (galois_group(subfield_generated (k:A ring) {},k) I)
                  {c:A->A}))) (M:X group#(K->X->X)) (\g:A->A.
                      (act:(A->A)->X->X) (\x:A. if x IN
                          maximal_unramified_outside (subfield_generated (k:A
                              ring) {},k) I (S:(A->bool)->bool) then g
                                  x else x)) 0)` ASSUME_TAC THENL
   [USE_THEN "h0eq" SUBST1_TAC THEN MATCH_MP_TAC MODULE_GROUP_COHOMOLOGY THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "h0eq" (K ALL_TAC) THEN
  SUBGOAL_THEN `module r (subgroup_generated (FST (M:X group#(K->X->X)))
      (group_invariants (subgroup_generated (galois_group(subfield_generated
          (k:A ring) {},k) I) {c:A->A}) (M:X group#(K->X->X))
              (\g:A->A. (act:(A->A)->X->X) (\x:A. if x IN
                  maximal_unramified_outside (subfield_generated (k:A ring)
                      {},k) I (S:(A->bool)->bool) then g x else
                          x))),SND (M:X group#(K->X->X)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:K ring`; `FST (M:X group#(K->X->X))`; `SND (M:X
       group#(K->X->X))`; `group_invariants (subgroup_generated
           (galois_group(subfield_generated (k:A ring) {},k) I)
               {c:A->A}) (M:X group#(K->X->X)) (\g:A->A. (act:(A->A)->X->X)
                   (\x:A. if x IN maximal_unramified_outside
                       (subfield_generated (k:A ring) {},k) I
                           (S:(A->bool)->bool) then g x else x))`]
                               MODULE_SUBMODULE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[discrete_group_module; group_module];
      MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_dimension r (group_continuous_cohomology
      (subgroup_generated (galois_group(subfield_generated (k:A ring) {},k) I) {c:A->A})
              (discrete_topology(group_carrier(subgroup_generated
                  (galois_group(subfield_generated (k:A ring) {},k) I)
                      {c:A->A}))) (M:X group#(K->X->X)) (\g:A->A.
                          (act:(A->A)->X->X) (\x:A. if x IN
                              maximal_unramified_outside (subfield_generated
                                  (k:A ring) {},k) I
                                      (S:(A->bool)->bool) then g x else x)) 0)
        = module_dimension r (subgroup_generated (FST (M:X group#(K->X->X)))
            (group_invariants (subgroup_generated
                (galois_group(subfield_generated (k:A ring) {},k) I)
                    {c:A->A}) (M:X group#(K->X->X)) (\g:A->A.
                        (act:(A->A)->X->X) (\x:A. if x IN
                            maximal_unramified_outside (subfield_generated
                                (k:A ring) {},k) I (S:(A->bool)->bool)
                                    then g x else x))),SND (M:X
                                        group#(K->X->X)))` (LABEL_TAC "h0dim")
        THENL
   [MP_TAC(ISPECL [`r:K ring`; `(subgroup_generated (FST (M:X
       group#(K->X->X))) (group_invariants (subgroup_generated
           (galois_group(subfield_generated (k:A ring) {},k) I)
               {c:A->A}) (M:X group#(K->X->X)) (\g:A->A. (act:(A->A)->X->X)
                   (\x:A. if x IN maximal_unramified_outside
                       (subfield_generated (k:A ring) {},k) I
                           (S:(A->bool)->bool) then g x else x))),SND (M:X
                               group#(K->X->X)))`;
                                   `group_continuous_cohomology
                                       (subgroup_generated
        (galois_group(subfield_generated (k:A ring) {},k) I) {c:A->A})
            (discrete_topology(group_carrier(subgroup_generated
                (galois_group(subfield_generated (k:A ring) {},k) I)
                    {c:A->A}))) (M:X group#(K->X->X)) (\g:A->A.
                        (act:(A->A)->X->X) (\x:A. if x IN
                            maximal_unramified_outside (subfield_generated
                                (k:A ring) {},k) I (S:(A->bool)->bool)
                                    then g x else x)) 0`]
                                        MODULE_DIMENSION_ISOMORPHIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
            ASM_REWRITE_TAC[FST] THEN
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(FST (M:X
            group#(K->X->X)))` THEN
        ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_invariants (subgroup_generated
      (galois_group(subfield_generated (k:A ring) {},k) I) {c:A->A})
          (M:X group#(K->X->X)) (\g:A->A. (act:(A->A)->X->X) (\x:A. if x IN
              maximal_unramified_outside (subfield_generated (k:A ring)
                  {},k) I (S:(A->bool)->bool) then g x else x)) =
                      group_invariants (subgroup_generated
                          (galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring)
                                  (maximal_unramified_outside
                                      (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool))) I) {(\x:A. if x IN
            maximal_unramified_outside (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool) then (c:A->A) x else x)}) (M:X
                    group#(K->X->X)) (act:(A->A)->X->X)` (LABEL_TAC "inveq")
                        THENL
   [MP_TAC(BETA_RULE(ISPECL [`subgroup_generated
       (galois_group(subfield_generated (k:A ring) {},k) I) {c:A->A}`;
           `subgroup_generated (galois_group(subfield_generated (k:A ring)
               {},subfield_generated (k:A ring)
                   (maximal_unramified_outside (subfield_generated (k:A ring)
                       {},k) I (S:(A->bool)->bool))) I) {(\x:A. if x
                           IN maximal_unramified_outside (subfield_generated
                               (k:A ring) {},k) I (S:(A->bool)->bool)
                                   then (c:A->A) x else x)}`; `\f x:A. if x IN
                                       maximal_unramified_outside
        (subfield_generated (k:A ring) {},k) I (S:(A->bool)->bool)
            then f x else x`; `(M:X group#(K->X->X))`; `(act:(A->A)->X->X)`]
      GROUP_INVARIANTS_PULLBACK_EPIMORPHISM)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
    MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) {},k)
        I`; `galois_group(subfield_generated (k:A ring) {},subfield_generated (k:A ring) (maximal_unramified_outside
                (subfield_generated (k:A ring) {},k) I
                    (S:(A->bool)->bool))) I`; `\f x:A. if x IN
                        maximal_unramified_outside (subfield_generated (k:A
                            ring) {},k) I (S:(A->bool)->bool) then f x
                                else x`; `{c:A->A}`]
                                    SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE)
                                        THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET;
                    IMAGE_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o
        SYM) THEN
    REWRITE_TAC[SUBSET_REFL] THEN MATCH_MP_TAC
        GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "h0dim" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "inveq" (fun th
      -> REWRITE_TAC[th]) THEN
   USE_THEN "d0" MP_TAC THEN
   MATCH_ACCEPT_TAC(INT_ARITH `!a b c d e:int. a + b + c - d - e = &0 ==> a -
       d + b = e - c`));;
