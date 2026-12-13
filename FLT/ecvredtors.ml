(* ========================================================================= *)
(* Reduction of an elliptic curve is injective on prime-to-p torsion         *)
(*                                                                           *)
(* As in EC_VREDUCE_VALUATION_HOM of Elliptic/ecflatgood.ml, the valuation   *)
(* ring is a valuation_subring v of the field k with maximal ideal m of      *)
(* subring_generated k v; reduction is ec_vreduce k v m; good reduction is   *)
(* ring_unit (subring_generated k v) (ec_disc ...); n a unit in the residue  *)
(* field is ~(ring_of_num k n IN m); n . P = 0 is P IN                       *)
(* ec_tors(k,a1,a2,a3,a4,a6) n.                                              *)
(*                                                                           *)
(* EC_VREDUCE_SOME_POINT, EC_VREDUCE_SOME_EQ_NONE,                           *)
(* EC_VREDUCE_ADD_NONINTEGRAL and EC_SHORT_JINV_INTEGRAL_DISC_DIVIDES,       *)
(* before the helpers. Integrality of x is x IN v; the reduced coordinate of *)
(* x is ring_coset (subring_generated k v) m x.                              *)
(*                                                                           *)
(* EC_VREDUCE_VALUATION_TORSION_SURJECTIVE, at the end after its sibling     *)
(* EC_VREDUCE_VALUATION_TORSION_INJECTIVE.                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 8 theorems of this file are kept.    *)

needs "Elliptic/ecflatgood.ml";;
needs "Elliptic/ectorsval.ml";;

(* ------------------------------------------------------------------------- *)
(* A curve point reduces to the identity iff x is not in v (no good          *)
(* reduction needed).                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_VREDUCE_SOME_EQ_NONE = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 x y.
     field k /\ valuation_subring k v /\
     maximal_ideal (subring_generated k v) m /\
     a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
     SOME(x,y) IN ec_points(k,a1,a2,a3,a4,a6)
     ==> (ec_vreduce k v m (SOME(x,y)) = NONE <=> ~(x IN v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] RVH_VREDUCE_SOME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SOME(x:A,y:A) IN ec_points(k,a1,a2,a3,a4,a6)` THEN
    REWRITE_TAC[IN; ec_points] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[distinctness "option"; GSYM(distinctness "option")]]);;

(* ------------------------------------------------------------------------- *)
(* A helper: a point of E[2] has x IN v when 2 is a unit in the residue      *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_TWO_VALUATION_INTEGRAL =
  let tors2 = prove
   (`!(k:A ring) a1 a2 a3 a4 a6 x y.
       field k /\ a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
       a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
       ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
       SOME(x,y) IN ec_tors(k,a1,a2,a3,a4,a6) 2
       ==> ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
           ring_add k (ring_mul k (ring_of_num k 2) y)
            (ring_add k (ring_mul k a1 x) a3) = ring_0 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[ec_tors; IN_ELIM_THM]) THEN STRIP_TAC THEN
    UNDISCH_TAC `SOME(x:A,y) IN ec_tors(k,a1,a2,a3,a4,a6) 2` THEN
    ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_inv (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) = SOME(x:A,y)`
    MP_TAC THENL [ASM_SMT_TAC[GROUP_LINV_EQ; GROUP_POW_2]; ALL_TAC] THEN
    UNDISCH_THEN `group_inv (ec_group (k:A ring,a1,a2,a3,a4,a6)) =
                  ec_neg (k,a1,a2,a3,a4,a6)` SUBST1_TAC THEN
    REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN ZCC_PURE_RING_TAC THEN
    ASM_SMT_TAC[ec_curve]) in
  let mneg = ASSUME `!x. x IN m ==> ring_neg (k:A ring) x IN m`
  and madd = ASSUME `!x y. x IN m /\ y IN m ==> ring_add (k:A ring) x y IN m`
  and vmm = ASSUME `!x y. x IN v /\ y IN m ==> ring_mul (k:A ring) x y IN m`
  and vadd = ASSUME `!x y. x IN v /\ y IN v ==> ring_add (k:A ring) x y IN v`
  and vmul = ASSUME `!x y. x IN v /\ y IN v ==> ring_mul (k:A ring) x y IN v` in
  prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 x y.
     field k /\ valuation_subring k v /\
     maximal_ideal (subring_generated k v) m /\
     a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
     ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(ring_of_num k 2 IN m) /\
     SOME(x,y) IN ec_tors(k,a1,a2,a3,a4,a6) 2
     ==> x IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    check (fun th -> can (term_match [] `(v:A->bool) subring_of k`)
                         (concl th))) THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] tors2) THEN
  ASM_REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(x:A) IN v` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_of_num k 2:A IN v` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `t = ring_inv k (x:A)` THEN
  SUBGOAL_THEN `(t:A) IN v /\ ring_mul k t x = ring_1 k` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SMT_TAC[valuation_subring; FIELD_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN m` ASSUME_TAC THENL
   [ASM_SMT_TAC[ZCC_VAL_DIV]; ALL_TAC] THEN
  ABBREV_TAC `n2 = ring_of_num k 2:A` THEN
  SUBGOAL_THEN
   `ring_mul (k:A ring) n2 n2 =
    ring_neg k
     (ring_add k
       (ring_mul k (ring_add k (ring_mul k a1 a1)
                               (ring_mul k (ring_mul k n2 n2) a2)) t)
       (ring_add k
         (ring_mul k (ring_add k (ring_mul k n2 (ring_mul k a1 a3))
                                 (ring_mul k (ring_mul k n2 n2) a4))
                     (ring_mul k t t))
         (ring_mul k (ring_add k (ring_mul k a3 a3)
                                 (ring_mul k (ring_mul k n2 n2) a6))
                     (ring_mul k t (ring_mul k t t)))))`
  ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      not (is_var(lhs(concl th))) && not (is_var(rhs(concl th))) &&
      can (find_term (fun u -> u = `x:A` || u = `t:A`)) (concl th)))) THEN
    SUBGOAL_THEN
     `(x:A) IN ring_carrier k /\ y IN ring_carrier k /\ t IN ring_carrier k`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "n2" THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k n2 n2:A IN m` MP_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ring_mul (k:A ring) n2 n2`)) THEN
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC; MATCH_MP_TAC mneg;
      MATCH_MP_TAC madd; MATCH_MP_TAC vmm; MATCH_MP_TAC vadd;
      MATCH_MP_TAC vmul]);
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `n2:A`; `n2:A`]
    ZCC_VAL_NOTIN_MUL) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A helper: the kernel of reduction has no nonzero N-torsion when N is a    *)
(* unit in the residue field.                                                *)
(* ------------------------------------------------------------------------- *)

let EC_VREDUCE_KERNEL_TORSION_TRIVIAL =
  let optcases = prove
   (`!Q:(A#A)option. Q = NONE \/ ?x y. Q = SOME(x,y)`,
    MESON_TAC[cases "option"; PAIR])
  and ishom th =
    try fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"
    with Failure _ -> false in
  prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 n P.
     field k /\ valuation_subring k v /\
     maximal_ideal (subring_generated k v) m /\
     a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
     ring_unit (subring_generated k v) (ec_disc(k,a1,a2,a3,a4,a6)) /\
     ~(ring_of_num k n IN m) /\ P IN ec_tors(k,a1,a2,a3,a4,a6) n /\
     ec_vreduce k v m P = NONE
     ==> P = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    check (fun th -> can (term_match [] `(v:A->bool) subring_of k`)
                         (concl th))) THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k:A ring,a1,a2,a3,a4,a6) = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_unit (subring_generated k v) (ec_disc(k:A ring,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_0 k = ring_0 (subring_generated k v:A ring)`
    SUBST1_TAC THENL [REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_0; TRIVIAL_RING_SUBRING_GENERATED;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. ring_of_num k j:A IN v` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subring_generated k v:A ring`; `j:num`] RING_OF_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j divides n ==> ~(ring_of_num k j:A IN m)` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
    UNDISCH_TAC `~(ring_of_num k n:A IN m)` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_MUL] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] EC_VREDUCE_VALUATION_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism] o check ishom) THEN
  ASM_REWRITE_TAC[ec_vreduce] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `ec_curve(k,a1,a2,a3,a4,a6) (P:(A#A)option) /\
    group_pow (ec_group(k,a1,a2,a3,a4,a6)) P n = NONE`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `P IN ec_tors(k:A ring,a1,a2,a3,a4,a6) n` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:(A#A)option) IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `P IN ec_tors(k:A ring,a1,a2,a3,a4,a6) n` THEN
    ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `d = group_element_order (ec_group(k:A ring,a1,a2,a3,a4,a6)) P` THEN
  SUBGOAL_THEN
   `!j. group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) P j = NONE <=>
        d divides j`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `P:(A#A)option`;
                   `j:num`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n:num = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k n:A IN m)` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:num) divides n` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d:num = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(d:num) divides n` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[divides; MULT_CLAUSES] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISJ_CASES_TAC(SPEC `d:num` EVEN_OR_ODD) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
      REWRITE_RULE[EVEN_EXISTS]) THEN
    SUBGOAL_THEN
     `~(group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) P e = NONE)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      UNDISCH_TAC `~(2 * e:num = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) P e IN
      ec_tors(k,a1,a2,a3,a4,a6) 2`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM; GROUP_POW;
                   GSYM GROUP_POW_MUL] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[MULT_SYM; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_vreduce k v m
       (group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) P e) = NONE`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o check ishom) THEN
      DISCH_THEN(MP_TAC o SPECL [`P:(A#A)option`; `e:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th -> if ishom th then
        MP_TAC(ISPEC (rand(hd(snd(strip_comb(concl th)))))
                     (GEN_ALL GROUP_POW_ID)) else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISJ_CASES_THEN2 (fun th -> ASM_SMT_TAC[th])
     (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC))
     (ISPEC `group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) P e` optcases) THEN
    SUBGOAL_THEN `~(ring_of_num k 2:A IN m)` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `2 * e:num` THEN ASM_REWRITE_TAC[divides] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`]
      EC_TORSION_TWO_VALUATION_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[ec_tors; IN_ELIM_THM] o
      check (fun th -> concl th =
        `SOME(x:A,y:A) IN ec_tors(k,a1,a2,a3,a4,a6) 2`)) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] RVH_VREDUCE_SOME) THEN
    ASM_REWRITE_TAC[option_DISTINCT];
    MP_TAC(ISPEC `P:(A#A)option` optcases) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
     (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC))) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `d:num`; `x:A`; `y:A`]
      EC_TORSION_VALUATION_INTEGRAL) THEN
    ASM_SIMP_TAC[ec_tors; IN_ELIM_THM; DIVIDES_REFL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `x:A`; `y:A`] RVH_VREDUCE_SOME) THEN
    ASM_REWRITE_TAC[option_DISTINCT]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction is injective on N-torsion when N is a unit in the residue       *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let EC_VREDUCE_VALUATION_TORSION_INJECTIVE =
  let ishom th =
    try fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"
    with Failure _ -> false in
  prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 n P Q.
     field k /\ valuation_subring k v /\
     maximal_ideal (subring_generated k v) m /\
     a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
     ring_unit (subring_generated k v) (ec_disc(k,a1,a2,a3,a4,a6)) /\
     ~(ring_of_num k n IN m) /\
     P IN ec_tors(k,a1,a2,a3,a4,a6) n /\ Q IN ec_tors(k,a1,a2,a3,a4,a6) n /\
     ec_vreduce k v m P = ec_vreduce k v m Q
     ==> P = Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    check (fun th -> can (term_match [] `(v:A->bool) subring_of k`)
                         (concl th))) THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k:A ring,a1,a2,a3,a4,a6) = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_unit (subring_generated k v) (ec_disc(k:A ring,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_0 k = ring_0 (subring_generated k v:A ring)`
    SUBST1_TAC THENL [REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_0; TRIVIAL_RING_SUBRING_GENERATED;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] EC_VREDUCE_VALUATION_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism] o check ishom) THEN
  ASM_REWRITE_TAC[ec_vreduce] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o check ishom) THEN
  SUBGOAL_THEN
   `group_div (ec_group(k:A ring,a1,a2,a3,a4,a6)) P Q IN
    ec_tors(k,a1,a2,a3,a4,a6) n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_SIMP_TAC[EC_TORS_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:(A#A)option) IN group_carrier(ec_group(k,a1,a2,a3,a4,a6)) /\
    (Q:(A#A)option) IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`] EC_TORS_GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; IN_ELIM_THM])) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_vreduce k v m
     (group_div (ec_group(k:A ring,a1,a2,a3,a4,a6)) P Q) = NONE`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if ishom th then
      MP_TAC(SPECL [`P:(A#A)option`; `Q:(A#A)option`]
        (MATCH_MP GROUP_HOMOMORPHISM_DIV th)) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `group_div (ec_group(k:A ring,a1,a2,a3,a4,a6)) P Q`]
    EC_VREDUCE_KERNEL_TORSION_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `P:(A#A)option`;
                 `Q:(A#A)option`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
