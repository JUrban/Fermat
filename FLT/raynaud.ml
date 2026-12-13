(* ========================================================================= *)
(* Raynaud's theorems on Hopf orders and full faithfulness.                  *)
(*                                                                           *)
(* Let r be a PID inside a field w of characteristic 0 (u : r -> w, with     *)
(* Galois descent to Frac(r)), M a finite abelian p-group (p odd) with a     *)
(* Galois action by automorphisms, and O a subring of w over u(r) with       *)
(* descent to u(r), with the datum: O is a DVR whose residue field is        *)
(* algebraically closed, with p irreducible, roots of unity of every order   *)
(* prime to p and Galois descent; w has a primitive p-th root of unity; and  *)
(* a normal subgroup P of Gal(w/O) contains the commutators and acts with    *)
(* p-power orders on finite subsets of w (wild inertia for Q-bar). Then      *)
(* comparable Hopf orders on M over r are equal (RAYNAUD_HOPF_ORDER_UNIQUE). *)
(* The proof:                                                                *)
(* - base change to O and descent back (hopforders.ml's HOPF_ORDER_BASE_     *)
(*   CHANGE and HOPF_ORDER_DESCENT);                                         *)
(* - over O, strong induction on |M| (RAYNAUD_HOPF_ORDER_UNIQUE_DATUM): a    *)
(*   stable proper subgroup N with M/N a line over a finite field Fe of      *)
(*   characteristic p commuting with the action (GROUP_ACTION_LINE_          *)
(*   QUOTIENT); the restrictions to N are equal by induction                 *)
(*   (HOPF_ORDER_RESTRICT), the invariant Hopf orders on M/N by              *)
(*   fvectschemes.ml's FVECT_HOPF_ORDER_UNIQUE with the Teichmueller datum   *)
(*   of Fe over O (DVR_TEICHMULLER_DATUM), and HOPF_ORDER_FIVE_LEMMA         *)
(*   concludes;                                                              *)
(* - the line: N is maximal among the stable proper subgroups containing     *)
(*   M^p, so M/N is irreducible of exponent p; P fixes a nonzero element of  *)
(*   M/N (a p-group acting on a set of size prime to p, through the image in *)
(*   symmetric_group: GROUP_ACTION_PRIME_POWER_ORDER_FIXPOINT), hence fixes  *)
(*   M/N, so the action on M/N is commutative; Fe is its bicommutant, a      *)
(*   field by Schur's lemma, and M/N is an Fe-line (GROUP_BICOMMUTANT_RING,  *)
(*   GROUP_BICOMMUTANT_FIELD_LINE). No Wedderburn is needed.                 *)
(*                                                                           *)
(* Full faithfulness (RAYNAUD_FULLY_FAITHFUL): with the same datum, let s1   *)
(* be a finite flat cocommutative Hopf algebra over r whose points in w have *)
(* p-power order, and s2 a finite flat Hopf algebra. Every Galois-           *)
(* equivariant homomorphism of point groups comes from a unique Hopf map s2  *)
(* -> s1. The Hopf order of s1 is maximal, by RAYNAUD_HOPF_ORDER_UNIQUE      *)
(* (HOPF_ORDER_MAXIMAL_FULLY_FAITHFUL). A Hopf map that is bijective on      *)
(* points is an isomorphism (RAYNAUD_POINTS_BIJECTIVE_IMP_ISOMORPHISM), so   *)
(* equivariant isomorphisms of points come from Hopf isomorphisms            *)
(* (RAYNAUD_HOPF_ISOMORPHISM). The modules forms (RAYNAUD_FULLY_FAITHFUL_    *)
(* MODULES, RAYNAUD_MODULES_ISOMORPHISM) take the points through             *)
(* equivariant isomorphisms onto Galois modules, as in flat_galois_module.   *)
(*                                                                           *)
(* The Q-bar instances. Let k be algebraically closed of characteristic 0    *)
(* and Galois over its prime field, and (v,m) a place of k over p. The       *)
(* inertia DVR v INTER Fix(I) carries the datum, with P the wild inertia     *)
(* group (QBAR_RAYNAUD_DATUM; wild elements compose, invert and conjugate:   *)
(* VALUATION_SUBRING_WILD_COMPOSE, _INVERSE and _CONJUGATE). Instances:      *)
(* - r = Z_(p) = rat_localized_at k p (RAYNAUD_DATUM_RAT_LOCALIZED, RAYNAUD_ *)
(*   FULLY_FAITHFUL_RAT_LOCALIZED, RAYNAUD_HOPF_ISOMORPHISM_RAT_LOCALIZED    *)
(*   and RAYNAUD_MODULES_ISOMORPHISM_RAT_LOCALIZED);                         *)
(* - r = the inertia DVR itself (RAYNAUD_FULLY_FAITHFUL_INERTIA_FIELD and    *)
(*   RAYNAUD_FULLY_FAITHFUL_MODULES_INERTIA_FIELD);                          *)
(* - r = the decomposition-field DVR of galois_rep_flat_at_place             *)
(*   (RAYNAUD_FULLY_FAITHFUL_DECOMPOSITION_FIELD).                           *)
(*                                                                           *)
(* The p-adic instance follows in raynaud_padic.ml.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 34 theorems of this file are kept.  *)

needs "FLT/fvectschemes.ml";;
needs "FLT/flatkummer.ml";;

(* ------------------------------------------------------------------------- *)
(* Finite fields in algebraically closed fields, roots of unity modulo an    *)
(* ideal, and the Teichmueller datum of a finite field over a DVR.           *)
(* ------------------------------------------------------------------------- *)

let FINITE_FIELD_EMBEDS_ALGEBRAICALLY_CLOSED = prove
 (`!(Fq:K ring) (l:B ring).
        field Fq /\ FINITE(ring_carrier Fq) /\ algebraically_closed_field l /\
        ring_char l = ring_char Fq
        ==> ?h. ring_monomorphism(Fq,l) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring) /\ prime(ring_char(Fq:K ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fq:K ring`; `l:B ring`]
         PRIME_SUBFIELD_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `j:K->B`) THEN
  SUBGOAL_THEN
   `field(subfield_generated (Fq:K ring) {}) /\
    FINITE(ring_carrier(subfield_generated Fq {})) /\
    field_extension(subfield_generated Fq {},l) (j:K->B) /\
    CARD(ring_carrier(subfield_generated Fq {})) = ring_char Fq`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; field_extension] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier(Fq:K ring)` THEN
      ASM_REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_IMP_NONTRIVIAL_RING];
      ASM_SIMP_TAC[PRIME_SUBFIELD_EQ_SUBRING] THEN
      MP_TAC(ISPEC `Fq:K ring` HAS_SIZE_PRIME_SUBRING) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; SIMP_TAC[HAS_SIZE]]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `Fq:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`j:K->B`; `subfield_generated (Fq:K ring) {}`; `l:B ring`;
                 `e:num`] FINITE_FIELD_ALGEBRAIC_CLOSURE_LAYER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `L = {x:B | x IN ring_carrier l /\
               ring_pow l x (ring_char(Fq:K ring) EXP e) = x}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`Fq:K ring`; `subfield_generated l (L:B->bool)`]
    FINITE_FIELD_HOMOMORPHISM_EXISTS) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(L:B->bool) HAS_SIZE ring_char(Fq:K ring) EXP e` THEN
    SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (q <=> p) ==> r`) THEN CONJ_TAC THENL
   [EXISTS_TAC `1` THEN
    UNDISCH_TAC `(L:B->bool) HAS_SIZE ring_char(Fq:K ring) EXP e` THEN
    ASM_SIMP_TAC[HAS_SIZE; EXP_1];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `h:K->B`) THEN EXISTS_TAC `h:K->B` THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
  SUBGOAL_THEN `(L:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ring_homomorphism(Fq,subfield_generated l L) (h:K->B)` THEN
  REWRITE_TAC[ring_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET_TRANS]);;

let RING_ROOT_OF_UNITY_COSET_EQ_1 = prove
 (`!r j n (w:A).
        integral_domain r /\ ring_ideal r j /\
        ~(ring_char(quotient_ring r j) divides n) /\
        w IN ring_carrier r /\ ring_pow r w n = ring_1 r /\
        ring_coset r j w = ring_1(quotient_ring r j)
        ==> w = ring_1 r`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `w:A = ring_1 r` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:A`; `n:num`] RING_SUM_POW_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `ring_coset r (j:A->bool)`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
      `ring_homomorphism(r,quotient_ring r j) (ring_coset r (j:A->bool))`);
               MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
      `ring_homomorphism(r,quotient_ring r j) (ring_coset r (j:A->bool))`);
               MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
      `ring_homomorphism(r,quotient_ring r j) (ring_coset r (j:A->bool))`);
               FINITE_NUMSEG_LT; RING_POW; o_DEF; RING_POW_ONE;
               RING_SUM_CONST; RING_1; CARD_NUMSEG_LT; RING_MUL_RID;
               RING_OF_NUM; RING_OF_NUM_EQ_0]);;

let RING_ROOT_OF_UNITY_COSET_INJ = prove
 (`!r j n (x:A) y.
        integral_domain r /\ ring_ideal r j /\
        ~(ring_char(quotient_ring r j) divides n) /\
        x IN ring_carrier r /\ ring_pow r x n = ring_1 r /\
        y IN ring_carrier r /\ ring_pow r y n = ring_1 r /\
        ring_coset r j x = ring_coset r j y
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `?m. n = SUC m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `n - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN `ring_mul r (x:A) (ring_pow r x m) = ring_1 r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_pow]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `SUC m`;
                 `ring_mul r (y:A) (ring_pow r x m)`]
                RING_ROOT_OF_UNITY_COSET_EQ_1) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_MUL_POW; RING_POW_POW;
               RING_MUL_LID; RING_1] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_coset r j (ring_mul r (x:A) (ring_pow r x m))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
        `ring_homomorphism(r,quotient_ring r j) (ring_coset r (j:A->bool))`);
                   RING_POW];
      ASM_SIMP_TAC[QUOTIENT_RING]];
    DISCH_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_mul r (x:A) (ring_mul r y (ring_pow r x m))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`x:A`; `y:A`; `ring_pow r (x:A) m`]
    (CONJUNCT2(CONJUNCT2(SPEC `r:A ring` RING_MUL_AC)))) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL_RID]);;

let RING_ROOT_OF_UNITY_COSET_LIFT = prove
 (`!r j n (z:A) t.
        integral_domain r /\ prime_ideal r j /\
        z IN ring_carrier r /\ ring_order r z = n /\ ~(n = 0) /\
        t IN ring_carrier(quotient_ring r j) /\
        ring_pow (quotient_ring r j) t n = ring_1(quotient_ring r j)
        ==> ?k. k < n /\ ring_coset r j (ring_pow r z k) = t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  UNDISCH_TAC `t IN ring_carrier(quotient_ring r (j:A->bool))` THEN
  ASM_SIMP_TAC[QUOTIENT_RING; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `y:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `ring_sub r (ring_pow r y n) (ring_1 r) IN (j:A->bool)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `ring_pow r (y:A) n`;
                  `ring_1 r:A`] RING_COSET_EQ) THEN
    ASM_SIMP_TAC[RING_POW; RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
      `ring_homomorphism(r,quotient_ring r j) (ring_coset r (j:A->bool))`);
                 QUOTIENT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_pow r y n) (ring_1 r) =
    ring_product r {k | k < n} (\k. ring_sub r (y:A) (ring_pow r z k))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `z:A`; `n:num`]
           POLY_VAR_POW_SUB_1_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\ppol. poly_eval (r:A ring) ppol y`) THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[POLY_EVAL_RING_PRODUCT; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_SUB;
                 RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; RING_POW;
                 RING_POLYNOMIAL_POW; RING_POLYNOMIAL_1] THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR; POLY_EVAL_1;
                 POLY_EVAL_CONST; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_1; RING_POLYNOMIAL_CONST; RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_IN_PRIME_IDEAL; FINITE_NUMSEG_LT; RING_SUB;
               RING_POW; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `ring_pow r (z:A) k`; `y:A`]
                RING_COSET_EQ) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sub r (ring_pow r z k) (y:A) =
    ring_neg r (ring_sub r y (ring_pow r z k))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_SUB; RING_POW]; ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fixed points of actions with p-power orders, and the bicommutant of a     *)
(* commuting set of endomorphisms.                                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_PRIME_POWER_ORDER_FIXPOINT = prove
 (`!(G:A group) s (act:A->X->X) W p.
        group_action G s act /\ W subgroup_of G /\ prime p /\
        FINITE s /\ ~(p divides CARD s) /\
        (!w. w IN W
             ==> ?a. !x. x IN s ==> act (group_pow G w (p EXP a)) x = x)
        ==> ?x. x IN s /\ !w. w IN W ==> act w x = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(W:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(G,symmetric_group s)
      (\g:A. \x:X. if x IN s then act g x else x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[SYMMETRIC_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `g:A` THEN DISCH_TAC THEN REWRITE_TAC[PERMUTES_ALT] THEN
      SIMP_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
      X_GEN_TAC `y:X` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `s:X->bool`; `act:A->X->X`; `g:A`]
        GROUP_ACTION_BIJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:X`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`g:A`; `h:A`] THEN STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `x:X` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(act:A->X->X) h x IN s` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
      ASM_SMT_TAC[GROUP_ACTION_MUL]];
    ALL_TAC] THEN
  ABBREV_TAC
   `H = subgroup_generated (symmetric_group s)
          (IMAGE (\g:A. \x:X. if x IN s then act g x else x) W)` THEN
  SUBGOAL_THEN
   `group_carrier H =
    IMAGE (\g:A. \x:X. if x IN s then act g x else x) W`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:(X->X) group`; `s:X->bool`; `\(t:X->X) (x:X). t x`;
                 `p:num`] PGROUP_ACTION_FIXPOINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GROUP_ACTION_ALT] THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "H" THEN
      REWRITE_TAC[SUBGROUP_GENERATED; SYMMETRIC_GROUP; I_THM; o_THM] THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `g:A` THEN DISCH_TAC THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[group_action; SUBSET];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(symmetric_group(s:X->bool))` THEN
      ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                  [GROUP_HOMOMORPHISM]) THEN
      ASM SET_TAC[];
      ASM_SIMP_TAC[PGROUP_SING] THEN ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `a:num` o C MATCH_MP
       (ASSUME `(w:A) IN W`)) THEN
      EXPAND_TAC "H" THEN
      REWRITE_TAC[GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED] THEN
      SUBGOAL_THEN
       `group_element_order (symmetric_group s)
          (\x:X. if x IN s then act (w:A) x else x) divides p EXP a`
      MP_TAC THENL
       [W(MP_TAC o PART_MATCH (rand o rand) GROUP_POW_EQ_ID o snd) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
          DISCH_THEN(MP_TAC o SPEC `w:A` o CONJUNCT1) THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        FIRST_ASSUM(MP_TAC o BETA_RULE o SPECL [`w:A`; `p EXP a`] o
          MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[SYMMETRIC_GROUP; FUN_EQ_THM; I_THM] THEN
        GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN MESON_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:X` THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:A`) THEN ASM_REWRITE_TAC[]);;

let GROUP_BICOMMUTANT_RING = prove
 (`!(V:B group) (gam:(B->B)->bool).
        abelian_group V /\
        (!h. h IN gam ==> group_homomorphism(V,V) h) /\
        (!h k x. h IN gam /\ k IN gam /\ x IN group_carrier V
                 ==> h(k x) = k(h x))
        ==> ?F:(B->B) ring.
              ring_carrier F =
              {f | EXTENSIONAL (group_carrier V) f /\
                   group_homomorphism(V,V) f /\
                   !g. group_homomorphism(V,V) g /\
                       (!h x. h IN gam /\ x IN group_carrier V
                              ==> g(h x) = h(g x))
                       ==> !x. x IN group_carrier V ==> f(g x) = g(f x)} /\
              ring_0 F = RESTRICTION (group_carrier V) (\x. group_id V) /\
              ring_1 F = RESTRICTION (group_carrier V) (\x. x) /\
              ring_neg F =
                (\f. RESTRICTION (group_carrier V) (\x. group_inv V (f x))) /\
              ring_add F =
                (\f g. RESTRICTION (group_carrier V)
                         (\x. group_mul V (f x) (g x))) /\
              ring_mul F =
                (\f g. RESTRICTION (group_carrier V) (\x. f(g x)))`,
  let homf v =
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      check (fun th ->
        concl th = mk_comb(`group_homomorphism(V:B group,V)`, v)))
  and dropc =
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_forall(concl th) && is_imp(snd(strip_forall(concl th))) &&
      can (find_term ((=) `gam:(B->B)->bool`)) (concl th)))) in
  let eqn vars =
    MAP_EVERY X_GEN_TAC vars THEN STRIP_TAC THEN
    dropc THEN MAP_EVERY homf vars THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:B` THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID; GROUP_MUL_LID;
                 GROUP_MUL_RID; GROUP_MUL_LINV; GROUP_MUL_RINV]
  and split2 =
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cf")))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cf'")))) in
  REPEAT STRIP_TAC THEN
  W(fun (_,gl) ->
     let cs = conjuncts(snd(dest_exists gl)) in
     let tup = end_itlist (curry mk_pair) (map rand cs) in
     EXISTS_TAC (mk_icomb(mk_const("ring",[]), tup))) THEN
  W(fun (_,gl) ->
     let tup = rand(rand(lhand(hd(conjuncts gl)))) in
     MP_TAC(fst(EQ_IMP_RULE(ISPEC tup (CONJUNCT2 ring_tybij))))) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add;
                    ring_mul]] THEN
  REWRITE_TAC[IN_ELIM_THM; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
  SUBGOAL_THEN
   `!h. h IN gam
        ==> group_homomorphism(V,V) h /\
            (!h' x. h' IN gam /\ x IN group_carrier V
                    ==> (h:B->B)(h' x) = h'(h x))`
  (LABEL_TAC "gamc") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; RESTRICTION;
                 GROUP_ID; GROUP_INV; GROUP_MUL; GROUP_INV_ID; GROUP_MUL_LID];
    X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN homf `g:B->B` THEN
    ASM_SIMP_TAC[RESTRICTION];
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; RESTRICTION;
                 GROUP_ID; GROUP_INV; GROUP_MUL];
    X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN homf `g:B->B` THEN
    ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `f:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cf"))) THEN
    homf `f:B->B` THEN CONJ_TAC THENL
     [dropc THEN
      ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; RESTRICTION;
                   GROUP_INV; GROUP_MUL; GROUP_ID; GROUP_INV_ID] THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV];
      X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN homf `g:B->B` THEN
      USE_THEN "cf" (MP_TAC o SPEC `g:B->B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      dropc THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_INV]];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `f':B->B`] THEN split2 THEN
    homf `f:B->B` THEN homf `f':B->B` THEN CONJ_TAC THENL
     [dropc THEN
      ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; RESTRICTION;
                   GROUP_INV; GROUP_MUL; GROUP_ID; GROUP_MUL_LID] THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL];
      X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN homf `g:B->B` THEN
      USE_THEN "cf" (MP_TAC o SPEC `g:B->B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      USE_THEN "cf'" (MP_TAC o SPEC `g:B->B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      dropc THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `f':B->B`] THEN split2 THEN
    homf `f:B->B` THEN homf `f':B->B` THEN CONJ_TAC THENL
     [dropc THEN
      ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; RESTRICTION;
                   GROUP_INV; GROUP_MUL; GROUP_ID];
      X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN homf `g:B->B` THEN
      USE_THEN "cf" (MP_TAC o SPEC `g:B->B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      USE_THEN "cf'" (MP_TAC o SPEC `g:B->B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      dropc THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION]];
    eqn [`f:B->B`; `f':B->B`];
    eqn [`f:B->B`; `f':B->B`; `f'':B->B`];
    eqn [`f:B->B`];
    eqn [`f:B->B`];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `f':B->B`] THEN split2 THEN
    SUBGOAL_THEN
     `!h x. h IN gam /\ x IN group_carrier V ==> (f':B->B)(h x) = h(f' x)`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`h:B->B`; `x:B`] THEN STRIP_TAC THEN
      USE_THEN "gamc" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(h:B->B) IN gam`)) THEN
      USE_THEN "cf'" (MP_TAC o SPEC `h:B->B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "cf" (MP_TAC o SPEC `f':B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    dropc THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `t:B` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    eqn [`f:B->B`; `f':B->B`; `f'':B->B`];
    eqn [`f:B->B`];
    eqn [`f:B->B`; `f':B->B`; `f'':B->B`]]);;

let GROUP_BICOMMUTANT_FIELD_LINE = prove
 (`!(V:B group) (gam:(B->B)->bool) p.
        abelian_group V /\ FINITE(group_carrier V) /\
        ~(group_carrier V = {group_id V}) /\ prime p /\
        (!x. x IN group_carrier V ==> group_pow V x p = group_id V) /\
        (!h. h IN gam ==> group_homomorphism(V,V) h) /\
        (!h k x. h IN gam /\ k IN gam /\ x IN group_carrier V
                 ==> h(k x) = k(h x)) /\
        (!U. U subgroup_of V /\ (!h x. h IN gam /\ x IN U ==> h x IN U)
             ==> U = {group_id V} \/ U = group_carrier V)
        ==> ?Fe:(B->B) ring.
              field Fe /\ FINITE(ring_carrier Fe) /\ ring_char Fe = p /\
              (!a x. a IN ring_carrier Fe /\ x IN group_carrier V
                     ==> a x IN group_carrier V) /\
              (!a x y. a IN ring_carrier Fe /\ x IN group_carrier V /\
                       y IN group_carrier V
                       ==> a(group_mul V x y) = group_mul V (a x) (a y)) /\
              (!a b x. a IN ring_carrier Fe /\ b IN ring_carrier Fe /\
                       x IN group_carrier V
                       ==> ring_add Fe a b x = group_mul V (a x) (b x)) /\
              (!a b x. a IN ring_carrier Fe /\ b IN ring_carrier Fe /\
                       x IN group_carrier V
                       ==> ring_mul Fe a b x = a(b x)) /\
              (!x. x IN group_carrier V ==> ring_1 Fe x = x) /\
              (!e0 x. e0 IN group_carrier V /\ ~(e0 = group_id V) /\
                      x IN group_carrier V
                      ==> ?c. c IN ring_carrier Fe /\ x = c e0) /\
              (!h a x. h IN gam /\ a IN ring_carrier Fe /\
                       x IN group_carrier V
                       ==> h(a x) = a(h x))`,
  let homf v =
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      check (fun th ->
        concl th = mk_comb(`group_homomorphism(V:B group,V)`, v)))
  and dropc =
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_forall(concl th) && is_imp(snd(strip_forall(concl th))) &&
      can (find_term ((=) `gam:(B->B)->bool`)) (concl th))))
  and dropvareq =
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let c = snd(strip_forall(concl th)) in
      is_imp c && is_eq(rand c) && is_var(lhand(rand c))))) in
  INTRO_TAC "!V gam p; ab fin ntriv pr expp hom comm irr" THEN
  MP_TAC(ISPECL [`V:B group`; `gam:(B->B)->bool`] GROUP_BICOMMUTANT_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fe:(B->B) ring`
   (CONJUNCTS_THEN2 (LABEL_TAC "car") STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `Fe:(B->B) ring` THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(Fe:(B->B) ring)
        ==> EXTENSIONAL (group_carrier(V:B group)) a /\
            group_homomorphism(V,V) a /\
            (!x. x IN group_carrier V ==> a x IN group_carrier V) /\
            a(group_id V) = group_id V /\
            (!x. x IN group_carrier V
                 ==> a(group_inv V x) = group_inv V (a x)) /\
            (!x y. x IN group_carrier V /\ y IN group_carrier V
                   ==> a(group_mul V x y) = group_mul V (a x) (a y)) /\
            (!g. group_homomorphism(V,V) g /\
                 (!h x. h IN gam /\ x IN group_carrier V
                        ==> g(h x) = h(g x))
                 ==> !x. x IN group_carrier V ==> a(g x) = g(a x))`
  (LABEL_TAC "mem") THENL
   [GEN_TAC THEN USE_THEN "car" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_homomorphism(V:B group,V) a` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a h x. a IN ring_carrier Fe /\ h IN gam /\ x IN group_carrier V
            ==> (a:B->B)(h x) = h(a x)`
  (LABEL_TAC "inC") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mem" (MP_TAC o last o CONJUNCTS o C MATCH_MP
      (ASSUME `(a:B->B) IN ring_carrier Fe`)) THEN
    DISCH_THEN(MP_TAC o SPEC `h:B->B`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(Fe:(B->B) ring)` ASSUME_TAC THENL
   [REWRITE_TAC[field] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `?x0:B. x0 IN group_carrier V /\ ~(x0 = group_id V)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPEC `V:B group` GROUP_ID) THEN UNDISCH_TAC
         `~(group_carrier V = {group_id(V:B group)})` THEN SET_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
      DISCH_THEN(MP_TAC o SPEC `x0:B`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `a:B->B` THEN STRIP_TAC THEN
    USE_THEN "mem" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(a:B->B) IN ring_carrier Fe`)) THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier V /\ (a:B->B) x = group_id V ==> x = group_id V`
    ASSUME_TAC THENL
     [USE_THEN "irr" (MP_TAC o SPEC
        `{x | x IN group_carrier V /\ (a:B->B) x = group_id V}`) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN dropc THEN
          ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; GROUP_INV_ID;
                       GROUP_MUL_LID];
          REWRITE_TAC[IN_ELIM_THM] THEN
          MAP_EVERY X_GEN_TAC [`h:B->B`; `x:B`] THEN STRIP_TAC THEN
          USE_THEN "hom" (MP_TAC o REWRITE_RULE[group_homomorphism; SUBSET;
            FORALL_IN_IMAGE] o C MATCH_MP (ASSUME `(h:B->B) IN gam`)) THEN
          STRIP_TAC THEN
          USE_THEN "inC" (MP_TAC o SPECL [`a:B->B`; `h:B->B`; `x:B`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
          dropc THEN ASM_SIMP_TAC[]];
        dropc THEN DISCH_THEN DISJ_CASES_TAC THENL
         [UNDISCH_TAC
           `{x | x IN group_carrier V /\ (a:B->B) x = group_id V} =
            {group_id V}` THEN
          SET_TAC[];
          SUBGOAL_THEN `a:B->B = ring_0 Fe`
           (fun th -> UNDISCH_TAC `~(a:B->B = ring_0 Fe)` THEN
                      REWRITE_TAC[th]) THEN
          REWRITE_TAC[ASSUME `ring_0 Fe =
            RESTRICTION (group_carrier V) (\x:B. group_id V)`] THEN
          REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:B` THEN
          COND_CASES_TAC THENL
           [UNDISCH_TAC
             `{x | x IN group_carrier V /\ (a:B->B) x = group_id V} =
              group_carrier V` THEN
            ASM SET_TAC[];
            UNDISCH_TAC `EXTENSIONAL (group_carrier V) (a:B->B)` THEN
            ASM_SIMP_TAC[EXTENSIONAL; IN_ELIM_THM]]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN group_carrier V /\ y IN group_carrier V /\ (a:B->B) x = a y
            ==> x = y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `group_div V x y = group_id(V:B group)` MP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN dropc THEN
        ASM_SIMP_TAC[GROUP_DIV; group_div; GROUP_MUL; GROUP_INV;
                     GROUP_MUL_RINV];
        MP_TAC(ISPECL [`V:B group`; `x:B`; `y:B`] GROUP_DIV_EQ_ID) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier V ==> ?x. x IN group_carrier V /\ (a:B->B) x = y`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`group_carrier(V:B group)`; `a:B->B`]
        SURJECTIVE_IFF_INJECTIVE) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN group_carrier V /\ y IN group_carrier V
            ==> ((a:B->B) x = a y <=> x = y)`
    (LABEL_TAC "inj") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    dropvareq THEN
    SUBGOAL_THEN
     `?b:B->B. EXTENSIONAL (group_carrier V) b /\
               (!y. y IN group_carrier V
                    ==> b y IN group_carrier V /\ (a:B->B)(b y) = y)`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC
       `RESTRICTION (group_carrier V)
          (\y. @x. x IN group_carrier V /\ (a:B->B) x = y)` THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
                  RESTRICTION] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (term_match [] `!y. y IN group_carrier(V:B group)
                  ==> ?x. x IN group_carrier V /\ (a:B->B) x = y`)
            (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN group_carrier V ==> (b:B->B)((a:B->B) x) = x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `b:B->B` THEN CONJ_TAC THENL
     [USE_THEN "car" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [dropc THEN
        REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[] THEN MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
        STRIP_TAC THEN
        USE_THEN "inj" (MP_TAC o SPECL
          [`(b:B->B)(group_mul V x y)`; `group_mul V ((b:B->B) x) (b y)`]) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        REMOVE_THEN "inj" (K ALL_TAC) THEN ASM_SIMP_TAC[GROUP_MUL];
        X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `g:B->B` o check (fun th ->
          can (term_match [] `!g. group_homomorphism(V,V) g /\
             (!h x. h IN gam /\ x IN group_carrier V ==> g(h x) = h(g x))
             ==> !x. x IN group_carrier V ==> (a:B->B)(g x) = g(a x)`)
             (concl th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        dropc THEN homf `g:B->B` THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        USE_THEN "inj" (MP_TAC o SPECL
          [`(b:B->B)((g:B->B) x)`; `(g:B->B)((b:B->B) x)`]) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        REMOVE_THEN "inj" (K ALL_TAC) THEN ASM_SIMP_TAC[]];
      dropc THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:B` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:B->B. h IN gam
             ==> RESTRICTION (group_carrier(V:B group)) h IN
                 ring_carrier(Fe:(B->B) ring)`
  (LABEL_TAC "hinF") THENL
   [X_GEN_TAC `h:B->B` THEN DISCH_TAC THEN
    USE_THEN "hom" (MP_TAC o REWRITE_RULE[group_homomorphism; SUBSET;
      FORALL_IN_IMAGE] o C MATCH_MP (ASSUME `(h:B->B) IN gam`)) THEN
    STRIP_TAC THEN
    USE_THEN "car" SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; RESTRICTION] THEN
      dropc THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL];
      X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN homf `g:B->B` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`h:B->B`; `y:B`] o check (fun th ->
        can (term_match [] `!h x. h IN gam /\ x IN group_carrier V
                     ==> (g:B->B)(h x) = h(g x)`) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      dropc THEN ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{f:B->B | (!x. x IN group_carrier V ==> f x IN group_carrier V) /\
                (!x. ~(x IN group_carrier V) ==> f x = ARB)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `f:B->B` THEN
      DISCH_TAC THEN
      USE_THEN "mem" (MP_TAC o C MATCH_MP
        (ASSUME `(f:B->B) IN ring_carrier Fe`)) THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!n. ring_of_num Fe n =
          RESTRICTION (group_carrier V) (\x:B. group_pow V x n)`
    ASSUME_TAC THENL
     [dropc THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_of_num; group_pow] THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:B` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ab" (MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_char(Fe:(B->B) ring) divides p` MP_TAC THENL
     [REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN dropc THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "pr" (MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [prime]) THEN
    DISCH_THEN(fun th -> DISCH_THEN(DISJ_CASES_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_char(Fe:(B->B) ring) = 1` THEN
    REWRITE_TAC[RING_CHAR_EQ_1] THEN ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mem" (MP_TAC o C MATCH_MP
      (ASSUME `(a:B->B) IN ring_carrier Fe`)) THEN
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN
    USE_THEN "mem" (MP_TAC o C MATCH_MP
      (ASSUME `(a:B->B) IN ring_carrier Fe`)) THEN
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`e0:B`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "irr"
     (MP_TAC o SPEC `IMAGE (\c:B->B. c e0) (ring_carrier Fe)`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[subgroup_of; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
        REPEAT CONJ_TAC THENL
         [X_GEN_TAC `c:B->B` THEN DISCH_TAC THEN
          USE_THEN "mem" (MP_TAC o C MATCH_MP
            (ASSUME `(c:B->B) IN ring_carrier Fe`)) THEN
          ASM_SMT_TAC[];
          EXISTS_TAC `ring_0(Fe:(B->B) ring)` THEN
          REWRITE_TAC[RING_0] THEN ASM_REWRITE_TAC[RESTRICTION];
          X_GEN_TAC `c:B->B` THEN DISCH_TAC THEN
          EXISTS_TAC `ring_neg Fe (c:B->B)` THEN
          dropc THEN ASM_SIMP_TAC[RING_NEG] THEN ASM_REWRITE_TAC[RESTRICTION];
          MAP_EVERY X_GEN_TAC [`u:B`; `v:B`] THEN
          DISCH_THEN(CONJUNCTS_THEN2
           (X_CHOOSE_THEN `c:B->B` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
           (X_CHOOSE_THEN `c':B->B`
             (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
          EXISTS_TAC `ring_add Fe (c:B->B) c'` THEN
          dropc THEN ASM_SIMP_TAC[RING_ADD] THEN ASM_REWRITE_TAC[RESTRICTION]];
        REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `h:B->B` THEN DISCH_TAC THEN
        X_GEN_TAC `c:B->B` THEN DISCH_TAC THEN
        REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC
         `ring_mul Fe (RESTRICTION (group_carrier V) (h:B->B)) c` THEN
        USE_THEN "hinF"
         (ASSUME_TAC o C MATCH_MP (ASSUME `(h:B->B) IN gam`)) THEN
        USE_THEN "mem" (MP_TAC o C MATCH_MP
          (ASSUME `(c:B->B) IN ring_carrier Fe`)) THEN STRIP_TAC THEN
        dropc THEN ASM_SIMP_TAC[RING_MUL; RESTRICTION]];
      ALL_TAC] THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [UNDISCH_TAC `~(e0:B = group_id V)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      SUBGOAL_THEN `(e0:B) IN IMAGE (\c:B->B. c e0) (ring_carrier Fe)`
      MP_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_1(Fe:(B->B) ring)` THEN
        dropc THEN ASM_SIMP_TAC[RING_1; RESTRICTION];
        ASM_REWRITE_TAC[IN_SING]];
      UNDISCH_TAC
       `IMAGE (\c:B->B. c e0) (ring_carrier Fe) = group_carrier V` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "inC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Raynaud's theorem: comparable Hopf orders are equal.                      *)
(* ------------------------------------------------------------------------- *)

let HOPF_ORDER_GALOIS_ACTION = prove
 (`!r w (u:A->W) (M:V group) m B.
        hopf_order (r,w) u M m B /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier M
               ==> m g x IN group_carrier M)
        ==> group_action (galois_group(r,w) u) (group_carrier M) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_ACTION_ALT] THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o GEN_REWRITE_RULE I [hopf_order]) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_ID] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `B:(V->W)->bool`; `f:V->W`;
                   `group_id(galois_group(r,w) (u:A->W))`; `x:V`]
      HOPF_ORDER_EQUIVARIANT) THEN
    ASM_SIMP_TAC[GROUP_ID] THEN REWRITE_TAC[GALOIS_GROUP; I_THM];
    MAP_EVERY X_GEN_TAC [`g:W->W`; `h:W->W`; `x:V`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `B:(V->W)->bool`; `f:V->W`]
      HOPF_ORDER_EQUIVARIANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REWRITE_TAC[GALOIS_GROUP; o_THM]]);;

let HOPF_ORDER_FINITE_SEPARATING = prove
 (`!r w (u:A->W) (M:V group) m B.
        hopf_order (r,w) u M m B /\ FINITE(group_carrier M)
        ==> ?B0. FINITE B0 /\ B0 SUBSET B /\
                 !x y. x IN group_carrier M /\ y IN group_carrier M /\
                       (!f. f IN B0 ==> f x = f y)
                       ==> x = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o GEN_REWRITE_RULE I [hopf_order]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?sel:V->V->V->W.
      !x y. x IN group_carrier M /\ y IN group_carrier M /\ ~(x = y)
            ==> sel x y IN B /\ ~(sel x y x = sel x y y)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `{(sel:V->V->V->W) x y | x IN group_carrier M /\
                            y IN {y | y IN group_carrier M /\ ~(x = y)}}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(M:V group)` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let HOPF_ORDER_PRIME_POWER_ACTION = prove
 (`!r w (u:A->W) (M:V group) m B f p.
        hopf_order (r,w) u M m B /\ FINITE(group_carrier M) /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier M
               ==> m g x IN group_carrier M) /\
        f IN group_carrier(galois_group(r,w) u) /\
        (!s. FINITE s /\ s SUBSET ring_carrier w
             ==> ?a. !y. y IN s
                         ==> group_pow (galois_group(r,w) u) f (p EXP a) y = y)
        ==> ?a. !x. x IN group_carrier M
                    ==> m (group_pow (galois_group(r,w) u) f (p EXP a)) x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`]
    HOPF_ORDER_FINITE_SEPARATING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B0:(V->W)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{(g:V->W) x | g IN B0 /\ x IN group_carrier M}`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER; SUBSET]];
    MATCH_MP_TAC MONO_EXISTS] THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW] THEN
  X_GEN_TAC `g:V->W` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `B:(V->W)->bool`; `g:V->W`;
                 `group_pow (galois_group(r,w) (u:A->W)) f (p EXP a)`; `x:V`]
    HOPF_ORDER_EQUIVARIANT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW] THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Wild inertia at a place of Q-bar over p, and the datum of the inertia     *)
(* DVR.                                                                      *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_WILD_COMPOSE = prove
 (`!(h:A->B) k l v m f g.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        f IN group_carrier(galois_group(k,l) h) /\
        g IN group_carrier(galois_group(k,l) h) /\
        (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
             ==> ring_sub l (ring_div l (f z) z) (ring_1 l) IN m) /\
        (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
             ==> ring_sub l (ring_div l (g z) z) (ring_1 l) IN m)
        ==> !z. z IN ring_carrier l /\ ~(z = ring_0 l)
                ==> ring_sub l (ring_div l ((f o g) z) z) (ring_1 l) IN m`,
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
    (!x. x IN ring_carrier l ==> (g:B->B) x IN ring_carrier l) /\
    (!x. x IN ring_carrier l /\ ~(x = ring_0 l) ==> ~(g x = ring_0 l))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER];
      ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER];
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
        concl th =
        `(g:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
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
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o check (fun th ->
    free_in `g:B->B` (concl th) && is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_div"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(g:B->B) z IN ring_carrier l` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`(g:B->B) z`,`y:B`) THEN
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

let VALUATION_SUBRING_WILD_INVERSE = prove
 (`!(h:A->B) k l v m f.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        f IN group_carrier(galois_group(k,l) h) /\
        (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
             ==> ring_sub l (ring_div l (f z) z) (ring_1 l) IN m)
        ==> !z. z IN ring_carrier l /\ ~(z = ring_0 l)
                ==> ring_sub l (ring_div l (inverse f z) z) (ring_1 l) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(l:B ring) /\ (v:B->bool) subring_of l /\
    ring_carrier(subring_generated l v) = v /\
    ring_ideal (subring_generated l v) m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[valuation_subring; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 l IN (m:B->bool))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:B->bool) SUBSET v /\
    (!x. x IN m ==> ring_neg l x IN m) /\
    (!x y. x IN m /\ y IN m ==> ring_add l x y IN m) /\
    (!x y. x IN v /\ y IN m ==> ring_mul l x y IN m)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        RING_IDEAL_IMP_SUBSET) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        IN_RING_IDEAL_NEG) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        IN_RING_IDEAL_ADD) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`]
        IN_RING_IDEAL_LMUL) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,l) (f:B->B) /\
    (!x. x IN ring_carrier l ==> inverse f x IN ring_carrier l) /\
    (!x. f(inverse f x) = x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER; GALOIS_GROUP_INVERSE];
      ASM_MESON_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES]];
    ALL_TAC] THEN
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `inverse (f:B->B) z IN ring_carrier l /\ f(inverse f z) = z`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`inverse (f:B->B) z`,`y:B`) THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `(f:B->B) y = z`)) THEN
  SUBGOAL_THEN `~(y = ring_0(l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((f:B->B) y = ring_0 l)` THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_div"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_div l y ((f:B->B) y) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`;
                   `ring_div l y ((f:B->B) y)`]
      VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN
     `ring_inv l (ring_div l y ((f:B->B) y)) = ring_div l (f y) y`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                   ~(a = ring_0 r) /\ ~(b = ring_0 r)
                   ==> ring_inv r (ring_div r a b) = ring_div r b a`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ring_1 l IN (m:B->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 l =
      ring_add l (ring_div l ((f:B->B) y) y)
                 (ring_neg l (ring_sub l (ring_div l (f y) y) (ring_1 l)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!r a:B. a IN ring_carrier r
                 ==> ring_1 r =
                     ring_add r a (ring_neg r (ring_sub r a (ring_1 r)))`,
        RING_TAC))) THEN
      ASM_SIMP_TAC[RING_DIV];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_div l y ((f:B->B) y)) (ring_1 l) =
    ring_mul l (ring_div l y (f y))
               (ring_neg l (ring_sub l (ring_div l (f y) y) (ring_1 l)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!r a b:B. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                 ~(a = ring_0 r) /\ ~(b = ring_0 r)
                 ==> ring_sub r (ring_div r a b) (ring_1 r) =
                     ring_mul r (ring_div r a b)
                       (ring_neg r (ring_sub r (ring_div r b a) (ring_1 r)))`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let VALUATION_SUBRING_WILD_CONJUGATE = prove
 (`!(h:A->B) k l v m f g.
        valuation_subring l v /\
        f IN group_carrier(galois_group(k,l) h) /\
        g IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN m ==> g x IN m) /\
        (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
             ==> ring_sub l (ring_div l (f z) z) (ring_1 l) IN m)
        ==> !z. z IN ring_carrier l /\ ~(z = ring_0 l)
                ==> ring_sub l (ring_div l ((g o f o inverse g) z) z)
                               (ring_1 l) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,l) (g:B->B) /\
    (!x. x IN ring_carrier l ==> (f:B->B) x IN ring_carrier l) /\
    (!x. x IN ring_carrier l ==> inverse g x IN ring_carrier l) /\
    (!x. g(inverse g x) = x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER];
      ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER; GALOIS_GROUP_INVERSE];
      ASM_MESON_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES]];
    ALL_TAC] THEN
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `inverse (g:B->B) z IN ring_carrier l /\ g(inverse g z) = z`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`inverse (g:B->B) z`,`y:B`) THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `(g:B->B) y = z`)) THEN
  SUBGOAL_THEN `~(y = ring_0(l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((g:B->B) y = ring_0 l)` THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div l ((g:B->B) ((f:B->B) y)) (g y) = g(ring_div l (f y) y)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MATCH_MP FIELD_HOMOMORPHISM_DIV
      (CONJ (ASSUME `field(l:B ring)`)
            (ASSUME `ring_homomorphism(l,l) (g:B->B)`))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l ((g:B->B) (ring_div l ((f:B->B) y) y)) (ring_1 l) =
    g(ring_sub l (ring_div l (f y) y) (ring_1 l))`
  SUBST1_TAC THENL
   [FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
      MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; RING_DIV]) o
      check (fun th -> concl th = `ring_homomorphism(l,l) (g:B->B)`));
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    concl th = `!x:B. x IN m ==> (g:B->B) x IN m`)) THEN
  ASM_SIMP_TAC[]);;

let QBAR_INERTIA_DVR_DATUM_FIXED = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> ?d. d = v INTER fixed_field k
                      (group_carrier
                        (inertia_group(subfield_generated k {},k) I
                           (subring_generated k v) m)) /\
                d subring_of k /\ d SUBSET v /\
                rat_localized_at k p SUBSET d /\
                DVR(subring_generated k d) /\ PID(subring_generated k d) /\
                ring_irreducible (subring_generated k d) (ring_of_num k p) /\
                (!x. x IN d /\ x IN m
                     ==> ~ring_unit (subring_generated k d) x) /\
                group_carrier(galois_group(subring_generated k d,k) (\x. x)) =
                group_carrier
                 (inertia_group(subfield_generated k {},k) I
                    (ring_of_integers k)
                    (m INTER ring_carrier(ring_of_integers k))) /\
                (!y. y IN ring_carrier k /\
                     (!g. g IN group_carrier
                                (galois_group(subring_generated k d,k) (\x. x))
                          ==> g y = y)
                     ==> ?a b. a IN d /\ b IN d /\ ~(b = ring_0 k) /\
                               ring_mul k b y = a) /\
                (!x n. x IN ring_carrier k /\ ring_pow k x n = ring_1 k /\
                       ~(p divides n)
                       ==> x IN d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ (v:A->bool) subring_of k /\
                algebraic_extension(subfield_generated k {},k) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; GALOIS_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
         QBAR_INERTIA_FIELD_DVR_FIXING_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A->bool` MP_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
         QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  ABBREV_TAC
   `Ik = group_carrier
          (inertia_group(subfield_generated k {},k) I
             (ring_of_integers k)
             (m INTER ring_carrier(ring_of_integers (k:A ring))))` THEN
  STRIP_TAC THEN
  POP_ASSUM(fun th1 -> POP_ASSUM(fun th2 ->
    LABEL_TAC "galiff" th2 THEN LABEL_TAC "fixin" th1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
         QBAR_INERTIA_GROUP_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f:A->A. f IN Ik
             ==> f IN group_carrier
                       (galois_group(subfield_generated k {},k) I) /\
                 ring_homomorphism(k,k) f`
  (LABEL_TAC "gal") THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `Ik:(A->A)->bool`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Ik:(A->A)->bool`)) THEN
  SUBGOAL_THEN `!x:A. x IN v ==> x IN ring_carrier k` (LABEL_TAC "vk") THENL
   [UNDISCH_TAC `(v:A->bool) subring_of k` THEN SIMP_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f x:A. f IN Ik /\ x IN d ==> f x = x` (LABEL_TAC "fixd") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "gal" (MP_TAC o SPEC `f:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "galiff" (MP_TAC o SPEC `f:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:A->bool) subring_of k` ASSUME_TAC THENL
   [SUBGOAL_THEN `d = v INTER fixed_field k (Ik:(A->A)->bool)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_FIXED_FIELD] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
         [UNDISCH_TAC `(d:A->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [USE_THEN "vk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN USE_THEN "fixd" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        STRIP_TAC THEN USE_THEN "fixin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC SUBRING_OF_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF THEN
      MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
      ASM_REWRITE_TAC[ring_endomorphism] THEN
      X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
      USE_THEN "gal" (MP_TAC o SPEC `f:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_localized_at (k:A ring) p SUBSET d` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
      RAT_LOCALIZED_AT_PLACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subring_generated k d,k) (\x:A. x)) = Ik`
  (LABEL_TAC "galeq") THENL
   [REWRITE_TAC[EXTENSION; GALOIS_GROUP; IN_ELIM_THM] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING o
      check (fun th -> concl th = `(d:A->bool) subring_of k`)) THEN
    X_GEN_TAC `f:A->A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN
       `(f:A->A) IN group_carrier
                      (galois_group(subfield_generated k {},k) I)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
        FIRST_ASSUM(SUBST1_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING o
          check (fun th ->
            concl th = `rat_localized_at (k:A ring) p subring_of k`)) THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `rat_localized_at (k:A ring) p SUBSET d` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "galiff" (MP_TAC o SPEC `f:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o snd o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN USE_THEN "gal" (MP_TAC o SPEC `f:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "fixd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "galiff" (K ALL_TAC) THEN REMOVE_THEN "fixd" (K ALL_TAC) THEN
  SUBGOAL_THEN `ring_ideal (subring_generated k v) (m:A->bool) /\
                ~(ring_1 k IN m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `PID(subring_generated k (d:A->bool))` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR(subring_generated k (d:A->bool))` THEN SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `d = v INTER fixed_field k (Ik:(A->A)->bool)`
  (LABEL_TAC "deq") THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_FIXED_FIELD] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
       [UNDISCH_TAC `(d:A->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "vk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
        UNDISCH_TAC `(f:A->A) IN Ik` THEN
        USE_THEN "galeq" (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
        FIRST_ASSUM(SUBST1_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING o
          check (fun th -> concl th = `(d:A->bool) subring_of k`)) THEN
        ASM_SMT_TAC[]];
      STRIP_TAC THEN USE_THEN "fixin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `d:A->bool` THEN
  CONJ_TAC THENL [USE_THEN "deq" ACCEPT_TAC; REMOVE_THEN "deq" (K ALL_TAC)] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `y = ring_0(k:A ring)` THENL
     [MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `ring_1 k:A`] THEN
      ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; FIELD_NONTRIVIAL; RING_MUL_RZERO;
                   RING_1];
      ALL_TAC] THEN
    UNDISCH_TAC `valuation_subring (k:A ring) v` THEN
    REWRITE_TAC[valuation_subring] THEN
    DISCH_THEN(MP_TAC o SPEC `y:A` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`y:A`; `ring_1 k:A`] THEN
      ASM_SIMP_TAC[IN_SUBRING_1; FIELD_NONTRIVIAL; RING_MUL_LID] THEN
      USE_THEN "fixin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `ring_inv k y:A`] THEN
      ASM_SIMP_TAC[IN_SUBRING_1; FIELD_INV_EQ_0; FIELD_MUL_LINV] THEN
      USE_THEN "fixin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
      USE_THEN "gal" (MP_TAC o SPEC `f:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:A`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `n:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  USE_THEN "fixin" MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`]
      VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[TAUT `p \/ ~q <=> q ==> p`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `ring_inv k (x:A)`; `n:num`] RING_POW_IN_IDEAL) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[GSYM RING_INV_POW; RING_INV_1];
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC QBAR_INERTIA_GROUP_ROOTS_OF_UNITY THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                          `n:num`] THEN
    ASM_REWRITE_TAC[]]);;

let QBAR_RAYNAUD_DATUM = prove
 (`!(k:A ring) p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> ?d mr P.
              d = v INTER
                  fixed_field k
                   (group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m)) /\
              d subring_of k /\ d SUBSET v /\ rat_localized_at k p SUBSET d /\
              PID(subring_generated k d) /\ DVR(subring_generated k d) /\
              maximal_ideal (subring_generated k d) mr /\
              algebraically_closed_field
               (quotient_ring (subring_generated k d) mr) /\
              (!y. y IN ring_carrier k /\
                   (!g. g IN group_carrier
                               (galois_group(subring_generated k d,k) (\x. x))
                        ==> g y = y)
                   ==> ?a b. a IN ring_carrier(subring_generated k d) /\
                             b IN ring_carrier(subring_generated k d) /\
                             ~(b = ring_0(subring_generated k d)) /\
                             ring_mul k b y = a) /\
              ring_irreducible (subring_generated k d)
                (ring_of_num (subring_generated k d) p) /\
              (!n. ~(n = 0) /\ ~(p divides n)
                   ==> ?z. z IN ring_carrier(subring_generated k d) /\
                           ring_order (subring_generated k d) z = n) /\
              (?z. z IN ring_carrier k /\ ring_order k z = p) /\
              P subgroup_of galois_group(subring_generated k d,k) (\x. x) /\
              (!g f. g IN group_carrier
                           (galois_group(subring_generated k d,k) (\x. x)) /\
                     f IN P
                     ==> group_mul
                          (galois_group(subring_generated k d,k) (\x. x))
                          (group_mul
                            (galois_group(subring_generated k d,k) (\x. x))
                            g f)
                          (group_inv
                            (galois_group(subring_generated k d,k) (\x. x))
                            g) IN P) /\
              (!f g. f IN group_carrier
                           (galois_group(subring_generated k d,k) (\x. x)) /\
                     g IN group_carrier
                           (galois_group(subring_generated k d,k) (\x. x))
                     ==> group_mul
                          (galois_group(subring_generated k d,k) (\x. x))
                          (group_mul
                            (galois_group(subring_generated k d,k) (\x. x))
                            f g)
                          (group_mul
                            (galois_group(subring_generated k d,k) (\x. x))
                            (group_inv
                              (galois_group(subring_generated k d,k) (\x. x))
                              f)
                            (group_inv
                              (galois_group(subring_generated k d,k) (\x. x))
                              g)) IN P) /\
              (!f s. f IN P /\ FINITE s /\ s SUBSET ring_carrier k
                     ==> ?a. !y. y IN s
                                 ==> group_pow
                                      (galois_group
                                        (subring_generated k d,k) (\x. x))
                                      f (p EXP a) y = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ (v:A->bool) subring_of k /\
                algebraic_extension(subfield_generated k {},k) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; GALOIS_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  ABBREV_TAC
   `Fi = fixed_field k
          (group_carrier
            (inertia_group(subfield_generated k {},k) I
               (subring_generated k v) (m:A->bool)))` THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_DVR_DATUM_FIXED) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "deq" o SYM) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `algebraically_closed_field
     (quotient_ring (subring_generated k d) ((m:A->bool) INTER Fi))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `ring_carrier(subfield_generated (k:A ring) {})`]
      QBAR_INERTIA_FIELD_RESIDUE_ALGEBRAICALLY_CLOSED) THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f:A->A. f IN group_carrier(galois_group(subring_generated k d,k) (\x. x))
              ==> f IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                  f IN group_carrier
                        (inertia_group(subfield_generated k {},k) I
                           (ring_of_integers k)
                           (m INTER ring_carrier(ring_of_integers k))) /\
                  (!a. a IN v ==> ring_sub k (f a) a IN m)) /\
    fixed_field k
      (group_carrier(galois_group(subring_generated k d,k) (\x. x))) = Fi`
  (CONJUNCTS_THEN2 (LABEL_TAC "galc") (LABEL_TAC "Fieq")) THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      QBAR_INERTIA_GROUP_VALUATION) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun e1 -> DISCH_THEN(fun e2 ->
      EXPAND_TAC "Fi" THEN REWRITE_TAC[GSYM e1] THEN
      REWRITE_TAC[e2; IN_ELIM_THM] THEN SIMP_TAC[]));
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    lhs(concl th) =
    `group_carrier(galois_group(subring_generated k d,k) (\x:A. x))`)) THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k v) (m:A->bool) /\
    ring_carrier(subring_generated k v) = v /\
    ring_carrier(subring_generated k d) = d`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:A->bool) SUBSET v /\ ring_0 k IN m /\ ~(ring_1 k IN m) /\
    (!x y. x IN m /\ y IN m ==> ring_add k x y IN m) /\
    (!x:A. x IN v ==> x IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
        RING_IDEAL_IMP_SUBSET) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
        IN_RING_IDEAL_0) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL o check (fun th ->
        concl th = `maximal_ideal (subring_generated k v) (m:A->bool)`)) THEN
      REWRITE_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
        IN_RING_IDEAL_ADD) THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      UNDISCH_TAC `(v:A->bool) subring_of k` THEN SIMP_TAC[subring_of; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Fi subfield_of (k:A ring)` ASSUME_TAC THENL
   [USE_THEN "Fieq" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
    ASM_REWRITE_TAC[ring_endomorphism] THEN
    MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN d ==> x IN v /\ x IN Fi) /\
    (!x:A. x IN v /\ x IN Fi ==> x IN d)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dO") (LABEL_TAC "dI")) THENL
   [USE_THEN "deq" (fun th -> REWRITE_TAC[GSYM th; IN_INTER]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x:A. g IN group_carrier(galois_group(subring_generated k d,k) (\x. x)) /\
            x IN m ==> g x IN m`
  (LABEL_TAC "gm") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "galc" (MP_TAC o SPEC `g:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
     [UNDISCH_TAC `(m:A->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (g:A->A) x IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:A->A) x = ring_add k (ring_sub k (g x) x) x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GSYM(REWRITE_RULE[IMP_IMP] (prove
       (`!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> ring_add r (ring_sub r x y) y = x`,
        RING_TAC)))) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
        `!x y. x IN m /\ y IN m ==> ring_add k x y IN (m:A->bool)`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated k d) ((m:A->bool) INTER Fi)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (d:A->bool)`; `(m:A->bool) INTER Fi`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[DVR]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(x:A) IN d` ASSUME_TAC THENL
       [USE_THEN "dI" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(m:A->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      STRIP_TAC THEN
      SUBGOAL_THEN `(x:A) IN v /\ x IN Fi` STRIP_ASSUME_TAC THENL
       [USE_THEN "dO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~ring_unit (subring_generated k d) (x:A)` THEN
      ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier k /\ ~(x = ring_0 k)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          DISCH_TAC THEN UNDISCH_TAC `~((x:A) IN m)` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN
      USE_THEN "dI" MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_inv k x:A`]
          VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; DISCH_THEN SUBST1_TAC] THEN
        DISJ2_TAC THEN ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT];
        MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier k /\
        (!g. g IN group_carrier(galois_group(subring_generated k d,k) (\x. x))
             ==> g y = y)
        ==> ?a b. a IN ring_carrier(subring_generated k d) /\
                  b IN ring_carrier(subring_generated k d) /\
                  ~(b = ring_0(subring_generated k d)) /\
                  ring_mul k b y = (a:A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_irreducible (subring_generated k d)
      (ring_of_num (subring_generated k (d:A->bool)) p)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. ~(n = 0) /\ ~(p divides n)
         ==> ?z:A. z IN ring_carrier(subring_generated k d) /\
                   ring_order (subring_generated k d) z = n) /\
    (?z:A. z IN ring_carrier k /\ ring_order k z = p)`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `n:num`]
        ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      EXISTS_TAC `z:A` THEN
      SUBGOAL_THEN `(z:A) IN d` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `ring_pow (k:A ring)`)) (concl th))) THEN
        EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ORDER_SUBRING_GENERATED];
      MP_TAC(ISPECL [`k:A ring`; `p:num`]
        ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ]; SIMP_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = {f:A->A | f IN group_carrier
                         (galois_group(subring_generated k d,k) (\x. x)) /\
                  !z. z IN ring_carrier k /\ ~(z = ring_0 k)
                      ==> ring_sub k (ring_div k (f z) z) (ring_1 k) IN m}` THEN
  SUBGOAL_THEN
   `P subgroup_of galois_group(subring_generated k d,k) (\x:A. x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; CONJUNCT2 GALOIS_GROUP] THEN
    SIMP_TAC[GALOIS_GROUP_I; I_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_div k z z = ring_1 (k:A ring)` SUBST1_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
         (`!r a:A. field r /\ a IN ring_carrier r /\ ~(a = ring_0 r)
                   ==> ring_div r a a = ring_1 r`,
          FIELD_TAC))) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_SUB_REFL; RING_1]];
      X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GALOIS_GROUP_INVERSE] THEN
      MATCH_MP_TAC VALUATION_SUBRING_WILD_INVERSE THEN
      MAP_EVERY EXISTS_TAC
       [`\x:A. x`; `subring_generated k (d:A->bool)`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`f:A->A`; `g:A->A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE] THEN
      MATCH_MP_TAC VALUATION_SUBRING_WILD_COMPOSE THEN
      MAP_EVERY EXISTS_TAC
       [`\x:A. x`; `subring_generated k (d:A->bool)`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g f. g IN group_carrier(galois_group(subring_generated k d,k) (\x. x)) /\
          f IN P
          ==> group_mul (galois_group(subring_generated k d,k) (\x. x))
                (group_mul (galois_group(subring_generated k d,k) (\x. x)) g f)
                (group_inv (galois_group(subring_generated k d,k) (\x. x)) g)
              IN (P:(A->A)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_THM; CONJUNCT2 GALOIS_GROUP; GSYM o_ASSOC] THEN
    MAP_EVERY X_GEN_TAC [`g:A->A`; `f:A->A`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE];
      MATCH_MP_TAC VALUATION_SUBRING_WILD_CONJUGATE THEN
      MAP_EVERY EXISTS_TAC
       [`\x:A. x`; `subring_generated k (d:A->bool)`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "gm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g. f IN group_carrier(galois_group(subring_generated k d,k) (\x. x)) /\
          g IN group_carrier(galois_group(subring_generated k d,k) (\x. x))
          ==> group_mul (galois_group(subring_generated k d,k) (\x. x))
                (group_mul (galois_group(subring_generated k d,k) (\x. x)) f g)
                (group_mul (galois_group(subring_generated k d,k) (\x. x))
                  (group_inv (galois_group(subring_generated k d,k) (\x. x)) f)
                  (group_inv (galois_group(subring_generated k d,k) (\x. x)) g))
              IN (P:(A->A)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_THM; CONJUNCT2 GALOIS_GROUP; GSYM o_ASSOC] THEN
    MAP_EVERY X_GEN_TAC [`f:A->A`; `g:A->A`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[GALOIS_GROUP_INVERSE];
      MATCH_MP_TAC QBAR_INERTIA_GROUP_COMMUTATOR_WILD THEN
      EXISTS_TAC `v:A->bool` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f s. f IN P /\ FINITE s /\ s SUBSET ring_carrier k
          ==> ?a. !y. y IN s
                      ==> group_pow
                           (galois_group(subring_generated k d,k) (\x. x))
                           f (p EXP a) y = (y:A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`f:A->A`; `s:A->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `f:A->A`; `s:A->bool`]
      QBAR_INERTIA_WILD_PRIME_POW_FIXES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. group_pow (galois_group(subfield_generated k {},k) I)
            (f:A->A) n =
          group_pow (galois_group(subring_generated k d,k) (\x. x)) f n`
    (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; CONJUNCT2 GALOIS_GROUP];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`d:A->bool`; `(m:A->bool) INTER Fi`; `P:(A->A)->bool`] THEN
  ASM_REWRITE_TAC[]);;
