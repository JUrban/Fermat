(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE PAIRING ON THE PARABOLIC    *)
(* HOMOMORPHISMS OF Gamma_0(M) IS SKEW-SYMMETRIC.                            *)
(*                                                                           *)
(*   cusp_form_bfam0_skew_block l bp                                         *)
(*                  the block of pairings cusp_form_bfam0_block l bp (FLT/   *)
(*                  FLT/mf_bfam.ml: perfect, T_q and the diamonds            *)
(*                  self-adjoint, j_d' adjoint to i_d) together with         *)
(*                  bp M y x = - bp M x y on the parabolic homomorphisms of  *)
(*                  Gamma_0(M) with values in l, for every M <> 0.           *)
(*   MLPAIR_SKEW_BASE_CHANGE                                                 *)
(*                  one level: a bilinear form over l that takes the cast    *)
(*                  of an antisymmetric integer valued form on the casts of  *)
(*                  a basis is skew-symmetric.                               *)
(*   MLPAIR_BASE_CHANGE_SKEW                                                 *)
(*                  the text of Q1a (FLT/ml_aut_pairing.ml) with the         *)
(*                  skew clause for the same family bp, from any family bz M *)
(*                  of integer valued forms with the five clauses of         *)
(*                  MLPAIR_BASE_CHANGE (the second is the antisymmetry).     *)
(*   ML_TPAIR_Q1A_SKEW                                                       *)
(*                  for every local integral domain l of characteristic 0 in *)
(*                  which the odd prime p is not a unit there is a family bp *)
(*                  with cusp_form_bfam0_skew_block l bp.                    *)
(*                                                                           *)
(* The form is that of ML_TPAIR_Q1A: bp M x y = b(x, W_M y), where b is the  *)
(* cup product form on the parabolic classes of Gamma_0(M) with values in Z  *)
(* (antisymmetric, ML_MANIN_FORM) and W_M the Fricke involution, extended    *)
(* from Z to l bilinearly in the coordinates of a Z-basis.                   *)
(*                                                                           *)
(* How the proofs go. Over Z the twisted form is antisymmetric: b(y, W x) =  *)
(* b(W y, W W x) = b(W y, x) = - b(x, W y), since b is invariant under W and *)
(* W is an involution; this is the second clause of MLPAIR_INT_FORM. The     *)
(* form over l takes the cast of the integer form on the casts of the basis  *)
(* elements (the last clause of MLPAIR_LEVEL_FORM), so the two bilinear maps *)
(* (x,y) |-> bp M y x and (x,y) |-> - bp M x y agree on the pairs of basis   *)
(* elements, and two bilinear maps that agree there agree (MLPAIR_BILINEAR_  *)
(* EXTENSION). MLPAIR_BASE_CHANGE_SKEW repeats the proof of MLPAIR_BASE_     *)
(* CHANGE, whose witness is this family, and adds the new clause.            *)
(*                                                                           *)
(* The first section holds a general lemma.                                  *)
(* One new constant: cusp_form_bfam0_skew_block.                             *)
(*                                                                           *)
(* Needs lines and what each is for:                                         *)
(*   FLT/ml_aut_pairing.ml  MLPAIR_BASE_CHANGE and its lemmas,               *)
(*                               MLPAIR_INT_FORM, ML_MANIN_FORM              *)
(*   FLT/mf_bfam.ml         the constant cusp_form_bfam0_block               *)
(* The file pins its own numeral priorities and restores the interface and   *)
(* the flag type_invention_error at its end.                                 *)
(* ========================================================================= *)

let ml_aut_pairing_skew_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_pairing.ml";;
type_invention_error := false;;
needs "FLT/mf_bfam.ml";;
needs "FLT/cohcarrier_matrices.ml";;
needs "FLT/cohcarrier_commute.ml";;
type_invention_error := true;;

let ml_aut_pairing_skew_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* The negative of a linear functional is a linear functional.               *)
(* ========================================================================= *)

let MLPAIR_NEG_FUNCTIONAL_GEN = prove
 (`!(r:A ring) (mo:B group#(A->B->B)) (f:B->A).
      module_homomorphism r (mo,ring_module r) f
      ==> module_homomorphism r (mo,ring_module r) (\x. ring_neg r (f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `mo:B group#(A->B->B)`; `ring_module(r:A ring)`; `f:B->A`]
   MODULE_HOMOMORPHISM_GROUP_INV_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP]);;

(* ========================================================================= *)
(* THE SKEW BLOCK: the block of pairings of FLT/mf_bfam.ml with one          *)
(* clause more, bp M y x = - bp M x y on the parabolic homomorphisms of      *)
(* Gamma_0(M) with values in l.                                              *)
(* ========================================================================= *)

let cusp_form_bfam0_skew_block = new_definition
 `cusp_form_bfam0_skew_block (l:R ring)
    (bp:num->(int^2^2->R)->(int^2^2->R)->R) <=>
  cusp_form_bfam0_block l bp /\
  (!(M:num) (Hm:int->bool) (W0:(int^2^2->R)->bool).
     ~(M = 0) /\
     Hm = group_carrier(unit_group(integer_mod_ring M)) /\
     W0 = period_parabolic_homs (cohcarrier_gamma_h M Hm)
            (ring_module l)
     ==> !(x:int^2^2->R) (y:int^2^2->R).
           x IN W0 /\ y IN W0 ==> bp M y x = ring_neg l (bp M x y))`;;

(* ========================================================================= *)
(* ONE LEVEL. If bf is bilinear on the parabolic homomorphisms of Gamma_H(M) *)
(* with values in l and takes the cast of bzf on the casts of the integer    *)
(* valued parabolic homomorphisms, and bzf is antisymmetric, then            *)
(* bf y x = - bf x y: both sides are bilinear in (x, y) and agree on the     *)
(* casts of the basis elements.                                              *)
(* ========================================================================= *)

let MLPAIR_SKEW_BASE_CHANGE = prove
 (`!(l:R ring) M (H:int->bool) n (e:num->int^2^2->int)
    (bzf:(int^2^2->int)->(int^2^2->int)->int)
    (bf:(int^2^2->R)->(int^2^2->R)->R).
      H subgroup_of unit_group(integer_mod_ring M) /\
      (!i. i < n
           ==> e i IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                            (ring_module integer_ring)) /\
      (!f. f IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                      (ring_module l)
           ==> ?!c. (!i. n <= i ==> c i = ring_0 l) /\
                    (!i. c i IN ring_carrier l) /\
                    f = RESTRICTION (cohcarrier_gamma_h M H)
                         (\t. ring_sum l {i | i < n}
                                (\i. ring_mul l (c i)
                                      (RESTRICTION (cohcarrier_gamma_h M H)
                                        (\s. ring_of_int l (e i s)) t)))) /\
      (!x. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                      (ring_module l)
           ==> module_homomorphism l
                 ((subgroup_generated
                    (FST(product_module (cohcarrier_gamma_h M H)
                          (\s:int^2^2. ring_module l)))
                    (period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module l)),
                   SND(product_module (cohcarrier_gamma_h M H)
                         (\s:int^2^2. ring_module l))),
                  ring_module l) (bf x)) /\
      (!y. y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                      (ring_module l)
           ==> module_homomorphism l
                 ((subgroup_generated
                    (FST(product_module (cohcarrier_gamma_h M H)
                          (\s:int^2^2. ring_module l)))
                    (period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module l)),
                   SND(product_module (cohcarrier_gamma_h M H)
                         (\s:int^2^2. ring_module l))),
                  ring_module l) (\x. bf x y)) /\
      (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring) /\
             y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring)
             ==> bf (RESTRICTION (cohcarrier_gamma_h M H)
                      (\t. ring_of_int l (x t)))
                    (RESTRICTION (cohcarrier_gamma_h M H)
                      (\t. ring_of_int l (y t))) =
                 ring_of_int l (bzf x y)) /\
      (!x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring) /\
             y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module integer_ring)
             ==> bzf y x = --(bzf x y))
      ==> !x y. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module l) /\
                y IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module l)
                ==> bf y x = ring_neg l (bf x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ez") (CONJUNCTS_THEN2 (LABEL_TAC "crdl")
    (CONJUNCTS_THEN2 (LABEL_TAC "b1") (CONJUNCTS_THEN2 (LABEL_TAC "b2")
     (CONJUNCTS_THEN2 (LABEL_TAC "full") (LABEL_TAC "anti"))))))) THEN
  MP_TAC(ISPECL [`l:R ring`; `M:num`; `H:int->bool`]
    MLPAIR_PARABOLIC_HOMS_SUBMODULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sub")] THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h M (H:int->bool) subgroup_of
    special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> RESTRICTION (cohcarrier_gamma_h M (H:int->bool))
              (\t. ring_of_int (l:R ring) ((e:num->int^2^2->int) i t)) IN
            period_parabolic_homs (cohcarrier_gamma_h M H) (ring_module l)`
  (LABEL_TAC "ul") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:R ring`; `cohcarrier_gamma_h M (H:int->bool)`;
                   `(e:num->int^2^2->int) i`] MLPAIR_PARABOLIC_CAST) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ez" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:R ring`; `cohcarrier_gamma_h M (H:int->bool)`;
    `cohcarrier_gamma_h M (H:int->bool)`;
    `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                           (ring_module(l:R ring))`;
    `period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                           (ring_module(l:R ring))`;
    `n:num`; `n:num`;
    `\i:num. RESTRICTION (cohcarrier_gamma_h M (H:int->bool))
        (\t:int^2^2. ring_of_int (l:R ring) ((e:num->int^2^2->int) i t))`;
    `\i:num. RESTRICTION (cohcarrier_gamma_h M (H:int->bool))
        (\t:int^2^2. ring_of_int (l:R ring) ((e:num->int^2^2->int) i t))`;
    `\(x:int^2^2->R) (y:int^2^2->R).
        (bf:(int^2^2->R)->(int^2^2->R)->R) y x`;
    `\(x:int^2^2->R) (y:int^2^2->R).
        ring_neg (l:R ring) ((bf:(int^2^2->R)->(int^2^2->R)->R) x y)`]
   MLPAIR_BILINEAR_EXTENSION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sub" ACCEPT_TAC; USE_THEN "ul" ACCEPT_TAC;
    USE_THEN "crdl" ACCEPT_TAC; USE_THEN "sub" ACCEPT_TAC;
    USE_THEN "ul" ACCEPT_TAC; USE_THEN "crdl" ACCEPT_TAC;
    USE_THEN "b2" ACCEPT_TAC;
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "b1" (MP_TAC o SPEC `x:int^2^2->R`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o BETA_RULE o
      MATCH_MP MLPAIR_NEG_FUNCTIONAL_GEN);
    REWRITE_TAC[ETA_AX] THEN USE_THEN "b1" ACCEPT_TAC;
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "b2" (MP_TAC o SPEC `y:int^2^2->R`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o BETA_RULE o
      MATCH_MP MLPAIR_NEG_FUNCTIONAL_GEN);
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(e:num->int^2^2->int) i IN
      period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                            (ring_module integer_ring) /\
      e j IN
      period_parabolic_homs (cohcarrier_gamma_h M (H:int->bool))
                            (ring_module integer_ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "ez" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "full" (MP_TAC o SPECL
     [`(e:num->int^2^2->int) j`; `(e:num->int^2^2->int) i`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "full" (MP_TAC o SPECL
     [`(e:num->int^2^2->int) i`; `(e:num->int^2^2->int) j`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM RING_OF_INT_NEG] THEN AP_TERM_TAC THEN
    USE_THEN "anti" MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE BASE CHANGE THEOREM WITH THE SKEW CLAUSE. The text of Q1a together    *)
(* with "bp M y x = - bp M x y on the parabolic homomorphisms of Gamma_0(M)  *)
(* with values in l" for the same family bp, from a family bz M with the     *)
(* five clauses of MLPAIR_BASE_CHANGE. The proof of MLPAIR_BASE_CHANGE is    *)
(* repeated (its witness, the family of the forms of MLPAIR_LEVEL_FORM, is   *)
(* not visible in its statement); the new clause is MLPAIR_SKEW_BASE_CHANGE  *)
(* at each level, from the second of the five clauses.                       *)
(* ========================================================================= *)

let mlpair_skew_clause_tm =
 `!(M:num) (Hm:int->bool) (W0:(int^2^2->R)->bool).
     ~(M = 0) /\
     Hm = group_carrier(unit_group(integer_mod_ring M)) /\
     W0 = period_parabolic_homs (cohcarrier_gamma_h M Hm)
            (ring_module(l:R ring))
     ==> !(x:int^2^2->R) (y:int^2^2->R).
           x IN W0 /\ y IN W0
           ==> (bp:num->(int^2^2->R)->(int^2^2->R)->R) M y x =
               ring_neg l (bp M x y)`;;

let mlpair_q1a_skew_tm =
  let vs,bod = strip_forall mlpair_q1a_tm in
  let ant,ex = dest_imp bod in
  let bp,q1a = dest_exists ex in
  list_mk_forall(vs,mk_imp(ant,mk_exists(bp,
    mk_conj(q1a,mlpair_skew_clause_tm))));;

let MLPAIR_BASE_CHANGE_SKEW = prove
 (mk_forall(`bz:num->(int^2^2->int)->(int^2^2->int)->int`,
            mk_imp(mlpair_zclauses,mlpair_q1a_skew_tm)),
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Z1")
   (CONJUNCTS_THEN2 (LABEL_TAC "Z2") (CONJUNCTS_THEN2 (LABEL_TAC "Z3")
    (CONJUNCTS_THEN2 (LABEL_TAC "Z4") (LABEL_TAC "Z5"))))) THEN
  MAP_EVERY X_GEN_TAC [`l:R ring`; `p:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN mlpair_level_tm
   (X_CHOOSE_THEN `nn:num->num`
     (X_CHOOSE_THEN `ee:num->num->int^2^2->int`
       (X_CHOOSE_THEN `bq:num->(int^2^2->R)->(int^2^2->R)->R`
         (LABEL_TAC "lev"))) o REWRITE_RULE[SKOLEM_THM]) THENL
   [X_GEN_TAC `M:num` THEN ASM_CASES_TAC `M = 0` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:R ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
      `(bz:num->(int^2^2->int)->(int^2^2->int)->int) M`]
     MLPAIR_LEVEL_FORM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_ACCEPT_TAC CARRIER_SUBGROUP_OF;
        MATCH_ACCEPT_TAC MLPAIR_NEG_ONE_IN_GAMMA0;
        X_GEN_TAC `x:int^2^2->int` THEN DISCH_TAC THEN
        USE_THEN "Z1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "Z2" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `f:(int^2^2->int)->int` THEN DISCH_TAC THEN
        USE_THEN "Z3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN ACCEPT_TAC th);
    ALL_TAC] THEN
  EXISTS_TAC `bq:num->(int^2^2->R)->(int^2^2->R)->R` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "lev" (MP_TAC o SPEC `M:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ez")
     (CONJUNCTS_THEN2 (LABEL_TAC "crdl") (CONJUNCTS_THEN2 (LABEL_TAC "b1")
      (CONJUNCTS_THEN2 (LABEL_TAC "b2") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "full"))))))) THEN
    MATCH_MP_TAC(ISPECL
     [`l:R ring`; `M:num`;
      `group_carrier(unit_group(integer_mod_ring M))`;
      `(nn:num->num) M`; `(ee:num->num->int^2^2->int) M`;
      `(bz:num->(int^2^2->int)->(int^2^2->int)->int) M`;
      `(bq:num->(int^2^2->R)->(int^2^2->R)->R) M`]
     MLPAIR_SKEW_BASE_CHANGE) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_ACCEPT_TAC CARRIER_SUBGROUP_OF;
      USE_THEN "ez" ACCEPT_TAC; USE_THEN "crdl" ACCEPT_TAC;
      USE_THEN "b1" ACCEPT_TAC; USE_THEN "b2" ACCEPT_TAC;
      USE_THEN "full" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "Z2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MLPAIR_PAIR_EQ_FST_SND] THEN
    GEN_REWRITE_TAC I [IMP_CONJ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MLPAIR_PARABOLIC_HOMS_MODULE] THEN
    USE_THEN "lev" (MP_TAC o SPEC `M:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ez")
     (CONJUNCTS_THEN2 (LABEL_TAC "crdl") (CONJUNCTS_THEN2 (LABEL_TAC "b1")
      (CONJUNCTS_THEN2 (LABEL_TAC "b2") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
       (CONJUNCTS_THEN2 (LABEL_TAC "sur") (LABEL_TAC "full"))))))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "b1" ACCEPT_TAC; USE_THEN "b2" ACCEPT_TAC;
      USE_THEN "inj" ACCEPT_TAC; USE_THEN "sur" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`q:num`; `x:int^2^2->R`; `y:int^2^2->R`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`l:R ring`; `M:num`;
        `group_carrier(unit_group(integer_mod_ring M))`; `q:num`;
        `(nn:num->num) M`; `(ee:num->num->int^2^2->int) M`;
        `(bz:num->(int^2^2->int)->(int^2^2->int)->int) M`;
        `(bq:num->(int^2^2->R)->(int^2^2->R)->R) M`]
       MLPAIR_HECKE_BASE_CHANGE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_ACCEPT_TAC CARRIER_SUBGROUP_OF;
          USE_THEN "ez" ACCEPT_TAC; USE_THEN "crdl" ACCEPT_TAC;
          USE_THEN "b1" ACCEPT_TAC; USE_THEN "b2" ACCEPT_TAC;
          USE_THEN "full" ACCEPT_TAC;
          REPEAT STRIP_TAC THEN USE_THEN "Z4" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`du:int`; `x:int^2^2->R`; `y:int^2^2->R`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `cohcarrier_diamond M
          (group_carrier(unit_group(integer_mod_ring M))) du
          (x:int^2^2->R) = x /\
        cohcarrier_diamond M
          (group_carrier(unit_group(integer_mod_ring M))) du
          (y:int^2^2->R) = y`
      (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
       [ALL_TAC; REFL_TAC] THEN
      CONJ_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`l:R ring`; `M:num`; `FST(ring_module(l:R ring))`;
        `SND(ring_module(l:R ring))`] COHCARRIER_DIAMOND_TOP) THEN
      ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
      MATCH_MP_TAC MLPAIR_PARABOLIC_IN_H1 THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC MLPAIR_LEVEL_LE_NONZERO THEN
    MAP_EVERY EXISTS_TAC
     [`M':num`; `group_carrier(unit_group(integer_mod_ring M))`;
      `group_carrier(unit_group(integer_mod_ring M'))`; `d:num`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "lev" (MP_TAC o SPEC `M:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ez")
   (CONJUNCTS_THEN2 (LABEL_TAC "crdl") (CONJUNCTS_THEN2 (LABEL_TAC "b1")
    (CONJUNCTS_THEN2 (LABEL_TAC "b2") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "full"))))))) THEN
  USE_THEN "lev" (MP_TAC o SPEC `M':num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ez'")
   (CONJUNCTS_THEN2 (LABEL_TAC "crdl'") (CONJUNCTS_THEN2 (LABEL_TAC "b1'")
    (CONJUNCTS_THEN2 (LABEL_TAC "b2'") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "full'"))))))) THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2->R`; `y:int^2^2->R`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:R ring`; `M:num`; `M':num`;
    `group_carrier(unit_group(integer_mod_ring M))`;
    `group_carrier(unit_group(integer_mod_ring M'))`; `d:num`; `d':num`;
    `(nn:num->num) M`; `(nn:num->num) M'`;
    `(ee:num->num->int^2^2->int) M`; `(ee:num->num->int^2^2->int) M'`;
    `(bz:num->(int^2^2->int)->(int^2^2->int)->int) M`;
    `(bz:num->(int^2^2->int)->(int^2^2->int)->int) M'`;
    `(bq:num->(int^2^2->R)->(int^2^2->R)->R) M`;
    `(bq:num->(int^2^2->R)->(int^2^2->R)->R) M'`]
   MLPAIR_DEG_BASE_CHANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      MATCH_ACCEPT_TAC CARRIER_SUBGROUP_OF;
      MATCH_ACCEPT_TAC CARRIER_SUBGROUP_OF;
      USE_THEN "ez" ACCEPT_TAC; USE_THEN "ez'" ACCEPT_TAC;
      USE_THEN "crdl" ACCEPT_TAC; USE_THEN "crdl'" ACCEPT_TAC;
      USE_THEN "b1" ACCEPT_TAC; USE_THEN "b2" ACCEPT_TAC;
      USE_THEN "b1'" ACCEPT_TAC; USE_THEN "b2'" ACCEPT_TAC;
      USE_THEN "full" ACCEPT_TAC; USE_THEN "full'" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "Z5" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE MAIN THEOREM. For every local integral domain l of characteristic 0   *)
(* in which the odd prime p is not a unit there is a family with the skew    *)
(* block: choose b by ML_MANIN_FORM, take the family of MLPAIR_INT_FORM      *)
(* (bz M x y = b(x, W_M y)), apply MLPAIR_BASE_CHANGE_SKEW, and fold the two *)
(* definitions.                                                              *)
(* ========================================================================= *)

let ML_TPAIR_Q1A_SKEW = prove
 (`!(l:R ring) (p:num).
      integral_domain l /\ ring_char l = 0 /\ local_ring l /\
      prime p /\ ~(p = 2) /\ ~ring_unit l (ring_of_num l p)
      ==> ?bp. cusp_form_bfam0_skew_block l bp`,
  let lam =
   `\M (x:int^2^2->int) (y:int^2^2->int).
       (b:(int^2^2->bool)->(int^2^2->int)->(int^2^2->int)->int)
         (cohcarrier_gamma_h M
           (group_carrier(unit_group(integer_mod_ring M)))) x
         (cohcarrier_fricke_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) y)` in
  let th1 = MP (SPEC mlpair_form_var MLPAIR_INT_FORM)
               (ASSUME mlpair_form_body) in
  let th2 = CONV_RULE(LAND_CONV(TOP_DEPTH_CONV BETA_CONV))
                     (ISPEC lam MLPAIR_BASE_CHANGE_SKEW) in
  let th3 = CHOOSE (mlpair_form_var,ML_MANIN_FORM) (MP th2 th1) in
  PURE_REWRITE_TAC[cusp_form_bfam0_skew_block; cusp_form_bfam0_block] THEN
  ACCEPT_TAC th3);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_pairing_skew_saved_interface;;
type_invention_error := ml_aut_pairing_skew_saved_tie;;
