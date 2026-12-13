(* ========================================================================= *)
(* Two lemmas on homomorphisms of congruence subgroups: conjugation by an    *)
(* element of the group does not change a homomorphism into an abelian       *)
(* group, and a transfer sum is unchanged by an automorphism of the group    *)
(* that preserves the subgroup. The statements and proofs are those of       *)
(* FLT/cohatkinlehnerexplicit.ml, letter for letter.                         *)
(* ========================================================================= *)

needs "FLT/cohlower.ml";;
needs "FLT/cohcarrier_calculus.ml";;

let cohtransfersumaut_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

let COHCARRIER_AL_HOM_CONJ_ABELIAN = prove
 (`!G V (f:A->B) t x.
        group_homomorphism(G,V) f /\ abelian_group V /\
        t IN group_carrier G /\ x IN group_carrier G
        ==> f(group_mul G t (group_mul G x (group_inv G t))) = f x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
    MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_MUL; GROUP_INV]) THEN
  SUBGOAL_THEN `(f:A->B) t IN group_carrier V /\ f x IN group_carrier V`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul V ((f:A->B) x) (group_inv V (f t)) =
    group_mul V (group_inv V (f t)) (f x)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_MUL_AC; GROUP_INV]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(f:A->B) t IN group_carrier V`; `(f:A->B) x IN group_carrier V`] THEN
  REWRITE_TAC[IMP_IMP] THEN GROUP_TAC);;

let COHCARRIER_AL_TRANSFER_SUM_AUT =
  let RUSE t = USE_THEN "R" (fun th -> MP_TAC(SPEC t th)) THEN
               ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] in
  prove
 (`!(G:K group) h (A:B group) (f:K->B) (e:K->K) g.
        h subgroup_of G /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        abelian_group A /\ group_homomorphism(subgroup_generated G h,A) f /\
        group_homomorphism(G,G) e /\
        (!x. x IN group_carrier G ==> (e x IN h <=> x IN h)) /\
        g IN group_carrier G
        ==> group_sum A {left_coset G x h |x| x IN group_carrier G}
              (\X. f(group_transfer_element G (e g) X)) =
            group_sum A {left_coset G x h |x| x IN group_carrier G}
              (\X. f(e(group_transfer_element G g X)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `C = {left_coset G x h |x| x IN group_carrier (G:K group)}` THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> ((e:K->K) x IN h <=> x IN h)`
  (LABEL_TAC "EH") THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (e:K->K) x IN group_carrier G) /\
    (!x. x IN group_carrier G ==> e(group_inv G x) = group_inv G (e x)) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> e(group_mul G x y) = group_mul G (e x) (e y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,G) (e:K->K)` THEN
    REWRITE_TAC[group_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:K->bool) SUBSET group_carrier G /\ group_id G IN h`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y. Y IN C ==> (@y:K. y IN Y) IN Y /\ (@y. y IN Y) IN group_carrier G /\
                   left_coset G (@y. y IN Y) h = Y`
  (LABEL_TAC "R") THENL
   [GEN_TAC THEN EXPAND_TAC "C" THEN DISCH_TAC THEN
    MATCH_MP_TAC LEFT_COSETS_REPRESENTATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> left_coset G x (h:K->bool) IN C`
  ASSUME_TAC THENL [EXPAND_TAC "C" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> x IN left_coset G x (h:K->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL_LINV]; ALL_TAC] THEN
  ABBREV_TAC `E = \Y:K->bool. left_coset G ((e:K->K)(@y:K. y IN Y)) h` THEN
  SUBGOAL_THEN `!Y. Y IN C ==> (E:(K->bool)->(K->bool)) Y IN C` ASSUME_TAC
      THENL
   [EXPAND_TAC "E" THEN BETA_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y1 Y2. Y1 IN C /\ Y2 IN C /\ (E:(K->bool)->(K->bool)) Y1 = E Y2
            ==> Y1 = Y2`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    RUSE `Y2:K->bool` THEN RUSE `Y1:K->bool` THEN
    ABBREV_TAC `r1 = @y:K. y IN Y1` THEN ABBREV_TAC `r2 = @y:K. y IN Y2` THEN
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(E:(K->bool)->(K->bool)) Y1 = E Y2` THEN
    EXPAND_TAC "E" THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G ((e:K->K) r1)) (e r2) =
      e(group_mul G (group_inv G r1) r2)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    ASM_SIMP_TAC[GSYM LEFT_COSET_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (E:(K->bool)->(K->bool)) C = C` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `s = \X:K->bool. (e:K->K)(@y:K. y IN (@Y. Y IN C /\
                       (E:(K->bool)->(K->bool)) Y = X))` THEN
  SUBGOAL_THEN
   `!Y. Y IN C ==> (s:(K->bool)->K)(E Y) = (e:K->K)(@y:K. y IN Y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `Y:K->bool` THEN DISCH_TAC THEN EXPAND_TAC "s" THEN BETA_TAC
       THEN
    SUBGOAL_THEN `(@Z. Z IN C /\ (E:(K->bool)->(K->bool)) Z = E Y) = Y`
    SUBST1_TAC THENL [ALL_TAC; REFL_TAC] THEN
    MP_TAC(ISPEC `\Z:K->bool. Z IN C /\ (E:(K->bool)->(K->bool)) Z = E Y`
      SELECT_AX) THEN
    BETA_TAC THEN DISCH_THEN(MP_TAC o SPEC `Y:K->bool`) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!X. X IN C ==> (s:(K->bool)->K) X IN X` ASSUME_TAC THENL
   [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?Y. Y IN C /\ (E:(K->bool)->(K->bool)) Y = X`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
    RUSE `Y:K->bool` THEN
    STRIP_TAC THEN EXPAND_TAC "E" THEN BETA_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y. Y IN C
        ==> left_coset G g Y IN C /\
            left_coset G ((e:K->K) g) (E Y) = E(left_coset G g Y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `Y:K->bool` THEN DISCH_TAC THEN
    RUSE `Y:K->bool` THEN
    ABBREV_TAC `y = @y:K. y IN Y` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `left_coset G g Y = left_coset G (group_mul G g y) (h:K->bool)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `left_coset G y h = (Y:K->bool)` THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th])
          THEN
      ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `group_mul G g (y:K)`]
      LEFT_COSET_REPRESENTATIVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ABBREV_TAC `z = @w:K. w IN left_coset G (group_mul G g y) h` THEN
    STRIP_TAC THEN EXPAND_TAC "E" THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET] THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G (group_mul G ((e:K->K) g) (e y))) (e z) =
      e(group_mul G (group_inv G (group_mul G g y)) z)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    USE_THEN "EH" (fun th -> W(fun (_,w) -> MP_TAC(SPEC (rand(lhand w)) th)))
        THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC]
        THEN
    UNDISCH_TAC `(z:K) IN left_coset G (group_mul G g y) h` THEN
    ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `A:B group`; `f:K->B`;
                 `s:(K->bool)->K`; `(e:K->K) g`] GROUP_TRANSFER_SUM_SECTION)
                     THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
   [SYM(ASSUME `IMAGE (E:(K->bool)->(K->bool)) C = C`)] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`A:B group`; `E:(K->bool)->(K->bool)`;
    rand(lhand w); `C:(K->bool)->bool`] GROUP_SUM_IMAGE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `Y:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[group_transfer_element] THEN
  RUSE `left_coset G g (Y:K->bool)` THEN RUSE `Y:K->bool` THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

the_interface := cohtransfersumaut_saved_interface;;
