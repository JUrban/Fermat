(* ========================================================================= *)
(* Linear algebra of commuting operators: an operator-algebra projector      *)
(* onto one eigenspace, divisor strings of commuting operators with at most  *)
(* one-dimensional joint eigenspaces, and finite-dimensional cyclic          *)
(* representations of a commutative algebra with one-dimensional joint       *)
(* eigenspaces, with general lemmas on module bases, ring actions and        *)
(* finite algebras.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 16 theorems of this file is kept.    *)

needs "Library/prime.ml";;
needs "Library/representations.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/algebras.ml";;

let moduleendeigen_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A finite module basis s has linear coordinate functionals crd b0 (b0 in   *)
(* s) with crd b0 b = 1 or 0 as b0 = b or not, and a vector whose            *)
(* coordinates are all zero is zero.                                         *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_DUAL_COORDINATES = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) s.
     module r (G,e) /\ FINITE s /\ module_basis r (G,e) s
     ==> ?crd. (!b0. b0 IN s
                     ==> module_homomorphism r ((G,e),ring_module r)
                                             (crd b0)) /\
               (!b0 b. b0 IN s /\ b IN s
                       ==> crd b0 b = if b0 = b then ring_1 r
                                      else ring_0 r) /\
               (!x. x IN group_carrier G /\
                    (!b0. b0 IN s ==> crd b0 x = ring_0 r)
                    ==> x = group_id G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_BASIS_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    MODULE_BASIS_COORDINATE_FUNCTIONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `crd:B->B->A` (LABEL_TAC "C")) THEN
  EXISTS_TAC `crd:B->B->A` THEN
  SUBGOAL_THEN
   `!b. b IN s
        ==> group_sum G s (\z. (e:A->B->B)
              (if z = b then ring_1 r else ring_0 r) z) = b`
  (LABEL_TAC "D") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `group_sum G s (\z:B. if z = b then b else group_id G)`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST [MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL (ASSUME
               `module (r:A ring) (G:B group,e)`));
             MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL (ASSUME
               `module (r:A ring) (G:B group,e)`))] THEN
      ASM SET_TAC[];
      MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `b0:B` THEN DISCH_TAC THEN
    USE_THEN "C" (MP_TAC o SPEC `b0:B`) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`b0:B`; `b:B`] THEN STRIP_TAC THEN
    USE_THEN "D" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP th (ASSUME `(b:B) IN s`))]) THEN
    USE_THEN "C" (MP_TAC o CONJUNCT2 o C MP (ASSUME `(b0:B) IN s`) o
      SPEC `b0:B`) THEN
    DISCH_THEN(MP_TAC o SPEC
      `\z:B. if z = b then ring_1 r else ring_0 (r:A ring)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `s:B->bool`;
      `x:B`] MODULE_BASIS_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->A` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `!b:B. b IN s ==> c b = ring_0 (r:A ring)` ASSUME_TAC THENL
     [X_GEN_TAC `b:B` THEN DISCH_TAC THEN
      USE_THEN "C" (MP_TAC o CONJUNCT2 o C MP (ASSUME `(b:B) IN s`) o
        SPEC `b:B`) THEN
      DISCH_THEN(MP_TAC o SPEC `c:B->A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `group_sum G s (\y:B. group_id(G:B group))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL (ASSUME
        `module (r:A ring) (G:B group,e)`)) THEN
      ASM SET_TAC[];
      REWRITE_TAC[GROUP_SUM_ID]]]);;

(* ------------------------------------------------------------------------- *)
(* A commutative ring R acting faithfully through h : K -> R on a finitely   *)
(* generated module G over a field K, with G spanned by submodules V i (i in *)
(* a finite set k), elements e i of R that are the identity on V i and zero  *)
(* on the other V j, each V i the orbit of one vector, and joint eigenspaces *)
(* of dimension at most one inside each V i, makes G free of rank one over   *)
(* R, and the joint eigenspace of every K-algebra character of R is a line.  *)
(* ------------------------------------------------------------------------- *)

the_interface := moduleendeigen_saved_interface;;
