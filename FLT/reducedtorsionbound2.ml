(* ========================================================================= *)
(* Torsion bound for reduced finite free Z-algebras (stacked on              *)
(* FLT/reducedtorsionbound.ml): for such a ring B there is c > 0 with        *)
(* |B/J| <= c |{x in B/nB | J x = 0}| for all ideals J containing an         *)
(* integer n <> 0. Counting lemmas: kernels and images of group              *)
(* homomorphisms, Z-basis residues, a Z/n-valued pairing through             *)
(* characters, and the e-torsion of B/nB.                                    *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: real, pinned    *)
(* after the needs; the interface is restored at the end.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 6 theorems of this file are kept.    *)

needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/hopf.ml";;
needs "Algebra/flatness.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Multivariate/cauchy.ml";;
needs "Library/galois.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Library/ring_det.ml";;
needs "ANT/integral.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/floor.ml";;
needs "Library/integer.ml";;
needs "ANT/ideal_norm.ml";;
needs "FLT/finitefreemodule.ml";;
needs "FLT/charactermodule.ml";;
(* Priorities and flag as reducedfunctional.ml set them at this place. *)
type_invention_error := true;;
needs "FLT/restrictscalars.ml";;
needs "FLT/exterior.ml";;

let reducedtorsionbound2_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* frac(a / n) = frac(b / n) exactly when a == b (mod n).                    *)
(* ------------------------------------------------------------------------- *)

let FRAC_INT_DIV_EQ_CONG = prove
 (`!a b n. ~(n = 0)
           ==> (frac(real_of_int a / &n) = frac(real_of_int b / &n) <=>
                (a == b) (mod &n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FRAC_EQ_FRAC; int_congruent] THEN
  SUBGOAL_THEN
   `real_of_int a / &n - real_of_int b / &n = real_of_int(a - b) / &n`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_sub_th; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`a - b:int`,`c:int`) THEN GEN_TAC THEN
  SUBGOAL_THEN `~(&n = &0:real)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[is_int] THEN
  ASM_SIMP_TAC[REAL_FIELD `~(n = &0) ==> (x / n = y <=> x = n * y)`] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `m:num` DISJ_CASES_TAC) THENL
     [EXISTS_TAC `&m:int`; EXISTS_TAC `--(&m):int`] THEN
    ASM_REWRITE_TAC[int_eq; int_mul_th; int_neg_th; int_of_num_th] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `d:int` SUBST1_TAC) THEN
    DISJ_CASES_TAC(SPEC `d:int` INT_IMAGE) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
    EXISTS_TAC `m:num` THEN REWRITE_TAC[int_mul_th; int_neg_th; int_of_num_th]
      THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A biadditive pairing G x H -> Z/n with H finite abelian gives             *)
(* |G| <= |H| * |left kernel| (through the characters of H: work/            *)
(* charactermodule.ml CARD_CHARACTER_GROUP_FINITE).                          *)
(* ------------------------------------------------------------------------- *)

let CARD_LE_MUL_CARD_INT_PAIRING_KERNEL = prove
 (`!G H (q:A->B->int) n.
        ~(n = 0) /\ abelian_group H /\
        FINITE(group_carrier G) /\ FINITE(group_carrier H) /\
        (!x h k. x IN group_carrier G /\ h IN group_carrier H /\
                 k IN group_carrier H
                 ==> (q x (group_mul H h k) == q x h + q x k) (mod &n)) /\
        (!x y h. x IN group_carrier G /\ y IN group_carrier G /\
                 h IN group_carrier H
                 ==> (q (group_mul G x y) h == q x h + q y h) (mod &n))
        ==> CARD(group_carrier G) <=
            CARD(group_carrier H) *
            CARD {x | x IN group_carrier G /\
                      !h. h IN group_carrier H ==> (q x h == &0) (mod &n)}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `f = \(x:A) (h:B). if h IN group_carrier H
                      then frac(real_of_int(q x h) / &n) else &0` THEN
  SUBGOAL_THEN
   `!a:int. frac(real_of_int a / &n) IN group_carrier rational_circle_group`
  ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_CIRCLE_GROUP; IN_ELIM_THM; FLOOR_FRAC] THEN
    GEN_TAC THEN MATCH_MP_TAC RATIONAL_FRAC THEN MATCH_MP_TAC RATIONAL_DIV THEN
    SIMP_TAC[RATIONAL_INTEGER; INTEGER_REAL_OF_INT; INTEGER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c:int. (c == a + b) (mod &n)
                ==> frac(real_of_int c / &n) =
                    frac(frac(real_of_int a / &n) + frac(real_of_int b / &n))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FRAC_ADD_FRAC_EITHER] THEN
    REWRITE_TAC[REAL_ARITH `x / n + y / n:real = (x + y) / n`] THEN
    REWRITE_TAC[GSYM int_add_th] THEN ASM_SIMP_TAC[FRAC_INT_DIV_EQ_CONG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(G,character_group H) (f:A->B->real)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                CHARACTER_GROUP; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                  RATIONAL_CIRCLE_GROUP] THEN
      EXPAND_TAC "f" THEN SIMP_TAC[GROUP_MUL] THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[RATIONAL_CIRCLE_GROUP];
        REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `h:B` THEN
      EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[REAL_ADD_LID; FRAC_NUM]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `character_group H:(B->real)group`;
                 `f:A->B->real`; `group_carrier G:A->bool`]
    CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPEC `H:B group` CARD_CHARACTER_GROUP_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[];
    MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier G:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]] THEN
    REWRITE_TAC[SUBSET; IN_INTER; group_kernel; IN_ELIM_THM;
                CHARACTER_GROUP] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `h:B`) THEN EXPAND_TAC "f" THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`(q:A->B->int) x h`; `&0:int`; `n:num`]
      FRAC_INT_DIV_EQ_CONG) THEN
    ASM_REWRITE_TAC[int_of_num_th; real_div; REAL_MUL_LZERO; FRAC_NUM] THEN
    ASM_REWRITE_TAC[GSYM real_div]]);;

the_interface := reducedtorsionbound2_saved_interface;;
