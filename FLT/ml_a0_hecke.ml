(* ========================================================================= *)
(* Modularity lifting, Ihara's lemma in group form: THE HECKE LEMMA. A class *)
(* of level N (a homomorphism of Gamma_0(N) into the group of a module) that *)
(* vanishes on Gamma_0(N) INTER Gamma(M) for some M > 0 is Eisenstein at     *)
(* EVERY prime l not dividing N: the Hecke operator T_l multiplies it by l + *)
(* 1.                                                                        *)
(*                                                                           *)
(*   ML_IHARA_CONGRUENCE_CLASS_IS_EIS   the main statement                   *)
(*   ML_A0H_HECKE_T_EQ_POW              the same as T_l f = f^(l + 1), the   *)
(*                                      form of cohheckegamma.ml's theorem   *)
(*                                                                           *)
(* The tree has the case of l not dividing M (FLT/cohheckegamma.ml:          *)
(* COHCARRIER_HECKE_T_EQ_SMUL_OF_FORALL_MEM_GAMMA_APPLY_EQ_ZERO_OF_NOT_DVD), *)
(* the value of T_l at level one on elements of trace 2 or -2                *)
(* (cohparaeis.ml: COHCARRIER_HECKE_T_APPLY_PARABOLIC) and the commutation   *)
(* of T_l with the restriction to a higher level (cohheckecomm.ml:           *)
(* COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME). The proof here:                *)
(*                                                                           *)
(*  (1) Eisenstein at l means T_l f = f^(l + 1) in the group of the carrier  *)
(*      (ML_A0H_IS_EIS_POW), and the Eisenstein classes are closed under     *)
(*      the multiplication of the carrier (ML_A0H_IS_EIS_MUL).               *)
(*  (2) Level one: T_l f and f^(l + 1) are homomorphisms of SL2(Z) that      *)
(*      agree on (1 1; 0 1) and (1 0; 1 1), which generate SL2(Z); so every  *)
(*      class of level one is Eisenstein at every prime l                    *)
(*      (ML_A0H_HECKE_T_LEVEL_ONE, ML_A0H_LEVEL_ONE_IS_EIS), and so is its   *)
(*      restriction to Gamma_0(N) for l not dividing N                       *)
(*      (ML_A0H_RESTRICT_IS_EIS).                                            *)
(*  (3) Write M N = P M1 with P a power of l and M1 prime to l; then N       *)
(*      divides M1 (ML_A0H_LEVEL_SPLIT). SL2(Z) = Gamma(P) Gamma(M1) by the  *)
(*      Chinese remainder theorem (ML_A0H_PRINCIPAL_CONGRUENCE_SETMUL), and  *)
(*      f is trivial on Gamma(P) INTER Gamma(M1) = Gamma(P M1). So the       *)
(*      restriction of f to Gamma(M1) extends to a homomorphism h of SL2(Z)  *)
(*      that is trivial on Gamma(P)                                          *)
(*      (ML_A0H_GROUP_HOMOMORPHISM_EXTEND_SETMUL).                           *)
(*  (4) f = f1 * (h restricted to Gamma_0(N)) in the carrier, where f1       *)
(*      vanishes on Gamma_0(N) INTER Gamma(M1): f1 is Eisenstein at l by the *)
(*      known case (l does not divide M1), the second factor by (2); (1)     *)
(*      gives the product. There is no case distinction on "l divides M":    *)
(*      for l not dividing M the argument runs with P = 1.                   *)
(*                                                                           *)
(* The first section holds eight general lemmas (group theory, integers,     *)
(* SL2(Z)). No new constant. The file pins the numeral priorities after its  *)
(* needs lines and restores the interface at its end.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 27 theorems of this file are kept.  *)

let ml_a0_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohlower.ml";;
needs "FLT/cohcarrier_index.ml";;
type_invention_error := false;;
needs "FLT/cohparaeis.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_commute.ml";;
type_invention_error := false;;
needs "FLT/heckering.ml";;
type_invention_error := false;;
needs "FLT/auxlevel.ml";;
needs "FLT/cohcarrier_base.ml";;
type_invention_error := true;;

let ml_a0_hecke_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Extension of a homomorphism across a product. If G = n h with n a normal  *)
(* subgroup and h a subgroup, then a homomorphism of h that is trivial on    *)
(* n INTER h extends to a homomorphism of G that is trivial on n (the        *)
(* isomorphism G/n = h/(n INTER h), without quotients).                      *)
(* ------------------------------------------------------------------------- *)

let ML_A0H_GROUP_HOMOMORPHISM_EXTEND_SETMUL = prove
 (`!G (n:A->bool) h (H:B group) (f:A->B).
        n normal_subgroup_of G /\ h subgroup_of G /\
        group_setmul G n h = group_carrier G /\
        group_homomorphism (subgroup_generated G h,H) f /\
        (!x. x IN n /\ x IN h ==> f x = group_id H)
        ==> ?f'. group_homomorphism (G,H) f' /\
                 (!x. x IN n ==> f' x = group_id H) /\
                 (!x. x IN h ==> f' x = f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `(!x:A. x IN n ==> x IN group_carrier G) /\
    (!x:A. x IN h ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x u:A. x IN group_carrier G /\ u IN n
            ==> group_mul G x (group_mul G u (group_inv G x)) IN n`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(n:A->bool) normal_subgroup_of G` THEN
    REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE;
                group_conjugation] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
               (ASSUME `(h:A->bool) subgroup_of G`)] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  (* a function s that picks the component in h: x = u (s x) with u in n *)
  SUBGOAL_THEN
   `?s:A->A. !x. x IN group_carrier G
                 ==> s x IN h /\ group_mul G x (group_inv G (s x)) IN n`
  (X_CHOOSE_TAC `s:A->A`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    UNDISCH_TAC `group_setmul G (n:A->bool) h = group_carrier G` THEN
    REWRITE_TAC[EXTENSION; IN_GROUP_SETMUL] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    EXISTS_TAC `v:A` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  (* the value f (s x) does not depend on the decomposition *)
  SUBGOAL_THEN
   `!x v:A. x IN group_carrier G /\ v IN h /\
            group_mul G x (group_inv G v) IN n
            ==> (f:A->B) (s x) = f v`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `v:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
      free_in `s:A->A` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:A->A) x IN group_carrier G /\ v IN group_carrier G /\
      group_inv G v IN h`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((s:A->A) x) (group_inv G v) IN n /\
      group_mul G (s x) (group_inv G v) IN h`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[IN_SUBGROUP_MUL]] THEN
      SUBGOAL_THEN
       `group_mul G ((s:A->A) x) (group_inv G v) =
        group_mul G (group_inv G (group_mul G x (group_inv G (s x))))
                    (group_mul G x (group_inv G v))`
      SUBST1_TAC THENL
       [GROUP_TAC; ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul H ((f:A->B) ((s:A->A) x)) (group_inv H (f v)) = group_id H`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(f:A->B) (group_mul G ((s:A->A) x) (group_inv G v)) = group_id H`
      MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(f:A->B) (group_mul G ((s:A->A) x) (group_inv G v)) =
        group_mul H (f (s x)) (group_inv H (f v))`
      SUBST1_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`H:B group`; `(f:A->B) ((s:A->A) x)`; `(f:A->B) v`]
      GROUP_DIV_EQ_ID) THEN
    ASM_SIMP_TAC[group_div];
    ALL_TAC] THEN
  EXISTS_TAC `\x:A. (f:A->B) (s x)` THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:A->A) x IN h /\ s y IN h /\
      group_mul G x (group_inv G (s x)) IN n /\
      group_mul G y (group_inv G (s y)) IN n`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->A) x IN group_carrier G /\ s y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(f:A->B) (group_mul G ((s:A->A) x) (s y))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GROUP_MUL];
      ASM_MESON_TAC[IN_SUBGROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G x y)
                  (group_inv G (group_mul G ((s:A->A) x) (s y))) =
      group_mul G
       (group_mul G x
         (group_mul G (group_mul G y (group_inv G (s y))) (group_inv G x)))
       (group_mul G x (group_inv G (s x)))`
    SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      not(free_in `s:A->A` (concl th)) &&
      not(free_in `f:A->B` (concl th)))) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(f:A->B) (group_id G)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_INV_ID; GROUP_MUL_RID];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV; IN_SUBGROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The Chinese remainder theorem for integer matrices of determinant one:    *)
(* for coprime m and n, a matrix of determinant 1 modulo m and a matrix of   *)
(* determinant 1 modulo n are the reductions of ONE matrix of determinant 1  *)
(* (INT_DET2_LIFT is the case of one modulus).                               *)
(* ------------------------------------------------------------------------- *)

let ML_A0H_INT_DET2_LIFT_CHINESE = prove
 (`!m n a b c d a' b' c' d':int.
        coprime(m,n) /\
        (a * d - b * c == &1) (mod m) /\
        (a' * d' - b' * c' == &1) (mod n)
        ==> ?p q r s.
                (p == a) (mod m) /\ (q == b) (mod m) /\
                (r == c) (mod m) /\ (s == d) (mod m) /\
                (p == a') (mod n) /\ (q == b') (mod n) /\
                (r == c') (mod n) /\ (s == d') (mod n) /\
                p * s - q * r = &1`,
  let lemma_det = INTEGER_RULE
   `!m a b c e p q r s:int.
        (p == a) (mod m) /\ (q == b) (mod m) /\
        (r == c) (mod m) /\ (s == e) (mod m) /\
        (a * e - b * c == &1) (mod m)
        ==> (p * s - q * r == &1) (mod m)`
  and lemma_chi = INTEGER_RULE
   `!m n x y:int.
        coprime(m,n) /\ (x == y) (mod m) /\ (x == y) (mod n)
        ==> (x == y) (mod (m * n))`
  and lemma_left = INTEGER_RULE
   `!m n x y z:int.
        (x == y) (mod (m * n)) /\ (y == z) (mod m) ==> (x == z) (mod m)`
  and lemma_right = INTEGER_RULE
   `!m n x y z:int.
        (x == y) (mod (m * n)) /\ (y == z) (mod n) ==> (x == z) (mod n)` in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:int`; `n:int`] INT_CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    X_CHOOSE_THEN `p1:int` STRIP_ASSUME_TAC (SPECL [`a:int`; `a':int`] th) THEN
    X_CHOOSE_THEN `q1:int` STRIP_ASSUME_TAC (SPECL [`b:int`; `b':int`] th) THEN
    X_CHOOSE_THEN `r1:int` STRIP_ASSUME_TAC (SPECL [`c:int`; `c':int`] th) THEN
    X_CHOOSE_THEN `s1:int` STRIP_ASSUME_TAC
     (SPECL [`d:int`; `d':int`] th)) THEN
  SUBGOAL_THEN
   `(p1 * s1 - q1 * r1:int == &1) (mod m) /\
    (p1 * s1 - q1 * r1:int == &1) (mod n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`m:int`; `a:int`; `b:int`; `c:int`; `d:int`;
                    `p1:int`; `q1:int`; `r1:int`; `s1:int`] lemma_det);
      MP_TAC(SPECL [`n:int`; `a':int`; `b':int`; `c':int`; `d':int`;
                    `p1:int`; `q1:int`; `r1:int`; `s1:int`] lemma_det)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m * n:int`; `p1:int`; `q1:int`; `r1:int`; `s1:int`]
    INT_DET2_LIFT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC lemma_chi THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  ASM_SMT_TAC[lemma_left; lemma_right]);;

(* ------------------------------------------------------------------------- *)
(* The principal congruence subgroups of SL2(Z): monotonicity, inclusion in  *)
(* Gamma_0, intersection and product for coprime levels.                     *)
(* ------------------------------------------------------------------------- *)

let ML_A0H_PRINCIPAL_CONGRUENCE_MONO = prove
 (`!m n. m divides n
         ==> principal_congruence_subgroup n SUBSET
             principal_congruence_subgroup m`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [num_divides] THEN
  DISCH_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  ASM_SMT_TAC[INTEGER_RULE
   `!m n x y:int. m divides n /\ (x == y) (mod n) ==> (x == y) (mod m)`;
   INTEGER_RULE
   `!m n x:int. m divides n /\ n divides x ==> m divides x`]);;

let ML_A0H_PRINCIPAL_CONGRUENCE_SUBSET_0 = prove
 (`!m n. m divides n
         ==> principal_congruence_subgroup n SUBSET congruence_subgroup_0 m`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [num_divides] THEN
  DISCH_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[INTEGER_RULE
   `!m n x:int. m divides n /\ n divides x ==> m divides x`]);;

let ML_A0H_PRINCIPAL_CONGRUENCE_INTER = prove
 (`!m n. coprime(m,n)
         ==> principal_congruence_subgroup m INTER
             principal_congruence_subgroup n =
             principal_congruence_subgroup (m * n)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [num_coprime] THEN
  DISCH_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INTER; FORALL_RING_MAT2;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  ASM_SIMP_TAC[INTEGER_RULE
   `!m n x y:int.
        coprime(m,n)
        ==> ((x == y) (mod (m * n)) <=>
             (x == y) (mod m) /\ (x == y) (mod n))`;
   INTEGER_RULE
   `!m n x:int.
        coprime(m,n)
        ==> ((m * n) divides x <=> m divides x /\ n divides x)`] THEN
  CONV_TAC TAUT);;

let ML_A0H_PRINCIPAL_CONGRUENCE_SETMUL = prove
 (`!m n. coprime(m,n)
         ==> group_setmul (special_linear_group integer_ring)
               (principal_congruence_subgroup m)
               (principal_congruence_subgroup n) =
             group_carrier(special_linear_group integer_ring)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [num_coprime] THEN
  DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SETMUL THEN
    SIMP_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP; NORMAL_SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL
   [`&m:int`; `&n:int`; `a:int`; `b:int`; `c:int`; `d:int`;
    `&1:int`; `&0:int`; `&0:int`; `&1:int`]
   ML_A0H_INT_DET2_LIFT_CHINESE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
  STRIP_TAC THEN REWRITE_TAC[IN_GROUP_SETMUL] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mat2 (a * s - b * r) (b * p - a * q)
               (c * s - d * r) (d * p - c * q):int^2^2`;
    `ring_mat2 p q r s:int^2^2`] THEN
  REWRITE_TAC[IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`a * d - b * c:int = &1`; `p * s - q * r:int = &1`] THEN
    CONV_TAC INT_RING;
    MAP_EVERY UNDISCH_TAC
     [`a * d - b * c:int = &1`; `(s:int == d) (mod &m)`;
      `(r:int == c) (mod &m)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(p:int == a) (mod &m)`; `(q:int == b) (mod &m)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(s:int == d) (mod &m)`; `(r:int == c) (mod &m)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`a * d - b * c:int = &1`; `(p:int == a) (mod &m)`;
      `(q:int == b) (mod &m)`] THEN
    CONV_TAC INTEGER_RULE;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `(q:int == &0) (mod &n)` THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `(r:int == &0) (mod &n)` THEN CONV_TAC INTEGER_RULE;
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* SL2(Z) is generated by the elementary matrices T = (1 1; 0 1) and         *)
(* L = (1 0; 1 1), since S = T^-1 L T^-1.                                    *)
(* ------------------------------------------------------------------------- *)

let ML_A0H_SL2_GENERATED_BY_T_L = prove
 (`group_carrier(subgroup_generated (special_linear_group integer_ring)
                                    {sl2_t,ring_mat2 (&1) (&0) (&1) (&1)}) =
   group_carrier(special_linear_group integer_ring)`,
  ABBREV_TAC
   `k = group_carrier(subgroup_generated (special_linear_group integer_ring)
                       {sl2_t,ring_mat2 (&1) (&0) (&1) (&1)})` THEN
  SUBGOAL_THEN
   `(k:int^2^2->bool) subgroup_of special_linear_group integer_ring /\
    sl2_t IN k /\ ring_mat2 (&1) (&0) (&1) (&1) IN k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT; SL2_S_T;
                IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SL2_INTEGER_GENERATED_BY_S_T] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
  SUBGOAL_THEN
   `sl2_s =
    group_mul (special_linear_group integer_ring)
     (group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) sl2_t)
       (ring_mat2 (&1) (&0) (&1) (&1)))
     (group_inv (special_linear_group integer_ring) sl2_t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[sl2_s; sl2_t] THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
             INT_ARITH `&1 * &1 - &1 * &0:int = &1`] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_REDUCE_CONV;
    ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]]);;

(* ========================================================================= *)
(* THE CARRIER H1 = Hom(Gamma_H(N),W): membership, values and the pointwise  *)
(* form of its operations (the tree has these inside proofs:                 *)
(* CARRIER_COHCARRIER_H1, COHCARRIER_H1_OPS, and the local MCQ_H1POW of      *)
(* cohheckegamma.ml).                                                        *)
(* ========================================================================= *)

let ML_A0H_IN_H1 = prove
 (`!(ro:R ring) (W:B group) (e:R->B->B) N (H:int->bool) f.
        module ro (W,e) /\ H subgroup_of unit_group(integer_mod_ring N)
        ==> (f IN group_carrier(FST(cohcarrier_h1 N H (W,e))) <=>
             f IN EXTENSIONAL (cohcarrier_gamma_h N H) /\
             group_homomorphism
              (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h N H),W) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `N:num`; `H:int->bool`;
                 `(W:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM]);;

let ML_A0H_H1_VALUE = prove
 (`!(ro:R ring) (W:B group) (e:R->B->B) N (H:int->bool) f x.
        module ro (W,e) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        f IN group_carrier(FST(cohcarrier_h1 N H (W,e))) /\
        x IN cohcarrier_gamma_h N H
        ==> f x IN group_carrier W`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[ML_A0H_IN_H1] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  MESON_TAC[]);;

let ML_A0H_H1_MUL_APPLY = prove
 (`!N (H:int->bool) (W:B group) (e:R->B->B) f1 f2 x.
        x IN cohcarrier_gamma_h N H
        ==> group_mul (FST(cohcarrier_h1 N H (W,e))) f1 f2 x =
            group_mul W (f1 x) (f2 x)`,
  SIMP_TAC[COHCARRIER_H1_OPS; RESTRICTION]);;

let ML_A0H_H1_POW = prove
 (`!N (H:int->bool) (W:B group) (e:R->B->B) (f:int^2^2->B) n.
        group_pow (FST(cohcarrier_h1 N H (W,e))) f n =
        RESTRICTION (cohcarrier_gamma_h N H) (\x. group_pow W (f x) n)`,
  REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; COHCARRIER_H1_OPS] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* EISENSTEIN CLASSES. cohcarrier_is_eis ro N H (W,e) l f says that T_l f is *)
(* f times the scalar l + 1 of the module; that scalar is the (l + 1)-th     *)
(* power in the group of the carrier (ML_A0H_IS_EIS_POW), so the Eisenstein  *)
(* classes at l are closed under the multiplication of the carrier           *)
(* (ML_A0H_IS_EIS_MUL). Then the theorem for l not dividing M                *)
(* (ML_A0H_CLASS_IS_EIS_NOT_DVD).                                            *)
(* ========================================================================= *)

let ML_A0H_IS_EIS_POW = prove
 (`!(ro:R ring) (W:B group) (e:R->B->B) N (H:int->bool) l f.
        module ro (W,e) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        f IN group_carrier(FST(cohcarrier_h1 N H (W,e)))
        ==> (cohcarrier_is_eis ro N H (W,e) l f <=>
             cohcarrier_hecke_t N H l (W,e) f =
             group_pow (FST(cohcarrier_h1 N H (W,e))) f (l + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_is_eis] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `FST(cohcarrier_h1 N H (W:B group,e:R->B->B))`;
    `SND(cohcarrier_h1 N H (W:B group,e:R->B->B))`] MODULE_OF_NUM_SMUL) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ML_A0H_IS_EIS_MUL = prove
 (`!(ro:R ring) (W:B group) (e:R->B->B) N (H:int->bool) l f1 f2.
        module ro (W,e) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        ~(l = 0) /\
        f1 IN group_carrier(FST(cohcarrier_h1 N H (W,e))) /\
        f2 IN group_carrier(FST(cohcarrier_h1 N H (W,e))) /\
        cohcarrier_is_eis ro N H (W,e) l f1 /\
        cohcarrier_is_eis ro N H (W,e) l f2
        ==> cohcarrier_is_eis ro N H (W,e) l
             (group_mul (FST(cohcarrier_h1 N H (W,e))) f1 f2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group(FST(cohcarrier_h1 N H (W:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP_GEN THEN
    EXISTS_TAC `ro:R ring` THEN
    MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t N H l (W:B group,e:R->B->B)
      (group_mul (FST(cohcarrier_h1 N H (W,e))) f1 f2) =
    group_mul (FST(cohcarrier_h1 N H (W,e)))
      (cohcarrier_hecke_t N H l (W,e) f1)
      (cohcarrier_hecke_t N H l (W,e) f2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ro:R ring`; `N:num`; `H:int->bool`; `l:num`;
                   `W:B group`; `e:R->B->B`]
      COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`cohcarrier_is_eis ro N H (W:B group,e:R->B->B) l f2`;
    `cohcarrier_is_eis ro N H (W:B group,e:R->B->B) l f1`] THEN
  ASM_SIMP_TAC[ML_A0H_IS_EIS_POW; GROUP_MUL] THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW]);;

let ML_A0H_CLASS_IS_EIS_NOT_DVD = prove
 (`!(ro:R ring) (W:B group) (e:R->B->B) N M l f.
        module ro (W,e) /\ ~(N = 0) /\ ~(M = 0) /\ prime l /\
        ~(l divides N) /\ ~(l divides M) /\
        f IN group_carrier(FST(cohcarrier_h1 N
              (group_carrier(unit_group(integer_mod_ring N))) (W,e))) /\
        (!x. x IN congruence_subgroup_0 N /\
             x IN principal_congruence_subgroup M
             ==> f x = group_id W)
        ==> cohcarrier_is_eis ro N
              (group_carrier(unit_group(integer_mod_ring N))) (W,e) l f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ML_A0H_IS_EIS_POW; CARRIER_SUBGROUP_OF] THEN
  MATCH_MP_TAC
   COHCARRIER_HECKE_T_EQ_SMUL_OF_FORALL_MEM_GAMMA_APPLY_EQ_ZERO_OF_NOT_DVD THEN
  MAP_EVERY EXISTS_TAC [`ro:R ring`; `M:num`] THEN
  ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP]);;

(* ========================================================================= *)
(* LEVEL ONE. Gamma_H(1) is SL2(Z), which is transitive on primitive         *)
(* vectors, so the formula for T_l on elements with trace^2 = 4 applies      *)
(* (four lemmas). T_l f and f^(l + 1) are homomorphisms of SL2(Z) that agree *)
(* on the generators (1 1; 0 1) and (1 0; 1 1), and both are extensional:    *)
(* they are equal (ML_A0H_HECKE_T_LEVEL_ONE).                                *)
(* ========================================================================= *)

let ML_A0H_GAMMA_H_LEVEL_ONE = prove
 (`cohcarrier_gamma_h 1 (group_carrier(unit_group(integer_mod_ring 1))) =
   group_carrier(special_linear_group integer_ring)`,
  REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; EXTENSION; FORALL_RING_MAT2] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  REWRITE_TAC[INT_DIVIDES_1]);;

let ML_A0H_TRANSITIVE_UPPER = prove
 (`!l P Q. coprime(&l * P,Q)
           ==> ?x:int^2^2.
                   x IN group_carrier(special_linear_group integer_ring) /\
                   x$1$1 * P + x$1$2 * Q = &l * P /\
                   x$2$1 * P + x$2$2 * Q = Q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_coprime; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN DISCH_TAC THEN
  EXISTS_TAC
   `ring_mat2 (&l * (u * &l * P) + v * Q) (v * P * (&l - &1))
              (u * Q * (&l - &1)) (v * Q + u * P):int^2^2` THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let ML_A0H_TRANSITIVE_LOWER = prove
 (`!l P Q. coprime(P,&l * Q)
           ==> ?x:int^2^2.
                   x IN group_carrier(special_linear_group integer_ring) /\
                   x$1$1 * P + x$1$2 * Q = P /\
                   x$2$1 * P + x$2$2 * Q = &l * Q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_coprime; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN DISCH_TAC THEN
  EXISTS_TAC
   `ring_mat2 (u * P + v * Q) (v * P * (&l - &1))
              (u * Q * (&l - &1)) (u * P + &l * (v * &l * Q)):int^2^2` THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let ML_A0H_HECKE_T_LEVEL_ONE_PARABOLIC = prove
 (`!(ro:R ring) (W:B group) (e:R->B->B) l f (x:int^2^2).
        module ro (W,e) /\ prime l /\
        f IN group_carrier(FST(cohcarrier_h1 1
              (group_carrier(unit_group(integer_mod_ring 1))) (W,e))) /\
        x IN group_carrier(special_linear_group integer_ring) /\
        ring_matrix_trace integer_ring x pow 2 = &4
        ==> cohcarrier_hecke_t 1
              (group_carrier(unit_group(integer_mod_ring 1))) l (W,e) f x =
            group_pow W (f x) (l + 1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COHCARRIER_HECKE_T_APPLY_PARABOLIC THEN
  EXISTS_TAC `ro:R ring` THEN
  ASM_REWRITE_TAC[ML_A0H_GAMMA_H_LEVEL_ONE; CARRIER_SUBGROUP_OF;
                  ML_A0H_TRANSITIVE_UPPER; ML_A0H_TRANSITIVE_LOWER] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ONE; PRIME_1]; ALL_TAC] THEN
  DISJ1_TAC THEN REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV);;

let ML_A0H_HECKE_T_LEVEL_ONE = prove
 (`!(ro:R ring) (W:B group) (e:R->B->B) l f.
        module ro (W,e) /\ prime l /\
        f IN group_carrier(FST(cohcarrier_h1 1
              (group_carrier(unit_group(integer_mod_ring 1))) (W,e)))
        ==> cohcarrier_hecke_t 1
              (group_carrier(unit_group(integer_mod_ring 1))) l (W,e) f =
            group_pow (FST(cohcarrier_h1 1
              (group_carrier(unit_group(integer_mod_ring 1))) (W,e)))
             f (l + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  (* both sides are homomorphisms of SL2(Z) *)
  SUBGOAL_THEN
   `group_homomorphism (special_linear_group integer_ring,W)
     (cohcarrier_hecke_t 1
       (group_carrier(unit_group(integer_mod_ring 1))) l
       (W:B group,e:R->B->B) f) /\
    group_homomorphism (special_linear_group integer_ring,W)
     (group_pow (FST(cohcarrier_h1 1
       (group_carrier(unit_group(integer_mod_ring 1)))
       (W:B group,e:R->B->B))) f (l + 1))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ro:R ring`; `1`; `group_carrier(unit_group(integer_mod_ring 1))`;
      `l:num`; `W:B group`; `e:R->B->B`; `f:int^2^2->B`]
     COHCARRIER_HECKE_T_IN_H1) THEN
    MP_TAC(ISPECL
     [`FST(cohcarrier_h1 1 (group_carrier(unit_group(integer_mod_ring 1)))
            (W:B group,e:R->B->B))`;
      `f:int^2^2->B`; `l + 1`] GROUP_POW) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    ASM_SIMP_TAC[ML_A0H_IN_H1; CARRIER_SUBGROUP_OF;
                 ML_A0H_GAMMA_H_LEVEL_ONE;
                 SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* they agree on the elements with trace^2 = 4 *)
  SUBGOAL_THEN
   `!x:int^2^2.
        x IN group_carrier(special_linear_group integer_ring) /\
        ring_matrix_trace integer_ring x pow 2 = &4
        ==> cohcarrier_hecke_t 1
             (group_carrier(unit_group(integer_mod_ring 1))) l
             (W:B group,e:R->B->B) f x =
            group_pow (FST(cohcarrier_h1 1
             (group_carrier(unit_group(integer_mod_ring 1))) (W,e)))
             f (l + 1) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ro:R ring`; `W:B group`; `e:R->B->B`; `l:num`;
                   `f:int^2^2->B`; `x:int^2^2`]
      ML_A0H_HECKE_T_LEVEL_ONE_PARABOLIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[ML_A0H_H1_POW; ML_A0H_GAMMA_H_LEVEL_ONE; RESTRICTION];
    ALL_TAC] THEN
  (* extensional functions that agree on the generators *)
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC
   `group_carrier(special_linear_group integer_ring):int^2^2->bool` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_hecke_t; ML_A0H_GAMMA_H_LEVEL_ONE;
                RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[ML_A0H_H1_POW; ML_A0H_GAMMA_H_LEVEL_ONE;
                RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`; `W:B group`;
    `{sl2_t,ring_mat2 (&1) (&0) (&1) (&1):int^2^2}`;
    `cohcarrier_hecke_t 1
       (group_carrier(unit_group(integer_mod_ring 1))) l
       (W:B group,e:R->B->B) f`;
    `group_pow (FST(cohcarrier_h1 1
       (group_carrier(unit_group(integer_mod_ring 1)))
       (W:B group,e:R->B->B))) f (l + 1)`]
   GROUP_HOMOMORPHISMS_EQ_ON_GENERATORS) THEN
  ASM_REWRITE_TAC[ML_A0H_SL2_GENERATED_BY_T_L] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[sl2_t; RING_MATRIX_TRACE_INTEGER_MAT2;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* ========================================================================= *)
(* RESTRICTION TO LEVEL N. cohcarrier_i_deg N U_N 1 is the restriction to    *)
(* Gamma_0(N) (ML_A0H_I_DEG_ONE); it commutes with T_l for l not dividing N  *)
(* (ML_A0H_RESTRICT_HECKE_T, from COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME). *)
(* So the restriction of a class of level one is a class of level N that is  *)
(* Eisenstein at l (ML_A0H_RESTRICT_IS_EIS).                                 *)
(* ========================================================================= *)

let ML_A0H_RESTRICT_HECKE_T = prove
 (`!(ro:R ring) (W:B group) (e:R->B->B) N l f.
        module ro (W,e) /\ ~(N = 0) /\ prime l /\ ~(l divides N) /\
        f IN group_carrier(FST(cohcarrier_h1 1
              (group_carrier(unit_group(integer_mod_ring 1))) (W,e)))
        ==> cohcarrier_i_deg N
              (group_carrier(unit_group(integer_mod_ring N))) 1
              (cohcarrier_hecke_t 1
                (group_carrier(unit_group(integer_mod_ring 1))) l (W,e) f) =
            cohcarrier_hecke_t N
              (group_carrier(unit_group(integer_mod_ring N))) l (W,e)
              (cohcarrier_i_deg N
                (group_carrier(unit_group(integer_mod_ring N))) 1 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_level_le 1 N (group_carrier(unit_group(integer_mod_ring 1)))
      (group_carrier(unit_group(integer_mod_ring N))) 1`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`1`; `N:num`; `1`] AUXLEVEL_LEVEL_LE_TOP) THEN
    REWRITE_TAC[MULT_CLAUSES; ARITH_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME THEN
  EXISTS_TAC `ro:R ring` THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COPRIME_1; ARITH_EQ]);;

let ML_A0H_I_DEG_ONE = prove
 (`!N (f:int^2^2->B).
        cohcarrier_i_deg N
          (group_carrier(unit_group(integer_mod_ring N))) 1 f =
        RESTRICTION (congruence_subgroup_0 N) f`,
  REWRITE_TAC[cohcarrier_i_deg; COHCARRIER_GAMMA_H_TOP;
              COHCARRIER_CONJ_LOWER_1; I_O_ID]);;

let ML_A0H_RESTRICT_IS_EIS = prove
 (`!(ro:R ring) (W:B group) (e:R->B->B) N l f.
        module ro (W,e) /\ ~(N = 0) /\ prime l /\ ~(l divides N) /\
        f IN group_carrier(FST(cohcarrier_h1 1
              (group_carrier(unit_group(integer_mod_ring 1))) (W,e)))
        ==> cohcarrier_i_deg N
              (group_carrier(unit_group(integer_mod_ring N))) 1 f IN
            group_carrier(FST(cohcarrier_h1 N
              (group_carrier(unit_group(integer_mod_ring N))) (W,e))) /\
            cohcarrier_is_eis ro N
              (group_carrier(unit_group(integer_mod_ring N))) (W,e) l
              (cohcarrier_i_deg N
                (group_carrier(unit_group(integer_mod_ring N))) 1 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(cohcarrier_h1 1 (group_carrier(unit_group(integer_mod_ring 1)))
            (W:B group,e:R->B->B)),
      FST(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (W:B group,e:R->B->B)))
     (cohcarrier_i_deg N (group_carrier(unit_group(integer_mod_ring N))) 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `ro:R ring` THEN
    MATCH_MP_TAC COHCARRIER_I_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ] THEN
    MP_TAC(SPECL [`1`; `N:num`; `1`] AUXLEVEL_LEVEL_LE_TOP) THEN
    REWRITE_TAC[MULT_CLAUSES; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_i_deg N (group_carrier(unit_group(integer_mod_ring N))) 1
      (f:int^2^2->B) IN
    group_carrier(FST(cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ML_A0H_IS_EIS_POW; CARRIER_SUBGROUP_OF] THEN
  MP_TAC(ISPECL [`ro:R ring`; `W:B group`; `e:R->B->B`; `N:num`; `l:num`;
                 `f:int^2^2->B`] ML_A0H_RESTRICT_HECKE_T) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ML_A0H_HECKE_T_LEVEL_ONE] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE HECKE LEMMA. M N = P M1 with P a power of l and M1 prime to l         *)
(* (ML_A0H_LEVEL_SPLIT); the restriction of f to Gamma(M1) extends to a      *)
(* homomorphism h of SL2(Z) = Gamma(P) Gamma(M1); f is the product in the    *)
(* carrier of f1, which vanishes on Gamma_0(N) INTER Gamma(M1), and of the   *)
(* restriction of h to Gamma_0(N).                                           *)
(* ========================================================================= *)

let ML_A0H_LEVEL_SPLIT = prove
 (`!(l:num) (N:num) (M:num).
        prime l /\ ~(N = 0) /\ ~(M = 0) /\ ~(l divides N)
        ==> ?(P:num) (M1:num).
                coprime(P,M1) /\ ~(M1 = 0) /\ ~(l divides M1) /\
                N divides M1 /\ M divides P * M1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`(M:num) * N`; `l:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`l EXP (index l ((M:num) * N))`; `M1:num`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_LEXP];
    ASM_MESON_TAC[MULT_EQ_0];
    ASM_MESON_TAC[PRIME_COPRIME_EQ];
    MATCH_MP_TAC COPRIME_DIVPROD THEN
    EXISTS_TAC `l EXP (index l ((M:num) * N))` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[COPRIME_REXP] THEN DISJ1_TAC THEN
      ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]];
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE]);;

let ML_IHARA_CONGRUENCE_CLASS_IS_EIS = prove
 (`!(ro:R ring) (V:B group) (e:R->B->B) N M l f.
        module ro (V,e) /\ ~(N = 0) /\ ~(M = 0) /\ prime l /\
        ~(l divides N) /\
        f IN group_carrier(FST(cohcarrier_h1 N
              (group_carrier(unit_group(integer_mod_ring N))) (V,e))) /\
        (!x. x IN congruence_subgroup_0 N /\
             x IN principal_congruence_subgroup M
             ==> f x = group_id V)
        ==> cohcarrier_is_eis ro N
              (group_carrier(unit_group(integer_mod_ring N))) (V,e) l f`,
  MAP_EVERY X_GEN_TAC
   [`ro:R ring`; `W:B group`; `e:R->B->B`; `N:num`; `M:num`; `l:num`;
    `f:int^2^2->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `N:num`; `M:num`] ML_A0H_LEVEL_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num`
   (X_CHOOSE_THEN `M1:num` STRIP_ASSUME_TAC)) THEN
  (* f is a homomorphism of Gamma_0(N), hence of Gamma(M1) *)
  MP_TAC(ISPECL
   [`ro:R ring`; `W:B group`; `e:R->B->B`; `N:num`;
    `group_carrier(unit_group(integer_mod_ring N))`; `f:int^2^2->B`]
   ML_A0H_IN_H1) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `principal_congruence_subgroup M1 SUBSET congruence_subgroup_0 N /\
    (!x. x IN principal_congruence_subgroup P /\
         x IN principal_congruence_subgroup M1
         ==> x IN principal_congruence_subgroup M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ML_A0H_PRINCIPAL_CONGRUENCE_SUBSET_0 THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`P:num`; `M1:num`]
        ML_A0H_PRINCIPAL_CONGRUENCE_INTER) THEN
      MP_TAC(SPECL [`M:num`; `(P:num) * M1`]
        ML_A0H_PRINCIPAL_CONGRUENCE_MONO) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
        (principal_congruence_subgroup M1),W) (f:int^2^2->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`f:int^2^2->B`;
      `subgroup_generated (special_linear_group integer_ring)
         (congruence_subgroup_0 N)`;
      `W:B group`; `principal_congruence_subgroup M1`]
     GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED) THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  (* SL2(Z) = Gamma(P) Gamma(M1), and the extension h of f on Gamma(M1) *)
  SUBGOAL_THEN
   `principal_congruence_subgroup M1 subgroup_of
    special_linear_group integer_ring /\
    group_setmul (special_linear_group integer_ring)
     (principal_congruence_subgroup P) (principal_congruence_subgroup M1) =
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP; NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    MATCH_MP_TAC ML_A0H_PRINCIPAL_CONGRUENCE_SETMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `principal_congruence_subgroup P`; `principal_congruence_subgroup M1`;
    `W:B group`; `f:int^2^2->B`]
   ML_A0H_GROUP_HOMOMORPHISM_EXTEND_SETMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int^2^2->B` STRIP_ASSUME_TAC) THEN
  (* h as a class f0 of level one, and its restriction fN to Gamma_0(N) *)
  SUBGOAL_THEN
   `?f0. f0 IN group_carrier(FST(cohcarrier_h1 1
               (group_carrier(unit_group(integer_mod_ring 1)))
               (W:B group,e:R->B->B))) /\
         (!x. x IN group_carrier(special_linear_group integer_ring)
              ==> f0 x = (h:int^2^2->B) x)`
  (X_CHOOSE_THEN `f0:int^2^2->B` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `RESTRICTION (group_carrier(special_linear_group integer_ring))
                  (h:int^2^2->B)` THEN
    ASM_SIMP_TAC[ML_A0H_IN_H1; CARRIER_SUBGROUP_OF;
                 ML_A0H_GAMMA_H_LEVEL_ONE;
                 SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL;
                    GROUP_HOMOMORPHISM_RESTRICTION] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?fN. fN IN group_carrier(FST(cohcarrier_h1 N
               (group_carrier(unit_group(integer_mod_ring N)))
               (W:B group,e:R->B->B))) /\
         cohcarrier_is_eis ro N
           (group_carrier(unit_group(integer_mod_ring N))) (W,e) l fN /\
         (!x. x IN congruence_subgroup_0 N ==> fN x = (h:int^2^2->B) x)`
  (X_CHOOSE_THEN `fN:int^2^2->B` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `cohcarrier_i_deg N (group_carrier(unit_group(integer_mod_ring N))) 1
        (f0:int^2^2->B)` THEN
    MP_TAC(ISPECL [`ro:R ring`; `W:B group`; `e:R->B->B`; `N:num`; `l:num`;
                   `f0:int^2^2->B`] ML_A0H_RESTRICT_IS_EIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ML_A0H_I_DEG_ONE] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(x:int^2^2) IN congruence_subgroup_0 N` THEN
    SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
    ALL_TAC] THEN
  (* the quotient f1 of f by fN in the carrier *)
  SUBGOAL_THEN
   `?f1. f1 IN group_carrier(FST(cohcarrier_h1 N
               (group_carrier(unit_group(integer_mod_ring N)))
               (W:B group,e:R->B->B))) /\
         group_mul (FST(cohcarrier_h1 N
               (group_carrier(unit_group(integer_mod_ring N))) (W,e)))
           f1 fN = f`
  (X_CHOOSE_THEN `f1:int^2^2->B` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `group_div (FST(cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N)))
        (W:B group,e:R->B->B))) f fN` THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN congruence_subgroup_0 N
        ==> group_mul W ((f1:int^2^2->B) x) (fN x) = (f:int^2^2->B) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
      `W:B group`; `e:R->B->B`; `f1:int^2^2->B`; `fN:int^2^2->B`;
      `x:int^2^2`] ML_A0H_H1_MUL_APPLY) THEN
    ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  (* f1 vanishes on Gamma_0(N) INTER Gamma(M1), where fN = h = f *)
  SUBGOAL_THEN
   `!x. x IN congruence_subgroup_0 N /\
        x IN principal_congruence_subgroup M1
        ==> (f1:int^2^2->B) x = group_id W`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
    MATCH_MP_TAC GROUP_LID_UNIQUE THEN
    EXISTS_TAC `(f:int^2^2->B) x` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ML_A0H_H1_VALUE THEN
      MAP_EVERY EXISTS_TAC
       [`ro:R ring`; `e:R->B->B`; `N:num`;
        `group_carrier(unit_group(integer_mod_ring N))`] THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP];
      MATCH_MP_TAC ML_A0H_H1_VALUE THEN
      MAP_EVERY EXISTS_TAC
       [`ro:R ring`; `e:R->B->B`; `N:num`;
        `group_carrier(unit_group(integer_mod_ring N))`] THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP];
      SUBGOAL_THEN `(fN:int^2^2->B) x = f x` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:int^2^2` o check (fun th ->
        is_forall(concl th) && free_in `f1:int^2^2->B` (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* f1 is Eisenstein by the case "l does not divide M1", fN by level one *)
  SUBGOAL_THEN
   `cohcarrier_is_eis ro N
      (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B) l f1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ML_A0H_CLASS_IS_EIS_NOT_DVD THEN
    EXISTS_TAC `M1:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_is_eis ro N
      (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B) l
      (group_mul (FST(cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (W,e))) f1 fN)`
  MP_TAC THENL
   [MATCH_MP_TAC ML_A0H_IS_EIS_MUL THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ASM_REWRITE_TAC[]]);;

the_interface := ml_a0_hecke_saved_interface;;
type_invention_error := ml_a0_hecke_saved_tie;;
