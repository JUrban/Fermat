(* ========================================================================== *)
(* The p-adic Tate module of an abelian group is finite free over the p-adic  *)
(* integers when its p-torsion is finite: for g abelian, p prime and          *)
(* {v | p v = 0} finite, tate_module g p with the scalar multiplication       *)
(* tate_module_smul g p (by the p-adic approximations padic_appr) is a        *)
(* finitely generated module over padic_integer_ring p with a finite basis.   *)
(* The theorem is TATE_MODULE_FINITE_FREE.                                   *)
(*                                                                            *)
(* Route: T_p g is a module (MODULE_PADIC_TATE_MODULE); it has no torsion     *)
(* (TATE_MODULE_PADIC_TORSION_FREE: a nonzero a divides some p^k, and T_p g   *)
(* has no p-power torsion); it is finitely generated                          *)
(* (FINITELY_GENERATED_TATE_MODULE_FINITE_TORSION: lift the finitely many     *)
(* values x 1 to a finite set S, peel off x = d + p x' repeatedly and take    *)
(* the p-adic limits of the coefficients, PADIC_OF_APPR); then                *)
(* PID_TORSION_FREE_FREE over the DVR padic_integer_ring p.                   *)
(*                                                                            *)
(* General lemmas (top-level): MODULE_PADIC_TATE_MODULE,                     *)
(* TATE_MODULE_PADIC_TORSION_FREE and                                        *)
(* FINITELY_GENERATED_TATE_MODULE_FINITE_TORSION. Local copies: the          *)
(* exponent-congruence step of GROUP_POW_EQ_MOD_EXPONENT                     *)
(* (FLT/curvetaterank.ml) and TATE_MODULE_GROUP_SUM_COMPONENT                *)
(* (FLT/modcurve_jzerotate.ml), both outside this closure.                   *)
(* ========================================================================== *)

let tatemodulefree_saved_interface = !the_interface;;

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "ANT/integral.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/valuation_ring.ml";;
needs "Algebra/completion.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "FLT/curvetatepair.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The Tate module is a module over the p-adic integers.                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_PADIC_TATE_MODULE = prove
 (`!(g:A group) p.
     abelian_group g /\ prime p
     ==> module (padic_integer_ring p) (tate_module g p,tate_module_smul g p)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `!x n. x IN group_carrier(tate_module g p)
          ==> (x:num->A) n IN group_carrier g /\
              group_pow g (x n) (p EXP n) = group_id g`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b N x y. b IN group_carrier g /\ group_pow g b N = group_id g /\
              (x == y) (mod N)
              ==> group_pow g (b:A) x = group_pow g b y`
  (LABEL_TAC "PM") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `N:num` THEN
    ASM_SMT_TAC[GROUP_POW_EQ_ID];
    ALL_TAC] THEN
  REWRITE_TAC[module_def] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tate_module] THEN MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[ABELIAN_PRODUCT_GROUP];
    ASM_SIMP_TAC[TATE_MODULE_SMUL];
    MAP_EVERY X_GEN_TAC [`a:num->int->bool`; `x:num->A`; `y:num->A`] THEN
    STRIP_TAC THEN
    REWRITE_TAC[TATE_MODULE_MUL_ID; tate_module_smul; FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN MATCH_MP_TAC ABELIAN_GROUP_MUL_POW THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`a:num->int->bool`; `b:num->int->bool`; `x:num->A`]
      THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[TATE_MODULE_MUL_ID; tate_module_smul; FUN_EQ_THM;
                 PADIC_APPR_ADD] THEN
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:num->A`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
    USE_THEN "PM" MATCH_MP_TAC THEN EXISTS_TAC `p EXP n` THEN
    ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL];
    MAP_EVERY X_GEN_TAC [`a:num->int->bool`; `b:num->int->bool`; `x:num->A`]
      THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[tate_module_smul; FUN_EQ_THM; PADIC_APPR_MUL] THEN
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:num->A`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_POW] THEN
    USE_THEN "PM" MATCH_MP_TAC THEN EXISTS_TAC `p EXP n` THEN
    ASM_REWRITE_TAC[CONG_LMOD] THEN
    REWRITE_TAC[MULT_SYM; CONG_REFL];
    X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    REWRITE_TAC[tate_module_smul; FUN_EQ_THM; GSYM RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[PADIC_APPR_RING_OF_NUM] THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:num->A`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `group_pow g ((x:num->A) n) 1` THEN CONJ_TAC THENL
     [USE_THEN "PM" MATCH_MP_TAC THEN EXISTS_TAC `p EXP n` THEN
      ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL];
      ASM_SIMP_TAC[GROUP_POW_1]]]);;

(* ------------------------------------------------------------------------- *)
(* The Tate module has no torsion over the p-adic integers.                  *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_PADIC_TORSION_FREE = prove
 (`!(g:A group) p.
     abelian_group g /\ prime p
     ==> module_torsion (padic_integer_ring p)
           (tate_module g p,tate_module_smul g p) =
         {group_id(tate_module g p)}`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`] MODULE_PADIC_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_ID) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_1_SMUL) THEN
  SUBGOAL_THEN
   `~(ring_1(padic_integer_ring p) = ring_0(padic_integer_ring p))`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `padic_appr p 1`) THEN
    ASM_SIMP_TAC[PADIC_APPR_0; GSYM RING_OF_NUM_1; PADIC_APPR_RING_OF_NUM] THEN
    REWRITE_TAC[EXP_1] THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `2 <= p ==> 1 < p`; ARITH_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[module_torsion; EXTENSION; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `x:num->A` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:num->int->bool` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`p:num`; `a:num->int->bool`]
      PADIC_INTEGER_DIVIDES_P_POW) THEN
    ASM_REWRITE_TAC[ring_divides; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `k:num` THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->int->bool` STRIP_ASSUME_TAC o
      CONJUNCT2) THEN
    SUBGOAL_THEN
     `!n. group_pow g ((x:num->A) n) (p EXP k) = group_id g`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`p EXP k`; `x:num->A`] (MATCH_MP MODULE_OF_NUM_SMUL
        (ASSUME `module (padic_integer_ring p)
                   (tate_module (g:A group) p,tate_module_smul g p)`))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul (padic_integer_ring p) a c =
                    ring_mul (padic_integer_ring p) c a`
      SUBST1_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[TATE_MODULE_POW; TATE_MODULE_MUL_ID; FUN_EQ_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[TATE_MODULE_MUL_ID; FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `x:num->A`; `n:num`; `k:num`]
      TATE_MODULE_COMPONENT_POW) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    EXISTS_TAC `ring_1(padic_integer_ring p)` THEN
    ASM_SIMP_TAC[RING_1; GROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* With finite p-torsion the Tate module is finitely generated.              *)
(* ------------------------------------------------------------------------- *)

let FINITELY_GENERATED_TATE_MODULE_FINITE_TORSION = prove
 (`!(g:A group) p.
     abelian_group g /\ prime p /\
     FINITE {v | v IN group_carrier g /\ group_pow g v p = group_id g}
     ==> finitely_generated_module (padic_integer_ring p)
           (tate_module g p,tate_module_smul g p)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`] MODULE_PADIC_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abelian_group(tate_module (g:A group) p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[module_def]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->A n. x IN group_carrier(tate_module g p)
                 ==> x n IN group_carrier g /\
                     group_pow g (x n) (p EXP n) = group_id g`
  (LABEL_TAC "MEM") THENL
   [ASM_SMT_TAC[IN_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b N x y. b IN group_carrier g /\ group_pow g b N = group_id g /\
              (x == y) (mod N)
              ==> group_pow g (b:A) x = group_pow g b y`
  (LABEL_TAC "PM") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `N:num` THEN
    ASM_SMT_TAC[GROUP_POW_EQ_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k (f:(num->A)->num->A) n.
       FINITE k /\ (!i. i IN k ==> f i IN group_carrier(tate_module g p))
       ==> group_sum (tate_module g p) k f n = group_sum g k (\i. f i n)`
  (LABEL_TAC "COMP") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`tate_module (g:A group) p`; `g:A group`;
                   `\y:num->A. y n`; `k:(num->A)->bool`;
                   `f:(num->A)->num->A`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; TATE_MODULE_MUL_ID; TATE_MODULE_INV;
                SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[IN_TATE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?l:A->num->A. !v. (?x. x IN group_carrier(tate_module g p) /\ x 1 = v)
        ==> l v IN group_carrier(tate_module g p) /\ l v 1 = v`
  (X_CHOOSE_THEN `l:A->num->A` (LABEL_TAC "L")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `S = IMAGE (l:A->num->A)
          (IMAGE (\x:num->A. x 1) (group_carrier(tate_module g p)))` THEN
  SUBGOAL_THEN
   `FINITE(S:(num->A)->bool) /\ S SUBSET group_carrier(tate_module g p) /\
    !u. u IN group_carrier(tate_module g p) ==> l((u:num->A) 1) IN S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[EXP_1];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:num->A. s IN S ==> s IN group_carrier(tate_module g p)`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?t':(num->A)->num->A.
      !u. u IN group_carrier(tate_module g p)
          ==> t' u IN group_carrier(tate_module g p) /\
              group_mul (tate_module g p) (l(u 1))
                (group_pow (tate_module g p) (t' u) p) = u`
  (X_CHOOSE_THEN `t':(num->A)->num->A` (LABEL_TAC "TP")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `u:num->A` THEN DISCH_TAC THEN
    USE_THEN "L" (MP_TAC o SPEC `(u:num->A) 1`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `group_mul (tate_module g p)
        (group_inv (tate_module g p) (l((u:num->A) 1))) u 1 = group_id g`
    ASSUME_TAC THENL
     [REWRITE_TAC[TATE_MODULE_MUL_ID; TATE_MODULE_INV] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "MEM" (MP_TAC o SPECL [`u:num->A`; `1`]) THEN
      ASM_SIMP_TAC[GROUP_MUL_LINV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `1`;
      `group_mul (tate_module g p)
         (group_inv (tate_module g p) (l((u:num->A) 1))) u`]
      TATE_MODULE_POW_DIVIDES) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; EXP_1] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:num->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `S:(num->A)->bool` THEN
  ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
  ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `t:num->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`t:num->A`; `\(z:num->A) (n:num). (t':(num->A)->num->A) z`]
    num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. (y:num->num->A) n IN group_carrier(tate_module g p)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\s:num->A. 0`;
    `\(h:(num->A)->num) (n:num) (s:num->A).
        h s + (if s = l((y:num->num->A) n 1) then p EXP n else 0)`]
    num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->(num->A)->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. group_mul (tate_module g p)
          (group_sum (tate_module g p) S
             (\s. group_pow (tate_module g p) s (c n s)))
          (group_pow (tate_module g p) ((y:num->num->A) n) (p EXP n)) = t`
  (LABEL_TAC "INV") THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_0; EXP; GROUP_SUM_ID; GROUP_POW_1;
                   GROUP_MUL_LID];
      X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "IH")] THEN
    ABBREV_TAC `d = (l:A->num->A)((y:num->num->A) n 1)` THEN
    SUBGOAL_THEN `(d:num->A) IN S` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(d:num->A) IN group_carrier(tate_module g p)` ASSUME_TAC
    THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(t':(num->A)->num->A) (y(n:num)) IN
                  group_carrier(tate_module g p)` ASSUME_TAC
    THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (tate_module g p) ((y:num->num->A) n) (p EXP n) =
      group_mul (tate_module g p) (group_pow (tate_module g p) d (p EXP n))
        (group_pow (tate_module g p) (y(SUC n)) (p EXP SUC n))`
    (LABEL_TAC "YD") THENL
     [USE_THEN "TP" (MP_TAC o SPEC `(y:num->num->A) n`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_POW_POW; EXP];
      ALL_TAC] THEN
    USE_THEN "IH" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    SUBGOAL_THEN
     `group_sum (tate_module g p) S
        (\s. group_pow (tate_module g p) s (c (SUC n) s)) =
      group_mul (tate_module g p)
        (group_sum (tate_module g p) S
           (\s. group_pow (tate_module g p) s (c n s)))
        (group_pow (tate_module g p) (d:num->A) (p EXP n))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `group_sum (tate_module g p) S
          (\s. group_mul (tate_module g p)
                 (group_pow (tate_module g p) s (c n s))
                 (if (s:num->A) = d
                  then group_pow (tate_module g p) d (p EXP n)
                  else group_id (tate_module g p)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `s:num->A` THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(s:num->A) IN group_carrier(tate_module g p)`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_POW_ADD] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[GROUP_POW_0; GROUP_MUL_RID; GROUP_POW];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`tate_module (g:A group) p`; `S:(num->A)->bool`;
        `\s:num->A. group_pow (tate_module g p) s (c (n:num) s)`;
        `\s:num->A. if s = d then group_pow (tate_module g p) d (p EXP n)
                    else group_id (tate_module g p)`]
        ABELIAN_GROUP_SUM_MUL) THEN
      ASM_SIMP_TAC[FINITE_RESTRICT] THEN ANTS_TAC THENL
       [X_GEN_TAC `s:num->A` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_POW; GROUP_ID];
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN
      MP_TAC(ISPECL [`tate_module (g:A group) p`; `S:(num->A)->bool`;
        `{d:num->A}`;
        `\s:num->A. if s = d then group_pow (tate_module g p) d (p EXP n)
                    else group_id (tate_module g p)`] GROUP_SUM_SUPERSET) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[SING_SUBSET; IN_SING]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[GROUP_SUM_SING; GROUP_POW];
      ALL_TAC] THEN
    USE_THEN "YD" (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_SUM; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?L:(num->A)->num->int->bool.
      !s. L s IN ring_carrier(padic_integer_ring p) /\
          !n. padic_appr p n (L s) = c n s MOD (p EXP n)`
  (X_CHOOSE_THEN `L:(num->A)->num->int->bool` (LABEL_TAC "LIM")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `s:num->A` THEN
    MATCH_MP_TAC PADIC_OF_APPR THEN
    ASM_SIMP_TAC[MOD_LT_EQ; EXP_EQ_0; CONG_RMOD] THEN
    X_GEN_TAC `n:num` THEN MATCH_MP_TAC CONG_TRANS THEN
    EXISTS_TAC `(c:num->(num->A)->num) (SUC n) s` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `p EXP SUC n` THEN
      REWRITE_TAC[CONG_LMOD; CONG_REFL] THEN REWRITE_TAC[EXP] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL];
      COND_CASES_TAC THEN
      REWRITE_TAC[ADD_CLAUSES; CONG_REFL] THEN
      REWRITE_TAC[NUMBER_RULE `!x n:num. (x + n == x) (mod n)`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t = group_sum (tate_module g p) S
          (\s. tate_module_smul g p ((L:(num->A)->num->int->bool) s) s)`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN
    MP_TAC(ISPECL [`padic_integer_ring p`;
      `(tate_module (g:A group) p,tate_module_smul g p)`;
      `S:(num->A)->bool`] SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:num->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "LIM" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
  SUBGOAL_THEN
   `!s:num->A. s IN S
      ==> tate_module_smul g p ((L:(num->A)->num->int->bool) s) s m =
          group_pow (tate_module g p) s (c m s) m`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:num->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:num->A) IN group_carrier(tate_module g p)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "MEM" (MP_TAC o SPECL [`s:num->A`; `m:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "LIM" (MP_TAC o SPEC `s:num->A`) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[tate_module_smul; TATE_MODULE_POW] THEN
    USE_THEN "PM" MATCH_MP_TAC THEN EXISTS_TAC `p EXP m` THEN
    ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL];
    ALL_TAC] THEN
  USE_THEN "INV" (MP_TAC o C AP_THM `m:num` o SPEC `m:num`) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[TATE_MODULE_MUL_ID] THEN
  SUBGOAL_THEN
   `group_pow (tate_module g p) ((y:num->num->A) m) (p EXP m) m =
    group_id g`
  SUBST1_TAC THENL
   [REWRITE_TAC[TATE_MODULE_POW] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (tate_module (g:A group) p) (S:(num->A)->bool)
      (\s. group_pow (tate_module g p) s ((c:num->(num->A)->num) m s)) m IN
    group_carrier g`
  ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_SUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID] THEN
  USE_THEN "COMP" (fun th ->
    MP_TAC(ISPECL [`S:(num->A)->bool`;
      `\s:num->A. group_pow (tate_module g p) s (c (m:num) s)`;
      `m:num`] th) THEN
    MP_TAC(ISPECL [`S:(num->A)->bool`;
      `\s:num->A. tate_module_smul g p ((L:(num->A)->num->int->bool) s) s`;
      `m:num`] th)) THEN
  ASM_SIMP_TAC[GROUP_POW; TATE_MODULE_SMUL] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main statement: finitely generated and free with a finite basis.      *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_FINITE_FREE = prove
 (`!(g:A group) p.
     abelian_group g /\ prime p /\
     FINITE {v | v IN group_carrier g /\ group_pow g v p = group_id g}
     ==> finitely_generated_module (padic_integer_ring p)
           (tate_module g p,tate_module_smul g p) /\
         ?b. FINITE b /\
             module_basis (padic_integer_ring p)
               (tate_module g p,tate_module_smul g p) b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`]
    FINITELY_GENERATED_TATE_MODULE_FINITE_TORSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PID_TORSION_FREE_FREE THEN
  ASM_SIMP_TAC[MODULE_PADIC_TATE_MODULE; TATE_MODULE_PADIC_TORSION_FREE] THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
  ASM_SIMP_TAC[DVR]);;

the_interface := tatemodulefree_saved_interface;;
