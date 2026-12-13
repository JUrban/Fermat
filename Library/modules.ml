(* ========================================================================= *)
(* Modules over commutative rings.                                           *)
(*                                                                           *)
(* Modules over a commutative ring r, represented as pairs (G,e): G is an    *)
(* abelian group whose group operation is the module addition, and e a x is  *)
(* the scalar multiple of x IN group_carrier G by a IN ring_carrier r. The   *)
(* predicate is module r (G,e); constructions return pairs, and all of       *)
(* Library/grouptheory.ml applies directly to the underlying groups.         *)
(*                                                                           *)
(* Submodules, spans and quotient modules; homomorphisms, kernels, images    *)
(* and isomorphisms, with the three isomorphism theorems                     *)
(* (FIRST_MODULE_ISOMORPHISM_THEOREM and its companions) and the             *)
(* correspondence theorem (QUOTIENT_MODULE_SUBMODULE_CORRESPONDENCE);        *)
(* products, direct sums and free modules with their universal properties;   *)
(* the module Hom_r(M,N); exact sequences; cyclic modules; linear            *)
(* independence and bases (MODULE_ISOMORPHISM_FREE_MODULE_BASIS); Noetherian *)
(* modules (NOETHERIAN_MODULE_EQ_ACC); the determinant trick and Nakayama's  *)
(* lemma (MODULE_DETERMINANT_TRICK, MODULE_NAKAYAMA); torsion; change of     *)
(* rings and M/jM as a module over r/j.                                      *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* Modules over a commutative ring r, represented as pairs (G,e): G is an    *)
(* abelian group whose group operation is the module addition, and e a x is  *)
(* the scalar multiple of x IN group_carrier G by a IN ring_carrier r. The   *)
(* predicate is module r (G,e); constructions return pairs, and all of       *)
(* grouptheory.ml applies directly to the underlying groups.                 *)
(*                                                                           *)
(* Basic lemmas whose left-hand sides do not mention r and G are stated as   *)
(* module r (G,e) ==> !a x. ..., like GROUP_HOMOMORPHISM_MUL, so that        *)
(* MATCH_MP with the module hypothesis gives rewrites usable by SIMP_TAC.    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The module predicate. A module over r is a pair (G,e) of an abelian group *)
(* G, whose group operation is the module addition, and a scalar action e.   *)
(* The OCaml binding is module_def since "module" is an OCaml keyword.       *)
(* ------------------------------------------------------------------------- *)

let module_def = new_definition
 `module (r:A ring) (G:B group,e:A->B->B) <=>
        abelian_group G /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> e a x IN group_carrier G) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier G /\ y IN group_carrier G
                 ==> e a (group_mul G x y) = group_mul G (e a x) (e a y)) /\
        (!a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                 x IN group_carrier G
                 ==> e (ring_add r a b) x = group_mul G (e a x) (e b x)) /\
        (!a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                 x IN group_carrier G
                 ==> e (ring_mul r a b) x = e a (e b x)) /\
        (!x. x IN group_carrier G ==> e (ring_1 r) x = x)`;;

let MODULE_IMP_ABELIAN_GROUP = prove
 (`!r (G:B group) (e:A->B->B). module r (G,e) ==> abelian_group G`,
  SIMP_TAC[module_def]);;

(* ------------------------------------------------------------------------- *)
(* Basic algebra. As with GROUP_HOMOMORPHISM_MUL, the module hypothesis is   *)
(* separated out so that MATCH_MP with it gives rewrites usable by SIMP_TAC  *)
(* (r and G do not in general occur in the left-hand sides). The _GEN forms  *)
(* at the end are for an arbitrary pair M.                                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier G
                  ==> e a x IN group_carrier G`,
  SIMP_TAC[module_def]);;

let MODULE_SMUL_MUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x y. a IN ring_carrier r /\
                    x IN group_carrier G /\ y IN group_carrier G
                    ==> e a (group_mul G x y) = group_mul G (e a x) (e a y)`,
  SIMP_TAC[module_def]);;

let MODULE_ADD_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN group_carrier G
                    ==> e (ring_add r a b) x = group_mul G (e a x) (e b x)`,
  SIMP_TAC[module_def]);;

let MODULE_MUL_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN group_carrier G
                    ==> e (ring_mul r a b) x = e a (e b x)`,
  SIMP_TAC[module_def]);;

let MODULE_1_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e) ==> !x. x IN group_carrier G ==> e (ring_1 r) x = x`,
  SIMP_TAC[module_def]);;

let MODULE_0_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !x. x IN group_carrier G ==> e (ring_0 r) x = group_id G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_LID_UNIQUE THEN
  EXISTS_TAC `(e:A->B->B) (ring_0 r) x` THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_ADD_SMUL th);
                 RING_0; RING_ADD_LZERO]));;

let MODULE_SMUL_ID = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a. a IN ring_carrier r ==> e a (group_id G) = group_id G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_LID_UNIQUE THEN
  EXISTS_TAC `(e:A->B->B) a (group_id G)` THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_SMUL_MUL th);
                 GROUP_ID; GROUP_MUL_LID]));;

let MODULE_NEG_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier G
                  ==> e (ring_neg r a) x = group_inv G (e a x)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_ADD_SMUL th);
                 MATCH_MP MODULE_0_SMUL th; RING_NEG; RING_ADD_LNEG]));;

let MODULE_SMUL_INV = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier G
                  ==> e a (group_inv G x) = group_inv G (e a x)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_SMUL_MUL th);
                 MATCH_MP MODULE_SMUL_ID th; GROUP_INV; GROUP_MUL_LINV]));;

let MODULE_SUB_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN group_carrier G
                    ==> e (ring_sub r a b) x = group_div G (e a x) (e b x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub; group_div] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_NEG_SMUL th;
                 RING_NEG]));;

let MODULE_SMUL_DIV = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x y. a IN ring_carrier r /\
                    x IN group_carrier G /\ y IN group_carrier G
                    ==> e a (group_div G x y) = group_div G (e a x) (e a y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL th; MATCH_MP MODULE_SMUL_INV th;
                 GROUP_INV]));;

let GROUP_HOMOMORPHISM_MODULE_SMUL = prove
 (`!r G (e:A->B->B) a.
        module r (G,e) /\ a IN ring_carrier r
        ==> group_homomorphism (G,G) (e a)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_SMUL_MUL th]));;

let GROUP_ISOMORPHISM_MODULE_SMUL_UNIT = prove
 (`!r G (e:A->B->B) u.
        module r (G,e) /\ ring_unit r u ==> group_isomorphism (G,G) (e u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_isomorphism] THEN
  EXISTS_TAC `(e:A->B->B) (ring_inv r u)` THEN
  REWRITE_TAC[group_isomorphisms] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ ring_inv r u IN ring_carrier r /\
    ring_mul r (ring_inv r u) u = ring_1 r /\
    ring_mul r u (ring_inv r u) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit; RING_INV; RING_MUL_LINV; RING_MUL_RINV];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_def]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r (ring_inv r u) u) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r u (ring_inv r u)) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]]);;

let GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT = prove
 (`!r G (e:A->B->B) x.
        module r (G,e) /\ x IN group_carrier G
        ==> group_homomorphism (ring_additive_group r,G) (\a. e a x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              RING_ADDITIVE_GROUP] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_ADD_SMUL th]));;

let MODULE_SMUL_SMUL_SYM = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN group_carrier G
                    ==> e a (e b x) = e b (e a x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[RING_MUL_SYM]);;

let MODULE_SMUL_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                  ==> SND M a x IN group_carrier(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_SMUL]);;

let MODULE_SMUL_MUL_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !a x y. a IN ring_carrier r /\
                    x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                    ==> SND M a (group_mul (FST M) x y) =
                        group_mul (FST M) (SND M a x) (SND M a y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_SMUL_MUL]);;

let MODULE_MUL_SMUL_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN group_carrier(FST M)
                    ==> SND M (ring_mul r a b) x = SND M a (SND M b x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_MUL_SMUL]);;

let MODULE_1_SMUL_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !x. x IN group_carrier(FST M) ==> SND M (ring_1 r) x = x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_1_SMUL]);;

(* ------------------------------------------------------------------------- *)
(* The module predicate only depends on e on scalars and vectors in the      *)
(* carriers; powers and integer multiples; finite sums of scalars, sums of   *)
(* (c z + d z) z, and iterates of the action of a scalar.                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_EQ = prove
 (`!r G (e:A->B->B) e'.
        (!a x. a IN ring_carrier r /\ x IN group_carrier G ==> e a x = e' a x)
        ==> (module r (G,e) <=> module r (G,e'))`,
  SUBGOAL_THEN
   `!r G (e:A->B->B) e'.
        (!a x. a IN ring_carrier r /\ x IN group_carrier G ==> e' a x = e a x)
        ==> module r (G,e) ==> module r (G,e')`
   (fun th -> MESON_TAC[th]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[module_def] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; RING_ADD; RING_MUL; RING_1]);;

let MODULE_SMUL_POW = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x n. a IN ring_carrier r /\ x IN group_carrier G
                    ==> e a (group_pow G x n) = group_pow G (e a x) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `a:A`]
        GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]));;

let MODULE_SMUL_ZPOW = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x n. a IN ring_carrier r /\ x IN group_carrier G
                    ==> e a (group_zpow G x n) = group_zpow G (e a x) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `a:A`]
        GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]));;

let MODULE_OF_NUM_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !n x. x IN group_carrier G
                  ==> e (ring_of_num r n) x = group_pow G x n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [FIRST_ASSUM(fun th ->
      SIMP_TAC[ring_of_num; group_pow; MATCH_MP MODULE_0_SMUL th]);
    REWRITE_TAC[ring_of_num; ADD1] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_1_SMUL th;
                   RING_OF_NUM; RING_1; GROUP_POW_ADD; GROUP_POW_1])]);;

let MODULE_GROUP_POW_RING_CHAR = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> group_pow (FST M) x (ring_char r) = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`ring_char(r:A ring)`; `x:B`]
    (MATCH_MP MODULE_OF_NUM_SMUL
      (ASSUME `module (r:A ring) (G:B group,e:A->B->B)`))) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_CHAR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
    (ASSUME `module (r:A ring) (G:B group,e:A->B->B)`)) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_OF_INT_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !n x. x IN group_carrier G
                  ==> e (ring_of_int r n) x = group_zpow G x n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_CASES; GROUP_ZPOW_POW] THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP MODULE_NEG_SMUL th; MATCH_MP MODULE_OF_NUM_SMUL th;
             RING_OF_NUM]));;

let MODULE_RING_SUM_SMUL = prove
 (`!r G (e:A->B->B) k (f:K->A) x.
        module r (G,e) /\ FINITE k /\
        (!i. i IN k ==> f i IN ring_carrier r) /\ x IN group_carrier G
        ==> e (ring_sum r k f) x = group_sum G k (\i. e (f i) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p ==> q ==> r ==> s <=> r ==> p ==> q ==> s`] THEN
  DISCH_TAC THEN SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; GROUP_SUM_EQ_ID; NOT_IN_EMPTY] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_0_SMUL th]);
    MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_SUM;
      ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT;
      MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_ADD_SMUL th])]);;

let MODULE_GROUP_SUM_SMUL_ADD = prove
 (`!r G (e:A->B->B) s c d.
        module r (G,e) /\ FINITE s /\ s SUBSET group_carrier G /\
        (!z. z IN s ==> c z IN ring_carrier r /\ d z IN ring_carrier r)
        ==> group_sum G s (\z. e (ring_add r (c z) (d z)) z) =
            group_mul G (group_sum G s (\z. e (c z) z))
                        (group_sum G s (\z. e (d z) z))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G s (\z. group_mul G ((e:A->B->B) (c z) z) (e (d z) z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SMT_TAC[MODULE_ADD_SMUL; SUBSET];
    MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP; MODULE_SMUL; SUBSET]]);;

let MODULE_ITER_SMUL = prove
 (`!r G (e:A->B->B) a x.
        module r (G,e) /\ a IN ring_carrier r /\ x IN group_carrier G
        ==> !n. ITER n (e a) x = e (ring_pow r a n) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITER; ring_pow] THENL
   [ASM_MESON_TAC[MODULE_1_SMUL];
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; RING_POW])]);;

(* ------------------------------------------------------------------------- *)
(* Abelian groups are exactly the modules over the integers, with integer    *)
(* powers as the only possible scalar multiplication. A module over the      *)
(* integers killed by n is, with the same scalars, a module over             *)
(* integer_mod_ring n (MODULE_INTEGER_MOD_RING_KILLED).                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_INTEGER_RING_ZPOW = prove
 (`!G:B group.
        abelian_group G ==> module integer_ring (G,\n x. group_zpow G x n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_def; INTEGER_RING; IN_UNIV] THEN
  ASM_SIMP_TAC[GROUP_ZPOW; GROUP_ZPOW_ADD; ABELIAN_GROUP_MUL_ZPOW;
               GROUP_ZPOW_1] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [INT_MUL_SYM] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL]);;

let MODULE_INTEGER_RING_UNIQUE = prove
 (`!G (e:int->B->B).
        module integer_ring (G,e)
        ==> !n x. x IN group_carrier G ==> e n x = group_zpow G x n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:int`; `x:B`] o
              MATCH_MP MODULE_OF_INT_SMUL) THEN
  ASM_REWRITE_TAC[INTEGER_RING_OF_INT; I_THM]);;

let MODULE_INTEGER_RING = prove
 (`!G (e:int->B->B).
        module integer_ring (G,e) <=>
        abelian_group G /\
        !n x. x IN group_carrier G ==> e n x = group_zpow G x n`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[MODULE_IMP_ABELIAN_GROUP; MODULE_INTEGER_RING_UNIQUE];
    STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `G:B group`; `e:int->B->B`;
                   `\n x. group_zpow (G:B group) x n`] MODULE_EQ) THEN
    ASM_SIMP_TAC[MODULE_INTEGER_RING_ZPOW]]);;

let MODULE_INTEGER_MOD_RING_KILLED = prove
 (`!n (M:B group#(int->B->B)).
        module integer_ring M /\
        (!x. x IN group_carrier(FST M) ==> SND M (&n) x = group_id(FST M))
        ==> module (integer_mod_ring n) M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `G:B group`; `e:int->B->B`] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_SIMP_TAC[INTEGER_MOD_RING_TRIVIAL] THEN
  REWRITE_TAC[MODULE_INTEGER_RING] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c x. x IN group_carrier G
          ==> group_zpow G x (c rem &n) = group_zpow (G:B group) x c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
     [GSYM(SPECL [`c:int`; `&n:int`] INT_DIVISION_SIMP)] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [INT_MUL_SYM] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      can (find_term ((=) `group_id(G:B group)`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ID; GROUP_ZPOW; GROUP_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[module_def; INTEGER_MOD_RING_CLAUSES] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW_ADD;
               GROUP_ZPOW_1] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [INT_MUL_SYM] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* A ring as a module over itself, and an algebra l as a module over k via   *)
(* a ring homomorphism h, in the setting of ring_span (k,l) h. The           *)
(* components of ring_module r are the additive group of r and ring_mul r    *)
(* (RING_MODULE_FST_SND); for the integers they are integer_group and        *)
(* integer powers (RING_MODULE_INTEGER_RING). The algebra module of the      *)
(* identity is ring_module r (ALGEBRA_MODULE_ID). The ring integer_mod_ring  *)
(* n is a module over the integers                                           *)
(* (MODULE_INTEGER_RING_RING_MODULE_INTEGER_MOD_RING).                       *)
(* ------------------------------------------------------------------------- *)

let ring_module = new_definition
 `ring_module (r:A ring) = (ring_additive_group r,ring_mul r)`;;

let MODULE_RING_MODULE = prove
 (`!r:A ring. module r (ring_module r)`,
  REWRITE_TAC[ring_module; module_def; ABELIAN_RING_ADDITIVE_GROUP;
              RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_ADD_RDISTRIB; RING_MUL_ASSOC;
           RING_MUL_LID]);;

let RING_MODULE_FST_SND = prove
 (`!r:A ring. FST(ring_module r) = ring_additive_group r /\
              SND(ring_module r) = ring_mul r`,
  REWRITE_TAC[ring_module]);;

let RING_MODULE_INTEGER_RING = prove
 (`ring_module integer_ring =
   (integer_group,\n x. group_zpow integer_group x n)`,
  REWRITE_TAC[ring_module; PAIR_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; INTEGER_GROUP; INTEGER_RING];
    REWRITE_TAC[FUN_EQ_THM; GROUP_ZPOW_INTEGER_GROUP; INTEGER_RING]]);;

let algebra_module = new_definition
 `algebra_module (k:A ring,l:B ring) (h:A->B) =
        (ring_additive_group l,\a x. ring_mul l (h a) x)`;;

let MODULE_ALGEBRA_MODULE = prove
 (`!k l (h:A->B).
        ring_homomorphism(k,l) h ==> module k (algebra_module (k,l) h)`,
  REWRITE_TAC[ring_homomorphism; algebra_module; module_def;
              ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
              SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_ADD_RDISTRIB; RING_MUL_ASSOC;
           RING_MUL_LID]);;

let RING_MODULE_ALGEBRA_MODULE = prove
 (`!r:A ring. ring_module r = algebra_module (r,r) I`,
  REWRITE_TAC[ring_module; algebra_module; I_THM; ETA_AX]);;

let MODULE_RESTRICT_SCALARS = prove
 (`!r r' (h:A->C) G (e:C->B->B).
        ring_homomorphism(r,r') h /\ module r' (G,e)
        ==> module r (G,\a. e (h a))`,
  REWRITE_TAC[ring_homomorphism; module_def; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

let MODULE_INTEGER_RING_RING_MODULE_INTEGER_MOD_RING = prove
 (`!n. module integer_ring (ring_module(integer_mod_ring n))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `integer_mod_ring n`;
                 `ring_of_int(integer_mod_ring n)`;
                 `ring_additive_group(integer_mod_ring n)`;
                 `ring_mul(integer_mod_ring n)`] MODULE_RESTRICT_SCALARS) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
              RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[ring_module; PAIR_EQ; INTEGER_MOD_RING_CLAUSES; FUN_EQ_THM] THEN
  REPEAT GEN_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN REFL_TAC);;

let ALGEBRA_MODULE = prove
 (`!(r:A ring) (s:C ring) (h:A->C).
        FST(algebra_module (r,s) h) = ring_additive_group s /\
        SND(algebra_module (r,s) h) = (\a x. ring_mul s (h a) x)`,
  REWRITE_TAC[algebra_module]);;

let ALGEBRA_MODULE_ID = prove
 (`!r:A ring. algebra_module (r,r) (\x. x) = ring_module r`,
  REWRITE_TAC[algebra_module; ring_module; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* ASM_SIMP_TAC with the basic lemmas instantiated to each module r (G,e)    *)
(* assumption, for goals that involve more than one module. The instances    *)
(* are beta-reduced, since constructed modules have lambda-terms as e.       *)
(* ------------------------------------------------------------------------- *)

let MODULE_ASM_SIMP_TAC =
  let rules =
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL;
    MODULE_1_SMUL; MODULE_0_SMUL; MODULE_SMUL_ID; MODULE_NEG_SMUL;
    MODULE_SMUL_INV; MODULE_SUB_SMUL; MODULE_SMUL_DIV; MODULE_SMUL_POW;
    MODULE_SMUL_ZPOW; MODULE_OF_NUM_SMUL; MODULE_OF_INT_SMUL] in
  fun ths ->
    ASSUM_LIST(fun asl ->
      ASM_SIMP_TAC(ths @ flat(map (fun th ->
        mapfilter (BETA_RULE o C MATCH_MP th) rules) asl)));;

(* ------------------------------------------------------------------------- *)
(* A normalizer for identities in a module (G,e) taken from the assumptions: *)
(* scalar products are split into nested single scalars, which are sorted,   *)
(* and sums are put into AC normal form. Extra rewrites are given in ths.    *)
(* DEEP_ASM_SIMP_TAC ths is ASM_SIMP_TAC with side conditions simplified to  *)
(* depth 12 rather than 3.                                                   *)
(*                                                                           *)
(* Both use deep_ss, which is basic_ss without the satisfy prover. Since     *)
(* upstream commit 2828953, basic_ss instantiates variables of conditional   *)
(* rewrites that do not occur in the left-hand side from the context; at     *)
(* depth 12 that search can explode (one goal in representations.ml did not  *)
(* finish and grew the process to 27GB), and the proofs that use these       *)
(* tactics do not need it.                                                   *)
(* ------------------------------------------------------------------------- *)

let deep_ss =
  let drop_provers(Simpset(net,prover,_,rewmaker)) =
    Simpset(net,prover,[],rewmaker) in
  fun thl -> drop_provers(basic_ss thl);;

let MODULE_NORM_TAC =
  let rules =
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL;
    MODULE_1_SMUL; MODULE_0_SMUL; MODULE_SMUL_ID; MODULE_NEG_SMUL;
    MODULE_SMUL_INV; MODULE_SMUL_SMUL_SYM] in
  let split th =
    let r = rand(rator(concl th)) and m = rand(concl th) in
    r,mk_icomb(`FST:X#Y->X`,m),mk_icomb(`SND:X#Y->Y`,m) in
  let inst th rule =
    let r,fm,sm = split th in
    BETA_RULE(MATCH_MP
     (REWRITE_RULE[PAIR; FST; SND] (ISPECL [r; fm; sm] rule)) th) in
  let abel th =
    let r,fm,sm = split th in
    REWRITE_RULE[ABELIAN_GROUP_MUL_AC]
     (MATCH_MP (REWRITE_RULE[PAIR; FST; SND]
                 (ISPECL [r; fm; sm] MODULE_IMP_ABELIAN_GROUP)) th) in
  let is_module th =
    try fst(dest_const(fst(strip_comb(concl th)))) = "module"
    with Failure _ -> false in
  fun ths ->
    ASSUM_LIST(fun asl ->
      let masl = filter is_module asl in
      let mths = flat(map (fun th -> mapfilter (inst th) rules) masl)
      and aths = mapfilter abel masl in
      ASM (CONV_TAC o GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (deep_ss []) 12)
       (ths @ mths @ aths @
        [GROUP_MUL; GROUP_INV; GROUP_ID; RING_MUL; RING_ADD; RING_1;
         GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL_LINV; GROUP_MUL_RINV]));;

let DEEP_ASM_SIMP_TAC ths =
  ASM (CONV_TAC o GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (deep_ss []) 12) ths;;

(* ------------------------------------------------------------------------- *)
(* MODULE_DEEP_ASM_SIMP_TAC is MODULE_ASM_SIMP_TAC with DEEP_ASM_SIMP_TAC in *)
(* place of ASM_SIMP_TAC. GEN_MODULE_DEEP_ASM_SIMP_TAC rules also            *)
(* instantiates the given rules to the assumptions, such as the laws of      *)
(* derivations in kahler.ml; the instances are simplified with FST and SND,  *)
(* for rules stated for a module M rather than a pair (G,e).                 *)
(* ------------------------------------------------------------------------- *)

let GEN_MODULE_DEEP_ASM_SIMP_TAC =
  let mrules =
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL;
    MODULE_1_SMUL; MODULE_0_SMUL; MODULE_SMUL_ID; MODULE_NEG_SMUL;
    MODULE_SMUL_INV; MODULE_SUB_SMUL; MODULE_SMUL_DIV; MODULE_SMUL_POW;
    MODULE_SMUL_ZPOW; MODULE_OF_NUM_SMUL; MODULE_OF_INT_SMUL] in
  fun rules ths ->
    ASSUM_LIST(fun asl ->
      DEEP_ASM_SIMP_TAC(ths @ flat(map (fun th ->
        mapfilter (REWRITE_RULE[FST; SND] o BETA_RULE o C MATCH_MP th)
                  (mrules @ rules)) asl)));;

let MODULE_DEEP_ASM_SIMP_TAC = GEN_MODULE_DEEP_ASM_SIMP_TAC [];;

(* ------------------------------------------------------------------------- *)
(* Submodules, the span of a set, and the submodule it generates. For a      *)
(* submodule s, the submodule generated by s is s itself with the scalars of *)
(* M (SUBMODULE_GENERATED_OF_SUBMODULE), and the submodule generated by the  *)
(* whole carrier is M (SUBMODULE_GENERATED_CARRIER). For an algebra h: r ->  *)
(* s and a subring K of s containing the image of h, K is a submodule of the *)
(* algebra module (SUBRING_SUBMODULE_ALGEBRA_MODULE), and the submodule it   *)
(* generates is the algebra module of subring_generated s K                  *)
(* (ALGEBRA_MODULE_SUBRING_GENERATED).                                       *)
(* ------------------------------------------------------------------------- *)

let submodule = new_definition
 `submodule (r:A ring) (G:B group,e:A->B->B) s <=>
        s subgroup_of G /\
        !a x. a IN ring_carrier r /\ x IN s ==> e a x IN s`;;

let SUBMODULE_IMP_SUBGROUP = prove
 (`!r G (e:A->B->B) s. submodule r (G,e) s ==> s subgroup_of G`,
  SIMP_TAC[submodule]);;

let SUBMODULE_IMP_SUBSET = prove
 (`!r G (e:A->B->B) s. submodule r (G,e) s ==> s SUBSET group_carrier G`,
  SIMP_TAC[submodule; SUBGROUP_OF_IMP_SUBSET]);;

let SUBMODULE_GEN = prove
 (`!r (M:B group#(A->B->B)) s.
        submodule r M s <=>
        s subgroup_of FST M /\
        !a x. a IN ring_carrier r /\ x IN s ==> SND M a x IN s`,
  REWRITE_TAC[FORALL_PAIR_THM; submodule; FST; SND]);;

let MODULE_SUBMODULE = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) /\ submodule r (G,e) s
        ==> module r (subgroup_generated G s,e)`,
  REWRITE_TAC[module_def; submodule] THEN
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
              MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED]);;

let SUBMODULE_CARRIER = prove
 (`!r G (e:A->B->B). module r (G,e) ==> submodule r (G,e) (group_carrier G)`,
  SIMP_TAC[submodule; CARRIER_SUBGROUP_OF; module_def]);;

let SUBMODULE_TRIVIAL = prove
 (`!r G (e:A->B->B). module r (G,e) ==> submodule r (G,e) {group_id G}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[submodule; TRIVIAL_SUBGROUP_OF; IN_SING] THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP MODULE_SMUL_ID th]));;

let SUBMODULE_INTER = prove
 (`!r (M:B group#(A->B->B)) s t.
        submodule r M s /\ submodule r M t
        ==> submodule r M (s INTER t)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SIMP_TAC[submodule; SUBGROUP_OF_INTER; IN_INTER]);;

let SUBMODULE_INTERS = prove
 (`!r (M:B group#(A->B->B)) u.
        (!s. s IN u ==> submodule r M s) /\ ~(u = {})
        ==> submodule r M (INTERS u)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[submodule; IN_INTERS] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTERS THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let SUBMODULE_RING_MODULE = prove
 (`!r j:A->bool. submodule r (ring_module r) j <=> ring_ideal r j`,
  REWRITE_TAC[ring_module; submodule; ring_ideal; subgroup_of;
              RING_ADDITIVE_GROUP] THEN
  MESON_TAC[]);;

let CARRIER_SUBGROUP_GENERATED_RING_IDEAL = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> group_carrier(subgroup_generated (ring_additive_group r) j) = j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `j:A->bool`] SUBMODULE_IMP_SUBGROUP) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM ring_module; SUBMODULE_RING_MODULE]);;

let module_span = new_definition
 `module_span (r:A ring) (G:B group,e:A->B->B) s =
        INTERS {t | submodule r (G,e) t /\
                    (group_carrier G INTER s) SUBSET t}`;;

let SUBMODULE_MODULE_SPAN = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M ==> submodule r M (module_span r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_span] THEN
  MATCH_MP_TAC SUBMODULE_INTERS THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY] THEN
  CONJ_TAC THENL [SIMP_TAC[]; EXISTS_TAC `group_carrier G:B->bool`] THEN
  ASM_SIMP_TAC[SUBMODULE_CARRIER; INTER_SUBSET]);;

let MODULE_SPAN_SUBSET = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) ==> module_span r (G,e) s SUBSET group_carrier G`,
  MESON_TAC[SUBMODULE_MODULE_SPAN; SUBMODULE_IMP_SUBSET]);;

let MODULE_SPAN_SUPERSET_GEN = prove
 (`!r G (e:A->B->B) s.
        group_carrier G INTER s SUBSET module_span r (G,e) s`,
  REWRITE_TAC[module_span; SUBSET_INTERS; IN_ELIM_THM] THEN SIMP_TAC[]);;

let MODULE_SPAN_SUPERSET = prove
 (`!r G (e:A->B->B) s.
        s SUBSET group_carrier G ==> s SUBSET module_span r (G,e) s`,
  MESON_TAC[MODULE_SPAN_SUPERSET_GEN;
            SET_RULE `(s:B->bool) SUBSET t ==> t INTER s = s`]);;

let IN_MODULE_SPAN_SUPERSET = prove
 (`!r G (e:A->B->B) s x.
        s SUBSET group_carrier G /\ x IN s ==> x IN module_span r (G,e) s`,
  MESON_TAC[MODULE_SPAN_SUPERSET; SUBSET]);;

let MODULE_SPAN_MINIMAL = prove
 (`!r G (e:A->B->B) s t.
        submodule r (G,e) t /\ group_carrier G INTER s SUBSET t
        ==> module_span r (G,e) s SUBSET t`,
  REWRITE_TAC[module_span; SUBSET; IN_INTERS; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let MODULE_SPAN_MONO = prove
 (`!r (M:B group#(A->B->B)) s t.
        s SUBSET t ==> module_span r M s SUBSET module_span r M t`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_span; SUBSET; IN_INTERS; IN_ELIM_THM; IN_INTER] THEN
  MESON_TAC[]);;

let MODULE_SPAN_EQ_SELF = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M
        ==> (module_span r M s = s <=> submodule r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_SPAN];
    DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
      ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]]]);;

let MODULE_SPAN_SPAN = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M
        ==> module_span r M (module_span r M s) =
            module_span r M s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SIMP_TAC[MODULE_SPAN_EQ_SELF; SUBMODULE_MODULE_SPAN]);;

let MODULE_SPAN_SING = prove
 (`!r G (e:A->B->B) x.
        module r (G,e) /\ x IN group_carrier G
        ==> module_span r (G,e) {x} = {e a x | a IN ring_carrier r}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN REWRITE_TAC[submodule] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_additive_group r:A group`; `G:B group`;
                     `\a. (e:A->B->B) a x`] SUBGROUP_GROUP_IMAGE) THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT; group_image;
                   RING_ADDITIVE_GROUP; SIMPLE_IMAGE];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_mul r a b:A` THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; RING_MUL]);
      ASM_SIMP_TAC[SET_RULE `(x:B) IN s ==> s INTER {x} = {x}`; SING_SUBSET;
                   IN_ELIM_THM] THEN
      EXISTS_TAC `ring_1 r:A` THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th; RING_1])];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `{x:B}`]
                  SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[GSYM SING_SUBSET] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[SING_SUBSET]]);;

let submodule_generated = new_definition
 `submodule_generated (r:A ring) (G:B group,e:A->B->B) s =
        subgroup_generated G (module_span r (G,e) s),e`;;

let MODULE_SUBMODULE_GENERATED = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M ==> module r (submodule_generated r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SIMP_TAC[submodule_generated; MODULE_SUBMODULE; SUBMODULE_MODULE_SPAN]);;

let CARRIER_SUBMODULE_GENERATED = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M
        ==> group_carrier(FST(submodule_generated r M s)) =
            module_span r M s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[submodule_generated] THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  ASM_MESON_TAC[SUBMODULE_MODULE_SPAN; SUBMODULE_IMP_SUBGROUP]);;

let SUBMODULE_GENERATED = prove
 (`!r (M:B group#(A->B->B)) s.
        group_id(FST(submodule_generated r M s)) = group_id(FST M) /\
        group_inv(FST(submodule_generated r M s)) = group_inv(FST M) /\
        group_mul(FST(submodule_generated r M s)) = group_mul(FST M) /\
        SND(submodule_generated r M s) = SND M`,
  REWRITE_TAC[FORALL_PAIR_THM; submodule_generated; FST; SND;
              CONJUNCT2 SUBGROUP_GENERATED]);;

let SUBMODULE_GENERATED_OF_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M /\ submodule r M s
        ==> submodule_generated r M s = (subgroup_generated (FST M) s,SND M)`,
  REWRITE_TAC[FORALL_PAIR_THM; submodule_generated; FST; SND] THEN
  MESON_TAC[MODULE_SPAN_EQ_SELF]);;

let SUBMODULE_GENERATED_CARRIER = prove
 (`!r (M:B group#(A->B->B)).
        module r M ==> submodule_generated r M (group_carrier(FST M)) = M`,
  REWRITE_TAC[FORALL_PAIR_THM; submodule_generated; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module_span (r:A ring) (G,e:A->B->B) (group_carrier G) =
                group_carrier (G:B group)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF; SUBMODULE_CARRIER];
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]]);;

let SUBRING_SUBMODULE_ALGEBRA_MODULE = prove
 (`!r s (h:A->B) K.
        ring_homomorphism(r,s) h /\ K subring_of s /\
        (!a. a IN ring_carrier r ==> h a IN K)
        ==> submodule r (algebra_module (r,s) h) K`,
  REWRITE_TAC[algebra_module; submodule; subgroup_of; RING_ADDITIVE_GROUP;
              subring_of] THEN
  SIMP_TAC[]);;

let ALGEBRA_MODULE_SUBRING_GENERATED = prove
 (`!r s (h:A->B) K.
        ring_homomorphism(r,s) h /\ K subring_of s /\
        (!a. a IN ring_carrier r ==> h a IN K)
        ==> algebra_module (r,subring_generated s K) h =
            submodule_generated r (algebra_module (r,s) h) K`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `K:B->bool`]
    SUBRING_SUBMODULE_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module_span r (algebra_module (r,s) (h:A->B)) K = K`
    MP_TAC THENL
   [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF; MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  REWRITE_TAC[algebra_module; submodule_generated] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBRING_IMP_SUBGROUP_ADDITIVE] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBRING_GENERATED; RING_ADDITIVE_GROUP];
    REWRITE_TAC[SUBRING_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* Quotient modules. The underlying group is quotient_group G n, whose       *)
(* elements are the right cosets of n; the scalar action has a choice-free   *)
(* definition, and sends the coset of x to the coset of e a x. M/n is        *)
(* trivial iff n is all of M; congruence modulo n is compatible with the     *)
(* scalars, and a is a zero divisor on M/n iff a z IN n for some z outside n *)
(* (QUOTIENT_MODULE_ZERO_DIVISOR). So if a x IN n implies x IN n, then a     *)
(* kills no nonzero element of M/n (QUOTIENT_MODULE_SMUL_EQ_ID).             *)
(* ------------------------------------------------------------------------- *)

let quotient_module = new_definition
 `quotient_module (G:B group,e:A->B->B) n =
        quotient_group G n,(\a c. group_setmul G n (IMAGE (e a) c))`;;

let QUOTIENT_MODULE_SMUL = prove
 (`!r G (e:A->B->B) n.
        module r (G,e) /\ submodule r (G,e) n
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier G
                  ==> group_setmul G n (IMAGE (e a) (right_coset G n x)) =
                      right_coset G n (e a x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_NONEMPTY) THEN
  SUBGOAL_THEN
   `IMAGE ((e:A->B->B) a) (right_coset G n x) =
    right_coset G (IMAGE (e a) n) (e a x)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `!y. y IN n
          ==> (e:A->B->B) a (group_mul G y x) = group_mul G (e a y) (e a x)`
    MP_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL th]);
      REWRITE_TAC[right_coset; group_setmul] THEN SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[right_coset] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SETMUL_ASSOC o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_SING] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `IMAGE ((e:A->B->B) a) n`]
                GROUP_SETMUL_RSUBSET_EQ) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMAGE_EQ_EMPTY] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]));;

let MODULE_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> module r (quotient_module M n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module; module_def] THEN
  ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; QUOTIENT_GROUP; SIMPLE_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; ETA_AX] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_SMUL_MUL th;
                 MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_MUL_SMUL th;
                 MATCH_MP MODULE_1_SMUL th; GROUP_SETMUL_RIGHT_COSET;
                 GROUP_MUL; FUN_IN_IMAGE; RING_ADD; RING_MUL; RING_1]));;

let QUOTIENT_MODULE_ALT = prove
 (`!(M:B group#(A->B->B)) n.
        quotient_module M n =
        quotient_group (FST M) n,
        (\a c. group_setmul (FST M) n (IMAGE (SND M a) c))`,
  REWRITE_TAC[FORALL_PAIR_THM; quotient_module]);;

let QUOTIENT_MODULE_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> (group_carrier(FST(quotient_module M n)) =
             {group_id(FST(quotient_module M n))} <=>
             n = group_carrier(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[quotient_module; FST; QUOTIENT_GROUP] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_SING; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `right_coset G n (y:B)`) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]];
    DISCH_THEN SUBST_ALL_TAC THEN X_GEN_TAC `z:B->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; CARRIER_SUBGROUP_OF];
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `group_id G:B` THEN
      CONV_TAC(RAND_CONV SYM_CONV) THEN
      ASM_SIMP_TAC[GROUP_ID; RIGHT_COSET_EQ_SUBGROUP; CARRIER_SUBGROUP_OF]]]);;

let RIGHT_COSET_SMUL_CONG = prove
 (`!r G (e:A->B->B) n a x y.
        module r (G,e) /\ submodule r (G,e) n /\ a IN ring_carrier r /\
        x IN group_carrier G /\ y IN group_carrier G /\
        right_coset G n x = right_coset G n y
        ==> right_coset G n (e a x) = right_coset G n (e a y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  UNDISCH_TAC `right_coset G n (x:B) = right_coset G n y` THEN
  MODULE_ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) a (group_div G x y) IN n` MP_TAC THENL
   [ASM_SMT_TAC[submodule]; MODULE_ASM_SIMP_TAC[]]);;

let QUOTIENT_MODULE_ZERO_DIVISOR = prove
 (`!r G (e:A->B->B) n a.
        module r (G,e) /\ submodule r (G,e) n /\ a IN ring_carrier r
        ==> ((?x. x IN group_carrier(FST(quotient_module (G,e) n)) /\
                  ~(x = group_id(FST(quotient_module (G,e) n))) /\
                  SND(quotient_module (G,e) n) a x =
                  group_id(FST(quotient_module (G,e) n))) <=>
             (?z. z IN group_carrier G /\ ~(z IN n) /\ e a z IN n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; EXISTS_IN_GSPEC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `~(right_coset G n (z:B) = n)` THEN
    UNDISCH_TAC
     `group_setmul G n (IMAGE ((e:A->B->B) a) (right_coset G n z)) = n`;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MODULE_ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]);;

let QUOTIENT_MODULE_SMUL_EQ_ID = prove
 (`!r (V:B group#(A->B->B)) t a.
        module r V /\ submodule r V t /\ a IN ring_carrier r /\
        (!x. x IN group_carrier(FST V) /\ SND V a x IN t ==> x IN t)
        ==> !z. z IN group_carrier(FST(quotient_module V t)) /\
                SND(quotient_module V t) a z =
                group_id(FST(quotient_module V t))
                ==> z = group_id(FST(quotient_module V t))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`; `a:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(t:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[quotient_module; QUOTIENT_GROUP; FST; SND] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(e:A->B->B) a x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SMUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* Module homomorphisms, kernels and images, the projection onto a quotient  *)
(* module, and the first isomorphism theorem. Homomorphisms that agree on    *)
(* the carrier, multiplication by a scalar, pointwise sums and the zero map, *)
(* isomorphisms between submodules, maps from and into submodules, and an    *)
(* ideal of r as a module; the universal property of quotients (a            *)
(* homomorphism killing n factors through M/n); and the definitions unfolded *)
(* for arbitrary pairs M. A homomorphism maps the carrier into the carrier   *)
(* (MODULE_HOMOMORPHISM_IN_CARRIER), a map that agrees with one on the       *)
(* carrier is one (MODULE_HOMOMORPHISM_EQ_ALT), and being one depends only   *)
(* on the group of the source and on its scalars on the carrier              *)
(* (MODULE_HOMOMORPHISM_SOURCE_EQ), and likewise of the target               *)
(* (MODULE_HOMOMORPHISM_TARGET_EQ). Over the integers every group            *)
(* homomorphism between modules is a module homomorphism                     *)
(* (MODULE_HOMOMORPHISM_INTEGER_RING). The equalizer of two homomorphisms is *)
(* a submodule (SUBMODULE_EQUALIZER). A homomorphism f from N to M has a     *)
(* section if for every maximal ideal m some homomorphism h has f(h x) = t x *)
(* with t outside m (MODULE_HOMOMORPHISM_SPLITS_LOCALLY). A homomorphism     *)
(* whose kernel contains that of an epimorphism f factors through f          *)
(* (MODULE_HOMOMORPHISM_EPIMORPHISM_FACTOR). Pointwise differences of        *)
(* homomorphisms are homomorphisms (MODULE_HOMOMORPHISM_GROUP_DIV, and for   *)
(* module variables MODULE_HOMOMORPHISM_GROUP_DIV_GEN), and so is x |-> f(x) *)
(* d for a functional f and a vector d (MODULE_HOMOMORPHISM_RANK_ONE).       *)
(* ------------------------------------------------------------------------- *)

let module_homomorphism = new_definition
 `module_homomorphism (r:A ring)
        ((G:B group,e:A->B->B),(G':C group,e':A->C->C)) (f:B->C) <=>
        group_homomorphism (G,G') f /\
        !a x. a IN ring_carrier r /\ x IN group_carrier G
              ==> f(e a x) = e' a (f x)`;;

let module_monomorphism = new_definition
 `module_monomorphism (r:A ring)
        ((G:B group,e:A->B->B),(G':C group,e':A->C->C)) (f:B->C) <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        group_monomorphism (G,G') f`;;

let module_epimorphism = new_definition
 `module_epimorphism (r:A ring)
        ((G:B group,e:A->B->B),(G':C group,e':A->C->C)) (f:B->C) <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        group_epimorphism (G,G') f`;;

let module_isomorphism = new_definition
 `module_isomorphism (r:A ring)
        ((G:B group,e:A->B->B),(G':C group,e':A->C->C)) (f:B->C) <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        group_isomorphism (G,G') f`;;

let isomorphic_module = new_definition
 `isomorphic_module (r:A ring)
        ((G:B group,e:A->B->B),(G':C group,e':A->C->C)) <=>
        ?f. module_isomorphism r ((G,e),(G',e')) f`;;

let MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_homomorphism r ((G,e),(G',e')) f
        ==> group_homomorphism (G,G') f`,
  SIMP_TAC[module_homomorphism]);;

let MODULE_HOMOMORPHISM_SMUL = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_homomorphism r ((G,e),(G',e')) f
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier G
                  ==> f(e a x) = e' a (f x)`,
  SIMP_TAC[module_homomorphism]);;

let MODULE_HOMOMORPHISM_ID = prove
 (`!r (M:B group#(A->B->B)). module_homomorphism r (M,M) (\x. x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_ID]);;

let MODULE_HOMOMORPHISM_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module_homomorphism r (M,N) f /\
        module_homomorphism r (N,P) g
        ==> module_homomorphism r (M,P) (g o f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_homomorphism] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE];
    RULE_ASSUM_TAC(REWRITE_RULE
     [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[o_THM]]);;

let MODULE_HOMOMORPHISM_COMPOSE_ALT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module_homomorphism r (M,N) f /\ module_homomorphism r (N,P) g
        ==> module_homomorphism r (M,P) (\x. g(f x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM o_DEF] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[]);;

let SUBMODULE_GROUP_KERNEL = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module r (G,e) /\ module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) f
        ==> submodule r (G,e) (group_kernel (G,G') f)`,
  REWRITE_TAC[module_homomorphism] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[submodule; SUBGROUP_GROUP_KERNEL] THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MODULE_ASM_SIMP_TAC[]);;

let SUBMODULE_GROUP_IMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module r (G,e) /\ module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) f
        ==> submodule r (G',e') (group_image (G,G') f)`,
  REWRITE_TAC[module_homomorphism] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[submodule; SUBGROUP_GROUP_IMAGE] THEN
  REWRITE_TAC[group_image; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(e:A->B->B) a x` THEN
  MODULE_ASM_SIMP_TAC[]);;

let SUBMODULE_EQUALIZER = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module r M /\ module r N /\
        module_homomorphism r (M,N) f /\ module_homomorphism r (M,N) g
        ==> submodule r M {x | x IN group_carrier(FST M) /\ f x = g x}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `g:B->C`] THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism; submodule;
              subgroup_of; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
    (ASSUME `module r (G:B group,e:A->B->B)`)]);;

let MODULE_EPIMORPHISM_RIGHT_COSET = prove
 (`!r G (e:A->B->B) n.
        module r (G,e) /\ submodule r (G,e) n
        ==> module_epimorphism r ((G,e),quotient_module (G,e) n)
                                (right_coset G n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[quotient_module; module_epimorphism; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; group_epimorphism;
               QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[]);;

let FIRST_MODULE_ISOMORPHISM_THEOREM = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module r (G,e) /\ module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) f
        ==> isomorphic_module r
             (quotient_module (G,e) (group_kernel (G,G') f),
              (subgroup_generated G' (group_image (G,G') f),e'))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`] SUBMODULE_GROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `group_kernel (G,G') (f:B->C)`] QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIRST_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  REWRITE_TAC[quotient_module; isomorphic_module; module_isomorphism;
              module_homomorphism] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:(B->bool)->C` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_GROUP_KERNEL] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  MODULE_ASM_SIMP_TAC[]);;

let FIRST_MODULE_EPIMORPHISM_THEOREM = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module r (G,e) /\ module r (G',e') /\
        module_epimorphism r ((G,e),(G',e')) f
        ==> isomorphic_module r
             (quotient_module (G,e) (group_kernel (G,G') f),(G',e'))`,
  REWRITE_TAC[module_epimorphism; group_epimorphism] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`] FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[group_image; SUBGROUP_GENERATED_GROUP_CARRIER]);;

let MODULE_HOMOMORPHISM_EQ = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f f'.
        module r (G,e) /\ module_homomorphism r ((G,e),(G',e')) f /\
        (!x. x IN group_carrier G ==> f' x = f x)
        ==> module_homomorphism r ((G,e),(G',e')) f'`,
  REWRITE_TAC[module_homomorphism] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_EQ]; MODULE_ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_EQ_ALT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f f'.
        module r M /\ module_homomorphism r (M,N) f /\
        (!x. x IN group_carrier(FST M) ==> f' x = f x)
        ==> module_homomorphism r (M,N) f'`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN EXISTS_TAC `f:B->C` THEN
  ASM_REWRITE_TAC[]);;

let MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_homomorphism r (M,M') f ==> group_homomorphism (FST M,FST M') f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

let MODULE_HOMOMORPHISM_GEN = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_homomorphism r (M,M') f <=>
        group_homomorphism (FST M,FST M') f /\
        !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
              ==> f(SND M a x) = SND M' a (f x)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism]);;

let MODULE_HOMOMORPHISM_IN_CARRIER = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_homomorphism r (M,N) f
        ==> !x. x IN group_carrier(FST M) ==> f x IN group_carrier(FST N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_SOURCE_EQ = prove
 (`!r (M:B group#(A->B->B)) M' (N:C group#(A->C->C)) f.
        FST M' = FST M /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> SND M' a x = SND M a x)
        ==> (module_homomorphism r (M',N) f <=>
             module_homomorphism r (M,N) f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GEN]);;

let MODULE_HOMOMORPHISM_TARGET_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) N' f.
        FST N' = FST N /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier(FST N)
               ==> SND N' a y = SND N a y)
        ==> (module_homomorphism r (M,N') f <=> module_homomorphism r (M,N) f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_INTEGER_RING = prove
 (`!(M:B group#(int->B->B)) (N:C group#(int->C->C)) f.
        module integer_ring M /\ module integer_ring N /\
        group_homomorphism (FST M,FST N) f
        ==> module_homomorphism integer_ring (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:int->B->B`; `G':C group`; `e':int->C->C`; `f:B->C`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:B->C) x IN group_carrier G'` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_INTEGER_RING_UNIQUE
   (ASSUME `module integer_ring (G:B group,e:int->B->B)`);
   MATCH_MP MODULE_INTEGER_RING_UNIQUE
   (ASSUME `module integer_ring (G':C group,e':int->C->C)`)] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_ZPOW]);;

let MODULE_MONOMORPHISM_GEN = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_monomorphism r (M,M') f <=>
        module_homomorphism r (M,M') f /\
        !x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
              f x = f y
              ==> x = y`,
  REWRITE_TAC[FORALL_PAIR_THM; module_monomorphism; group_monomorphism;
              FST] THEN
  SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

let MODULE_EPIMORPHISM_GEN = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_epimorphism r (M,M') f <=>
        module_homomorphism r (M,M') f /\
        IMAGE f (group_carrier(FST M)) = group_carrier(FST M')`,
  REWRITE_TAC[FORALL_PAIR_THM; module_epimorphism; group_epimorphism; FST] THEN
  SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

let MODULE_ISOMORPHISM_GEN = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_isomorphism r (M,M') f <=>
        module_homomorphism r (M,M') f /\ group_isomorphism (FST M,FST M') f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; module_isomorphism]);;

let MODULE_HOMOMORPHISM_RESTRICTION_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M
        ==> (module_homomorphism r (M,N)
                (RESTRICTION (group_carrier(FST M)) f) <=>
             module_homomorphism r (M,N) f)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_RESTRICTION] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED]);;

let MODULE_HOMOMORPHISM_SCALAR = prove
 (`!r G (e:A->B->B) a.
        module r (G,e) /\ a IN ring_carrier r
        ==> module_homomorphism r ((G,e),(G,e)) (e a)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  MODULE_ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `x:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_REWRITE_TAC[]);;

let MODULE_HOMOMORPHISM_SCALAR_GEN = prove
 (`!r (M:B group#(A->B->B)) a.
        module r M /\ a IN ring_carrier r
        ==> module_homomorphism r (M,M) (SND M a)`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_HOMOMORPHISM_SCALAR]);;

let MODULE_HOMOMORPHISM_GROUP_MUL = prove
 (`!r G (e:A->B->B) P (g:A->C->C) f1 f2.
        module r (P,g) /\
        module_homomorphism r ((G,e),(P,g)) f1 /\
        module_homomorphism r ((G,e),(P,g)) f2
        ==> module_homomorphism r ((G,e),(P,g))
                                  (\x. group_mul P (f1 x) (f2 x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL THEN
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP;
                  MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    MODULE_ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_GROUP_DIV = prove
 (`!r (G:B group) (e:A->B->B) (P:C group) (g:A->C->C) f1 f2.
        module r (G,e) /\ module r (P,g) /\
        module_homomorphism r ((G,e),(P,g)) f1 /\
        module_homomorphism r ((G,e),(P,g)) f2
        ==> module_homomorphism r ((G,e),(P,g))
                                  (\x. group_div P (f1 x) (f2 x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `(g:A->C->C) (ring_neg r (ring_1 r)) o (f2:B->C)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(P:C group,(g:A->C->C))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN
    ASM_SIMP_TAC[RING_NEG; RING_1];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:C group`; `g:A->C->C`] MODULE_NEG_SMUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `P:C group`; `g:A->C->C`] MODULE_1_SMUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(f2:B->C) x IN group_carrier P` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> concl th =
          `module_homomorphism r
           ((G:B group,(e:A->B->B)),(P:C group,(g:A->C->C))) f2`)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1]]);;

let MODULE_HOMOMORPHISM_GROUP_DIV_GEN = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) f1 f2.
        module r M /\ module r P /\
        module_homomorphism r (M,P) f1 /\ module_homomorphism r (M,P) f2
        ==> module_homomorphism r (M,P)
                                  (\x. group_div (FST P) (f1 x) (f2 x))`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_HOMOMORPHISM_GROUP_DIV]);;

let MODULE_HOMOMORPHISM_RANK_ONE = prove
 (`!r G (e:A->B->B) H (e':A->C->C) f d.
        module r (G,e) /\ module r (H,e') /\
        module_homomorphism r ((G,e),ring_module r) f /\ d IN group_carrier H
        ==> module_homomorphism r ((G,e),(H,e')) (\x. e' (f x) d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_module; module_homomorphism; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`] MODULE_ADD_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`] MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_GROUP_MUL_GEN = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) f1 f2.
        module r P /\
        module_homomorphism r (M,P) f1 /\ module_homomorphism r (M,P) f2
        ==> module_homomorphism r (M,P)
                                  (\x. group_mul (FST P) (f1 x) (f2 x))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL THEN
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP;
                  MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    MODULE_ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_ZERO = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)).
        module r P ==> module_homomorphism r (M,P) (\x. group_id(FST P))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; module_homomorphism; GROUP_HOMOMORPHISM;
              SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID]);;

let MODULE_HOMOMORPHISM_SPLITS_LOCALLY = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\ module_homomorphism r (N,M) f /\
        (!m. maximal_ideal r m
             ==> ?t h. t IN ring_carrier r /\ ~(t IN m) /\
                       module_homomorphism r (M,N) h /\
                       !x. x IN group_carrier(FST M) ==> f(h x) = SND M t x)
        ==> ?h. module_homomorphism r (M,N) h /\
                !x. x IN group_carrier(FST M) ==> f(h x) = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loc")))) THEN
  MAP_EVERY (fun th -> MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`]
     th)))
   [MODULE_ADD_SMUL; MODULE_0_SMUL; MODULE_1_SMUL; MODULE_MUL_SMUL] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `f:C->B`)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> rand(concl th) = `f:C->B`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  ABBREV_TAC
   `j0 = {t | t IN ring_carrier r /\
              ?h. module_homomorphism r
                   (M:B group#(A->B->B),N:C group#(A->C->C)) h /\
                  !x. x IN group_carrier(FST M)
                      ==> (f:C->B)(h x) = SND M t x}` THEN
  SUBGOAL_THEN
   `!t h a. t IN ring_carrier r /\
            module_homomorphism r
             (M:B group#(A->B->B),N:C group#(A->C->C)) h /\
            (!x. x IN group_carrier(FST M) ==> (f:C->B)(h x) = SND M t x) /\
            a IN ring_carrier r
            ==> ring_mul r a t IN j0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "j0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL] THEN
    EXISTS_TAC `\x. SND (N:C group#(A->C->C)) a ((h:B->C) x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `N:C group#(A->C->C)` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `h:B->C`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (j0:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_ideal] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "j0" THEN SIMP_TAC[SUBSET; IN_ELIM_THM];
      EXPAND_TAC "j0" THEN REWRITE_TAC[IN_ELIM_THM; RING_0] THEN
      EXISTS_TAC `\x:B. group_id(FST(N:C group#(A->C->C)))` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ZERO];
      X_GEN_TAC `t:A` THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(ASSUME
        `{t | t IN ring_carrier r /\
              ?h. module_homomorphism r
                   (M:B group#(A->B->B),N:C group#(A->C->C)) h /\
                  !x. x IN group_carrier(FST M)
                      ==> (f:C->B)(h x) = SND M t x} =
         j0`)] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_neg r t:A = ring_mul r (ring_neg r (ring_1 r)) t`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1]; ALL_TAC] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_1] THEN
      ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`t1:A`; `t2:A`] THEN EXPAND_TAC "j0" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h1:B->C` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h2:B->C` STRIP_ASSUME_TAC)))
      THEN ASM_SIMP_TAC[RING_ADD] THEN
      EXISTS_TAC `\x. group_mul (FST(N:C group#(A->C->C)))
                                ((h1:B->C) x) ((h2:B->C) x)` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GROUP_MUL_GEN] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `h1:B->C`)) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> rand(concl th) = `h2:B->C`)) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `t:A`] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM(ASSUME
        `{t | t IN ring_carrier r /\
              ?h. module_homomorphism r
                   (M:B group#(A->B->B),N:C group#(A->C->C)) h /\
                  !x. x IN group_carrier(FST M)
                      ==> (f:C->B)(h x) = SND M t x} =
         j0`)] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_1 r IN (j0:A->bool)` THENL
   [UNDISCH_TAC `ring_1 r IN (j0:A->bool)` THEN EXPAND_TAC "j0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h:B->C` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `h:B->C` THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `j0:A->bool`] MAXIMAL_SUPERIDEAL_EXISTS) THEN
    ASM_REWRITE_TAC[PROPER_IDEAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "loc" (MP_TAC o SPEC `m:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `h:B->C`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(t:A) IN j0` MP_TAC THENL
     [EXPAND_TAC "j0" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ASM SET_TAC[]]]);;

let MODULE_ISOMORPHISM_BETWEEN_SUBMODULES = prove
 (`!r G (e:A->B->B) H (f:A->C->C) h s t.
        module_isomorphism r ((G,e),(H,f)) h /\
        submodule r (G,e) s /\ submodule r (H,f) t /\ IMAGE h s = t
        ==> module_isomorphism r
             ((subgroup_generated G s,e),(subgroup_generated H t,f)) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of G /\ (t:C->bool) subgroup_of H`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier G` MP_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC
   `module_isomorphism (r:A ring) ((G,(e:A->B->B)),(H,(f:A->C->C)))
                       (h:B->C)` THEN
  REWRITE_TAC[module_isomorphism; module_homomorphism; GROUP_ISOMORPHISM;
              group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[]);;

let MODULE_HOMOMORPHISM_FROM_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) s f.
        module_homomorphism r (M,N) f
        ==> module_homomorphism r ((subgroup_generated (FST M) s,SND M),N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_homomorphism] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let MODULE_HOMOMORPHISM_INTO_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) t f.
        module_homomorphism r (M,N) f /\
        IMAGE f (group_carrier(FST M)) SUBSET t
        ==> module_homomorphism r (M,(subgroup_generated (FST N) t,SND N)) f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_homomorphism] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP]);;

let MODULE_MONOMORPHISM_SUBMODULE_INCLUSION = prove
 (`!r (M:B group#(A->B->B)) s.
        module_monomorphism r ((subgroup_generated (FST M) s,SND M),M) (\x. x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_monomorphism;
              module_homomorphism; GROUP_MONOMORPHISM_INCLUSION;
              GROUP_HOMOMORPHISM_INCLUSION]);;

let MODULE_ISOMORPHISM_ONTO_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_monomorphism r (M,N) f
        ==> module_isomorphism r
             (M,(subgroup_generated (FST N) (group_image (FST M,FST N) f),
                 SND N)) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_monomorphism; module_isomorphism;
              FST; SND] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GROUP_ISOMORPHISM_ONTO_IMAGE] THEN
  MP_TAC(ISPECL [`r:A ring`; `(p1:B group,p2:A->B->B)`;
                 `(p1':C group,p2':A->C->C)`;
                 `group_image (p1:B group,p1':C group) f`; `f:B->C`]
                MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
  ASM_REWRITE_TAC[FST; SND; group_image; SUBSET_REFL]);;

let MODULE_RING_IDEAL = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> module r
             (subgroup_generated (ring_additive_group r) j,ring_mul r) /\
            module_monomorphism r
             ((subgroup_generated (ring_additive_group r) j,ring_mul r),
              ring_module r) (\x. x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM SUBMODULE_RING_MODULE] THEN
  REWRITE_TAC[ring_module] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN
    ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE];
    REWRITE_TAC[module_monomorphism; module_homomorphism;
                GROUP_MONOMORPHISM_INCLUSION; GROUP_HOMOMORPHISM_INCLUSION]]);;

let QUOTIENT_MODULE_UNIVERSAL = prove
 (`!r G (e:A->B->B) n G' (e':A->C->C) f.
        module r (G,e) /\ submodule r (G,e) n /\
        module_homomorphism r ((G,e),(G',e')) f /\
        n SUBSET group_kernel (G,G') f
        ==> ?g. module_homomorphism r (quotient_module (G,e) n,(G',e')) g /\
                !x. x IN group_carrier G ==> g(right_coset G n x) = f x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
  MP_TAC(ISPECL [`G:B group`; `G':C group`; `n:B->bool`; `f:B->C`]
                QUOTIENT_GROUP_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:(B->bool)->C` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[quotient_module; module_homomorphism] THEN
  MODULE_ASM_SIMP_TAC[QUOTIENT_GROUP; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                      FORALL_IN_GSPEC]);;

let MODULE_HOMOMORPHISM_EPIMORPHISM_FACTOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module r M /\ module r N /\ module r P /\
        module_epimorphism r (M,N) f /\ module_homomorphism r (M,P) g /\
        group_kernel (FST M,FST N) f SUBSET group_kernel (FST M,FST P) g
        ==> ?h. module_homomorphism r (N,P) h /\
                !x. x IN group_carrier(FST M) ==> h(f x) = g x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `f:B->C`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `g:B->D`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> rand(concl th) = `f:B->C`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> rand(concl th) = `g:B->D`)) THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier(FST(M:B group#(A->B->B))) /\
           y IN group_carrier(FST M)
           ==> group_mul (FST(N:C group#(A->C->C))) ((f:B->C) x) (f y) =
               f(group_mul (FST M) x y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
           ==> SND N a ((f:B->C) x) = f(SND M a x)) /\
    (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
           ==> (g:B->D)(group_mul (FST M) x y) =
               group_mul (FST(P:D group#(A->D->D))) (g x) (g y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
           ==> (g:B->D)(SND M a x) = SND P a (g x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r
      (M:B group#(A->B->B),N:C group#(A->C->C)) f` THEN
    UNDISCH_TAC `module_homomorphism r
      (M:B group#(A->B->B),P:D group#(A->D->D)) g` THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(M:B group#(A->B->B))) /\
          y IN group_carrier(FST M) /\ (f:B->C) x = f y
          ==> (g:B->D) x = g y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `group_kernel (FST(M:B group#(A->B->B)),FST(N:C group#(A->C->C))) f
      SUBSET group_kernel (FST M,FST(P:D group#(A->D->D))) g` THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `group_div (FST(M:B group#(A->B->B))) x y`) THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL; GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (g:B->D) (@x'. x' IN group_carrier(FST M) /\
                           (f:B->C) x' = f x) = g x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\z. (g:B->D) (@x. x IN group_carrier(FST(M:B group#(A->B->B))) /\
                      (f:B->C) x = z)` THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM] THEN
  UNDISCH_TAC
   `IMAGE (f:B->C) (group_carrier(FST(M:B group#(A->B->B)))) =
    group_carrier(FST(N:C group#(A->C->C)))` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ASM_SIMP_TAC[GROUP_MUL; MATCH_MP MODULE_SMUL_GEN
    (ASSUME `module r (M:B group#(A->B->B))`)]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphisms: identity, composition, inverses, and isomorphisms from      *)
(* mutually inverse homomorphisms; isomorphism of modules is an equivalence, *)
(* with ISOMORPHIC_MODULE_TRANS_TAC tm as the TRANS_TAC for it; the          *)
(* automorphism group of a module, whose elements are the extensional        *)
(* automorphisms, with composition as the group operation. An isomorphism is *)
(* an epimorphism, and triviality of modules passes along epimorphisms and   *)
(* isomorphisms. For modules in general form: an isomorphism has an inverse  *)
(* isomorphism (MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN), a homomorphism with  *)
(* an inverse function is an isomorphism (MODULE_ISOMORPHISM_FROM_INVERSE),  *)
(* and isomorphisms cancel on either side (MODULE_ISOMORPHISM_CANCEL_LEFT,   *)
(* MODULE_ISOMORPHISM_CANCEL_RIGHT), and two modules with the same group and *)
(* the same scalar action on the carrier are isomorphic                      *)
(* (ISOMORPHIC_MODULE_EQ_STRUCTURE). A monomorphism is a homomorphism and,   *)
(* on the additive groups, a group monomorphism                              *)
(* (MODULE_MONOMORPHISM_IMP_HOMOMORPHISM,                                    *)
(* MODULE_MONOMORPHISM_IMP_GROUP_MONOMORPHISM).                              *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_INVERSE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f g.
        module r (G,e) /\ module r (G',e') /\
        module_isomorphism r ((G,e),(G',e')) f /\
        (!y. y IN group_carrier G' ==> g y IN group_carrier G /\ f(g y) = y)
        ==> module_isomorphism r ((G',e'),(G,e)) g /\
            (!x. x IN group_carrier G ==> g(f x) = x)`,
  REWRITE_TAC[module_isomorphism; module_homomorphism; GROUP_ISOMORPHISM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (g:C->B)((f:B->C) x) = x`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y = (f:B->C) x ==> (g:C->B) y = x`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC(TAUT `(p /\ l) /\ i ==> (p /\ l) /\ p /\ i`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_ID];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN MODULE_ASM_SIMP_TAC[];
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let MODULE_ISOMORPHISM_ID = prove
 (`!r (M:B group#(A->B->B)). module_isomorphism r (M,M) (\x. x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_isomorphism; MODULE_HOMOMORPHISM_ID;
              GROUP_ISOMORPHISM_ID]);;

let MODULE_ISOMORPHISM_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module_isomorphism r (M,N) f /\
        module_isomorphism r (N,P) g
        ==> module_isomorphism r (M,P) (g o f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_isomorphism] THEN
  SMT_TAC[MODULE_HOMOMORPHISM_COMPOSE; GROUP_ISOMORPHISM_COMPOSE]);;

let MODULE_ISOMORPHISM_EQ = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f f'.
        module r (G,e) /\ module_isomorphism r ((G,e),(G',e')) f /\
        (!x. x IN group_carrier G ==> f' x = f x)
        ==> module_isomorphism r ((G,e),(G',e')) f'`,
  REWRITE_TAC[module_isomorphism; module_homomorphism] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_EQ];
    MODULE_ASM_SIMP_TAC[];
    ASM_SMT_TAC[GROUP_ISOMORPHISM_EQ]]);;

let MODULE_ISOMORPHISM_IMP_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_isomorphism r (M,M') f ==> module_homomorphism r (M,M') f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_isomorphism] THEN SIMP_TAC[]);;

let MODULE_MONOMORPHISM_IMP_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_monomorphism r (M,N) f ==> module_homomorphism r (M,N) f`,
  SIMP_TAC[MODULE_MONOMORPHISM_GEN]);;

let MODULE_MONOMORPHISM_IMP_GROUP_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_monomorphism r (M,N) f ==> group_monomorphism(FST M,FST N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_monomorphism; FST] THEN SIMP_TAC[]);;

let MODULE_ISOMORPHISM_IMP_EPIMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f ==> module_epimorphism r (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_isomorphism; module_epimorphism] THEN
  MESON_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM]);;

let MODULE_ISOMORPHISM_CHOICE_INVERSE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_isomorphism r ((G,e),(G',e')) f
        ==> (!x. x IN group_carrier G ==> f x IN group_carrier G') /\
            (!y. y IN group_carrier G'
                 ==> (@x. x IN group_carrier G /\ f x = y) IN group_carrier G /\
                     f(@x. x IN group_carrier G /\ f x = y) = y) /\
            (!x. x IN group_carrier G
                 ==> (@x'. x' IN group_carrier G /\ f x' = f x) = x)`,
  REWRITE_TAC[module_isomorphism; GROUP_ISOMORPHISM; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    ASM SET_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    ASM_MESON_TAC[]]);;

let ISOMORPHIC_MODULE_REFL = prove
 (`!r (M:B group#(A->B->B)). isomorphic_module r (M,M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[isomorphic_module] THEN MESON_TAC[MODULE_ISOMORPHISM_ID]);;

let ISOMORPHIC_MODULE_SYM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        isomorphic_module r (M,N)
        ==> isomorphic_module r (N,M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`] THEN
  REWRITE_TAC[isomorphic_module] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP MODULE_ISOMORPHISM_CHOICE_INVERSE) THEN
  EXISTS_TAC `\y. @x. x IN group_carrier G /\ (f:B->C) x = y` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`;
                 `\y. @x. x IN group_carrier G /\ (f:B->C) x = y`]
                MODULE_ISOMORPHISM_INVERSE) THEN
  ASM_SIMP_TAC[]);;

let ISOMORPHIC_MODULE_TRANS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        isomorphic_module r (M,N) /\ isomorphic_module r (N,P)
        ==> isomorphic_module r (M,P)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC[isomorphic_module] THEN
  MESON_TAC[MODULE_ISOMORPHISM_COMPOSE]);;

(* TRANS_TAC for a relation on pairs: given th of the form                   *)
(* R (x,y) /\ R (y,z) ==> R (x,z) and a middle term tm, reduce R (l,r) to    *)
(* R (l,tm) /\ R (tm,r), instantiating the types of th to those of l, tm, r. *)

let (PAIR_TRANS_TAC:thm->term->tactic) =
  fun th ->
    let ctm = snd(strip_forall(concl th)) in
    let cl,cr = dest_conj(lhand ctm) in
    let x,y = dest_pair(rand cl) and z = snd(dest_pair(rand cr)) in
    fun tm (asl,w as gl) ->
      let l,r = dest_pair(rand w) in
      let ilist =
        itlist2 type_match (map type_of [x;y;z]) (map type_of [l;tm;r]) [] in
      let th' = INST_TYPE ilist th in
      (MATCH_MP_TAC th' THEN EXISTS_TAC tm) gl;;

let ISOMORPHIC_MODULE_TRANS_TAC = PAIR_TRANS_TAC ISOMORPHIC_MODULE_TRANS;;

let module_automorphism_group = new_definition
 `module_automorphism_group (r:A ring) (G:B group,e:A->B->B) =
        group({f | EXTENSIONAL (group_carrier G) f /\
                   module_isomorphism r ((G,e),(G,e)) f},
              RESTRICTION (group_carrier G) (\x. x),
              (\f. RESTRICTION (group_carrier G)
                     (\y. @x. x IN group_carrier G /\ f x = y)),
              (\f g. RESTRICTION (group_carrier G) (f o g)))`;;

let MODULE_AUTOMORPHISM_GROUP = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> group_carrier(module_automorphism_group r (G,e)) =
              {f | EXTENSIONAL (group_carrier G) f /\
                   module_isomorphism r ((G,e),(G,e)) f} /\
            group_id(module_automorphism_group r (G,e)) =
              RESTRICTION (group_carrier G) (\x. x) /\
            group_inv(module_automorphism_group r (G,e)) =
              (\f. RESTRICTION (group_carrier G)
                     (\y. @x. x IN group_carrier G /\ f x = y)) /\
            group_mul(module_automorphism_group r (G,e)) =
              (\f g. RESTRICTION (group_carrier G) (f o g))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl module_automorphism_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM module_automorphism_group] THEN ANTS_TAC THENL
   [ALL_TAC; SIMP_TAC[group_carrier; group_id; group_inv; group_mul]] THEN
  REWRITE_TAC[IN_ELIM_THM; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_EQ THEN EXISTS_TAC `\x:B. x` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_ID; RESTRICTION];
    X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP MODULE_ISOMORPHISM_CHOICE_INVERSE) THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_EQ THEN
    EXISTS_TAC `\y. @x. x IN group_carrier G /\ (f:B->B) x = y` THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                   `e:A->B->B`; `f:B->B`;
                   `\y. @x. x IN group_carrier G /\ (f:B->B) x = y`]
                  MODULE_ISOMORPHISM_INVERSE) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_EQ THEN
    EXISTS_TAC `(f:B->B) o (g:B->B)` THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    ASM_MESON_TAC[MODULE_ISOMORPHISM_COMPOSE];
    REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP MODULE_ISOMORPHISM_CHOICE_INVERSE)) THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION; o_THM];
    REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP MODULE_ISOMORPHISM_CHOICE_INVERSE)) THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM];
    REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP MODULE_ISOMORPHISM_CHOICE_INVERSE)) THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION; o_THM]]);;

let MODULE_ISOMORPHISM_FROM_INVERSES = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f g.
        module_homomorphism r ((G,e),(G',e')) f /\
        module_homomorphism r ((G',e'),(G,e)) g /\
        (!x. x IN group_carrier G ==> g(f x) = x) /\
        (!y. y IN group_carrier G' ==> f(g y) = y)
        ==> module_isomorphism r ((G,e),(G',e')) f /\
            module_isomorphism r ((G',e'),(G,e)) g`,
  REWRITE_TAC[module_isomorphism; group_isomorphism; group_isomorphisms] THEN
  SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

let MODULE_ISOMORPHISM_FROM_INVERSES_GEN = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f g.
        module_homomorphism r (M,M') f /\ module_homomorphism r (M',M) g /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = x) /\
        (!y. y IN group_carrier(FST M') ==> f(g y) = y)
        ==> module_isomorphism r (M,M') f /\ module_isomorphism r (M',M) g`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_FROM_INVERSES]);;

let MODULE_ISOMORPHISM_INVERSE_EXISTS = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module r (G,e) /\ module r (G',e') /\
        module_isomorphism r ((G,e),(G',e')) f
        ==> ?g. module_isomorphism r ((G',e'),(G,e)) g /\
                (!x. x IN group_carrier G ==> g(f x) = x) /\
                (!y. y IN group_carrier G' ==> f(g y) = y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP MODULE_ISOMORPHISM_CHOICE_INVERSE) THEN
  EXISTS_TAC `\y. @x. x IN group_carrier G /\ (f:B->C) x = y` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`;
                 `\y. @x. x IN group_carrier G /\ (f:B->C) x = y`]
                MODULE_ISOMORPHISM_INVERSE) THEN
  ASM_SIMP_TAC[]);;

let MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\ module_isomorphism r (M,N) f
        ==> ?g. module_isomorphism r (N,M) g /\
                (!x. x IN group_carrier(FST M) ==> g(f x) = x) /\
                (!y. y IN group_carrier(FST N) ==> f(g y) = y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_INVERSE_EXISTS THEN ASM_REWRITE_TAC[]);;

let MODULE_ISOMORPHISM_FROM_INVERSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module r M /\ module r N /\ module_homomorphism r (M,N) f /\
        (!y. y IN group_carrier(FST N)
             ==> g y IN group_carrier(FST M) /\ f(g y) = y) /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = x)
        ==> module_isomorphism r (M,N) f /\ module_isomorphism r (N,M) g`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `g:C->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module_isomorphism (r:A ring) ((G,(e:A->B->B)),(H,(e':A->C->C))) (f:B->C)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[module_isomorphism; GROUP_ISOMORPHISM] THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [group_homomorphism]);
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:C` THEN
        DISCH_TAC THEN EXISTS_TAC `(g:C->B) y` THEN ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `(g:C->B)((f:B->C) x)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]]];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                   `e':A->C->C`; `f:B->C`; `g:C->B`]
      MODULE_ISOMORPHISM_INVERSE) THEN
    ASM_SIMP_TAC[]]);;

let MODULE_ISOMORPHISM_FROM_COMPOSITES = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module r M /\ module r N /\
        module_homomorphism r (M,N) f /\ module_homomorphism r (N,M) g /\
        module_isomorphism r (M,M) (\x. g(f x)) /\
        module_isomorphism r (N,N) (\y. f(g y))
        ==> module_isomorphism r (M,N) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                 `\x. (g:C->B)((f:B->C) x)`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `N:C group#(A->C->C)`;
                 `\y. (f:B->C)((g:C->B) y)`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C->C` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B->B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> can (find_term ((=) t)) (concl th))))
   [`w:C->C`; `u:B->B`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> concl th = t)))
   [`module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C)) f`;
    `module_homomorphism r (N:C group#(A->C->C),M:B group#(A->B->B)) g`] THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (g:C->B)((w:C->C)((f:B->C) x)) = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `(u:B->B)((g:C->B)((f:B->C)((g:C->B)((w:C->C)((f:B->C) x)))))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `(f:B->C)((g:C->B)((w:C->C)((f:B->C) x))) = f x`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `f:B->C`; `\y. (g:C->B)((w:C->C) y)`]
    MODULE_ISOMORPHISM_FROM_INVERSE) THEN
  ASM_SIMP_TAC[]);;

let MODULE_ISOMORPHISM_CANCEL_LEFT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     f g h.
        module r M /\ module r N /\ module r P /\
        module_homomorphism r (M,N) f /\
        module_isomorphism r (N,P) g /\ module_isomorphism r (M,P) h /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = h x)
        ==> module_isomorphism r (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `K:D group`; `e'':A->D->D`; `f:B->C`; `g:C->D`; `h:B->D`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`; `K:D group`;
                 `e'':A->D->D`; `g:C->D`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':D->C` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_EQ THEN
  EXISTS_TAC `(g':D->C) o (h:B->D)` THEN ASM_REWRITE_TAC[o_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(K:D group,(e'':A->D->D))` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:B->C) x IN group_carrier H` ASSUME_TAC THENL
     [UNDISCH_TAC `module_homomorphism (r:A ring)
                    ((G,(e:A->B->B)),(H,(e':A->C->C))) (f:B->C)` THEN
      REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      TRANS_TAC EQ_TRANS `(g':D->C)(g((f:B->C) x))` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]]]);;

let MODULE_ISOMORPHISM_CANCEL_RIGHT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     f u h.
        module r M /\ module r N /\ module r P /\
        module_isomorphism r (P,M) u /\ module_isomorphism r (P,N) h /\
        (!z. z IN group_carrier(FST P) ==> f(u z) = h z)
        ==> module_isomorphism r (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `K:D group`; `e'':A->D->D`; `f:B->C`; `u:D->B`; `h:D->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `K:D group`; `e'':A->D->D`; `G:B group`;
                 `e:A->B->B`; `u:D->B`] MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':B->D` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_EQ THEN
  EXISTS_TAC `(h:D->C) o (u':B->D)` THEN ASM_REWRITE_TAC[o_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(K:D group,(e'':A->D->D))` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u':B->D) y IN group_carrier K` ASSUME_TAC THENL
     [UNDISCH_TAC `module_isomorphism (r:A ring)
                    ((G,(e:A->B->B)),(K,(e'':A->D->D))) (u':B->D)` THEN
      REWRITE_TAC[module_isomorphism; module_homomorphism;
                  group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      TRANS_TAC EQ_TRANS `(f:B->C)(u((u':B->D) y))` THEN CONJ_TAC THENL
       [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]);;

let ISOMORPHIC_MODULE_GEN = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)).
        isomorphic_module r (M,M') <=> ?f. module_isomorphism r (M,M') f`,
  REWRITE_TAC[FORALL_PAIR_THM; isomorphic_module]);;

let ISOMORPHIC_MODULE_EQ_STRUCTURE = prove
 (`!r (M1:B group#(A->B->B)) M2.
        FST M1 = FST M2 /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M1)
               ==> SND M1 a x = SND M2 a x)
        ==> isomorphic_module r (M1,M2)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[isomorphic_module] THEN EXISTS_TAC `\x:B. x` THEN
  ASM_SIMP_TAC[module_isomorphism; module_homomorphism;
               GROUP_HOMOMORPHISM_ID; GROUP_ISOMORPHISM_ID]);;

let ISOMORPHIC_QUOTIENT_MODULE_BIJ = prove
 (`!r (M:C group#(A->C->C)) (P:B group#(A->B->B)) z b.
        isomorphic_module r
          (M,quotient_module (subgroup_generated (FST P) z,SND P) b)
        ==> !(f:B->D) t.
              abelian_group(FST P) /\
              z subgroup_of FST P /\ b subgroup_of FST P /\ b SUBSET z /\
              IMAGE f z = t /\
              (!x y. x IN z /\ y IN z
                     ==> (f x = f y <=> group_div (FST P) x y IN b))
              ==> ?g. BIJ g (group_carrier(FST M)) t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN; MODULE_ISOMORPHISM_GEN;
              GROUP_ISOMORPHISM; quotient_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:C->B->bool` STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated (FST(P:B group#(A->B->B))) z`;
                 `b:B->bool`; `f:B->D`; `t:D->bool`] QUOTIENT_GROUP_BIJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 ABELIAN_SUBGROUP_GENERATED; ABELIAN_GROUP_NORMAL_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_EQ; group_div;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[GSYM group_div];
    DISCH_THEN(X_CHOOSE_TAC `g:(B->bool)->D`)] THEN
  EXISTS_TAC `(g:(B->bool)->D) o (h:C->B->bool)` THEN
  MATCH_MP_TAC(prove
   (`!f:A->B g:B->C s t u. BIJ f s t /\ BIJ g t u ==> BIJ (g o f) s u`,
    REWRITE_TAC[BIJ; INJ; SURJ; o_THM] THEN MESON_TAC[])) THEN
  EXISTS_TAC
   `group_carrier(quotient_group
     (subgroup_generated (FST(P:B group#(A->B->B))) z) b)` THEN
  ASM_REWRITE_TAC[BIJ; INJ; SURJ] THEN
  MAP_EVERY UNDISCH_TAC
   [`!x y. x IN group_carrier(FST(M:C group#(A->C->C))) /\
           y IN group_carrier(FST M) /\ (h:C->B->bool) x = h y
           ==> x = y`;
    `IMAGE (h:C->B->bool) (group_carrier(FST(M:C group#(A->C->C)))) =
     group_carrier(quotient_group
       (subgroup_generated (FST(P:B group#(A->B->B))) z) b)`] THEN
  SET_TAC[]);;

let ISOMORPHIC_MODULE_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f ==> isomorphic_module r (M,N)`,
  REWRITE_TAC[FORALL_PAIR_THM; isomorphic_module] THEN MESON_TAC[]);;

let TRIVIAL_MODULE_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_epimorphism r (M,N) f /\ trivial_group(FST M)
        ==> trivial_group(FST N)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; module_epimorphism] THEN
  MESON_TAC[GROUP_EPIMORPHISM_FROM_TRIVIAL_GROUP]);;

let ISOMORPHIC_MODULE_TRIVIALITY = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N)
        ==> (trivial_group(FST M) <=> trivial_group(FST N))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; isomorphic_module; module_isomorphism] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISOMORPHIC_GROUP_TRIVIALITY THEN
  REWRITE_TAC[isomorphic_group] THEN ASM_MESON_TAC[]);;

let ISOMORPHIC_MODULE_EPIMORPHISM_QUOTIENT = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module r M /\ module r M' /\ module_epimorphism r (M,M') f
        ==> isomorphic_module r
             (M',quotient_module M (group_kernel (FST M,FST M') f))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[FIRST_MODULE_EPIMORPHISM_THEOREM] THEN
  MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[SUBMODULE_GROUP_KERNEL; module_epimorphism]);;

(* ------------------------------------------------------------------------- *)
(* Products and direct sums of modules, and free modules. An indexed family  *)
(* of modules is a function M:K->(B group)#(A->B->B). Homomorphisms f i into *)
(* the factors combine into a homomorphism into the product                  *)
(* (MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE). The injections into a direct   *)
(* sum over 1..m commute with scalars and finite sums; the identity map      *)
(* extends to direct sums of copies; the free module on {} is trivial. The   *)
(* algebra module of a product_ring along x |-> RESTRICTION k (\i. h i x) is *)
(* the product of the algebra modules (ALGEBRA_MODULE_PRODUCT_RING).         *)
(* Isomorphisms of the factors give an isomorphism of the products, (x,y)    *)
(* |-> (f1 x,f2 y) (MODULE_ISOMORPHISM_PROD_MODULE_PAIRED).                  *)
(* ------------------------------------------------------------------------- *)

let prod_module = new_definition
 `prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C) =
        prod_group G H,(\a (x,y). e a x,f a y)`;;

let MODULE_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module r (prod_module M N)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[prod_module; module_def; ABELIAN_PROD_GROUP; PROD_GROUP;
              FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  SIMP_TAC[]);;

let MODULE_ISOMORPHISM_PROD_MODULE_PAIRED = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
     (N1:D group#(A->D->D)) (N2:E group#(A->E->E)) f1 f2.
        module_isomorphism r (M1,N1) f1 /\ module_isomorphism r (M2,N2) f2
        ==> module_isomorphism r (prod_module M1 M2,prod_module N1 N2)
             (\(x,y). f1 x,f2 y)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `H1:D group`; `d1:A->D->D`; `H2:E group`; `d2:A->E->E`;
    `f1:B->D`; `f2:C->E`] THEN
  REWRITE_TAC[module_isomorphism; module_homomorphism; prod_module] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_PAIRED2; GROUP_ISOMORPHISM_PAIRED2] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
  ASM_SIMP_TAC[]);;

let product_module = new_definition
 `product_module k (M:K->B group#(A->B->B)) =
        product_group k (\i. FST(M i)),
        (\a x. RESTRICTION k (\i. SND(M i) a (x i)))`;;

let MODULE_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        (!i. i IN k ==> module r (M i))
        ==> module r (product_module k M)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN
  REWRITE_TAC[product_module; module_def; ABELIAN_PRODUCT_GROUP;
              PRODUCT_GROUP; FST; SND] THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION;
              IN_CARTESIAN_PRODUCT; RESTRICTION_UNIQUE] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

(* For a subgroup s of M, the subgroups and submodules of a power of         *)
(* (subgroup_generated (FST M) s,SND M) are those of the same power of M     *)
(* with entries in s (SUBMODULE_PRODUCT_MODULE_SUBGROUP_GENERATED).          *)
let SUBMODULE_PRODUCT_MODULE_SUBGROUP_GENERATED = prove
 (`!r k (M:B group#(A->B->B)) s (c:(K->B)->bool).
        s subgroup_of FST M
        ==> (c subgroup_of
             FST(product_module k (\i. subgroup_generated (FST M) s,SND M)) <=>
             c subgroup_of FST(product_module k (\i. M)) /\
             !x i. x IN c /\ i IN k ==> x i IN s) /\
            (submodule r
               (product_module k (\i. subgroup_generated (FST M) s,SND M)) c
                 <=>
             submodule r (product_module k (\i. M)) c /\
             !x i. x IN c /\ i IN k ==> x i IN s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MATCH_MP_TAC(TAUT `(p <=> p') /\ ((p <=> p') ==> (q <=> q'))
                     ==> (p <=> p') /\ (q <=> q')`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[product_module; subgroup_of; PRODUCT_GROUP; FST; SND] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN
    REWRITE_TAC[SUBSET; cartesian_product; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT
     `(a <=> a' /\ e) ==> (a /\ b /\ c /\ d <=> (a' /\ b /\ c /\ d)
       /\ e)`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_MESON_TAC[];
    DISCH_TAC THEN
    REWRITE_TAC[product_module; submodule; FST; SND] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[product_module; FST]) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[]]);;

let sum_module = new_definition
 `sum_module k (M:K->B group#(A->B->B)) =
        sum_group k (\i. FST(M i)),
        (\a x. RESTRICTION k (\i. SND(M i) a (x i)))`;;

let MODULE_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        (!i. i IN k ==> module r (M i))
        ==> module r (sum_module k M)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN DISCH_TAC THEN
  REWRITE_TAC[sum_module; sum_group; ETA_AX] THEN
  MATCH_MP_TAC MODULE_SUBMODULE THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:K->bool`;
                   `\i. (G:K->B group) i,(e:K->A->B->B) i`]
                  MODULE_PRODUCT_MODULE) THEN
    ASM_REWRITE_TAC[product_module; ETA_AX];
    REWRITE_TAC[submodule; SUBGROUP_SUM_GROUP]] THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT;
              IN_CARTESIAN_PRODUCT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `module r ((G:K->B group) i,(e:K->A->B->B) i)` ASSUME_TAC
    THENL [ASM_MESON_TAC[]; MODULE_ASM_SIMP_TAC[]];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
    ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `module r ((G:K->B group) i,(e:K->A->B->B) i)` MP_TAC
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID th])]);;

let MODULE_HOMOMORPHISM_PRODUCT_PROJECTION = prove
 (`!r k (M:K->B group#(A->B->B)) i.
        i IN k ==> module_homomorphism r (product_module k M,M i) (\x. x i)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`; `i:K`] THEN
  DISCH_TAC THEN REWRITE_TAC[product_module; module_homomorphism; ETA_AX] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_PRODUCT_PROJECTION; RESTRICTION]);;

let MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:K->C group#(A->C->C)) (f:K->B->C) k.
        (!i. i IN k ==> module_homomorphism r (M,N i) (f i))
        ==> module_homomorphism r (M,product_module k N)
              (\x. RESTRICTION k (\i. f i x))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`; `H:K->C group`;
                       `e':K->A->C->C`; `f:K->B->C`; `k:K->bool`] THEN
  SIMP_TAC[product_module; module_homomorphism; ETA_AX] THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:K->B->C) i` THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION]]);;

let MODULE_HOMOMORPHISM_SUM_PROJECTION = prove
 (`!r k (M:K->B group#(A->B->B)) i.
        i IN k ==> module_homomorphism r (sum_module k M,M i) (\x. x i)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`; `i:K`] THEN
  DISCH_TAC THEN REWRITE_TAC[sum_module; module_homomorphism; ETA_AX] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_SUM_PROJECTION; RESTRICTION]);;

let MODULE_HOMOMORPHISM_SUM_INJECTION = prove
 (`!r k (M:K->B group#(A->B->B)) i.
        (!j. j IN k ==> module r (M j)) /\ i IN k
        ==> module_homomorphism r (M i,sum_module k M)
              (\x. RESTRICTION k (\j. if j = i then x
                                      else group_id(FST(M j))))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`; `i:K`] THEN
  STRIP_TAC THEN REWRITE_TAC[sum_module; module_homomorphism; ETA_AX] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_SUM_INJECTION] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `module r ((G:K->B group) j,(e:K->A->B->B) j)` ASSUME_TAC
  THENL [ASM_MESON_TAC[]; MODULE_ASM_SIMP_TAC[]]);;

let SUM_MODULE_INJECTION_SMUL = prove
 (`!r (P:num->B group#(A->B->B)) m l a v.
        (!i. i IN 1..m ==> module r (P i)) /\ l IN 1..m /\
        a IN ring_carrier r /\ v IN group_carrier(FST(P l))
        ==> SND(sum_module (1..m) P) a
             (RESTRICTION (1..m)
               (\j. if j = l then v else group_id(FST(P j)))) =
            RESTRICTION (1..m)
             (\j. if j = l then SND(P l) a v else group_id(FST(P j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sum_module; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `module r (FST((P:num->B group#(A->B->B)) j),SND(P j))`
  ASSUME_TAC THENL [ASM_MESON_TAC[PAIR]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID th]));;

let SUM_MODULE_INJECTION_GROUP_SUM = prove
 (`!r (P:num->B group#(A->B->B)) m l (g:K->B) t.
        (!i. i IN 1..m ==> module r (P i)) /\ l IN 1..m /\ FINITE t /\
        (!u. u IN t ==> g u IN group_carrier(FST(P l)))
        ==> RESTRICTION (1..m)
             (\j. if j = l then group_sum (FST(P l)) t g
                  else group_id(FST(P j))) =
            group_sum (FST(sum_module (1..m) P)) t
             (\u. RESTRICTION (1..m)
                   (\j. if j = l then g u else group_id(FST(P j))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN 1..m ==> abelian_group(FST((P:num->B group#(A->B->B)) i))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`FST((P:num->B group#(A->B->B)) l)`;
                 `sum_group (1..m) (\i. FST((P:num->B group#(A->B->B)) i))`;
                 `\a:B. RESTRICTION (1..m)
                         (\j. if j = l then a
                              else group_id
                                    (FST((P:num->B group#(A->B->B)) j)))`;
                 `t:K->bool`; `g:K->B`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[ABELIAN_SUM_GROUP; FINITE_RESTRICT; sum_module; o_DEF] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`1..m`; `\i. FST((P:num->B group#(A->B->B)) i)`; `l:num`]
    GROUP_HOMOMORPHISM_SUM_INJECTION) THEN
  REWRITE_TAC[]);;

let MODULE_HOMOMORPHISM_SUM_MODULE_INCLUSION = prove
 (`!r (k:K->bool) (M:B group#(A->B->B)) N.
        module_homomorphism r (M,N) (\x. x)
        ==> module_homomorphism r (sum_module k (\i. M),sum_module k (\i. N))
                                (\x. x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; IMAGE_ID;
              SUBSET] THEN
  REWRITE_TAC[sum_module; FST; SND; SUM_GROUP_CLAUSES; IN_ELIM_THM;
              IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let free_module = new_definition
 `free_module (r:A ring) (k:K->bool) = sum_module k (\i. ring_module r)`;;

let FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        free_module r k =
        sum_group k (\i. ring_additive_group r),
        (\a x. RESTRICTION k (\i. ring_mul r a (x i)))`,
  REWRITE_TAC[free_module; sum_module; ring_module]);;

let MODULE_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool). module r (free_module r k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[free_module] THEN
  MATCH_MP_TAC MODULE_SUM_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE]);;

let CARRIER_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        group_carrier(FST(free_module r k)) =
        {x | EXTENSIONAL k x /\ (!i. i IN k ==> x i IN ring_carrier r) /\
             FINITE {i | i IN k /\ ~(x i = ring_0 r)}}`,
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
              IN_CARTESIAN_PRODUCT; CONJ_ASSOC]);;

let RESTRICTION_IN_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) x.
        FINITE k /\ (!i. i IN k ==> x i IN ring_carrier r)
        ==> RESTRICTION k x IN group_carrier(FST(free_module r k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `k:K->bool` THEN
  ASM_REWRITE_TAC[] THEN SET_TAC[]);;

let FINITE_FREE_MODULE = prove
 (`!(r:A ring) (s:K->bool).
        FINITE(ring_carrier r) /\ FINITE s
        ==> FINITE(group_carrier(FST(free_module r s)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{f:K->A | (!i. i IN s ==> f i IN ring_carrier r) /\
                        (!i. ~(i IN s) ==> f i = ARB)}` THEN
  ASM_SIMP_TAC[FINITE_FUNSPACE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[MESON[IN] `!s (f:K->A). EXTENSIONAL s f <=> f IN EXTENSIONAL s`;
              IN_EXTENSIONAL] THEN
  MESON_TAC[]);;

let FREE_MODULE_INV_DIV = prove
 (`(!(r:A ring) (s:K->bool) x.
        group_inv (FST(free_module r s)) x =
        RESTRICTION s (\i. ring_neg r (x i))) /\
   (!(r:A ring) (s:K->bool) x y.
        group_div (FST(free_module r s)) x y =
        RESTRICTION s (\i. ring_sub r (x i) (y i)))`,
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
              group_div] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; ring_sub] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_MODULE_COORDINATE = prove
 (`!(r:A ring) (s:K->bool) x i.
        x IN group_carrier(FST(free_module r s)) /\ i IN s
        ==> x i IN ring_carrier r`,
  SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM]);;

let TRIVIAL_GROUP_FREE_MODULE_EMPTY = prove
 (`!r:A ring. trivial_group(FST(free_module r ({}:K->bool)))`,
  REWRITE_TAC[FREE_MODULE; TRIVIAL_SUM_GROUP; NOT_IN_EMPTY]);;

let SUM_MODULE_EQ_PRODUCT_MODULE = prove
 (`!k (M:K->B group#(A->B->B)).
        FINITE k ==> sum_module k M = product_module k M`,
  SIMP_TAC[sum_module; product_module; SUM_GROUP_EQ_PRODUCT_GROUP]);;

let PROD_MODULE_ALT = prove
 (`!(M:B group#(A->B->B)) (N:C group#(A->C->C)).
        prod_module M N =
        prod_group (FST M) (FST N),(\a (x,y). SND M a x,SND N a y)`,
  REWRITE_TAC[FORALL_PAIR_THM; prod_module]);;

let ALGEBRA_MODULE_PRODUCT_RING = prove
 (`!r k (R:K->B ring) (h:K->A->B).
        algebra_module (r,product_ring k R) (\x. RESTRICTION k (\i. h i x)) =
        product_module k (\i. algebra_module (r,R i) (h i))`,
  REWRITE_TAC[algebra_module; product_module; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; PRODUCT_RING; PRODUCT_GROUP;
                FST];
    REWRITE_TAC[FUN_EQ_THM; PRODUCT_RING; SND; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* The universal property of direct sums; the free module on k with its      *)
(* standard basis, and its universal property, so that maps out of it lift   *)
(* along epimorphisms (FREE_MODULE_LIFT); every module is a quotient of the  *)
(* free module on its carrier (MODULE_EPIMORPHISM_FREE_MODULE_CARRIER); the  *)
(* operations of a free module explicitly, finite sums included              *)
(* (FREE_MODULE_GROUP_SUM_APPLY), and two rearrangements of sums and         *)
(* differences (FREE_MODULE_DIV_MUL_REARRANGE); the submodule of the         *)
(* elements supported in a subset t of k, and that of the elements with      *)
(* coordinates in an ideal (SUBMODULE_FREE_MODULE_COORDINATES); the          *)
(* canonical projections and injections of a binary product, the map (x,y)   *)
(* |-> h1 x + h2 y out of it, and paired maps into it.                       *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_GROUP_SUM = prove
 (`!r k (M:K->B group#(A->B->B)) (H:C group) (e':A->C->C) (f:K->B->C).
        module r (H,e') /\
        (!i. i IN k
             ==> module r (M i) /\ module_homomorphism r (M i,(H,e')) (f i))
        ==> module_homomorphism r (sum_module k M,(H,e'))
              (\x. group_sum H k (\i. f i (x i)))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`; `H:C group`;
                       `e':A->C->C`; `f:K->B->C`] THEN
  REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  REWRITE_TAC[sum_module; module_homomorphism; ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_SUM THEN
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:K->B`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum (H:C group) k (\i. (e':A->C->C) a ((f:K->B->C) i (x i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`H:C group`; `H:C group`; `(e':A->C->C) a`; `k:K->bool`;
                 `\i. (f:K->B->C) i (x i)`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
    ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
    ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
    ASM_SMT_TAC[]]);;

let free_module_basis = new_definition
 `free_module_basis (r:A ring) (k:K->bool) i =
        RESTRICTION k (\j. if j = i then ring_1 r else ring_0 r)`;;

let FREE_MODULE_BASIS_IN_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) i.
        i IN k
        ==> free_module_basis r k i IN group_carrier(FST(free_module r k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; free_module_basis] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:K}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `j:K` THEN ASM_CASES_TAC `j:K = i` THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let MODULE_HOMOMORPHISM_FREE_MODULE = prove
 (`!r (k:K->bool) (H:C group) (e:A->C->C) v.
        module r (H,e) /\ (!i. i IN k ==> v i IN group_carrier H)
        ==> module_homomorphism r (free_module r k,(H,e))
              (\x. group_sum H k (\i. e (x i) (v i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[free_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `\i:K. ring_module(r:A ring)`;
                 `H:C group`; `e:A->C->C`;
                 `\(i:K) (a:A). (e:A->C->C) a (v i)`]
                MODULE_HOMOMORPHISM_GROUP_SUM) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[ring_module; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT] THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN MODULE_ASM_SIMP_TAC[]);;

let GROUP_SUM_FREE_MODULE_BASIS = prove
 (`!r (k:K->bool) (H:C group) (e:A->C->C) v i.
        module r (H,e) /\ (!i. i IN k ==> v i IN group_carrier H) /\ i IN k
        ==> group_sum H k (\j. e (free_module_basis r k i j) (v j)) = v i`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum (H:C group) {i:K}
              (\j. (e:A->C->C) (free_module_basis r k i j) (v j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN
    X_GEN_TAC `j:K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[free_module_basis; RESTRICTION] THEN MODULE_ASM_SIMP_TAC[];
    REWRITE_TAC[GROUP_SUM_SING; free_module_basis; RESTRICTION] THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[]]);;

let RING_SUM_FREE_MODULE_BASIS_MUL = prove
 (`!(r:A ring) (s:K->bool) j x.
        j IN s /\ (!k. k IN s ==> x k IN ring_carrier r)
        ==> ring_sum r s (\k. ring_mul r (free_module_basis r s j k) (x k)) =
            x j`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\k:K. if k = j then (x:K->A) j else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[free_module_basis; RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let FREE_MODULE_EXPANSION = prove
 (`!(r:A ring) (k:K->bool) x.
        x IN group_carrier(FST(free_module r k))
        ==> group_sum (FST(free_module r k)) k
                      (\i. SND(free_module r k) (x i)
                           (free_module_basis r k i)) = x`,
  REPEAT GEN_TAC THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         MODULE_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_BASIS_IN_FREE_MODULE)) THEN
  REWRITE_TAC[FREE_MODULE] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `k:K->bool` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`sum_group k (\i:K. ring_additive_group(r:A ring))`;
                   `k:K->bool`;
                   `\i. RESTRICTION k (\j:K. ring_mul (r:A ring) (x i)
                                        (free_module_basis r k i j))`]
                  GROUP_SUM) THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[IN];
    UNDISCH_TAC
     `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))` THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[IN];
    ALL_TAC] THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))` THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`sum_group k (\i:K. ring_additive_group(r:A ring))`;
                 `ring_additive_group(r:A ring)`; `\z:K->A. z j`; `k:K->bool`;
                 `\i. RESTRICTION k (\j:K. ring_mul (r:A ring) (x i)
                                      (free_module_basis r k i j))`]
                GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ABELIAN_SUM_GROUP; ABELIAN_RING_ADDITIVE_GROUP] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\i:K. ring_additive_group(r:A ring)`; `k:K->bool`;
                     `j:K`] GROUP_HOMOMORPHISM_SUM_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
      ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_TAC THEN
      ASM_REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
                      RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `l:K` THEN DISCH_TAC THEN
      REWRITE_TAC[free_module_basis; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN SIMP_TAC[RING_MUL_LZERO; RING_0; RING_1];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o BETA_RULE o
        SPECL [`(x:K->A) i`; `free_module_basis (r:A ring) (k:K->bool) i`] o
        MATCH_MP MODULE_SMUL) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  REWRITE_TAC[o_DEF] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (ring_additive_group r) {j:K}
              (\i. ring_mul (r:A ring) (x i) (free_module_basis r k i j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING; RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `i:K` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(j:K = i)` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[free_module_basis; RESTRICTION] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    REWRITE_TAC[GROUP_SUM_SING; RING_ADDITIVE_GROUP; free_module_basis;
                RESTRICTION] THEN
    ASM_SIMP_TAC[RING_MUL_RID]]);;

let MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION = prove
 (`!r (k:K->bool) (H:C group) (e:A->C->C) h x.
        module r (H,e) /\
        module_homomorphism r (free_module r k,(H,e)) h /\
        x IN group_carrier(FST(free_module r k))
        ==> h x = group_sum H k (\i. e (x i) (h(free_module_basis r k i)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `x:K->A`] FREE_MODULE_EXPANSION) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         MODULE_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_BASIS_IN_FREE_MODULE)) THEN
  REWRITE_TAC[FREE_MODULE; module_homomorphism] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  UNDISCH_TAC
   `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))` THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`sum_group k (\i:K. ring_additive_group(r:A ring))`;
                 `H:C group`; `h:(K->A)->C`; `k:K->bool`;
                 `\i. RESTRICTION k (\j:K. ring_mul (r:A ring) (x i)
                                      (free_module_basis r k i j))`]
                GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABELIAN_SUM_GROUP; ABELIAN_RING_ADDITIVE_GROUP] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
      ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_TAC THEN
      ASM_REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
                      RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `l:K` THEN DISCH_TAC THEN
      REWRITE_TAC[free_module_basis; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN SIMP_TAC[RING_MUL_LZERO; RING_0; RING_1];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o BETA_RULE o
        SPECL [`(x:K->A) i`; `free_module_basis (r:A ring) (k:K->bool) i`] o
        MATCH_MP MODULE_SMUL) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`(x:K->A) i`; `free_module_basis (r:A ring) (k:K->bool) i`]) THEN
  ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_FREE_MODULE_EQ = prove
 (`!r (k:K->bool) (M:C group#(A->C->C)) f g.
        module r M /\
        module_homomorphism r (free_module r k,M) f /\
        module_homomorphism r (free_module r k,M) g /\
        (!i. i IN k ==> f(free_module_basis r k i) = g(free_module_basis r k i))
        ==> !x. x IN group_carrier(FST(free_module r k)) ==> f x = g x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN GEN_TAC THEN MAP_EVERY X_GEN_TAC [`H:C group`; `e:A->C->C`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `H:C group`; `e:A->C->C`;
                 `f:(K->A)->C`; `x:K->A`]
                MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `H:C group`; `e:A->C->C`;
                 `g:(K->A)->C`; `x:K->A`]
                MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]);;

(* In coordinates, an endomorphism h of r^s has h(x)_j = sum_i x_i h(e_i)_j  *)
(* (FREE_MODULE_ENDOMORPHISM_COORDINATE).                                    *)
let FREE_MODULE_ENDOMORPHISM_COORDINATE = prove
 (`!(r:A ring) (s:K->bool) h x j.
        FINITE s /\
        module_homomorphism r (free_module r s,free_module r s) h /\
        x IN group_carrier(FST(free_module r s)) /\ j IN s
        ==> h x j =
            ring_sum r s (\i. ring_mul r (x i) (h(free_module_basis r s i)
              j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`;
                 `FST(free_module (r:A ring) (s:K->bool))`;
                 `SND(free_module (r:A ring) (s:K->bool))`;
                 `h:(K->A)->K->A`; `x:K->A`]
    MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> SND(free_module (r:A ring) (s:K->bool)) (x i)
              (h(free_module_basis r s i):K->A) IN
            group_carrier(FST(free_module r s))`
  MP_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (s:K->bool))`;
                   `SND(free_module (r:A ring) (s:K->bool))`] MODULE_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FREE_MODULE_COORDINATE THEN EXISTS_TAC `s:K->bool` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]];
    ALL_TAC] THEN
  REWRITE_TAC[FREE_MODULE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:K->bool`; `\i:K. ring_additive_group(r:A ring)`;
                 `s:K->bool`;
                 `\i. RESTRICTION s
                        (\l. ring_mul r ((x:K->A) i)
                               ((h:(K->A)->K->A) (free_module_basis r s i)
                                 l))`;
                 `j:K`]
    GROUP_SUM_SUM_GROUP_COMPONENT) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RESTRICTION]);;

let FREE_MODULE_UNIVERSAL = prove
 (`!r (k:K->bool) (H:C group) (e:A->C->C) v.
        module r (H,e) /\ (!i. i IN k ==> v i IN group_carrier H)
        ==> ?h. module_homomorphism r (free_module r k,(H,e)) h /\
                (!i. i IN k ==> h(free_module_basis r k i) = v i) /\
                (!h'. module_homomorphism r (free_module r k,(H,e)) h' /\
                      (!i. i IN k ==> h'(free_module_basis r k i) = v i)
                      ==> !x. x IN group_carrier(FST(free_module r k))
                              ==> h' x = h x)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\x:K->A. group_sum (H:C group) k
                (\i. (e:A->C->C) (x i) ((v:K->C) i))` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FREE_MODULE;
               GROUP_SUM_FREE_MODULE_BASIS] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `H:C group`; `e:A->C->C`;
                 `h':(K->A)->C`; `x:K->A`]
                MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]);;

let FREE_MODULE_LIFT = prove
 (`!r (k:K->bool) (N:B group#(A->B->B)) (M:C group#(A->C->C)) f g.
        module r N /\ module r M /\
        module_epimorphism r (N,M) f /\
        module_homomorphism r (free_module r k,M) g
        ==> ?h. module_homomorphism r (free_module r k,N) h /\
                (!x. x IN group_carrier(FST(free_module r k))
                     ==> h x IN group_carrier(FST N) /\ f(h x) = g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> (@y. y IN group_carrier(FST(N:B group#(A->B->B))) /\
                 (f:B->C) y = (g:(K->A)->C)(free_module_basis (r:A ring) k i))
            IN group_carrier(FST N) /\
            f(@y. y IN group_carrier(FST N) /\
                  f y = g(free_module_basis (r:A ring) k i)) =
            g(free_module_basis (r:A ring) k i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = `g:(K->A)->C`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `free_module_basis (r:A ring) (k:K->bool) i` o
        CONJUNCT1) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    UNDISCH_TAC `IMAGE (f:B->C) (group_carrier(FST(N:B group#(A->B->B)))) =
                 group_carrier(FST(M:C group#(A->C->C)))` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `FST(N:B group#(A->B->B))`;
                 `SND(N:B group#(A->B->B))`;
                 `\i. @y. y IN group_carrier(FST(N:B group#(A->B->B))) /\
                          (f:B->C) y = (g:(K->A)->C)(free_module_basis (r:A
                              ring) k i)`]
    FREE_MODULE_UNIVERSAL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(K->A)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  EXISTS_TAC `h:(K->A)->B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
       MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = `h:(K->A)->B`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `M:C group#(A->C->C)`;
                   `(f:B->C) o (h:(K->A)->B)`; `g:(K->A)->C`]
      MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
    ASM_SIMP_TAC[o_THM] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `N:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `x:K->A`) THEN ASM_REWRITE_TAC[]]]);;

let MODULE_EPIMORPHISM_FREE_MODULE_CARRIER = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_epimorphism r (free_module r (group_carrier(FST M)),M)
             (\c. group_sum (FST M) (group_carrier(FST M))
                            (\y. SND M (c y) y))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN REWRITE_TAC[MODULE_EPIMORPHISM_GEN; FST] THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier(G:B group)`; `G:B group`;
                 `e:A->B->B`; `\y:B. y`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[FST; SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    EXISTS_TAC `free_module_basis (r:A ring) (group_carrier(G:B group)) x` THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `group_carrier(G:B group)`; `G:B group`;
                   `e:A->B->B`; `\y:B. y`; `x:B`]
      GROUP_SUM_FREE_MODULE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let FREE_MODULE_OPERATIONS = prove
 (`(!(r:A ring) (k:K->bool) x y.
        group_mul (FST(free_module r k)) x y =
        RESTRICTION k (\i. ring_add r (x i) (y i))) /\
   (!(r:A ring) (k:K->bool).
        group_id (FST(free_module r k)) = RESTRICTION k (\i. ring_0 r)) /\
   (!(r:A ring) (k:K->bool) a x.
        SND(free_module r k) a x = RESTRICTION k (\i. ring_mul r a (x i)))`,
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP]);;

let FREE_MODULE_GROUP_SUM_APPLY = prove
 (`!r (s:S->bool) k (w:K->S->A) y.
        FINITE k /\
        (!i. i IN k ==> w i IN group_carrier(FST(free_module r s))) /\
        y IN s
        ==> group_sum (FST(free_module r s)) k w y = ring_sum r k (\i. w i y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`FST(free_module (r:A ring) (s:S->bool))`;
                 `ring_additive_group (r:A ring)`; `\x:S->A. x y`; `k:K->bool`;
                 `w:K->S->A`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; ABELIAN_RING_ADDITIVE_GROUP] THEN CONJ_TAC
     THENL
     [MATCH_MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring)
       (s:S->bool))`;
        `SND(free_module (r:A ring) (s:S->bool))`] MODULE_IMP_ABELIAN_GROUP)
          THEN
      REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                  RING_ADDITIVE_GROUP; CARRIER_FREE_MODULE; IN_ELIM_THM;
                  FREE_MODULE_OPERATIONS; RESTRICTION] THEN
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; o_DEF]]);;

let FREE_MODULE_DIV_MUL_REARRANGE = prove
 (`!(r:A ring) (s:I->bool) a b c d.
        a IN group_carrier(FST(free_module r s)) /\
        b IN group_carrier(FST(free_module r s)) /\
        c IN group_carrier(FST(free_module r s)) /\
        d IN group_carrier(FST(free_module r s))
        ==> group_div (FST(free_module r s))
              (group_mul (FST(free_module r s)) a b)
              (group_mul (FST(free_module r s)) c d) =
            group_mul (FST(free_module r s))
              (group_div (FST(free_module r s)) a c)
              (group_div (FST(free_module r s)) b d) /\
            group_mul (FST(free_module r s))
              (group_div (FST(free_module r s)) a b)
              (group_mul (FST(free_module r s)) c
                (group_div (FST(free_module r s)) b d)) =
            group_div (FST(free_module r s))
              (group_mul (FST(free_module r s)) a c) d`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[FREE_MODULE_OPERATIONS; FREE_MODULE_INV_DIV;
              RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub (r:A ring) (ring_add r a b) (ring_add r c d) =
      ring_add r (ring_sub r a c) (ring_sub r b d)`);
    MATCH_MP_TAC(RING_RULE
     `ring_add (r:A ring) (ring_sub r a b) (ring_add r c (ring_sub r b d)) =
      ring_sub r (ring_add r a c) d`)] THEN
  ASM_SIMP_TAC[]);;

(* Rank 2: vectors of r^{0,1} are equal iff their two coordinates are        *)
(* (FREE_MODULE_2_EQ), and the coordinates of basis vectors, scalar          *)
(* multiples and differences are explicit (FREE_MODULE_2_COORDINATES).       *)
let FREE_MODULE_2_EQ = prove
 (`!(r:A ring) x y.
        x IN group_carrier(FST(free_module r {i:num | i < 2})) /\
        y IN group_carrier(FST(free_module r {i:num | i < 2}))
        ==> (x = y <=> x 0 = y 0 /\ x 1 = y 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN STRIP_TAC THEN
  EQ_TAC THENL [SIMP_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `i < 2` THENL
   [SUBGOAL_THEN `i = 0 \/ i = 1` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[]]);;

let FREE_MODULE_2_COORDINATES = prove
 (`(!(r:A ring) i j.
        i < 2 /\ j < 2
        ==> free_module_basis r {i:num | i < 2} j i =
            if i = j then ring_1 r else ring_0 r) /\
   (!(r:A ring) c x i.
        i < 2
          ==> SND(free_module r {i:num | i < 2}) c x i = ring_mul r c (x i)) /\
   (!(r:A ring) x y i.
        i < 2 ==> group_div (FST(free_module r {i:num | i < 2})) x y i =
                  ring_sub r (x i) (y i))`,
  SIMP_TAC[free_module_basis; FREE_MODULE_OPERATIONS; FREE_MODULE_INV_DIV;
           RESTRICTION; IN_ELIM_THM]);;

let MODULE_HOMOMORPHISM_FREE_MODULE_DIV = prove
 (`!(r:A ring) (s:K->bool) (M:C group#(A->C->C)) f1 f2.
        module_homomorphism r (M,free_module r s) f1 /\
        module_homomorphism r (M,free_module r s) f2
        ==> module_homomorphism r (M,free_module r s)
              (\x. group_div (FST(free_module r s)) (f1 x) (f2 x))`,
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_DIV] THEN
  REWRITE_TAC[FREE_MODULE_OPERATIONS; FREE_MODULE_INV_DIV;
              RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CARRIER_FREE_MODULE; IN_ELIM_THM]) THEN
  FIRST
   [MATCH_MP_TAC(RING_RULE
     `ring_sub (r:A ring) (ring_add r a a') (ring_add r b b') =
      ring_add r (ring_sub r a b) (ring_sub r a' b')`);
    MATCH_MP_TAC(RING_RULE
     `ring_sub (r:A ring) (ring_mul r c a) (ring_mul r c b) =
      ring_mul r c (ring_sub r a b)`)] THEN
  ASM_SIMP_TAC[]);;

let FREE_MODULE_DIV_TRIANGLE = prove
 (`!(r:A ring) (s:K->bool) x y z w.
        x IN group_carrier(FST(free_module r s)) /\
        y IN group_carrier(FST(free_module r s)) /\
        z IN group_carrier(FST(free_module r s)) /\
        w IN group_carrier(FST(free_module r s))
        ==> group_mul (FST(free_module r s))
              (group_div (FST(free_module r s)) x y)
              (group_div (FST(free_module r s)) z x) =
            group_mul (FST(free_module r s))
              (group_div (FST(free_module r s)) z w)
              (group_div (FST(free_module r s)) w y)`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[FREE_MODULE_OPERATIONS; FREE_MODULE_INV_DIV;
              RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add (r:A ring) (ring_sub r x y) (ring_sub r z x) =
    ring_add r (ring_sub r z w) (ring_sub r w y)`) THEN
  ASM_SIMP_TAC[]);;

let FREE_MODULE_SHUFFLE = prove
 (`!(r:A ring) (s:K->bool) u x y.
        u IN group_carrier(FST(free_module r s)) /\
        x IN group_carrier(FST(free_module r s)) /\
        y IN group_carrier(FST(free_module r s))
        ==> group_mul (FST(free_module r s)) u
              (group_inv (FST(free_module r s)) x) =
            group_mul (FST(free_module r s))
              (group_inv (FST(free_module r s)) y)
              (group_mul (FST(free_module r s)) u
                 (group_mul (FST(free_module r s)) y
                    (group_inv (FST(free_module r s)) x)))`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[FREE_MODULE_OPERATIONS; FREE_MODULE_INV_DIV;
              RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add (r:A ring) u (ring_neg r x) =
    ring_add r (ring_neg r y)
      (ring_add r u (ring_add r y (ring_neg r x)))`) THEN
  ASM_SIMP_TAC[]);;

let FREE_MODULE_UNIPOTENT_ISOMORPHISM = prove
 (`!(r:A ring) (s:K->bool) d.
        module_homomorphism r (free_module r s,free_module r s) d /\
        (!x. x IN group_carrier(FST(free_module r s))
             ==> d(d x) = group_id(FST(free_module r s)))
        ==> module_isomorphism r (free_module r s,free_module r s)
              (\x. group_mul (FST(free_module r s)) x (d x)) /\
            (!x. x IN group_carrier(FST(free_module r s))
                 ==> group_div (FST(free_module r s))
                       (group_mul (FST(free_module r s)) x (d x))
                       (d (group_mul (FST(free_module r s)) x (d x))) = x) /\
            (!y. y IN group_carrier(FST(free_module r s))
                 ==> group_mul (FST(free_module r s))
                       (group_div (FST(free_module r s)) y (d y))
                       (d (group_div (FST(free_module r s)) y (d y))) = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`FST(free_module (r:A ring) (s:K->bool))`;
                 `FST(free_module (r:A ring) (s:K->bool))`;
                 `d:(K->A)->K->A`] GROUP_HOMOMORPHISM_DIV) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN);
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(free_module r s))
         ==> group_div (FST(free_module r s))
               (group_mul (FST(free_module r s)) x ((d:(K->A)->K->A) x))
               (d (group_mul (FST(free_module r s)) x (d x))) = x) /\
    (!y. y IN group_carrier(FST(free_module (r:A ring) (s:K->bool)))
         ==> group_mul (FST(free_module r s))
               (group_div (FST(free_module r s)) y (d y))
               (d (group_div (FST(free_module r s)) y (d y))) = y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "left") (LABEL_TAC "right")) THENL
   [CONJ_TAC THEN X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(d:(K->A)->K->A) x IN group_carrier(FST(free_module r s))`
     ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_DIV] THEN
    UNDISCH_TAC `(x:K->A) IN group_carrier(FST(free_module r s))` THEN
    UNDISCH_TAC `(d:(K->A)->K->A) x IN group_carrier(FST(free_module r s))` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; FREE_MODULE_INV_DIV] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:K` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0] THEN
    TRY(MATCH_MP_TAC(RING_RULE
      `ring_sub (r:A ring) (ring_add r x y) (ring_add r y (ring_0 r)) = x`)
        THEN
        ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC(RING_RULE
      `ring_add (r:A ring) (ring_sub r x y) (ring_sub r y (ring_0 r)) = x`)
        THEN
        ASM_SIMP_TAC[] THEN NO_TAC) THEN
    (MP_TAC(ISPECL [`s:K->bool`; `x:K->A`; `i:K`] IN_EXTENSIONAL_UNDEFINED) THEN
     ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[IN]; DISCH_THEN(ACCEPT_TAC o SYM)]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r /\ s ==> p /\ q /\ r /\ s`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL_GEN THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID];
    DISCH_THEN(ACCEPT_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN);
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:K->A` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      DISCH_TAC THEN
      EXISTS_TAC `group_div (FST(free_module (r:A ring) (s:K->bool))) y
                    ((d:(K->A)->K->A) y)` THEN
      ASM_SIMP_TAC[GROUP_DIV]];
    MAP_EVERY X_GEN_TAC [`x:K->A`; `y:K->A`] THEN STRIP_TAC THEN
    REMOVE_THEN "left" (fun th -> MP_TAC(SPEC `y:K->A` th) THEN
                                  MP_TAC(SPEC `x:K->A` th)) THEN
    ASM_SMT_TAC[]]);;

let FREE_MODULE_CORRECTION = prove
 (`!(R:B ring) (s:V->bool) b c.
        FINITE s /\
        (!v. v IN s ==> b v IN ring_carrier R /\ c v IN ring_carrier R)
        ==> module_homomorphism R (free_module R s,free_module R s)
             (\w. RESTRICTION s
                   (\v. ring_sub R (w v)
                         (ring_mul R (ring_sum R s (\u. ring_mul R (b u) (w u)))
                                     (c v))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w:V->B.
        ring_sum R s (\u. ring_mul R (b u) (RESTRICTION s w u)) =
        ring_sum R s (\u. ring_mul R (b u) (w u))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; CARRIER_FREE_MODULE; IN_ELIM_THM;
              FREE_MODULE_OPERATIONS] THEN
  ASM_REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:V->B` THEN STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; RING_SUB; RING_MUL; RING_SUM];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:V->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    MAP_EVERY X_GEN_TAC [`w:V->B`; `w':V->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_UNIQUE; REWRITE_RULE[IN]
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; RING_SUM_ADD; RING_MUL; RING_ADD] THEN
    SUBGOAL_THEN
     `ring_sum R s (\u. ring_mul R (b u) (ring_add R (w u) (w' u))) =
      ring_add R (ring_sum R s (\u. ring_mul R (b u) (w u)))
       (ring_sum R s (\u. ring_mul R ((b:V->B) u) (w' u)))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_SUM_ADD; RING_MUL] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_ADD_LDISTRIB];
      ALL_TAC] THEN
    MP_TAC(ISPECL
       [`R:B ring`; `s:V->bool`; `\u. ring_mul R ((b:V->B) u) (w u)`]
       RING_SUM) THEN
    MP_TAC(ISPECL
       [`R:B ring`; `s:V->bool`; `\u. ring_mul R ((b:V->B) u) (w' u)`]
       RING_SUM) THEN
    SPEC_TAC(`ring_sum R s (\u. ring_mul R ((b:V->B) u) (w u))`,`l:B`) THEN
    SPEC_TAC(`ring_sum R s (\u. ring_mul R ((b:V->B) u) (w' u))`,`l':B`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(w:V->B) v IN ring_carrier R /\
      (w':V->B) v IN ring_carrier R /\
      (c:V->B) v IN ring_carrier R` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    RING_TAC;
    MAP_EVERY X_GEN_TAC [`a:B`; `w:V->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_UNIQUE; REWRITE_RULE[IN]
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `ring_sum R s (\u. ring_mul R (b u) (ring_mul R a (w u))) =
      ring_mul R a (ring_sum R s (\u. ring_mul R ((b:V->B) u) (w u)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:V` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(w:V->B) u IN ring_carrier R /\ (b:V->B) u IN ring_carrier R`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      RING_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
       [`R:B ring`; `s:V->bool`; `\u. ring_mul R ((b:V->B) u) (w u)`]
       RING_SUM) THEN
    SPEC_TAC(`ring_sum R s (\u. ring_mul R ((b:V->B) u) (w u))`,`l:B`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:V->B) v IN ring_carrier R /\ (c:V->B) v IN ring_carrier R`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    RING_TAC]);;

let SUBMODULE_FREE_MODULE_SUPPORT = prove
 (`!(r:A ring) (k:K->bool) (t:K->bool).
        submodule r (free_module r k)
         {y | y IN group_carrier(FST(free_module r k)) /\
              !i. i IN k /\ ~(i IN t) ==> (y:K->A) i = ring_0 r}`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ID];
    REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN SIMP_TAC[RESTRICTION];
    GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RESTRICTION; RING_NEG_0];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; RING_ADD_LZERO;
                   RING_0]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MODULE_NORM_TAC[];
      ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; RING_MUL_RZERO]]]);;

let SUBMODULE_FREE_MODULE_COORDINATES = prove
 (`!(r:A ring) (k:K->bool) j.
        ring_ideal r j
        ==> submodule r (free_module r k)
             {y | y IN group_carrier(FST(free_module r k)) /\
                  !i. i IN k ==> (y:K->A) i IN j}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ID];
    ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_RING_IDEAL_0];
    GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_RING_IDEAL_NEG];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_RING_IDEAL_ADD]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MODULE_NORM_TAC[];
      ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION;
                   IN_RING_IDEAL_LMUL]]]);;

let MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module_homomorphism r (prod_module M N,M) FST /\
        module_homomorphism r (prod_module M N,N) SND`,
  REWRITE_TAC[FORALL_PAIR_THM; prod_module; module_homomorphism;
              GROUP_HOMOMORPHISM; PROD_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_CROSS] THEN
  SIMP_TAC[FORALL_PAIR_THM]);;

let MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        module r (G,e) /\ module r (H,f)
        ==> module_homomorphism r ((G,e),prod_module (G,e) (H,f))
                                  (\x. x,group_id H) /\
            module_homomorphism r ((H,f),prod_module (G,e) (H,f))
                                  (\y. group_id G,y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[prod_module; module_homomorphism; GROUP_HOMOMORPHISM;
              PROD_GROUP; SUBSET; FORALL_IN_IMAGE; IN_CROSS] THEN
  MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID]);;

let MODULE_HOMOMORPHISM_PROD_MODULE_SUM = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) h1 h2.
        module r (P,g) /\
        module_homomorphism r ((G,e),(P,g)) h1 /\
        module_homomorphism r ((H,f),(P,g)) h2
        ==> module_homomorphism r (prod_module (G,e) (H,f),(P,g))
                                  (\z. group_mul P (h1(FST z)) (h2(SND z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!a b c d. a IN group_carrier P /\ b IN group_carrier P /\
              c IN group_carrier P /\ d IN group_carrier P
              ==> group_mul P (group_mul P a b) (group_mul P c d) =
                  group_mul P (group_mul P a c) (group_mul P (b:D) d)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[abelian_group];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; GROUP_HOMOMORPHISM;
                              SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[prod_module; module_homomorphism; GROUP_HOMOMORPHISM;
              PROD_GROUP; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
              IN_CROSS; FST; SND] THEN
  MODULE_ASM_SIMP_TAC[GROUP_MUL]);;

let MODULE_HOMOMORPHISM_PAIRED = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) h k.
        module_homomorphism r (M,prod_module N P) (\x. h x,k x) <=>
        module_homomorphism r (M,N) h /\ module_homomorphism r (M,P) k`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_homomorphism; prod_module; GROUP_HOMOMORPHISM_PAIRED] THEN
  REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;

(* Polynomial rings as free modules. r[X_s] is the free r-module on the      *)
(* monomials, a family of coefficients giving the polynomial with those      *)
(* coefficients (MODULE_ISOMORPHISM_FREE_POLY_RING). For a univariate d      *)
(* whose leading coefficient is a unit, division with remainder makes the    *)
(* cosets of 1, t, ..., t^(n-1), n the degree of d, a basis of r[t]/(d)      *)
(* (MODULE_ISOMORPHISM_FREE_QUOTIENT_POLY_RING).                             *)
let MODULE_ISOMORPHISM_FREE_POLY_RING = prove
 (`!(r:A ring) (s:V->bool).
        module_isomorphism r
         (free_module r {m | monomial s m},
          algebra_module (r,poly_ring r s) (poly_const r))
         (\c m. if monomial s m then c m else ring_0 r)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(FST(free_module r {m:V->num | monomial s m}))
        ==> (\m. if monomial s m then (c:(V->num)->A) m else ring_0 r) IN
            ring_carrier(poly_ring r s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:(V->num)->A` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries;
                poly_vars] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      REWRITE_TAC[monomial] THEN MESON_TAC[INFINITE];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{i | i IN {m:V->num | monomial s m} /\
                       ~((c:(V->num)->A) i = ring_0 r)}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
      REWRITE_TAC[monomial] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM;
              MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[algebra_module; FST; SND; RING_ADDITIVE_GROUP;
              FREE_MODULE_OPERATIONS] THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[POLY_RING; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; poly_add; RESTRICTION; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:(V->num)->A` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; POLY_RING] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[POLY_MUL_CONST] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; poly_add; RESTRICTION; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `p:(V->num)->A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:(V->num)->A` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:(V->num)->A` o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; POLY_RING];
      STRIP_TAC THEN
      EXISTS_TAC `RESTRICTION {m:V->num | monomial s m} (p:(V->num)->A)` THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_polynomial; ring_powerseries;
                                  poly_vars;
                                  UNIONS_SUBSET; FORALL_IN_GSPEC]) THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        POP_ASSUM MP_TAC THEN REWRITE_TAC[monomial] THEN
        ASM_SMT_TAC[INFINITE];
        ASM_SIMP_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{m:V->num | ~((p:(V->num)->A) m = ring_0 r)}` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]];
    MAP_EVERY X_GEN_TAC [`x:(V->num)->A`; `y:(V->num)->A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `{m:V->num | monomial s m}` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[IN]; ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `m:V->num` o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_ISOMORPHISM_FREE_QUOTIENT_POLY_RING = prove
 (`!(r:A ring) d.
     d IN ring_carrier(poly_ring r (:1)) /\
     ring_unit r (coeff (poly_deg r d) d)
     ==> module_isomorphism r
          (free_module r {k | k < poly_deg r d},
           algebra_module
            (r,quotient_ring (poly_ring r (:1))
                             (ideal_generated (poly_ring r (:1)) {d}))
            (ring_coset (poly_ring r (:1))
                        (ideal_generated (poly_ring r (:1)) {d}) o
             poly_const r))
          (\c. ring_coset (poly_ring r (:1))
                          (ideal_generated (poly_ring r (:1)) {d})
                (\m. if m one < poly_deg r d then c(m one) else ring_0 r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = poly_deg (r:A ring) (d:(1->num)->A)` THEN
  SUBGOAL_THEN
   `!c. (!i. i < n ==> (c:num->A) i IN ring_carrier r)
        ==> (\m:1->num. if m one < n then c(m one) else ring_0 r) IN
            ring_carrier(poly_ring r (:1)) /\
            (poly_deg r (\m:1->num. if m one < n then c(m one) else ring_0 r)
             < n \/
             (\m:1->num. if m one < n then c(m one) else ring_0 r) =
             ring_0(poly_ring r (:1)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; POLY_RING_CLAUSES] THEN
      REWRITE_TAC[RING_POLYNOMIAL_COEFF; coeff] THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN
        MESON_TAC[]];
      DISCH_TAC THEN
      ASM_CASES_TAC
       `(\m:1->num. if m one < n then (c:num->A)(m one) else ring_0 r) =
        ring_0(poly_ring r (:1))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ARITH_RULE `(n <= x ==> F) ==> x < n:num`) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`;
        `\m:1->num. if m one < n then (c:num->A)(m one) else ring_0 r`]
        POLY_TOP_NONZERO) THEN
      ASM_REWRITE_TAC[coeff] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[NOT_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (poly_ring (r:A ring) (:1))
               (ideal_generated (poly_ring r (:1)) {d})`
  ASSUME_TAC THENL [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM;
              MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[algebra_module; FST; SND; RING_ADDITIVE_GROUP;
              FREE_MODULE_OPERATIONS; o_THM] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
       EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th -> 
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_ADD th)]) THEN
      AP_TERM_TAC THEN REWRITE_TAC[POLY_RING; poly_add; FUN_EQ_THM] THEN
      X_GEN_TAC `m:1->num` THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_const r (a:A) IN ring_carrier(poly_ring r (:1))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> 
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
    AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num->A` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[POLY_MUL_CONST] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th -> 
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_ADD th)]) THEN
      AP_TERM_TAC THEN REWRITE_TAC[POLY_RING; poly_add; FUN_EQ_THM] THEN
      X_GEN_TAC `m:1->num` THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
    ALL_TAC; ALL_TAC] THENL
  [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
     GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
     X_GEN_TAC `X:((1->num)->A)->bool` THEN EQ_TAC THENL
      [DISCH_THEN(X_CHOOSE_THEN `x:num->A` STRIP_ASSUME_TAC) THEN
       EXISTS_TAC
        `\m:1->num. if m one < n then (x:num->A)(m one) else ring_0 r` THEN
       ASM_SIMP_TAC[];
       DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC)] THEN
     MP_TAC(ISPECL [`r:A ring`; `q:(1->num)->A`; `d:(1->num)->A`]
       POLY_DEG_REM) THEN
     MP_TAC(ISPECL [`r:A ring`; `q:(1->num)->A`; `d:(1->num)->A`]
       POLY_DIVIDES_REM) THEN
     MP_TAC(ISPECL [`r:A ring`; `q:(1->num)->A`; `d:(1->num)->A`] POLY_REM) THEN
     ASM_REWRITE_TAC[] THEN
     ABBREV_TAC `t = poly_rem (r:A ring) q d` THEN REPEAT DISCH_TAC THEN
     EXISTS_TAC `RESTRICTION {k:num | k < n} (\i. coeff i (t:(1->num)->A))` THEN
     REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
     REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
     SUBGOAL_THEN `ring_polynomial r (t:(1->num)->A)` ASSUME_TAC THENL
      [ASM_SMT_TAC[RING_POLYNOMIAL; POLY_RING_CLAUSES]; ALL_TAC] THEN
     REPEAT CONJ_TAC THENL
      [ASM_REWRITE_TAC[] THEN
       TRANS_TAC EQ_TRANS
        `ring_coset (poly_ring r (:1)) (ideal_generated (poly_ring r (:1)) {d})
                    (t:(1->num)->A)` THEN
       CONJ_TAC THENL
        [ASM_SIMP_TAC[RING_COSET_EQ; IDEAL_GENERATED_SING; IN_ELIM_THM];
         AP_TERM_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
         X_GEN_TAC `k:num` THEN GEN_REWRITE_TAC RAND_CONV [COEFF] THEN
         BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
         FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
          [MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[] THEN
           ASM_ARITH_TAC;
           ASM_REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_0]]];
       ASM_SIMP_TAC[COEFF_IN_CARRIER; RING_POLYNOMIAL_IMP_POWERSERIES];
       MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
       REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]];
   MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
     SUBGOAL_THEN
      `(\m:1->num. if m one < n then (x:num->A)(m one) else ring_0 r) =
       (\m:1->num. if m one < n then (y:num->A)(m one) else ring_0 r)`
     MP_TAC THENL
      [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
       FIRST_ASSUM((fun th -> MP_TAC(SPEC `y:num->A` th) THEN
                              MP_TAC(SPEC `x:num->A` th)) o
         check (fun th -> is_forall(concl th) &&
                          type_of(fst(dest_forall(concl th))) = `:num->A`)) THEN
       ASM_REWRITE_TAC[] THEN
       REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
       ASM_SIMP_TAC[RING_COSET_EQ; IDEAL_GENERATED_SING; IN_ELIM_THM] THEN
       DISCH_TAC THEN
       MP_TAC(ISPECL [`r:A ring`;
         `\m:1->num. if m one < n then (x:num->A)(m one) else ring_0 r`;
         `d:(1->num)->A`;
         `\m:1->num. if m one < n then (y:num->A)(m one) else ring_0 r`]
         POLY_REM_UNIQUE) THEN
       MP_TAC(ISPECL [`r:A ring`;
         `\m:1->num. if m one < n then (x:num->A)(m one) else ring_0 r`;
         `d:(1->num)->A`;
         `\m:1->num. if m one < n then (x:num->A)(m one) else ring_0 r`]
         POLY_REM_UNIQUE) THEN
       ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0];
       DISCH_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
       EXISTS_TAC `{k:num | k < n}` THEN
       REPEAT CONJ_TAC THENL
        [ASM_REWRITE_TAC[IN]; ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
       REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
       FIRST_X_ASSUM(MP_TAC o C AP_THM `\v:1. (k:num)` o
         check (is_eq o concl)) THEN
       ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphisms of products and of finite direct sums: componentwise         *)
(* isomorphisms, the symmetry of binary products, dropping a trivial factor, *)
(* reindexing along bijections, free modules on finite sets, and direct sums *)
(* over a disjoint union, a singleton and an insertion. Likewise             *)
(* product_module (a INSERT k) M is M a x product_module k M for a not in k  *)
(* (ISOMORPHIC_PRODUCT_MODULE_INSERT).                                       *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_MODULE_PROD_MODULE = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
     (N1:D group#(A->D->D)) (N2:E group#(A->E->E)).
        isomorphic_module r (M1,N1) /\ isomorphic_module r (M2,N2)
        ==> isomorphic_module r (prod_module M1 M2,prod_module N1 N2)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `H1:D group`; `d1:A->D->D`; `H2:E group`; `d2:A->E->E`] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_homomorphism;
              prod_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `f1:B->D` STRIP_ASSUME_TAC)
                             (X_CHOOSE_THEN `f2:C->E` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\(x:B,y:C). (f1:B->D) x,(f2:C->E) y` THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_PAIRED2; GROUP_ISOMORPHISM_PAIRED2] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
  ASM_SIMP_TAC[]);;

let ISOMORPHIC_MODULE_PROD_MODULE_SYM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (prod_module M N,prod_module N M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_homomorphism;
              prod_module; group_isomorphism] THEN
  EXISTS_TAC `\(x:B,y:C). y,x` THEN
  MP_TAC(ISPECL [`G:B group`; `H:C group`]
    GROUP_ISOMORPHISMS_PROD_GROUP_SWAP) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN SMT_TAC[group_isomorphisms]);;

let ISOMORPHIC_MODULE_PROD_MODULE_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        trivial_group(FST M) ==> isomorphic_module r (prod_module M N,N)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  REWRITE_TAC[FST] THEN DISCH_TAC THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_homomorphism;
              prod_module] THEN
  EXISTS_TAC `SND:B#C->C` THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM_SND; GROUP_HOMOMORPHISM_SND] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS]);;

let ISOMORPHIC_PRODUCT_MODULE_BIJECTIONS = prove
 (`!r s (M:K->B group#(A->B->B)) t (N:L->C group#(A->C->C)) f g.
        (!x. x IN s ==> f x IN t /\ g(f x) = x) /\
        (!y. y IN t ==> g y IN s /\ f(g y) = y) /\
        (!i. i IN s ==> isomorphic_module r (M i,N(f i)))
        ==> isomorphic_module r (product_module s M,product_module t N)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`H:L->C group`; `d:L->A->C->C`; `f:K->L`; `g:L->K`] THEN
  REPLICATE_TAC 2 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[product_module; FST; SND; ETA_AX] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; group_isomorphism] THEN
  REWRITE_TAC[RIGHT_AND_EXISTS_THM] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:K->B->C`; `k:K->C->B`] THEN
  REWRITE_TAC[group_isomorphisms; module_homomorphism; FORALL_AND_THM;
              TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\(x:K->B). RESTRICTION t (\j:L. (h:K->B->C) (g j) (x (g j)))`;
    `\(y:L->C). RESTRICTION s (\i:K. (k:K->C->B) i (y (f i)))`] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `q /\ p /\ r ==> (p /\ q) /\ p /\ r`) THEN CONJ_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `x:K->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `j:L` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(g:L->K) j IN s /\ (f:K->L)(g j) = j` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; PRODUCT_GROUP; FORALL_IN_GSPEC;
    IMP_CONJ; CARTESIAN_PRODUCT_AS_RESTRICTIONS] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_COMPONENTWISE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PRODUCT_GROUP] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN SIMP_TAC[RESTRICTION] THEN
  CONJ_TAC THENL [X_GEN_TAC `j:L`; X_GEN_TAC `i:K`] THEN
  DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THENL
   [EXISTS_TAC `(G:K->B group) (g(j:L))`;
    EXISTS_TAC `(H:L->C group) (f(i:K))`] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_PRODUCT_PROJECTION] THEN
  ASM_MESON_TAC[]);;

let ISOMORPHIC_SUM_MODULE_BIJECTIONS = prove
 (`!r s (M:K->B group#(A->B->B)) t (N:L->C group#(A->C->C)) f g.
        FINITE s /\
        (!x. x IN s ==> f x IN t /\ g(f x) = x) /\
        (!y. y IN t ==> g y IN s /\ f(g y) = y) /\
        (!i. i IN s ==> isomorphic_module r (M i,N(f i)))
        ==> isomorphic_module r (sum_module s M,sum_module t N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(t:L->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `t = IMAGE (f:K->L) s` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[FINITE_IMAGE]];
    ASM_SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE] THEN
    MATCH_MP_TAC ISOMORPHIC_PRODUCT_MODULE_BIJECTIONS THEN
    MAP_EVERY EXISTS_TAC [`f:K->L`; `g:L->K`] THEN ASM_REWRITE_TAC[]]);;

let ISOMORPHIC_FREE_MODULE_NUMSEG = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k
        ==> isomorphic_module r (free_module r (1..CARD k),free_module r k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITE_INDEX_NUMSEG]) THEN
  ABBREV_TAC `n = CARD(k:K->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->K`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `!i. i IN 1..n ==> (@j. j IN 1..n /\ (f:num->K) j = f i) = i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[free_module] THEN
  MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
  MAP_EVERY EXISTS_TAC
   [`f:num->K`; `\x:K. @i. i IN 1..n /\ (f:num->K) i = x`] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; ring_module; ISOMORPHIC_MODULE_REFL] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; FUN_IN_IMAGE]);;

let ISOMORPHIC_SUM_MODULE_DISJOINT_UNION = prove
 (`!r k l (M:K->B group#(A->B->B)).
        DISJOINT k l
        ==> isomorphic_module r
             (sum_module (k UNION l) M,
              prod_module (sum_module k M) (sum_module l M))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN DISCH_TAC THEN
  REWRITE_TAC[sum_module; prod_module; FST; SND; ETA_AX] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_homomorphism] THEN
  EXISTS_TAC `\f:K->B. RESTRICTION k f,RESTRICTION l f` THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_SUM_GROUP_DISJOINT_UNION;
               GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; IN_UNION]);;

let ISOMORPHIC_SUM_MODULE_SING = prove
 (`!r i (M:K->B group#(A->B->B)). isomorphic_module r (sum_module {i} M,M i)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:K}`;
                 `\i:K. (G:K->B group) i,(e:K->A->B->B) i`; `i:K`]
    MODULE_HOMOMORPHISM_SUM_PROJECTION) THEN
  REWRITE_TAC[IN_SING; sum_module; FST; SND; ETA_AX] THEN DISCH_TAC THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism] THEN
  EXISTS_TAC `\x:K->B. x i` THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM_SUM_PROJECTION]);;

let ISOMORPHIC_SUM_MODULE_INSERT = prove
 (`!r i k (M:K->B group#(A->B->B)).
        ~(i IN k)
        ==> isomorphic_module r
             (sum_module (i INSERT k) M,prod_module (M i) (sum_module k M))`,
  REPEAT STRIP_TAC THEN
  SUBST1_TAC(SET_RULE `(i:K) INSERT k = {i} UNION k`) THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module (sum_module {i:K} (M:K->B group#(A->B->B)))
                (sum_module k M)` THEN
  ASM_SIMP_TAC[ISOMORPHIC_SUM_MODULE_DISJOINT_UNION; DISJOINT_SING] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULE THEN
  REWRITE_TAC[ISOMORPHIC_SUM_MODULE_SING; ISOMORPHIC_MODULE_REFL]);;

let ISOMORPHIC_PRODUCT_MODULE_INSERT = prove
 (`!r k a (M:K->B group#(A->B->B)).
        ~(a IN k)
        ==> isomorphic_module r
             (product_module (a INSERT k) M,
              prod_module (M a) (product_module k M))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
  EXISTS_TAC `\x:K->B. x a,RESTRICTION k x` THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; product_module; PROD_MODULE_ALT;
              FST; SND] THEN
  REWRITE_TAC[module_homomorphism; GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM;
              PRODUCT_GROUP; PROD_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_CROSS; IN_CARTESIAN_PRODUCT; IN_INSERT] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[PAIR_EQ; RESTRICTION_EXTENSION; RESTRICTION; IN_INSERT];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[PAIR_EQ; RESTRICTION_EXTENSION; RESTRICTION; IN_INSERT];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[PAIR_EQ; RESTRICTION_EXTENSION; RESTRICTION; IN_INSERT];
    REWRITE_TAC[EXTENSION] THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REWRITE_TAC[IN_IMAGE; IN_CROSS; PAIR_EQ; FST; SND] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_INSERT] THEN
    MAP_EVERY X_GEN_TAC [`y:B`; `z:K->B`] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
      STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE
       [SET_RULE `EXTENSIONAL s (f:K->B) <=> f IN EXTENSIONAL s`;
        IN_EXTENSIONAL]) THEN
      EXISTS_TAC
       `RESTRICTION (a INSERT k) (\i. if i = a then y else (z:K->B) i)` THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[RESTRICTION; IN_INSERT; FUN_EQ_THM] THEN
      CONJ_TAC THEN X_GEN_TAC `i:K` THENL
       [ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[] THENL
         [ASM_CASES_TAC `i:K = a` THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
          ASM_MESON_TAC[]];
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]];
    REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION] THEN
    REWRITE_TAC[SET_RULE `EXTENSIONAL s (f:K->B) <=> f IN EXTENSIONAL s`;
                IN_EXTENSIONAL; IN_INSERT] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
    ASM_CASES_TAC `i:K = a` THENL
     [ASM_REWRITE_TAC[]; ASM_CASES_TAC `(i:K) IN k` THEN ASM_MESON_TAC[]]]);;

(* A split surjection with a free cyclic kernel. If f: N -> M has a section  *)
(* i (f o i = I on M) and its kernel is r g with ann(g) = 0, then M (+) r is *)
(* isomorphic to N by (x,a) |-> i(x) + a g                                   *)
(* (MODULE_ISOMORPHISM_SPLIT_CYCLIC_KERNEL,                                  *)
(* ISOMORPHIC_MODULE_SPLIT_CYCLIC_KERNEL).                                   *)
let MODULE_ISOMORPHISM_SPLIT_CYCLIC_KERNEL = prove
 (`!r (N:B group#(A->B->B)) (M:C group#(A->C->C)) f i g.
        module r N /\ module r M /\
        module_homomorphism r (N,M) f /\ module_homomorphism r (M,N) i /\
        (!x. x IN group_carrier(FST M) ==> f(i x) = x) /\
        g IN group_carrier(FST N) /\ f g = group_id(FST M) /\
        (!w. w IN group_carrier(FST N) /\ f w = group_id(FST M)
             ==> ?a. a IN ring_carrier r /\ w = SND N a g) /\
        (!a. a IN ring_carrier r /\ SND N a g = group_id(FST N)
             ==> a = ring_0 r)
        ==> module_isomorphism r (prod_module M (ring_module r),N)
             (\z. group_mul (FST N) (i(FST z)) (SND N (SND z) g))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `d:A->C->C`;
    `f:B->C`; `i:C->B`; `g:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier H ==> (i:C->B) x IN group_carrier G) /\
    (!w. w IN group_carrier G ==> (f:B->C) w IN group_carrier H)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REWRITE_RULE[FORALL_PAIR_THM; FST]
                    MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r (prod_module (H,d) (ring_module r),(G,e))
     (\z. group_mul G ((i:C->B)(FST z)) ((e:A->B->B) (SND z) g))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_module] THEN
    MP_TAC(ISPECL [`r:A ring`; `H:C group`; `d:A->C->C`;
                   `ring_additive_group r:A group`; `ring_mul r:A->A->A`;
                   `G:B group`; `e:A->B->B`; `i:C->B`;
                   `\a:A. (e:A->B->B) a g`]
      MODULE_HOMOMORPHISM_PROD_MODULE_SUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
  REWRITE_TAC[ring_module; prod_module; FST] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
    REWRITE_RULE[ring_module; prod_module]) THEN
  SIMP_TAC[GROUP_ISOMORPHISM] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[PROD_GROUP; RING_ADDITIVE_GROUP] THEN CONJ_TAC
  THENL
   [SUBGOAL_THEN `group_homomorphism(G,H) (f:B->C)` ASSUME_TAC THENL
      [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
     FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th) THEN
                           ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV th)) THEN
     REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST; SND] THEN
     X_GEN_TAC `w:B` THEN EQ_TAC THENL
      [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[GROUP_MUL];
       DISCH_TAC] THEN
     SUBGOAL_THEN `(f:B->C) w IN group_carrier H /\
                   (i:C->B)(f w) IN group_carrier G`
     STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
     FIRST_X_ASSUM(MP_TAC o SPEC
      `group_mul G (group_inv G ((i:C->B)((f:B->C) w))) w` o
      check (is_exists o rand o snd o strip_forall o concl)) THEN
     ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_LINV] THEN
     DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
     MAP_EVERY EXISTS_TAC [`(f:B->C) w`; `a:A`] THEN
     ASM_SIMP_TAC[] THEN
     FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
     ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND; PAIR_EQ] THEN
     MAP_EVERY X_GEN_TAC [`x:C`; `a:A`; `y:C`; `b:A`] THEN STRIP_TAC THEN
     SUBGOAL_THEN
      `!a x. a IN ring_carrier (r:A ring) /\ x IN group_carrier G
             ==> (f:B->C)((e:A->B->B) a x) = (d:A->C->C) a (f x)`
     ASSUME_TAC THENL [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
     SUBGOAL_THEN `group_homomorphism(G,H) (f:B->C)` ASSUME_TAC THENL
      [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
     FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
     SUBGOAL_THEN `x:C = y` SUBST_ALL_TAC THENL
      [FIRST_X_ASSUM(MP_TAC o AP_TERM `f:B->C` o check (is_eq o concl)) THEN
       MODULE_ASM_SIMP_TAC[GROUP_MUL_RID];
       ALL_TAC] THEN
     REWRITE_TAC[] THEN
     FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
     MODULE_ASM_SIMP_TAC[GROUP_MUL_LCANCEL] THEN DISCH_TAC THEN
     SUBGOAL_THEN `ring_sub (r:A ring) a b = ring_0 r` MP_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN
       MODULE_ASM_SIMP_TAC[RING_SUB; GROUP_DIV_REFL];
       ASM_SIMP_TAC[RING_SUB_EQ_0]]]);;

let ISOMORPHIC_MODULE_SPLIT_CYCLIC_KERNEL = prove
 (`!r (N:B group#(A->B->B)) (M:C group#(A->C->C)) f i g.
        module r N /\ module r M /\
        module_homomorphism r (N,M) f /\ module_homomorphism r (M,N) i /\
        (!x. x IN group_carrier(FST M) ==> f(i x) = x) /\
        g IN group_carrier(FST N) /\ f g = group_id(FST M) /\
        (!w. w IN group_carrier(FST N) /\ f w = group_id(FST M)
             ==> ?a. a IN ring_carrier r /\ w = SND N a g) /\
        (!a. a IN ring_carrier r /\ SND N a g = group_id(FST N)
             ==> a = ring_0 r)
        ==> isomorphic_module r (prod_module M (ring_module r),N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_SPLIT_CYCLIC_KERNEL) THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Images and preimages of submodules and spans (the image of a span also    *)
(* for arbitrary pairs M and N, MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN); the span *)
(* of s as the image of the free module on s (finite linear combinations),   *)
(* and the free module on k as isomorphic to M when the b_i (i IN k) span M  *)
(* with unique coefficients; finitely generated modules, also up to          *)
(* isomorphism; annihilators: they are ideals, the general-pair form of the  *)
(* definition, isomorphism invariance, the annihilator of a direct sum, of r *)
(* itself and of a quotient M/n, and Ann(M) is proper iff M is nonzero; the  *)
(* ideal of the scalars taking x, or all of M, into a submodule, and the     *)
(* submodule of the x that a set of scalars takes into it (for the zero      *)
(* submodule, the x that the set kills, SUBMODULE_TORSION_BY_SET).           *)
(* Homomorphisms that agree on a set agree on its span, and the span of the  *)
(* cosets of s in a quotient. A module isomorphism h carries the submodule   *)
(* generated by s isomorphically onto the one generated by h(s)              *)
(* (MODULE_ISOMORPHISM_SUBMODULE_GENERATED_IMAGE), and M/t is isomorphic to  *)
(* N/h(t) (ISOMORPHIC_QUOTIENT_MODULE_ISOMORPHISM); for an epimorphism f,    *)
(* M/(s + ker f) is isomorphic to N/f(s)                                     *)
(* (ISOMORPHIC_QUOTIENT_MODULE_EPIMORPHIC_IMAGE).                            *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_HOMOMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f s.
        module r M /\ module r N /\
        module_homomorphism r (M,N) f /\ submodule r M s
        ==> submodule r N (IMAGE f s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`] THEN
  REWRITE_TAC[module_homomorphism; submodule] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
              MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(e:A->B->B) a x` THEN
  ASM_SIMP_TAC[]);;

let SUBMODULE_HOMOMORPHIC_PREIMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f t.
        module r (G,e) /\ module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) f /\ submodule r (G',e') t
        ==> submodule r (G,e) {x | x IN group_carrier G /\ f x IN t}`,
  REWRITE_TAC[module_homomorphism; submodule] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_HOMOMORPHIC_PREIMAGE]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN MODULE_ASM_SIMP_TAC[]);;

let MODULE_SPAN_HOMOMORPHIC_IMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f s.
        module r (G,e) /\ module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) f /\ s SUBSET group_carrier G
        ==> IMAGE f (module_span r (G,e) s) =
            module_span r (G',e') (IMAGE f s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `IMAGE (f:B->C) s SUBSET group_carrier G'` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `s SUBSET {x | x IN group_carrier(G:B group) /\ (f:B->C) x IN t}
      ==> IMAGE f s SUBSET t`) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
      MAP_EVERY EXISTS_TAC [`G':C group`; `e':A->C->C`] THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
      MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`;
                     `IMAGE (f:B->C) s`] MODULE_SPAN_SUPERSET) THEN
      ASM SET_TAC[]];
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(G:B group,e:A->B->B)` THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
                    MODULE_SPAN_SUPERSET) THEN
      ASM SET_TAC[]]]);;

let MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f s.
        module r M /\ module r N /\ module_homomorphism r (M,N) f /\
        s SUBSET group_carrier(FST M)
        ==> IMAGE f (module_span r M s) = module_span r N (IMAGE f s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_SPAN_HOMOMORPHIC_IMAGE]);;

let MODULE_ISOMORPHISM_SUBMODULE_GENERATED_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) h s.
        module r M /\ module r N /\ module_isomorphism r (M,N) h /\
        s SUBSET group_carrier(FST M)
        ==> module_isomorphism r
             (submodule_generated r M s,submodule_generated r N (IMAGE h s)) h`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                       `e':A->C->C`; `h:B->C`; `s:B->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[submodule_generated] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_BETWEEN_SUBMODULES THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
  MATCH_MP_TAC MODULE_SPAN_HOMOMORPHIC_IMAGE THEN
  ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let ISOMORPHIC_QUOTIENT_MODULE_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) h t.
        module r M /\ module r N /\ module_isomorphism r (M,N) h /\
        submodule r M t
        ==> isomorphic_module r
             (quotient_module M t,quotient_module N (IMAGE h t))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                       `e':A->C->C`; `h:B->C`; `t:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `submodule r (H:C group,e':A->C->C) (IMAGE (h:B->C) t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN
    ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `quotient_module (H:C group,e':A->C->C) (IMAGE (h:B->C) t)`;
                 `right_coset (H:C group) (IMAGE (h:B->C) t) o h`]
    ISOMORPHIC_MODULE_EPIMORPHISM_QUOTIENT) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`; `IMAGE (h:B->C) t`]
      MODULE_EPIMORPHISM_RIGHT_COSET) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_EPIMORPHISM) THEN
    REWRITE_TAC[quotient_module; module_epimorphism] THEN
    SMT_TAC[MODULE_HOMOMORPHISM_COMPOSE; GROUP_EPIMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel
     (G:B group,FST(quotient_module (H:C group,e':A->C->C) (IMAGE (h:B->C) t)))
     (right_coset H (IMAGE h t) o h) = t`
  SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier G /\ y IN group_carrier G /\ (h:B->C) x = h y
           ==> x = y) /\
    (!x. x IN group_carrier G ==> (h:B->C) x IN group_carrier H) /\
    (t:B->bool) SUBSET group_carrier G /\
    IMAGE (h:B->C) t subgroup_of H /\ abelian_group (H:C group)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_isomorphism] o
      check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "module_isomorphism")) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET];
      ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
      ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]];
    ALL_TAC] THEN
  REWRITE_TAC[group_kernel; quotient_module; FST; o_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID; ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN group_carrier G` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN REWRITE_TAC[IN_IMAGE] THEN
    ASM SET_TAC[];
    ASM SET_TAC[]]);;

let ISOMORPHIC_QUOTIENT_MODULE_EPIMORPHIC_IMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f s.
        module r (G,e) /\ module r (G',e') /\
        module_epimorphism r ((G,e),(G',e')) f /\ submodule r (G,e) s
        ==> isomorphic_module r
              (quotient_module (G,e) (group_setmul G s (group_kernel (G,G') f)),
               quotient_module (G',e') (IMAGE f s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_epimorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `submodule r (G':C group,(e':A->C->C)) (IMAGE (f:B->C) s) /\
    (IMAGE (f:B->C) s) normal_subgroup_of G' /\
    (IMAGE (f:B->C) s) subgroup_of G' /\ (s:B->bool) SUBSET group_carrier G /\
    abelian_group (G:B group)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) /\ d /\ x ==> a /\ b /\ c /\ d /\ x`)
    THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(G:B group,(e:A->B->B))` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `abelian_group (G':C group)` ASSUME_TAC THENL
       [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
      ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
      ASM_MESON_TAC[SUBMODULE_IMP_SUBSET];
      ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]];
    ALL_TAC] THEN
  ABBREV_TAC `fs = IMAGE (f:B->C) s` THEN
  ABBREV_TAC `Qf = quotient_module (G':C group,(e':A->C->C)) fs` THEN
  SUBGOAL_THEN
   `module r (Qf:(C->bool)group#(A->(C->bool)->(C->bool))) /\
    group_id(FST Qf) = fs /\
    module_epimorphism r ((G':C group,(e':A->C->C)),Qf) (right_coset G' fs)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Qf" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[quotient_module; FST] THEN ASM_SIMP_TAC[QUOTIENT_GROUP_ID];
      MATCH_MP_TAC MODULE_EPIMORPHISM_RIGHT_COSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism r ((G:B group,(e:A->B->B)),
      (Qf:(C->bool)group#(A->(C->bool)->(C->bool)))) (right_coset G' fs o f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_GEN; FST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(G':C group,(e':A->C->C))` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `module_epimorphism r ((G':C group,(e':A->C->C)),
          (Qf:(C->bool)group#(A->(C->bool)->(C->bool)))) (right_coset G' fs)`
      THEN SIMP_TAC[MODULE_EPIMORPHISM_GEN];
      REWRITE_TAC[IMAGE_o] THEN
      REWRITE_TAC[ASSUME
       `IMAGE (f:B->C) (group_carrier G) = group_carrier G'`] THEN
      UNDISCH_TAC
       `module_epimorphism r ((G':C group,(e':A->C->C)),
          (Qf:(C->bool)group#(A->(C->bool)->(C->bool)))) (right_coset G' fs)`
      THEN SIMP_TAC[MODULE_EPIMORPHISM_GEN; FST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (G,FST(Qf:(C->bool)group#(A->(C->bool)->(C->bool))))
      (right_coset G' fs o (f:B->C)) =
    group_setmul G s (group_kernel (G,G') f)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_kernel; o_THM] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
    REWRITE_TAC[IN_ELIM_THM; group_setmul] THEN
    ASM_CASES_TAC `(x:B) IN group_carrier G` THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
        STRIP_ASSUME_TAC)) THEN
      UNDISCH_TAC `~((x:B) IN group_carrier G)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[]] THEN
    SUBGOAL_THEN `(f:B->C) x IN group_carrier G'` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G':C group`; `fs:C->bool`; `(f:B->C) x`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBST1_TAC(SYM(ASSUME `IMAGE (f:B->C) s = fs`)) THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`y:B`; `group_mul G (group_inv G y) (x:B)`] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                   GROUP_MUL_LID] THEN
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      MP_TAC(ISPECL [`G:B group`; `G':C group`; `f:B->C`]
        GROUP_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`G:B group`; `G':C group`; `f:B->C`]
        GROUP_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      MATCH_MP_TAC GROUP_MUL_LINV THEN ASM SET_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:B group`; `G':C group`; `f:B->C`]
        GROUP_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        W(MP_TAC o PART_MATCH (lhand o rand) (SPEC_ALL th) o lhand o snd)) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL_RID THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`;
    `FST(Qf:(C->bool)group#(A->(C->bool)->(C->bool)))`;
    `SND(Qf:(C->bool)group#(A->(C->bool)->(C->bool)))`;
    `right_coset (G':C group) fs o (f:B->C)`]
    FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_epimorphism r
        ((G:B group,(e:A->B->B)),(Qf:(C->bool)group#(A->(C->bool)->(C->bool))))
        (right_coset G' fs o (f:B->C))` THEN
    SIMP_TAC[MODULE_EPIMORPHISM_GEN];
    ALL_TAC] THEN
  MP_TAC(ASSUME
   `module_epimorphism r
      ((G:B group,(e:A->B->B)),(Qf:(C->bool)group#(A->(C->bool)->(C->bool))))
      (right_coset G' fs o (f:B->C))`) THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN; FST] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[group_image; SUBGROUP_GENERATED_GROUP_CARRIER; PAIR]);;

let MODULE_SPAN_FREE_MODULE_IMAGE = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) /\ s SUBSET group_carrier G
        ==> module_span r (G,e) s =
            IMAGE (\c. group_sum G s (\x. e (c x) x))
                  (group_carrier(FST(free_module r s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `G:B group`; `e:A->B->B`;
                 `\x:B. x`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[FREE_MODULE] THEN DISCH_TAC] THEN
  REWRITE_TAC[FREE_MODULE] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`;
                     `sum_group s (\i:B. ring_additive_group(r:A ring))`;
                     `\a (x:B->A). RESTRICTION s
                                    (\i. ring_mul (r:A ring) a (x i))`;
                     `G:B group`; `e:A->B->B`;
                     `\c. group_sum (G:B group) s (\x. (e:A->B->B) (c x) x)`]
                    SUBMODULE_GROUP_IMAGE) THEN
      ASM_REWRITE_TAC[REWRITE_RULE[FREE_MODULE] MODULE_FREE_MODULE] THEN
      REWRITE_TAC[group_image];
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      EXISTS_TAC `free_module_basis (r:A ring) (s:B->bool) x` THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `x:B`]
                    FREE_MODULE_BASIS_IN_FREE_MODULE) THEN
      ASM_REWRITE_TAC[FREE_MODULE] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `G:B group`; `e:A->B->B`;
                     `\x:B. x`; `x:B`] GROUP_SUM_FREE_MODULE_BASIS) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[]]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:B->A` THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s:B->bool`]
                  SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
     `\y:B. y IN module_span r (G:B group,e:A->B->B) s` GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                                      `s:B->bool`] MODULE_SPAN_SUPERSET) THEN
    ASM SET_TAC[]]);;

let MODULE_ISOMORPHISM_FREE_MODULE_SUM = prove
 (`!r (M:B group#(A->B->B)) k (b:K->B).
        module r M /\ (!i. i IN k ==> b i IN group_carrier(FST M)) /\
        module_span r M (IMAGE b k) = group_carrier(FST M) /\
        (!x. (!i. i IN k ==> x i IN ring_carrier r) /\
             FINITE {i | i IN k /\ ~(x i = ring_0 r)} /\
             group_sum (FST M) k (\i. SND M (x i) (b i)) = group_id(FST M)
             ==> !i. i IN k ==> x i = ring_0 r)
        ==> module_isomorphism r (free_module r k,M)
              (\x. group_sum (FST M) k (\i. SND M (x i) (b i)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:K->bool`; `b:K->B`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "ind" o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_0(r:A ring)`)) (concl th))) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `G:B group`; `e:A->B->B`;
                 `b:K->B`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`]
    FREE_MODULE_BASIS_IN_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[FREE_MODULE] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[module_isomorphism; GROUP_ISOMORPHISM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [SIMP_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_span r (G,e) (IMAGE (b:K->B) k) SUBSET
      IMAGE (\x. group_sum G k (\i. (e:A->B->B) (x i) (b i)))
            (group_carrier(sum_group k (\i:K. ring_additive_group r)))`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(sum_group k (\i:K. ring_additive_group(r:A ring)),
                   (\a (x:K->A). RESTRICTION k (\i. ring_mul r a (x i))))` THEN
      ASM_SIMP_TAC[SUBMODULE_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `j:K` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `free_module_basis (r:A ring) k (j:K)` THEN
    ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_FREE_MODULE_BASIS THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `group_monomorphism (sum_group k (\i:K. ring_additive_group r),G)
       (\x. group_sum G k (\i. (e:A->B->B) (x i) (b i)))`
    MP_TAC THENL
     [REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] CARRIER_FREE_MODULE) THEN
      REWRITE_TAC[FREE_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP; IN_ELIM_THM] THEN
      X_GEN_TAC `x:K->A` THEN BETA_TAC THEN STRIP_TAC THEN
      USE_THEN "ind" (MP_TAC o SPEC `x:K->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `k:K->bool` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[IN]; ASM_SIMP_TAC[RESTRICTION]];
      REWRITE_TAC[group_monomorphism] THEN MESON_TAC[]]]);;

let finitely_generated_module = new_definition
 `finitely_generated_module (r:A ring) (G:B group,e:A->B->B) <=>
        ?s. FINITE s /\ s SUBSET group_carrier G /\
            module_span r (G,e) s = group_carrier G`;;

let FINITE_IMP_FINITELY_GENERATED_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ FINITE(group_carrier(FST M))
        ==> finitely_generated_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `group_carrier(G:B group)` THEN
  ASM_SIMP_TAC[SUBSET_REFL; MODULE_SPAN_EQ_SELF; SUBMODULE_CARRIER]);;

let FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\
        module_epimorphism r (M,N) f /\
        finitely_generated_module r M
        ==> finitely_generated_module r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`] THEN
  REWRITE_TAC[module_epimorphism; group_epimorphism;
              finitely_generated_module] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `IMAGE (f:B->C) s` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`; `s:B->bool`]
                MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[]);;

let FINITELY_GENERATED_MODULE_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\ isomorphic_module r (M,N)
        ==> (finitely_generated_module r M <=> finitely_generated_module r N)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `isomorphic_module r ((H:C group,e':A->C->C),(G:B group,e))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[isomorphic_module; module_isomorphism]) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                         `(H:C group,e':A->C->C)`]
                        FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE);
    MATCH_MP_TAC(ISPECL [`r:A ring`; `(H:C group,e':A->C->C)`;
                         `(G:B group,e:A->B->B)`]
                        FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE)] THEN
  ASM_REWRITE_TAC[module_epimorphism] THEN
  ASM_MESON_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM]);;

let FINITELY_GENERATED_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n /\
        finitely_generated_module r M
        ==> finitely_generated_module r (quotient_module M n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
                MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[quotient_module] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`(G:B group,e:A->B->B)`; `right_coset G (n:B->bool)`] THEN
  ASM_REWRITE_TAC[]);;

let module_annihilator = new_definition
 `module_annihilator (r:A ring) (G:B group,e:A->B->B) =
        {a | a IN ring_carrier r /\
             !x. x IN group_carrier G ==> e a x = group_id G}`;;

let RING_IDEAL_MODULE_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)).
        module r M ==> ring_ideal r (module_annihilator r M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_ideal; module_annihilator; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
  MODULE_ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID]);;

let RING_IDEAL_MODULE_CONDUCTOR = prove
 (`!r (M:B group#(A->B->B)) k x.
        module r M /\ submodule r M k /\ x IN group_carrier(FST M)
        ==> ring_ideal r {a | a IN ring_carrier r /\ SND M a x IN k}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:B->bool`; `x:B`] THEN
  REWRITE_TAC[submodule] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  MODULE_ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
  ASM_SMT_TAC[subgroup_of; MODULE_SMUL; SUBSET]);;

let RING_IDEAL_MODULE_COLON = prove
 (`!r G (e:A->B->B) t.
        module r (G,e) /\ submodule r (G,e) t
        ==> ring_ideal r
             {c | c IN ring_carrier r /\
                  !x. x IN group_carrier G ==> e c x IN t}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `group_id G IN t /\
    (!x y:B. x IN t /\ y IN t ==> group_mul G x y IN t) /\
    (!x:B. x IN t ==> group_inv G x IN t) /\
    (!c x. c IN ring_carrier r /\ x IN t ==> (e:A->B->B) c x IN t)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; submodule]; ALL_TAC] THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
  REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[]);;

let SUBMODULE_IDEAL_COLON = prove
 (`!r G (e:A->B->B) n p.
        module r (G,e) /\ submodule r (G,e) n /\ p SUBSET ring_carrier r
        ==> submodule r (G,e)
              {w | w IN group_carrier G /\ !a. a IN p ==> e a w IN n} /\
            n SUBSET {w | w IN group_carrier G /\ !a. a IN p ==> e a w IN n}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [submodule]) THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN
  TRY(MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; IN_SUBGROUP_ID;
                          IN_SUBGROUP_INV; IN_SUBGROUP_MUL] THEN NO_TAC) THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `w:B`] THEN STRIP_TAC THEN
  MODULE_ASM_SIMP_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    MODULE_SMUL_SMUL_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`; `w:B`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let SUBMODULE_TORSION_BY_SET = prove
 (`!r G (e:A->B->B) u.
        module r (G,e) /\ u SUBSET ring_carrier r
        ==> submodule r (G,e)
              {m | m IN group_carrier G /\ !a. a IN u ==> e a m = group_id G}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_ID) THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_INV th]) THEN
    REWRITE_TAC[GROUP_INV_ID];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL th]) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
    MAP_EVERY X_GEN_TAC [`b:A`; `m:B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(e:A->B->B) b (e a m)` THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[] THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_ID) THEN
        ASM_REWRITE_TAC[]]]]);;

let MODULE_ANNIHILATOR_ALT = prove
 (`!r (M:B group#(A->B->B)).
        module_annihilator r M =
        {a | a IN ring_carrier r /\
             !x. x IN group_carrier(FST M) ==> SND M a x = group_id(FST M)}`,
  REWRITE_TAC[FORALL_PAIR_THM; module_annihilator]);;

let ISOMORPHIC_MODULE_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ isomorphic_module r (M,N)
        ==> module_annihilator r M = module_annihilator r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_homomorphism;
              GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `f:B->C` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier H`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[module_annihilator; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?x:B. x IN group_carrier G /\ (f:B->C) x = y`
    STRIP_ASSUME_TAC
    THENL [ASM SET_TAC[]; ASM_MESON_TAC[]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_imp(snd(strip_forall(concl th))) &&
      length(fst(strip_forall(concl th))) = 2)) THEN
    ASM_SMT_TAC[GROUP_ID; MODULE_SMUL]]);;

let MODULE_ANNIHILATOR_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        (!i. i IN k ==> module r (M i))
        ==> module_annihilator r (sum_module k M) =
            {a | a IN ring_carrier r /\
                 !i. i IN k ==> a IN module_annihilator r (M i)}`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN DISCH_TAC THEN
  REWRITE_TAC[MODULE_ANNIHILATOR_ALT; sum_module; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
  ASM_REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                  RESTRICTION_EXTENSION] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `RESTRICTION k
       (\j. if j = i then y else group_id((G:K->B group) j))`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:K}` THEN
        REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `j:K` THEN ASM_SIMP_TAC[RESTRICTION] THEN MESON_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `i:K`) THEN ASM_SIMP_TAC[RESTRICTION]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let MODULE_ANNIHILATOR_RING_MODULE = prove
 (`!r:A ring. module_annihilator r (ring_module r) = {ring_0 r}`,
  GEN_TAC THEN
  REWRITE_TAC[ring_module; module_annihilator; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `a:A` THEN EQ_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 r:A`) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID];
    DISCH_THEN SUBST1_TAC THEN SIMP_TAC[RING_0; RING_MUL_LZERO]]);;

let MODULE_ANNIHILATOR_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> module_annihilator r (quotient_module M n) =
            {a | a IN ring_carrier r /\
                 !x. x IN group_carrier(FST M) ==> SND M a x IN n}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[quotient_module; module_annihilator] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `(e:A->B->B) a x`]
    RIGHT_COSET_EQ_SUBGROUP) THEN
  MODULE_ASM_SIMP_TAC[]);;

let PROPER_MODULE_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (proper_ideal r (module_annihilator r M) <=>
             ~(group_carrier(FST M) = {group_id(FST M)}))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[PROPER_IDEAL; RING_IDEAL_MODULE_ANNIHILATOR] THEN
  REWRITE_TAC[module_annihilator; IN_ELIM_THM; RING_1] THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP MODULE_1_SMUL th]) THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN
  MP_TAC(ISPEC `G:B group` GROUP_ID) THEN MESON_TAC[]);;

let FINITELY_GENERATED_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k ==> finitely_generated_module r (free_module r k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         MODULE_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_BASIS_IN_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_EXPANSION)) THEN
  REWRITE_TAC[FREE_MODULE; finitely_generated_module] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o C MATCH_MP (ASSUME
   `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))`)) THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k` o
              MATCH_MP SUBMODULE_MODULE_SPAN) THEN
  REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
   `\y:K->A. y IN module_span r
      (sum_group k (\i:K. ring_additive_group(r:A ring)),
       (\a (x:K->A). RESTRICTION k (\i. ring_mul r a (x i))))
      (IMAGE (free_module_basis r k) k)` GROUP_SUM_CLOSED)) THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `i:K` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o
    SPECL [`(x:K->A) i`; `free_module_basis (r:A ring) (k:K->bool) i`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))` THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC(SET_RULE `!s. (x:K->A) IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k` THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM SET_TAC[]]);;

let FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (finitely_generated_module r M <=>
             ?s:B->bool f.
                FINITE s /\ module_epimorphism r (free_module r s,M) f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[finitely_generated_module] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`s:B->bool`; `\c. group_sum (G:B group) s (\x. (e:A->B->B) (c x) x)`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `G:B group`; `e:A->B->B`;
                   `\x:B. x`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[FREE_MODULE] THEN DISCH_TAC] THEN
    ASM_REWRITE_TAC[FREE_MODULE; module_epimorphism; group_epimorphism] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
                  MODULE_SPAN_FREE_MODULE_IMAGE) THEN
    ASM_REWRITE_TAC[FREE_MODULE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[FREE_MODULE]
     (ISPECL [`r:A ring`; `free_module (r:A ring) (s:B->bool)`]
             FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE)) THEN
    EXISTS_TAC `f:(B->A)->B` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FREE_MODULE]) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REWRITE_RULE[FREE_MODULE] MODULE_FREE_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B->bool`] FINITELY_GENERATED_FREE_MODULE) THEN
    ASM_REWRITE_TAC[FREE_MODULE]]);;

let MODULE_HOMOMORPHISM_EQ_ON_SPAN = prove
 (`!r G (e:A->B->B) P (g:A->C->C) h h' s.
        module r (G,e) /\ module r (P,g) /\
        module_homomorphism r ((G,e),(P,g)) h /\
        module_homomorphism r ((G,e),(P,g)) h' /\
        (!x. x IN s /\ x IN group_carrier G ==> h x = h' x)
        ==> !x. x IN module_span r (G,e) s ==> h x = h' x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_span r (G:B group,e:A->B->B) s SUBSET
    {x | x IN group_carrier G /\ (h:B->C) x = h' x}`
  MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                              SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL]);;

let MODULE_SPAN_QUOTIENT_MODULE = prove
 (`!r G (e:A->B->B) n s.
        module r (G,e) /\ submodule r (G,e) n /\ s SUBSET group_carrier G
        ==> module_span r (quotient_module (G,e) n)
                        (IMAGE (right_coset G n) s) =
            IMAGE (right_coset G n) (module_span r (G,e) s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
                MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[quotient_module; module_epimorphism] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULE_SPAN_HOMOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The module Hom_r(M,N) of homomorphisms: the extensional linear maps form  *)
(* a submodule of the product of copies of N indexed by the carrier of M.    *)
(* Commutativity of r is what makes the scalar multiples linear again. The   *)
(* elements of Hom are extensional group homomorphisms                       *)
(* (HOM_MODULE_IMP_GROUP_HOMOMORPHISM, HOM_MODULE_IMP_EXTENSIONAL), and sums *)
(* and differences in Hom are pointwise (HOM_MODULE_MUL_APPLY,               *)
(* HOM_MODULE_DIV_APPLY). A homomorphism restricted to the carrier is an     *)
(* element of Hom (IN_HOM_MODULE_RESTRICTION); composition with a fixed      *)
(* homomorphism on either side is linear (HOM_MODULE_POSTCOMPOSE,            *)
(* HOM_MODULE_PRECOMPOSE), so isomorphic modules have isomorphic Hom modules *)
(* (HOM_MODULE_ISOMORPHIC); and conjugation a |-> f o a o g by an            *)
(* isomorphism f with inverse g is an isomorphism of the endomorphism        *)
(* modules (HOM_MODULE_CONJUGATE_ISOMORPHISM). The dual module in general    *)
(* form (DUAL_MODULE_GEN, DUAL_MODULE, IN_DUAL_MODULE) and its operations    *)
(* (DUAL_MODULE_APPLY; negatives and differences of functionals are          *)
(* pointwise too, DUAL_MODULE_APPLY_DIV), also on finite combinations        *)
(* (DUAL_MODULE_GROUP_SUM_APPLY); a functional on the module of an algebra   *)
(* h: k -> s takes values in k, is additive, and commutes with combinations  *)
(* sum_i h(a_i) y_i (DUAL_ALGEBRA_MODULE_ADD_SUB,                            *)
(* DUAL_MODULE_ALGEBRA_RING_SUM); it depends only on the group of M and on   *)
(* its scalars on the carrier (DUAL_MODULE_SOURCE_EQ). Functionals are       *)
(* homomorphisms into r (IN_DUAL_MODULE_HOMOMORPHISM), and evaluation at a   *)
(* vector is linear (MODULE_HOMOMORPHISM_DUAL_EVAL).                         *)
(* ------------------------------------------------------------------------- *)

let hom_module = new_definition
 `hom_module (r:A ring) ((G:B group,e:A->B->B),(H:C group,e':A->C->C)) =
        subgroup_generated (product_group (group_carrier G) (\x. H))
          {f | EXTENSIONAL (group_carrier G) f /\
               module_homomorphism r ((G,e),(H,e')) f},
        (\a f. RESTRICTION (group_carrier G) (\x. e' a (f x)))`;;

let SUBMODULE_HOM_MODULE = prove
 (`!r G (e:A->B->B) H (e':A->C->C).
        module r (G,e) /\ module r (H,e')
        ==> submodule r
             (product_group (group_carrier G) (\x. H),
              (\a f. RESTRICTION (group_carrier G) (\x. e' a (f x))))
             {f | EXTENSIONAL (group_carrier G) f /\
                  module_homomorphism r ((G,e),(H,e')) f}`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP MODULE_IMP_ABELIAN_GROUP
    (ASSUME `module r (H:C group,e':A->C->C)`)) THEN
  REWRITE_TAC[submodule; subgroup_of; PRODUCT_GROUP; SUBSET; IN_ELIM_THM] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; module_homomorphism] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
              GROUP_HOMOMORPHISM_RESTRICTION] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`a:A`; `f:B->C`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`; `a:A`]
                    GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:B group`; `H:C group`; `H:C group`; `f:B->C`;
                     `(e':A->C->C) a`] GROUP_HOMOMORPHISM_COMPOSE) THEN
      ASM_REWRITE_TAC[o_DEF];
      MAP_EVERY X_GEN_TAC [`b:A`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(e:A->B->B) b x IN group_carrier G` ASSUME_TAC THENL
       [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(f:B->C) x IN group_carrier H` ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                    FORALL_IN_IMAGE]) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MP_TAC(MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module r (H:C group,e':A->C->C)`)) THEN
      DISCH_THEN(fun th ->
        MP_TAC(SPECL [`a:A`; `b:A`; `(f:B->C) x`] th) THEN
        MP_TAC(SPECL [`b:A`; `a:A`; `(f:B->C) x`] th)) THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RING_MUL_SYM]]] THEN
  CONJ_TAC THENL
   [SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL] THEN
    MODULE_ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:B->C` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:B group`; `H:C group`; `H:C group`; `f:B->C`;
                     `group_inv (H:C group)`] GROUP_HOMOMORPHISM_COMPOSE) THEN
      ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION; o_DEF];
      RULE_ASSUM_TAC(REWRITE_RULE
       [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      MODULE_ASM_SIMP_TAC[RESTRICTION]];
    MAP_EVERY X_GEN_TAC [`f:B->C`; `g:B->C`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL THEN ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE
       [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      MODULE_ASM_SIMP_TAC[RESTRICTION]]]);;

let MODULE_HOM_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module r (hom_module r (M,N))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[hom_module] THEN
  MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_SIMP_TAC[SUBMODULE_HOM_MODULE] THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier G:B->bool`;
                 `\x:B. (H:C group),(e':A->C->C)`] MODULE_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[product_module]);;

let CARRIER_HOM_MODULE = prove
 (`!r G (e:A->B->B) H (e':A->C->C).
        module r (G,e) /\ module r (H,e')
        ==> group_carrier(FST(hom_module r ((G,e),(H,e')))) =
            {f | EXTENSIONAL (group_carrier G) f /\
                 module_homomorphism r ((G,e),(H,e')) f}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hom_module] THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  ASM_SMT_TAC[SUBMODULE_HOM_MODULE; SUBMODULE_IMP_SUBGROUP]);;

let dual_module = new_definition
 `dual_module (r:A ring) (G:B group,e:A->B->B) =
        hom_module r ((G,e),(ring_additive_group r,ring_mul r))`;;

let MODULE_DUAL_MODULE = prove
 (`!r (M:B group#(A->B->B)). module r M ==> module r (dual_module r M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[dual_module] THEN
  MATCH_MP_TAC MODULE_HOM_MODULE THEN
  ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE]);;

let HOM_MODULE_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module r (hom_module r (M,N)) /\
            group_carrier(FST(hom_module r (M,N))) =
              {f | f IN EXTENSIONAL (group_carrier(FST M)) /\
                   module_homomorphism r (M,N) f} /\
            group_mul(FST(hom_module r (M,N))) =
              (\f g. RESTRICTION (group_carrier(FST M))
                       (\x. group_mul (FST N) (f x) (g x))) /\
            SND(hom_module r (M,N)) =
              (\a f. RESTRICTION (group_carrier(FST M)) (\x. SND N a (f x)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_SIMP_TAC[MODULE_HOM_MODULE; CARRIER_HOM_MODULE] THEN
  REWRITE_TAC[hom_module; SUBGROUP_GENERATED; PRODUCT_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN REWRITE_TAC[IN]);;

let HOM_MODULE_ID = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        group_id(FST(hom_module r (M,N))) =
        RESTRICTION (group_carrier(FST M)) (\x. group_id(FST N))`,
  REWRITE_TAC[FORALL_PAIR_THM; hom_module; FST; SUBGROUP_GENERATED;
              PRODUCT_GROUP]);;

let HOM_MODULE_INV = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        group_inv(FST(hom_module r (M,N))) =
        \f. RESTRICTION (group_carrier(FST M)) (\x. group_inv (FST N) (f x))`,
  REWRITE_TAC[FORALL_PAIR_THM; hom_module; FST; SUBGROUP_GENERATED;
              PRODUCT_GROUP]);;

let HOM_MODULE_IMP_GROUP_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\
        f IN group_carrier(FST(hom_module r (M,N)))
        ==> group_homomorphism(FST M,FST N) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
  EXISTS_TAC `r:A ring` THEN
  UNDISCH_TAC `(f:B->C) IN group_carrier(FST(hom_module r
                 ((M:B group#(A->B->B)),(N:C group#(A->C->C)))))` THEN
  ASM_SIMP_TAC[HOM_MODULE_GEN; IN_ELIM_THM]);;

let HOM_MODULE_IMP_EXTENSIONAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\
        f IN group_carrier(FST(hom_module r (M,N)))
        ==> f IN EXTENSIONAL (group_carrier(FST M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(f:B->C) IN group_carrier(FST(hom_module r
                 ((M:B group#(A->B->B)),(N:C group#(A->C->C)))))` THEN
  ASM_SIMP_TAC[HOM_MODULE_GEN; IN_ELIM_THM]);;

let HOM_MODULE_MUL_APPLY = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g x.
        module r M /\ module r N /\ x IN group_carrier(FST M)
        ==> group_mul (FST(hom_module r (M,N))) f g x =
            group_mul (FST N) (f x) (g x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HOM_MODULE_GEN] THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

let HOM_MODULE_DIV_APPLY = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g x.
        module r M /\ module r N /\ x IN group_carrier(FST M)
        ==> group_div (FST(hom_module r (M,N))) f g x =
            group_div (FST N) (f x) (g x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[group_div; HOM_MODULE_GEN; HOM_MODULE_INV]
    THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

(* Two elements of End(r^s) are equal iff their entries h(e_j)_i are         *)
(* (HOM_MODULE_FREE_MODULE_EQ).                                              *)
let HOM_MODULE_FREE_MODULE_EQ = prove
 (`!(r:A ring) (s:K->bool) f g.
        f IN group_carrier(FST(hom_module r (free_module r s,free_module r s)))
          /\
        g IN group_carrier(FST(hom_module r (free_module r s,free_module r s)))
        ==> (f = g <=>
             !i j. i IN s /\ j IN s
                   ==> f(free_module_basis r s j) i =
                       g(free_module_basis r s j) i)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (s:K->bool)`;
                 `free_module (r:A ring) (s:K->bool)`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  EQ_TAC THENL [SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module (r:A ring) (s:K->bool)))
        ==> (f:(K->A)->K->A) x = g x`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE_EQ THEN
    EXISTS_TAC `free_module (r:A ring) (s:K->bool)` THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN X_GEN_TAC `j:K` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:(K->A)->K->A)(free_module_basis r s j) IN
      group_carrier(FST(free_module r (s:K->bool))) /\
      (g:(K->A)->K->A)(free_module_basis r s j) IN
      group_carrier(FST(free_module r s))`
    MP_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
      REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; EXTENSIONAL] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN STRIP_TAC THEN X_GEN_TAC `i:K` THEN
      ASM_CASES_TAC `(i:K) IN s` THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:K->A` THEN
    ASM_CASES_TAC
     `(x:K->A) IN group_carrier(FST(free_module (r:A ring) (s:K->bool)))` THEN
    ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[]]);;

let FINITE_HOM_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        FINITE(group_carrier(FST M)) /\ FINITE(group_carrier(FST N))
        ==> FINITE(group_carrier(FST(hom_module r (M,N))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HOM_MODULE_GEN] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{f:B->C | (!x. x IN group_carrier(FST(M:B group#(A->B->B)))
                              ==> f x IN group_carrier
                                           (FST(N:C group#(A->C->C)))) /\
                        (!x. ~(x IN group_carrier(FST M)) ==> f x = ARB)}` THEN
  ASM_SIMP_TAC[FINITE_FUNSPACE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_EXTENSIONAL] THEN
  SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN; group_homomorphism;
            SUBSET; FUN_IN_IMAGE]);;

let IN_HOM_MODULE_RESTRICTION = prove
 (`!r (G:B group) (e:A->B->B) (P:C group) (g:A->C->C) f.
        module r (G,e) /\ module r (P,g) /\
        module_homomorphism r ((G,e),(P,g)) f
        ==> RESTRICTION (group_carrier G) f IN
            group_carrier(FST(hom_module r ((G,e),(P,g))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CARRIER_HOM_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `f:B->C` THEN ASM_SIMP_TAC[RESTRICTION]);;

let HOM_MODULE_POSTCOMPOSE = prove
 (`!r (G:B group) (e:A->B->B) (N:C group) (eN:A->C->C) (P:D group)
    (eP:A->D->D) q.
        module r (G,e) /\ module r (N,eN) /\ module r (P,eP) /\
        module_homomorphism r ((N,eN),(P,eP)) q
        ==> module_homomorphism r
             (hom_module r ((G,e),(N,eN)),hom_module r ((G,e),(P,eP)))
             (\f. RESTRICTION (group_carrier G) (q o f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                 `(N:C group,(eN:A->C->C))`] HOM_MODULE_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                 `(P:D group,(eP:A->D->D))`] HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier N /\ y IN group_carrier N
           ==> (q:C->D)(group_mul N x y) = group_mul P (q x) (q y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier N
           ==> q((eN:A->C->C) a x) = (eP:A->D->D) a (q x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r ((N:C group,(eN:A->C->C)),
                                        (P:D group,(eP:A->D->D))) q` THEN
    SIMP_TAC[module_homomorphism; GROUP_HOMOMORPHISM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:B->C` THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(q:C->D) o (f:B->C)` THEN ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(N:C group,(eN:A->C->C))` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B->C`; `g:B->C`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; FST];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:B->C`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; FST]]);;

let HOM_MODULE_PRECOMPOSE = prove
 (`!r (G:B group) (e:A->B->B) (G':C group) (e':A->C->C) (N:D group)
    (eN:A->D->D) q.
        module r (G,e) /\ module r (G',e') /\ module r (N,eN) /\
        module_homomorphism r ((G',e'),(G,e)) q
        ==> module_homomorphism r
             (hom_module r ((G,e),(N,eN)),hom_module r ((G',e'),(N,eN)))
             (\f. RESTRICTION (group_carrier G') (f o q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                 `(N:D group,(eN:A->D->D))`] HOM_MODULE_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G':C group,(e':A->C->C))`;
                 `(N:D group,(eN:A->D->D))`] HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G' ==> (q:C->B) x IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; FST]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:B->D` THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:B->D) o (q:C->B)` THEN ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(G:B group,(e:A->B->B))` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B->D`; `g:B->D`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:C` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:B->D`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:C` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let HOM_MODULE_ISOMORPHIC = prove
 (`!r (G:B group) (e:A->B->B) (G':C group) (e':A->C->C) (N:D group)
    (eN:A->D->D) (N':E group) (eN':A->E->E).
        module r (G,e) /\ module r (G',e') /\
        module r (N,eN) /\ module r (N',eN') /\
        isomorphic_module r ((G,e),(G',e')) /\
        isomorphic_module r ((N,eN),(N',eN'))
        ==> isomorphic_module r
             (hom_module r ((G,e),(N,eN)),hom_module r ((G',e'),(N',eN')))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_module; ISOMORPHIC_MODULE_GEN] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `q:D->E`) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `f:B->C`) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:D group`; `eN:A->D->D`; `N':E group`;
                 `eN':A->E->E`; `q:D->E`]
                   MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q':E->D` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `f':C->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_homomorphism r ((G:B group,(e:A->B->B)),(G',e')) f /\
    module_homomorphism r ((G',e'),(G,e)) (f':C->B) /\
    module_homomorphism r ((N:D group,(eN:A->D->D)),(N',eN')) q /\
    module_homomorphism r ((N',eN'),(N,eN)) (q':E->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[module_isomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier G') /\
    (!x. x IN group_carrier G' ==> (f':C->B) x IN group_carrier G) /\
    (!x. x IN group_carrier N ==> (q:D->E) x IN group_carrier N') /\
    (!x. x IN group_carrier N' ==> (q':E->D) x IN group_carrier N)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; FST]; ALL_TAC] THEN
  EXISTS_TAC
   `(\g:C->D. RESTRICTION (group_carrier G') ((q:D->E) o g)) o
    (\h:B->D. RESTRICTION (group_carrier G') (h o (f':C->B)))` THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `hom_module r ((G:B group,(e:A->B->B)),(N:D group,(eN:A->D->D)))`;
    `hom_module r ((G':C group,(e':A->C->C)),(N':E group,(eN':A->E->E)))`;
    `(\g:C->D. RESTRICTION (group_carrier G') ((q:D->E) o g)) o
     (\h:B->D. RESTRICTION (group_carrier G') (h o (f':C->B)))`;
    `(\g:B->E. RESTRICTION (group_carrier G) ((q':E->D) o g)) o
     (\h:C->E. RESTRICTION (group_carrier G) (h o (f:B->C)))`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `hom_module r
                ((G':C group,(e':A->C->C)),(N:D group,(eN:A->D->D)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOM_MODULE_PRECOMPOSE; MATCH_MP_TAC
      HOM_MODULE_POSTCOMPOSE] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `hom_module r
                ((G:B group,(e:A->B->B)),(N':E group,(eN':A->E->E)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOM_MODULE_PRECOMPOSE; MATCH_MP_TAC
      HOM_MODULE_POSTCOMPOSE] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CARRIER_HOM_MODULE; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `h:B->D` THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN X_GEN_TAC `x:B` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THENL
     [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; FST];
      MP_TAC(ISPECL [`group_carrier(G:B group)`; `h:B->D`; `x:B`]
        IN_EXTENSIONAL_UNDEFINED) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN]; DISCH_THEN(ACCEPT_TAC o SYM)]];
    ASM_SIMP_TAC[CARRIER_HOM_MODULE; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `h:C->E` THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN X_GEN_TAC `x:C` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THENL
     [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; FST];
      MP_TAC(ISPECL [`group_carrier(G':C group)`; `h:C->E`; `x:C`]
        IN_EXTENSIONAL_UNDEFINED) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN]; DISCH_THEN(ACCEPT_TAC o SYM)]]]);;

let HOM_MODULE_CONJUGATE_ISOMORPHISM = prove
 (`!r (G:B group) (e:A->B->B) (G':C group) (e':A->C->C) f g.
        module r (G,e) /\ module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) f /\
        module_homomorphism r ((G',e'),(G,e)) g /\
        (!x. x IN group_carrier G ==> g(f x) = x) /\
        (!y. y IN group_carrier G' ==> f(g y) = y)
        ==> module_isomorphism r
             (hom_module r ((G,e),(G,e)),hom_module r ((G',e'),(G',e')))
             (\a. RESTRICTION (group_carrier G') (f o a o g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier G') /\
    (!y. y IN group_carrier G' ==> (g:C->B) y IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                     `(G':C group,e':A->C->C)`; `f:B->C`]
        MODULE_HOMOMORPHISM_IN_CARRIER);
      MP_TAC(ISPECL [`r:A ring`; `(G':C group,e':A->C->C)`;
                     `(G:B group,e:A->B->B)`; `g:C->B`]
        MODULE_HOMOMORPHISM_IN_CARRIER)] THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a. RESTRICTION (group_carrier G') ((f:B->C) o a o (g:C->B))) =
    (\h. RESTRICTION (group_carrier G') (f o h)) o
    (\a. RESTRICTION (group_carrier G') (a o g)) /\
    (\b. RESTRICTION (group_carrier G) (g o b o f)) =
    (\h. RESTRICTION (group_carrier G) (g o h)) o
    (\b. RESTRICTION (group_carrier G) (b o f))`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `hom_module r ((G:B group,e:A->B->B),(G,e))`;
    `hom_module r ((G':C group,e':A->C->C),(G',e'))`;
    `\a. RESTRICTION (group_carrier G') ((f:B->C) o a o (g:C->B))`;
    `\b. RESTRICTION (group_carrier G) ((g:C->B) o b o (f:B->C))`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `hom_module r
                ((G':C group,e':A->C->C),(G:B group,e:A->B->B))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOM_MODULE_PRECOMPOSE; MATCH_MP_TAC
      HOM_MODULE_POSTCOMPOSE] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `hom_module r
                ((G:B group,e:A->B->B),(G':C group,e':A->C->C))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOM_MODULE_PRECOMPOSE; MATCH_MP_TAC
      HOM_MODULE_POSTCOMPOSE] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:B->B` THEN ASM_SIMP_TAC[CARRIER_HOM_MODULE; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
                   `a:B->B`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM; RESTRICTION];
    X_GEN_TAC `b:C->C` THEN ASM_SIMP_TAC[CARRIER_HOM_MODULE; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G':C group,e':A->C->C)`;
                   `(G':C group,e':A->C->C)`; `b:C->C`]
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM; RESTRICTION]]);;

let DUAL_MODULE_GEN = prove
 (`!r (M:B group#(A->B->B)).
        dual_module r M = hom_module r (M,ring_module r)`,
  REWRITE_TAC[FORALL_PAIR_THM; dual_module; ring_module]);;

let DUAL_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module r (dual_module r M) /\
            group_carrier(FST(dual_module r M)) =
              {f | f IN EXTENSIONAL (group_carrier(FST M)) /\
                   module_homomorphism r (M,ring_module r) f} /\
            group_id(FST(dual_module r M)) =
              RESTRICTION (group_carrier(FST M)) (\x. ring_0 r) /\
            group_mul(FST(dual_module r M)) =
              (\f g. RESTRICTION (group_carrier(FST M))
                       (\x. ring_add r (f x) (g x))) /\
            SND(dual_module r M) =
              (\a f. RESTRICTION (group_carrier(FST M))
                       (\x. ring_mul r a (f x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `ring_module(r:A ring)`]
    HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; GSYM DUAL_MODULE_GEN] THEN
  SUBGOAL_THEN
   `FST(ring_module(r:A ring)) = ring_additive_group r /\
    SND(ring_module r) = ring_mul r`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[ring_module]; ALL_TAC] THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; dual_module; hom_module; FST] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; PRODUCT_GROUP; RING_ADDITIVE_GROUP]);;

let IN_DUAL_MODULE = prove
 (`!r (M:B group#(A->B->B)) f.
        module r M
        ==> (f IN group_carrier(FST(dual_module r M)) <=>
             f IN EXTENSIONAL (group_carrier(FST M)) /\
             (!x. x IN group_carrier(FST M) ==> f x IN ring_carrier r) /\
             (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                    ==> f(group_mul (FST M) x y) = ring_add r (f x) (f y)) /\
             (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                    ==> f(SND M a x) = ring_mul r a (f x)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; ring_module; RING_ADDITIVE_GROUP; FST; SND] THEN
  REWRITE_TAC[CONJ_ASSOC]);;

let DUAL_MODULE_APPLY = prove
 (`!r (M:B group#(A->B->B)) f g a x.
        module r M /\ x IN group_carrier(FST M)
        ==> group_id(FST(dual_module r M)) x = ring_0 r /\
            group_mul(FST(dual_module r M)) f g x = ring_add r (f x) (g x) /\
            SND(dual_module r M) a f x = ring_mul r a (f x)`,
  SIMP_TAC[DUAL_MODULE; RESTRICTION_DEFINED]);;

let DUAL_MODULE_GROUP_SUM_APPLY = prove
 (`!r (M:B group#(A->B->B)) (c:K->A) f tt x.
        module r M /\ FINITE tt /\
        (!t. t IN tt
             ==> f t IN group_carrier(FST(dual_module r M)) /\
                 c t IN ring_carrier r) /\
        x IN group_carrier(FST M)
        ==> group_sum (FST(dual_module r M)) tt
              (\t. SND(dual_module r M) (c t) (f t)) x =
            ring_sum r tt (\t. ring_mul r (c t) (f t x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (dual_module r (M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_DUAL_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dm") THEN
  MP_TAC(ISPECL
   [`FST(dual_module r (M:B group#(A->B->B)))`;
    `ring_additive_group (r:A ring)`;
    `\g:B->A. g x`; `tt:K->bool`;
    `\t:K. SND(dual_module r (M:B group#(A->B->B))) (c t) (f t)`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(dual_module r (M:B group#(A->B->B)))`;
                     `SND(dual_module r (M:B group#(A->B->B)))`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP];
      REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `g:B->A` THEN USE_THEN "dm" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (fun th -> rand(concl th) = `g:B->A`)) THEN
        ASM_SIMP_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP];
        USE_THEN "dm" (fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[RESTRICTION]];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `tt:K->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `t:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(MATCH_MP MODULE_SMUL_GEN
        (ASSUME `module r (dual_module r (M:B group#(A->B->B)))`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `c:K->A`)) (concl th) && is_forall (concl th))) THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

let DUAL_MODULE_ALGEBRA_RING_SUM = prove
 (`!k s (h:A->B) t (a:K->A) y S.
        ring_homomorphism(k,s) h /\
        t IN group_carrier(FST(dual_module k (algebra_module (k,s) h))) /\
        FINITE S /\ (!i. i IN S ==> a i IN ring_carrier k /\ y i IN
                     ring_carrier s)
        ==> t(ring_sum s S (\i. ring_mul s (h(a i)) (y i))) =
            ring_sum k S (\i. ring_mul k (a i) (t(y i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module k (algebra_module (k:A ring,s:B ring) h)`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `algebra_module (k:A ring,s:B ring) h`]
         DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC o check (fun th ->
    can (find_term ((=) `module_homomorphism:A ring->(B group#(A->B->B))#
                         (A group#(A->A->A))->(B->A)->bool`)) (concl th) &&
    is_conj(concl th))) THEN
  REWRITE_TAC[algebra_module; ring_module; module_homomorphism] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_additive_group (s:B ring)`;
                 `ring_additive_group (k:A ring)`;
                 `t:B->A`; `S:K->bool`;
                 `\i:K. ring_mul s ((h:A->B)(a i)) (y i)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:K->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; o_DEF] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (find_term ((=) `ring_mul (s:B ring)`)) (concl th) &&
      is_forall(concl th))) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP]);;

let DUAL_ALGEBRA_MODULE_ADD_SUB = prove
 (`!k t (f:A->C) L.
        ring_homomorphism(k,t) f /\
        L IN group_carrier(FST(dual_module k (algebra_module (k,t) f)))
        ==> (!x. x IN ring_carrier t ==> L x IN ring_carrier k) /\
            (!x y. x IN ring_carrier t /\ y IN ring_carrier t
                   ==> L(ring_add t x y) = ring_add k (L x) (L y) /\
                       L(ring_sub t x y) = ring_sub k (L x) (L y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [MATCH_MP IN_DUAL_MODULE th])) THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(L:C->A) x = ring_add k (L(ring_sub t x y)) (L y)`
    ASSUME_TAC THENL
   [MP_TAC(INST [`t:C ring`,`r':C ring`; `x:C`,`x':C`; `y:C`,`y':C`]
      (RING_RULE `ring_add r' (ring_sub r' x' y') y':C = x'`)) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(INST [`k:A ring`,`r':A ring`; `(L:C->A)(ring_sub t x y)`,`a':A`;
               `(L:C->A) y`,`b':A`]
    (RING_RULE `ring_sub r' (ring_add r' a' b') b':A = a'`)) THEN
  ASM_SIMP_TAC[RING_SUB]);;

let DUAL_MODULE_SOURCE_EQ = prove
 (`!r (M:B group#(A->B->B)) M'.
        FST M' = FST M /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> SND M' a x = SND M a x)
        ==> dual_module r M' = dual_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`;
                       `G':B group`; `e':A->B->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  REWRITE_TAC[dual_module; hom_module; PAIR_EQ] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `f:B->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                 `(G:B group,(e':A->B->B))`;
                 `(ring_additive_group r,ring_mul(r:A ring))`; `f:B->A`]
    MODULE_HOMOMORPHISM_SOURCE_EQ) THEN
  ASM_SIMP_TAC[FST; SND]);;

let IN_DUAL_MODULE_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) f.
        module r M /\ f IN group_carrier(FST(dual_module r M))
        ==> module_homomorphism r (M,ring_module r) f`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM]);;

let MODULE_HOMOMORPHISM_DUAL_EVAL = prove
 (`!r (M:B group#(A->B->B)) u.
        module r M /\ u IN group_carrier(FST M)
        ==> module_homomorphism r (dual_module r M,ring_module r) (\f. f u)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; ring_module; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[DUAL_MODULE_APPLY] THEN
  X_GEN_TAC `f:B->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `f:B->A`]
    IN_DUAL_MODULE) THEN
  ASM_SIMP_TAC[]);;

let DUAL_MODULE_APPLY_DIV = prove
 (`!r (M:B group#(A->B->B)) f g x.
        module r M /\
        f IN group_carrier(FST(dual_module r M)) /\
        g IN group_carrier(FST(dual_module r M)) /\
        x IN group_carrier(FST M)
        ==> group_inv(FST(dual_module r M)) g x = ring_neg r (g x) /\
            group_div(FST(dual_module r M)) f g x = ring_sub r (f x) (g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `x:B`]
    MODULE_HOMOMORPHISM_DUAL_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
             MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[ring_module; FST] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:B->A` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`f:B->A`; `g:B->A`] o
              MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; ring_sub] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Exact sequences of modules, and the correspondence theorem for submodules *)
(* of a quotient module; the definitions unfolded for arbitrary pairs; the   *)
(* middle term of a short exact sequence is trivial iff the outer ones are.  *)
(* The four lemma for monomorphisms, and a chase: if M1 -f-> M2 -g-> M3 is   *)
(* exact, with b o f = a and c o g = h o b for injective a and c, then b is  *)
(* injective. If g is a section of f, the image of x |-> x - g(f x) is the   *)
(* kernel of f (MODULE_EXACTNESS_RETRACTION).                                *)
(* ------------------------------------------------------------------------- *)

let module_exactness = new_definition
 `module_exactness (r:A ring)
        ((G:B group,e:A->B->B),(G':C group,e':A->C->C),
         (G'':D group,e'':A->D->D))
        (f:B->C,g:C->D) <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        module_homomorphism r ((G',e'),(G'',e'')) g /\
        group_image (G,G') f = group_kernel (G',G'') g`;;

let short_exact_module_sequence = new_definition
 `short_exact_module_sequence (r:A ring)
        ((G:B group,e:A->B->B),(G':C group,e':A->C->C),
         (G'':D group,e'':A->D->D))
        (f:B->C,g:C->D) <=>
        module_monomorphism r ((G,e),(G',e')) f /\
        module_exactness r ((G,e),(G',e'),(G'',e'')) (f,g) /\
        module_epimorphism r ((G',e'),(G'',e'')) g`;;

let MODULE_EXACTNESS = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) G'' (e'':A->D->D) f g.
        module_exactness r ((G,e),(G',e'),(G'',e'')) (f,g) <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        module_homomorphism r ((G',e'),(G'',e'')) g /\
        group_exactness (G,G',G'') (f,g)`,
  REWRITE_TAC[module_exactness; group_exactness; module_homomorphism] THEN
  SMT_TAC[]);;

let SHORT_EXACT_MODULE_SEQUENCE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) G'' (e'':A->D->D) f g.
        short_exact_module_sequence r ((G,e),(G',e'),(G'',e'')) (f,g) <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        module_homomorphism r ((G',e'),(G'',e'')) g /\
        short_exact_sequence (G,G',G'') (f,g)`,
  REWRITE_TAC[short_exact_module_sequence; module_exactness;
              module_monomorphism; module_epimorphism;
              short_exact_sequence; group_exactness] THEN
  SMT_TAC[group_monomorphism; group_epimorphism]);;

let SHORT_EXACT_MODULE_SEQUENCE_QUOTIENT = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) G'' (e'':A->D->D) f g.
        module r (G,e) /\ module r (G',e') /\ module r (G'',e'') /\
        short_exact_module_sequence r ((G,e),(G',e'),(G'',e'')) (f,g)
        ==> isomorphic_module r
             (quotient_module (G',e') (group_image (G,G') f),(G'',e''))`,
  REWRITE_TAC[short_exact_module_sequence; module_exactness] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIRST_MODULE_EPIMORPHISM_THEOREM THEN ASM_REWRITE_TAC[]);;

let SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE = prove
 (`!r G (e:A->B->B) n.
        module r (G,e) /\ submodule r (G,e) n
        ==> short_exact_module_sequence r
             ((subgroup_generated G n,e),(G,e),quotient_module (G,e) n)
             ((\x. x),right_coset G n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[quotient_module] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[module_epimorphism]) THEN
  ASM_SIMP_TAC[SHORT_EXACT_SEQUENCE_NORMAL_SUBGROUP] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_INCLUSION]);;

let QUOTIENT_MODULE_SUBMODULE_CORRESPONDENCE = prove
 (`!r G (e:A->B->B) n k.
        module r (G,e) /\ submodule r (G,e) n
        ==> (submodule r (quotient_module (G,e) n) k <=>
             ?i. submodule r (G,e) i /\ n SUBSET i /\
                 {x | x IN group_carrier G /\ right_coset G n x IN k} = i /\
                 IMAGE (right_coset G n) i = k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module; submodule] THEN
  ASM_SIMP_TAC[QUOTIENT_SUBGROUP_CORRESPONDENCE] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `i:B->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    EXISTS_TAC `i:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    UNDISCH_TAC `(x:B) IN i` THEN EXPAND_TAC "i" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `right_coset G n ((e:A->B->B) a x) =
      group_setmul G n (IMAGE (e a) (right_coset G n x))`
    SUBST1_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `i:B->bool` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `i:B->bool` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "k" THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "k" THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]]]);;

let MODULE_EXACTNESS_GEN = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) (M'':D group#(A->D->D))
     f g.
        module_exactness r (M,M',M'') (f,g) <=>
        module_homomorphism r (M,M') f /\ module_homomorphism r (M',M'') g /\
        group_image (FST M,FST M') f = group_kernel (FST M',FST M'') g`,
  REWRITE_TAC[FORALL_PAIR_THM; module_exactness; FST]);;

let MODULE_EXACTNESS_IMP_GROUP_EXACTNESS = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) (M'':D group#(A->D->D))
     f g.
        module_exactness r (M,M',M'') (f,g)
        ==> group_exactness (FST M,FST M',FST M'') (f,g)`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_EXACTNESS; FST] THEN SIMP_TAC[]);;

let MODULE_EXACTNESS_COMPARISON = prove
 (`!r (H0:X group#(A->X->X)) (H1:Y group#(A->Y->Y))
    (H2:U group#(A->U->U)) (H3:V group#(A->V->V))
    (K2:W group#(A->W->W)) (K3:Z group#(A->Z->Z))
    fi fr oi orr cq cg cu.
        module_homomorphism r (H0,H2) fi /\
        module_homomorphism r (H2,H3) fr /\
        module_monomorphism r (H1,K2) oi /\
        module_exactness r (H1,K2,K3) (oi,orr) /\
        module_monomorphism r (H0,H1) cq /\
        module_monomorphism r (H2,K2) cg /\
        module_monomorphism r (H3,K3) cu /\
        (!x. x IN group_carrier(FST H0) ==> cg(fi x) = oi(cq x)) /\
        (!y. y IN group_carrier(FST H2) ==> cu(fr y) = orr(cg y)) /\
        (!x y. x IN group_carrier(FST H1) /\ y IN group_carrier(FST H2) /\
               oi x = cg y
               ==> ?x'. x' IN group_carrier(FST H0) /\ cq x' = x)
        ==> module_monomorphism r (H0,H2) fi /\
            module_exactness r (H0,H2,H3) (fi,fr)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN; MODULE_EXACTNESS_GEN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; group_homomorphism;
                              SUBSET; FORALL_IN_IMAGE]) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:X`; `y:X`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS `(cg:U->W) ((fi:X->U) x)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:U` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:X` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(oi:Y->W) ((cq:X->Y) x) IN
      group_kernel (FST(K2:W group#(A->W->W)),FST(K3:Z group#(A->Z->Z)))
                   (orr:W->Z)`
    MP_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME
       `group_image (FST(H1:Y group#(A->Y->Y)),FST(K2:W group#(A->W->W)))
                    (oi:Y->W) =
        group_kernel (FST K2,FST(K3:Z group#(A->Z->Z))) (orr:W->Z)`)] THEN
      REWRITE_TAC[group_image] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN STRIP_TAC] THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_ID];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(cg:U->W) y IN
    group_kernel (FST(K2:W group#(A->W->W)),FST(K3:Z group#(A->Z->Z)))
                 (orr:W->Z)`
  MP_TAC THENL
   [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS `(cu:V->Z) ((fr:U->V) y)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    REWRITE_TAC[GSYM(ASSUME
     `group_image (FST(H1:Y group#(A->Y->Y)),FST(K2:W group#(A->W->W)))
                  (oi:Y->W) =
      group_kernel (FST K2,FST(K3:Z group#(A->Z->Z))) (orr:W->Z)`)] THEN
    REWRITE_TAC[group_image; IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:Y` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:Y`; `y:U`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':X` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x':X` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let SHORT_EXACT_MODULE_SEQUENCE_GEN = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) (M'':D group#(A->D->D))
     f g.
        short_exact_module_sequence r (M,M',M'') (f,g) <=>
        module_monomorphism r (M,M') f /\
        module_exactness r (M,M',M'') (f,g) /\
        module_epimorphism r (M',M'') g`,
  REWRITE_TAC[FORALL_PAIR_THM; short_exact_module_sequence]);;

let SHORT_EXACT_MODULE_SEQUENCE_TRIVIALITY = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> (trivial_group(FST M2) <=>
             trivial_group(FST M1) /\ trivial_group(FST M3))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  REWRITE_TAC[short_exact_module_sequence; module_exactness;
              module_monomorphism; module_epimorphism] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SHORT_EXACT_SEQUENCE_TRIVIALITY THEN
  MAP_EVERY EXISTS_TAC [`u:B->C`; `v:C->D`] THEN
  ASM_REWRITE_TAC[short_exact_sequence; group_exactness] THEN
  ASM_SMT_TAC[module_homomorphism]);;

let MODULE_FOUR_LEMMA_MONO = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (M4:E group#(A->E->E)) (N1:F group#(A->F->F)) (N2:G group#(A->G->G))
     (N3:H group#(A->H->H)) (N4:I group#(A->I->I))
     f g h f' g' h' a b c d.
        module_epimorphism r (M1,N1) a /\
        module_monomorphism r (M2,N2) b /\
        module_homomorphism r (M3,N3) c /\
        module_monomorphism r (M4,N4) d /\
        module_exactness r (M1,M2,M3) (f,g) /\
        module_exactness r (M2,M3,M4) (g,h) /\
        module_exactness r (N1,N2,N3) (f',g') /\
        module_exactness r (N2,N3,N4) (g',h') /\
        (!x. x IN group_carrier(FST M1) ==> f'(a x) = b(f x)) /\
        (!y. y IN group_carrier(FST M2) ==> g'(b y) = c(g y)) /\
        (!z. z IN group_carrier(FST M3) ==> h'(c z) = d(h z))
        ==> module_monomorphism r (M3,N3) c`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `G4:E group`; `e4:A->E->E`;
    `H1:F group`; `k1:A->F->F`; `H2:G group`; `k2:A->G->G`;
    `H3:H group`; `k3:A->H->H`; `H4:I group`; `k4:A->I->I`;
    `f:B->C`; `g:C->D`; `h:D->E`; `f':F->G`; `g':G->H`; `h':H->I`;
    `a:B->F`; `b:C->G`; `c:D->H`; `d:E->I`] THEN
  REWRITE_TAC[module_epimorphism; module_monomorphism; module_exactness] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASSUM_LIST(fun ths ->
    MAP_EVERY (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)
      (filter (can (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM))
              ths)) THEN
  MP_TAC(ISPECL
   [`f:B->C`; `g:C->D`; `h:D->E`; `f':F->G`; `g':G->H`; `h':H->I`;
    `a:B->F`; `b:C->G`; `c:D->H`; `d:E->I`;
    `G1:B group`; `G2:C group`; `G3:D group`; `G4:E group`;
    `H1:F group`; `H2:G group`; `H3:H group`; `H4:I group`]
   FOUR_LEMMA_MONO) THEN
  ASM_REWRITE_TAC[group_exactness]);;

let MODULE_MONOMORPHISM_EXACT_CHASE = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (P:E group#(A->E->E)) (Q:F group#(A->F->F)) f g h a b c.
        module_exactness r (M1,M2,M3) (f,g) /\
        module_homomorphism r (M2,P) b /\ module_homomorphism r (P,Q) h /\
        module_monomorphism r (M1,P) a /\ module_monomorphism r (M3,Q) c /\
        (!x. x IN group_carrier(FST M1) ==> b(f x) = a x) /\
        (!y. y IN group_carrier(FST M2) ==> c(g y) = h(b y))
        ==> module_monomorphism r (M2,P) b`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `GP:E group`; `eP:A->E->E`;
    `GQ:F group`; `eQ:A->F->F`;
    `f:B->C`; `g:C->D`; `h:E->F`; `a:B->E`; `b:C->E`; `c:D->F`] THEN
  REWRITE_TAC[module_monomorphism; module_exactness;
              GROUP_MONOMORPHISM_ALT] THEN
  STRIP_TAC THEN
  ASSUM_LIST(fun ths ->
    MAP_EVERY (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)
      (filter (can (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM))
              ths)) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                              group_image; group_kernel]) THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:C->D) y = group_id G3` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?x. x IN group_carrier G1 /\ (f:B->C) x = y`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let MODULE_EXACTNESS_RETRACTION = prove
 (`!r H (e:A->C->C) G (e':A->B->B) f g.
        module r (H,e) /\ module r (G,e') /\
        module_homomorphism r ((H,e),(G,e')) f /\
        module_homomorphism r ((G,e'),(H,e)) g /\
        (!y. y IN group_carrier G ==> f(g y) = y)
        ==> module_exactness r ((H,e),(H,e),(G,e'))
             ((\x. group_mul H x (group_inv H (g(f x)))),f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_exactness] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[module_homomorphism; group_homomorphism; SUBSET;
                 FORALL_IN_IMAGE] o
    check (fun th -> rand(concl th) = `f:C->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[module_homomorphism; group_homomorphism; SUBSET;
                 FORALL_IN_IMAGE] o
    check (fun th -> rand(concl th) = `g:B->C`)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\x. group_inv H ((g:B->C) ((f:C->B) x))) = group_inv H o g o f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `H:C group` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `G:B group` THEN
        ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
        ASM_MESON_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION;
                      MODULE_IMP_ABELIAN_GROUP]];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(g:B->C) (f(x:C)) IN group_carrier H` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SMUL_INV
        (ASSUME `module r (H:C group,e:A->C->C)`))]];
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    X_GEN_TAC `z:C` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:C` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(f:C->B) x IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(g:B->C) (f(x:C)) IN group_carrier H` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RINV];
      STRIP_TAC THEN EXISTS_TAC `z:C` THEN
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID]]]);;

(* ------------------------------------------------------------------------- *)
(* Sums of submodules, submodules of a submodule, and the second and third   *)
(* isomorphism theorems for modules (via the explicit group versions in      *)
(* grouptheory.ml). Internal direct sums: if submodules s and t meet in {0}  *)
(* and s + t = M then M is isomorphic to s x t, and similarly for a finite   *)
(* family of submodules in which every element has a unique decomposition.   *)
(* The images aM = IMAGE (e a) M and the sums n + aM are submodules. And     *)
(* z IN n + aM iff z = a w modulo n for some w (IN_SETMUL_IMAGE_SMUL_COSET). *)
(* A homomorphism hn on a submodule n extends to n + r x, with x |-> w, if   *)
(* hn(c x) = c w whenever c x IN n (MODULE_HOMOMORPHISM_EXTEND_CYCLIC).      *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_GROUP_SETMUL = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e) /\ submodule r (G,e) s /\ submodule r (G,e) t
        ==> submodule r (G,e) (group_setmul G s t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_SETMUL THEN ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier G /\ t SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `z:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`(e:A->B->B) a x`; `(e:A->B->B) a y`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[submodule]) THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MODULE_ASM_SIMP_TAC[]);;

let SUBMODULE_IMAGE_SMUL = prove
 (`!r G (e:A->B->B) a.
        module r (G,e) /\ a IN ring_carrier r
        ==> submodule r (G,e) (IMAGE (e a) (group_carrier G))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `a:A`]
      GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
    REWRITE_TAC[group_image];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(e:A->B->B) c x` THEN
    MODULE_ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r c a) x` THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A`; `a:A`] RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MODULE_ASM_SIMP_TAC[]]);;

let SUBMODULE_SETMUL_IMAGE_SMUL = prove
 (`!r G (e:A->B->B) n a.
        module r (G,e) /\ submodule r (G,e) n /\ a IN ring_carrier r
        ==> submodule r (G,e)
             (group_setmul G n (IMAGE (e a) (group_carrier G)))`,
  SIMP_TAC[SUBMODULE_GROUP_SETMUL; SUBMODULE_IMAGE_SMUL]);;

let IN_SETMUL_IMAGE_SMUL = prove
 (`!G (e:A->B->B) n a x.
        x IN group_setmul G n (IMAGE (e a) (group_carrier G)) <=>
        ?y z. y IN n /\ z IN group_carrier G /\ x = group_mul G y (e a z)`,
  REWRITE_TAC[group_setmul; IN_ELIM_THM; IN_IMAGE] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`x':B`; `x'':B`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`y:B`; `(e:A->B->B) a z`] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[]]);;

let IN_SETMUL_IMAGE_SMUL_COSET = prove
 (`!r G (e:A->B->B) n a z.
        module r (G,e) /\ submodule r (G,e) n /\ a IN ring_carrier r /\
        z IN group_carrier G
        ==> (z IN group_setmul G n (IMAGE (e a) (group_carrier G)) <=>
             ?w. w IN group_carrier G /\
                 right_coset G n z = right_coset G n (e a w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[IN_SETMUL_IMAGE_SMUL] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
    MODULE_ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                        GROUP_MUL_RINV; GROUP_MUL_RID];
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `right_coset G n (z:B) = right_coset G n ((e:A->B->B) a w)` THEN
    MODULE_ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`group_div G z ((e:A->B->B) a w)`; `w:B`] THEN
    ASM_REWRITE_TAC[] THEN
    MODULE_ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                        GROUP_MUL_LINV; GROUP_MUL_RID]]);;

let SUBMODULE_OF_SUBGROUP_GENERATED = prove
 (`!r G (e:A->B->B) s u.
        submodule r (G,e) s
        ==> (submodule r (subgroup_generated G s,e) u <=>
             submodule r (G,e) u /\ u SUBSET s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[submodule; SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN MESON_TAC[]);;

let SECOND_MODULE_ISOMORPHISM_THEOREM = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e) /\ submodule r (G,e) s /\ submodule r (G,e) t
        ==> isomorphic_module r
             (quotient_module (subgroup_generated G s,e) (s INTER t),
              quotient_module (subgroup_generated G (group_setmul G s t),e) t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of G /\ (t:B->bool) normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `s:B->bool`; `t:B->bool`]
                SECOND_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(B->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `st = group_setmul G s (t:B->bool)` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) st` ASSUME_TAC THENL
   [EXPAND_TAC "st" THEN MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:B->bool) SUBSET st /\ t SUBSET st /\ st subgroup_of G /\
    (s INTER t) normal_subgroup_of subgroup_generated G s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "st" THEN
    ASM_SMT_TAC[GROUP_SETMUL_INC; SUBMODULE_IMP_SUBGROUP;
                  NORMAL_SUBGROUP_INTER_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (subgroup_generated G s,(e:A->B->B)) /\
    module r (subgroup_generated G st,e)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[MODULE_SUBMODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (subgroup_generated G s,(e:A->B->B)) (s INTER t) /\
    submodule r (subgroup_generated G st,e) t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED; SUBMODULE_INTER;
                 INTER_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (s:B->bool)`;
                 `e:A->B->B`; `s INTER (t:B->bool)`] QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (st:B->bool)`;
                 `e:A->B->B`; `t:B->bool`] QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RIGHT_COSET_SUBGROUP_GENERATED;
               GROUP_SETMUL_SUBGROUP_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[isomorphic_module; quotient_module; module_isomorphism;
              module_homomorphism] THEN
  EXISTS_TAC `f:(B->bool)->(B->bool)` THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RIGHT_COSET_SUBGROUP_GENERATED;
               GROUP_SETMUL_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) a x IN s /\ (x:B) IN st` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[submodule]) THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let THIRD_MODULE_ISOMORPHISM_THEOREM = prove
 (`!r G (e:A->B->B) m n.
        module r (G,e) /\ submodule r (G,e) n /\ submodule r (G,e) m /\
        n SUBSET m
        ==> isomorphic_module r
             (quotient_module (quotient_module (G,e) n)
                              (IMAGE (right_coset G n) m),
              quotient_module (G,e) m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `(n:B->bool) normal_subgroup_of G /\ (m:B->bool) normal_subgroup_of G /\
    IMAGE (right_coset G n) m normal_subgroup_of quotient_group G n`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; SUBMODULE_IMP_SUBGROUP;
                  NORMAL_SUBGROUP_QUOTIENT_GROUP_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `m:B->bool`; `n:B->bool`]
                THIRD_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:((B->bool)->bool)->(B->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
                MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[quotient_module] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `submodule r (quotient_group G n,
                 (\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c)))
              (IMAGE (right_coset G n) m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN
    ASM_SMT_TAC[module_epimorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_group G (n:B->bool)`;
                 `\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c)`;
                 `IMAGE (right_coset G n) (m:B->bool)`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `m:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[isomorphic_module; quotient_module; module_isomorphism;
              module_homomorphism] THEN
  EXISTS_TAC `f:((B->bool)->bool)->(B->bool)` THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM; QUOTIENT_GROUP] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) a x IN group_carrier G` ASSUME_TAC THENL
   [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset G n (x:B) IN group_carrier(quotient_group G n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let MODULE_ISOMORPHISM_INTERNAL_DIRECT_SUM = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e) /\ submodule r (G,e) s /\ submodule r (G,e) t /\
        s INTER t = {group_id G} /\ group_setmul G s t = group_carrier G
        ==> module_isomorphism r
             (prod_module (subgroup_generated G s,e)
                          (subgroup_generated G t,e),(G,e))
             (\(x,y). group_mul G x y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of G /\ (t:B->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[prod_module; module_isomorphism; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_GROUP_MUL; GROUP_HOMOMORPHISM_GROUP_MUL;
               SUBSET_REFL] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; MODULE_ASM_SIMP_TAC[]]);;

let MODULE_ISOMORPHISM_SUM_MODULE_INTERNAL = prove
 (`!r G (e:A->B->B) k (n:K->B->bool).
        module r (G,e) /\ FINITE k /\
        (!i. i IN k ==> submodule r (G,e) (n i)) /\
        (!x. x IN group_carrier G
             ==> ?y. (!i. i IN k ==> y i IN n i) /\ group_sum G k y = x) /\
        (!y. (!i. i IN k ==> y i IN n i) /\ group_sum G k y = group_id G
             ==> !i. i IN k ==> y i = group_id G)
        ==> module_isomorphism r
             (sum_module k (\i. subgroup_generated G (n i),e),(G,e))
             (\y. group_sum G k y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  SUBGOAL_THEN `!i. i IN k ==> (n:K->B->bool) i subgroup_of G`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(sum_group k (\i:K. subgroup_generated G (n i))) =
    {y | EXTENSIONAL k y /\ !i. i IN k ==> y i IN (n:K->B->bool) i}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUM_GROUP_CLAUSES; IN_CARTESIAN_PRODUCT; EXTENSION;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FINITE_RESTRICT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`;
                 `\i:K. subgroup_generated G ((n:K->B->bool) i),(e:A->B->B)`;
                 `G:B group`; `e:A->B->B`; `\i:K x:B. x`]
    MODULE_HOMOMORPHISM_GROUP_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE; module_homomorphism;
                 GROUP_HOMOMORPHISM_INCLUSION];
    REWRITE_TAC[ETA_AX; sum_module; FST; SND] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (group_sum G k)
          (group_carrier(sum_group k
            (\i:K. subgroup_generated G ((n:K->B->bool) i)))) =
    group_carrier(G:B group)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:K->B` (SUBST1_TAC o CONJUNCT1)) THEN
      REWRITE_TAC[GROUP_SUM];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (is_forall o concl) o
      check (free_in `group_sum (G:B group) (k:K->bool)` o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:K->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION k (y:K->B)` THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX; sum_module; FST; SND; module_isomorphism] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[GROUP_ISOMORPHISM]] THEN
  MP_TAC(ISPECL [`sum_group k (\i:K. subgroup_generated G ((n:K->B->bool) i))`;
                 `G:B group`; `group_sum (G:B group) (k:K->bool)`]
    GROUP_MONOMORPHISM_ALT) THEN
  REWRITE_TAC[group_monomorphism] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
    [module_homomorphism] th)]) THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; SUBGROUP_GENERATED] THEN
  X_GEN_TAC `y:K->B` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[RESTRICTION_UNIQUE] THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let MODULE_HOMOMORPHISM_EXTEND_CYCLIC = prove
 (`!r G (e:A->B->B) H (f:A->C->C) n hn x w.
        module r (G,e) /\ module r (H,f) /\ submodule r (G,e) n /\
        module_homomorphism r ((subgroup_generated G n,e),(H,f)) hn /\
        x IN group_carrier G /\ w IN group_carrier H /\
        (!c. c IN ring_carrier r /\ e c x IN n ==> hn(e c x) = f c w)
        ==> ?pg. module_homomorphism r
                    ((subgroup_generated G
                       (group_setmul G n (module_span r (G,e) {x})),e),(H,f))
                    pg /\
                 (!z. z IN n ==> pg z = hn z) /\ pg x = w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `!z:B. z IN n ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC
   `module_homomorphism (r:A ring)
      ((subgroup_generated (G:B group) n,(e:A->B->B)),(H:C group,(f:A->C->C)))
      (hn:B->C)` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[SUBGROUP_GENERATED] o
    REWRITE_RULE[module_homomorphism; group_homomorphism; SUBSET;
                 FORALL_IN_IMAGE;
                 MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
                   (ASSUME `(n:B->bool) subgroup_of G`)]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SUB_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`] MODULE_SUB_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!z c z' c'.
      z IN n /\ c IN ring_carrier r /\ z' IN n /\ c' IN ring_carrier r /\
      group_mul G z ((e:A->B->B) c x) = group_mul G z' (e c' x)
      ==> group_mul H ((hn:B->C) z) ((f:A->C->C) c w) =
          group_mul H (hn z') (f c' w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(e:A->B->B) (ring_sub r c c') x IN n /\
                  e (ring_sub r c c') x = group_mul G (group_inv G z) z'`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`G:B group`; `(e:A->B->B) c x`; `(e:A->B->B) c' x`;
                     `z:B`; `z':B`]
        (GROUP_RULE
         `!G a b z z':A.
            a IN group_carrier G /\ b IN group_carrier G /\
            z IN group_carrier G /\ z' IN group_carrier G
            ==> (group_mul G z a = group_mul G z' b <=>
                 group_div G a b = group_mul G (group_inv G z) z')`)) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div H ((f:A->C->C) c w) (f c' w) =
      group_mul H (group_inv H ((hn:B->C) z)) (hn z')`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub r c c':A` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `w:C`)) (concl th) &&
        can (find_term ((=) `hn:B->C`)) (concl th))) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`H:C group`; `(f:A->C->C) c w`; `(f:A->C->C) c' w`;
                   `(hn:B->C) z`; `(hn:B->C) z'`]
      (GROUP_RULE
       `!G a b z z':A.
          a IN group_carrier G /\ b IN group_carrier G /\
          z IN group_carrier G /\ z' IN group_carrier G
          ==> (group_mul G z a = group_mul G z' b <=>
               group_div G a b = group_mul G (group_inv G z) z')`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (r:A ring) (G,(e:A->B->B))
      (group_setmul G n (module_span r (G,e) {x:B}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G n (module_span (r:A ring) (G,(e:A->B->B)) {x:B}) =
    {group_mul G z (e c x) | z,c | z IN n /\ c IN ring_carrier r}`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[MODULE_SPAN_SING] THEN REWRITE_TAC[group_setmul] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G
      {group_mul G z ((e:A->B->B) c x) | z,c | z IN n /\ c IN ring_carrier r}) =
    {group_mul G z (e c x) | z,c | z IN n /\ c IN ring_carrier r}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      fst(strip_comb(concl th)) =
      `submodule:A ring->B group#(A->B->B)->(B->bool)->bool`)) THEN
    SIMP_TAC[submodule];
    ALL_TAC] THEN
  ABBREV_TAC
   `pg = \y:B. @v:C. ?z c. z IN n /\ c IN ring_carrier r /\
                           y = group_mul G z ((e:A->B->B) c x) /\
                           v = group_mul H ((hn:B->C) z) ((f:A->C->C) c w)` THEN
  SUBGOAL_THEN
   `!z c. z IN n /\ c IN ring_carrier r
          ==> (pg:B->C) (group_mul G z ((e:A->B->B) c x)) =
              group_mul H ((hn:B->C) z) ((f:A->C->C) c w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "pg" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `v:C` THEN BETA_TAC THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z':B`
        (X_CHOOSE_THEN `c':A` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY EXISTS_TAC [`z:B`; `c:A`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `pg:B->C` THEN
  MP_TAC(MATCH_MP MODULE_IMP_ABELIAN_GROUP
    (ASSUME `module (r:A ring) (G:B group,(e:A->B->B))`)) THEN
  MP_TAC(MATCH_MP MODULE_IMP_ABELIAN_GROUP
    (ASSUME `module (r:A ring) (H:C group,(f:A->C->C))`)) THEN
  REWRITE_TAC[ABELIAN_GROUP_MUL_AC] THEN STRIP_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `module (r:A ring) (G:B group,(e:A->B->B))`)) THEN
     MP_TAC(MATCH_MP th (ASSUME `module (r:A ring) (H:C group,(f:A->C->C))`)))
    [MODULE_ADD_SMUL; MODULE_SMUL_MUL; MODULE_MUL_SMUL; MODULE_0_SMUL;
     MODULE_1_SMUL] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!a z:B. a IN ring_carrier r /\ z IN n ==> (e:A->B->B) a z IN n`
  ASSUME_TAC THENL [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBGROUP_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_GSPEC] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      X_GEN_TAC `z1:B` THEN DISCH_TAC THEN X_GEN_TAC `c1:A` THEN DISCH_TAC THEN
      X_GEN_TAC `z2:B` THEN DISCH_TAC THEN X_GEN_TAC `c2:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G z1 ((e:A->B->B) c1 x))
                    (group_mul G z2 (e c2 x)) =
        group_mul G (group_mul G z1 z2) (e (ring_add r c1 c2) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL];
        ASM_SIMP_TAC[RING_ADD; IN_SUBGROUP_MUL; GROUP_MUL]];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(e:A->B->B) a (group_mul G z (e c x)) =
        group_mul G (e a z) (e (ring_mul r a c) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL];
        ASM_SIMP_TAC[RING_MUL; GROUP_MUL]]];
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_mul G z ((e:A->B->B) (ring_0 r) x) = z` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_RID]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[RING_0; GROUP_MUL_LID; GROUP_MUL_RID];
    SUBGOAL_THEN `group_mul G (group_id G) ((e:A->B->B) (ring_1 r) x) = x`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_LID]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[RING_1; IN_SUBGROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Cyclic modules: if ann(x) = (a) then r x is isomorphic to r/(a). The      *)
(* operations of r/(a), finite sums there and the annihilator of r/j,        *)
(* scalars that act trivially, and the Chinese remainder theorem: in a       *)
(* Bezout ring, if a and b are coprime then r/(ab) is isomorphic to          *)
(* r/(a) x r/(b). In general the annihilator of x is an ideal                *)
(* (RING_IDEAL_ELEMENT_ANNIHILATOR), and r x is isomorphic to r/ann(x)       *)
(* (ISOMORPHIC_MODULE_CYCLIC).                                               *)
(* ------------------------------------------------------------------------- *)

let QUOTIENT_RING_MODULE_CLAUSES = prove
 (`!r (j:A->bool).
        ring_ideal r j
        ==> group_carrier(FST(quotient_module (ring_module r) j)) =
              {right_coset (ring_additive_group r) j y | y |
               y IN ring_carrier r} /\
            group_id(FST(quotient_module (ring_module r) j)) = j /\
            (!y z. y IN ring_carrier r /\ z IN ring_carrier r
                   ==> group_mul (FST(quotient_module (ring_module r) j))
                        (right_coset (ring_additive_group r) j y)
                        (right_coset (ring_additive_group r) j z) =
                       right_coset (ring_additive_group r) j
                        (ring_add r y z)) /\
            (!a y. a IN ring_carrier r /\ y IN ring_carrier r
                   ==> SND(quotient_module (ring_module r) j) a
                        (right_coset (ring_additive_group r) j y) =
                       right_coset (ring_additive_group r) j
                        (ring_mul r a y)) /\
            (!y. y IN ring_carrier r
                 ==> (right_coset (ring_additive_group r) j y = j <=>
                      y IN j)) /\
            (!y z. y IN ring_carrier r /\ z IN ring_carrier r
                   ==> (right_coset (ring_additive_group r) j y =
                        right_coset (ring_additive_group r) j z <=>
                        ring_sub r y z IN j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `j:A->bool`] QUOTIENT_MODULE_SMUL) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  ASM_REWRITE_TAC[SUBMODULE_RING_MODULE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(j:A->bool) subgroup_of ring_additive_group r /\
    j normal_subgroup_of ring_additive_group r`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                     `ring_mul r:A->A->A`; `j:A->bool`]
        SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[GSYM ring_module; SUBMODULE_RING_MODULE];
      SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_RING_ADDITIVE_GROUP]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_module; quotient_module; FST; SND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_module; quotient_module; FST; SND]) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; RING_ADDITIVE_GROUP; GROUP_SETMUL_RIGHT_COSET;
               RIGHT_COSET_EQ_SUBGROUP; RIGHT_COSET_EQ] THEN
  REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; ring_sub]);;

let MODULE_QUOTIENT_RING_MODULE = prove
 (`!r j:A->bool.
        ring_ideal r j ==> module r (quotient_module (ring_module r) j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_module] THEN
  MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                  SUBMODULE_RING_MODULE]);;

let GROUP_SUM_QUOTIENT_RING_MODULE = prove
 (`!r (j:A->bool) (g:K->A) s.
        ring_ideal r j /\ FINITE s /\ (!t. t IN s ==> g t IN ring_carrier r)
        ==> group_sum (FST(quotient_module (ring_module r) j)) s
             (\t. right_coset (ring_additive_group r) j (g t)) =
            right_coset (ring_additive_group r) j (ring_sum r s g)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] MODULE_QUOTIENT_RING_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP o
    MATCH_MP (MESON[PAIR]
     `module r (M:B group#(A->B->B)) ==> module r (FST M,SND M)`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier r
        ==> right_coset (ring_additive_group r) j y IN
            group_carrier(FST(quotient_module (ring_module r) (j:A->bool)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS);
                RING_SUM_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[RING_0; IN_RING_IDEAL_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_SUM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let MODULE_ANNIHILATOR_QUOTIENT_RING = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> module_annihilator r (quotient_module (ring_module r) j) = j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULE_ANNIHILATOR_ALT] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN
  EQ_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 r:A`) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL; RING_MUL_RID];
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[]]);;

let QUOTIENT_MODULE_SMUL_TRIVIAL = prove
 (`!r G (e:A->B->B) n a.
        module r (G,e) /\ submodule r (G,e) n /\ a IN ring_carrier r /\
        (!x. x IN group_carrier G ==> e a x IN n)
        ==> !c. c IN group_carrier(FST(quotient_module (G,e) n))
                ==> SND(quotient_module (G,e) n) a c =
                    group_id(FST(quotient_module (G,e) n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MODULE_ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]);;

let ISOMORPHIC_MODULE_CYCLIC_QUOTIENT_RING = prove
 (`!r G (e:A->B->B) x a.
        module r (G,e) /\ x IN group_carrier G /\ a IN ring_carrier r /\
        {c | c IN ring_carrier r /\ e c x = group_id G} =
        ideal_generated r {a}
        ==> isomorphic_module r
             (quotient_module (ring_module r) (ideal_generated r {a}),
              (subgroup_generated G (module_span r (G,e) {x}),e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `G:B group`; `e:A->B->B`;
                 `\c:A. (e:A->B->B) c x`]
    FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (ring_additive_group r,G) (\c:A. (e:A->B->B) c x) =
    ideal_generated r {a}`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[group_kernel; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image (ring_additive_group r,G) (\c:A. (e:A->B->B) c x) =
    module_span r (G,e) {x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_image; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[MODULE_SPAN_SING] THEN SET_TAC[];
    REWRITE_TAC[]]);;

let element_annihilator = new_definition
 `element_annihilator (r:A ring) (M:B group#(A->B->B)) x =
        {a | a IN ring_carrier r /\ SND M a x = group_id(FST M)}`;;

let RING_IDEAL_ELEMENT_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> ring_ideal r (element_annihilator r M x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `{group_id G:B}`; `x:B`]
    RING_IDEAL_MODULE_CONDUCTOR) THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL; FST; SND; IN_SING; element_annihilator]);;

let ISOMORPHIC_MODULE_CYCLIC = prove
 (`!r G (e:A->B->B) x.
        module r (G,e) /\ x IN group_carrier G
        ==> isomorphic_module r
             (quotient_module (ring_module r)
                {c | c IN ring_carrier r /\ e c x = group_id G},
              (subgroup_generated G (module_span r (G,e) {x}),e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `G:B group`; `e:A->B->B`;
                 `\c:A. (e:A->B->B) c x`]
    FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (ring_additive_group r,G) (\c:A. (e:A->B->B) c x) =
    {c | c IN ring_carrier r /\ e c x = group_id G}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image (ring_additive_group r,G) (\c:A. (e:A->B->B) c x) =
    module_span r (G,e) {x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_image; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[MODULE_SPAN_SING] THEN SET_TAC[];
    REWRITE_TAC[]]);;

let ISOMORPHIC_QUOTIENT_RING_MODULE_COPRIME = prove
 (`!r a b:A.
        bezout_ring r /\ ring_coprime r (a,b)
        ==> isomorphic_module r
             (quotient_module (ring_module r)
               (ideal_generated r {ring_mul r a b}),
              prod_module
               (quotient_module (ring_module r) (ideal_generated r {a}))
               (quotient_module (ring_module r) (ideal_generated r {b})))`,
  let iepi = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_epimorphism r (M,N) f ==> module_homomorphism r (M,N) f`,
    REWRITE_TAC[FORALL_PAIR_THM; module_epimorphism] THEN MESON_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEZOUT_RING_COPRIME) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [th])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!c:A. c IN ring_carrier r
          ==> submodule r (ring_module r) (ideal_generated r {c}) /\
              ideal_generated r {c} subgroup_of ring_additive_group r /\
              ideal_generated r {c} normal_subgroup_of ring_additive_group r /\
              !x. x IN ideal_generated r {c} <=> ring_divides r c x`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SUBMODULE_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                     `ring_mul r:A->A->A`; `ideal_generated r {c:A}`]
        SUBMODULE_IMP_SUBGROUP) THEN
      REWRITE_TAC[GSYM ring_module; SUBMODULE_RING_MODULE;
                  RING_IDEAL_IDEAL_GENERATED];
      SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_RING_ADDITIVE_GROUP];
      ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated r {ring_mul r a b} =
    group_kernel
     (ring_additive_group r,
      FST(prod_module
           (quotient_module (ring_module r) (ideal_generated r {a}))
           (quotient_module (ring_module r) (ideal_generated r {b}))))
     (\x:A. right_coset (ring_additive_group r) (ideal_generated r {a}) x,
            right_coset (ring_additive_group r) (ideal_generated r {b}) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; prod_module; quotient_module; ring_module;
                FST; PROD_GROUP; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier r` THENL
     [ALL_TAC; ASM_SIMP_TAC[RING_MUL] THEN ASM_MESON_TAC[ring_divides]] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID; PAIR_EQ; RING_MUL] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; RING_ADDITIVE_GROUP] THEN
    EQ_TAC THENL
     [ASM_MESON_TAC[RING_DIVIDES_TRANS; RING_DIVIDES_RMUL; RING_DIVIDES_LMUL;
                    RING_DIVIDES_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)
     (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    EXISTS_TAC `ring_add r (ring_mul r u t) (ring_mul r v s):A` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ring_module] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  MATCH_MP_TAC FIRST_MODULE_EPIMORPHISM_THEOREM THEN
  REWRITE_TAC[module_epimorphism; PAIR] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    MATCH_MP_TAC MODULE_PROD_MODULE THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[MODULE_HOMOMORPHISM_PAIRED; ETA_AX] THEN CONJ_TAC THEN
    MATCH_MP_TAC iepi THEN MATCH_MP_TAC MODULE_EPIMORPHISM_RIGHT_COSET THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[prod_module; quotient_module; FST] THEN
  REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM_PAIRED; ETA_AX] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET] THEN
  ASM_SIMP_TAC[PROD_GROUP; QUOTIENT_GROUP; RING_ADDITIVE_GROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`c:A->bool`; `d:A->bool`] THEN
  EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
   (X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  EXISTS_TAC
   `ring_add r (ring_mul r y (ring_mul r b v))
               (ring_mul r z (ring_mul r a u)):A` THEN
  SUBGOAL_THEN
   `ring_add r (ring_mul r y (ring_mul r b v))
               (ring_mul r z (ring_mul r a u)) IN ring_carrier (r:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ring_additive_group r:A group`; `ideal_generated r {a:A}`; `y:A`;
      `ring_add r (ring_mul r y (ring_mul r b v))
                  (ring_mul r z (ring_mul r a u)):A`] RIGHT_COSET_EQ);
    MP_TAC(ISPECL
     [`ring_additive_group r:A group`; `ideal_generated r {b:A}`; `z:A`;
      `ring_add r (ring_mul r y (ring_mul r b v))
                  (ring_mul r z (ring_mul r a u)):A`] RIGHT_COSET_EQ)] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; ring_divides] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG] THENL
   [EXISTS_TAC `ring_mul r u (ring_sub r y z):A`;
    EXISTS_TAC `ring_mul r v (ring_sub r z y):A`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* More on spans: the span of a union is the sum of the spans, the span of   *)
(* x INSERT s (and of x INSERT N for a submodule N), closure properties, and *)
(* the finitary property. A generator whose coefficient in a relation is a   *)
(* unit is redundant (MODULE_SPAN_DELETE_UNIT_RELATION). A nontrivial        *)
(* finitely generated module is the span of x INSERT n for a submodule n not *)
(* containing x, and so has a quotient isomorphic to r/j with j proper. Over *)
(* a finite ring the span of a finite set is finite (FINITE_MODULE_SPAN).    *)
(* The homomorphisms taking a set s into a submodule t form a submodule of   *)
(* Hom(M,N) (SUBMODULE_HOM_MODULE_PRESERVING), and so do those vanishing on  *)
(* s (SUBMODULE_HOM_MODULE_VANISHING).                                       *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_0 = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) ==> group_id G IN module_span r (G,e) s`,
  SMT_TAC[SUBMODULE_MODULE_SPAN; submodule; subgroup_of]);;

let MODULE_SPAN_UNION = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e)
        ==> module_span r (G,e) (s UNION t) =
            group_setmul G (module_span r (G,e) s) (module_span r (G,e) t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_GROUP_SETMUL; SUBMODULE_MODULE_SPAN] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_UNION; group_setmul; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:B`; `group_id G:B`];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:B`]] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID] THEN
    ASM_SIMP_TAC[REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN;
                 MODULE_SPAN_0];
    REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
    X_GEN_TAC `z:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `module_span r (G,e) s SUBSET module_span r (G,(e:A->B->B)) (s UNION t) /\
      module_span r (G,e) t SUBSET module_span r (G,e) (s UNION t)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s UNION t:B->bool`]
                  SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]]);;

let MODULE_SPAN_CLOSED = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> (!s. group_id G IN module_span r (G,e) s) /\
            (!s x. x IN module_span r (G,e) s ==> x IN group_carrier G) /\
            (!s x. x IN module_span r (G,e) s
                   ==> group_inv G x IN module_span r (G,e) s) /\
            (!s x y. x IN module_span r (G,e) s /\ y IN module_span r (G,e) s
                     ==> group_mul G x y IN module_span r (G,e) s) /\
            (!s a x. a IN ring_carrier r /\ x IN module_span r (G,e) s
                     ==> e a x IN module_span r (G,e) s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(GEN `s:B->bool` (ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                                  `s:B->bool`] SUBMODULE_MODULE_SPAN)) THEN
  ASM_REWRITE_TAC[submodule; subgroup_of; SUBSET] THEN MESON_TAC[]);;

let MODULE_SPAN_INSERT = prove
 (`!r G (e:A->B->B) s x.
        module r (G,e) /\ x IN group_carrier G
        ==> module_span r (G,e) (x INSERT s) =
            {group_mul G (e a x) y | a,y |
             a IN ring_carrier r /\ y IN module_span r (G,e) s}`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[SET_RULE `(x:B) INSERT s = {x} UNION s`] THEN
  ASM_SIMP_TAC[MODULE_SPAN_UNION; MODULE_SPAN_SING] THEN
  REWRITE_TAC[group_setmul] THEN SET_TAC[]);;

let MODULE_SPAN_UNION_INSERT = prove
 (`!r G (e:A->B->B) t f a.
        module r (G,e) /\ t SUBSET group_carrier G /\
        f SUBSET group_carrier G /\ a IN group_carrier G
        ==> module_span r (G,e) (t UNION (a INSERT f)) =
            module_span r (G,e) (a INSERT module_span r (G,e) (t UNION f))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MONO THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t UNION f:B->bool`]
      MODULE_SPAN_SUPERSET) THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN SET_TAC[];
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    MATCH_MP_TAC(SET_RULE
     `(a:B) IN u /\ v SUBSET u ==> g INTER (a INSERT v) SUBSET u`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; UNION_SUBSET] THEN SET_TAC[];
      MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[]]]);;

let MODULE_SPAN_FINITARY = prove
 (`!r (M:B group#(A->B->B)) s x.
        module r M /\ x IN module_span r M s
        ==> ?t. FINITE t /\ t SUBSET s /\ x IN module_span r M t`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
  SUBGOAL_THEN
   `module_span r (G,e) s SUBSET
    {x | ?t. FINITE t /\ t SUBSET s /\ x IN module_span r (G,(e:A->B->B)) t}`
  MP_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      EXISTS_TAC `{}:B->bool` THEN ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET];
      ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`u:B`; `v:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `t1:B->bool` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `t2:B->bool` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `t1 UNION t2:B->bool` THEN
      ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
      SUBGOAL_THEN
       `module_span r (G,e) t1 SUBSET
        module_span r (G,(e:A->B->B)) (t1 UNION t2) /\
        module_span r (G,e) t2 SUBSET module_span r (G,e) (t1 UNION t2)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[];
        ASM_MESON_TAC[SUBSET]];
      ASM_MESON_TAC[]];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    STRIP_TAC THEN EXISTS_TAC `{y:B}` THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN
    ASM_SIMP_TAC[REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN;
                 IN_SING]]);;

let FINITE_MODULE_SPAN = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M /\ FINITE(ring_carrier r) /\ FINITE s /\
        s SUBSET group_carrier(FST M)
        ==> FINITE(module_span r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{group_id G:B}` THEN REWRITE_TAC[FINITE_SING] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
    MAP_EVERY X_GEN_TAC [`x:B`; `s:B->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_SPAN_INSERT] THEN
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_SIMP_TAC[]]);;

let SUBMODULE_CLOSED = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) /\ submodule r (G,e) s
        ==> group_id G IN s /\
            (!x. x IN s ==> x IN group_carrier G) /\
            (!x. x IN s ==> group_inv G x IN s) /\
            (!x y. x IN s /\ y IN s ==> group_mul G x y IN s) /\
            (!a x. a IN ring_carrier r /\ x IN s ==> e a x IN s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s:B->bool`]
    MODULE_SPAN_EQ_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
  ASM_MESON_TAC[]);;

let SUBMODULE_HOM_MODULE_PRESERVING = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) s t.
        module r M /\ module r N /\ s SUBSET group_carrier(FST M) /\
        submodule r N t
        ==> submodule r (hom_module r (M,N))
             {f | f IN group_carrier(FST(hom_module r (M,N))) /\
                  !x. x IN s ==> f x IN t}`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[] THEN
  SUBGOAL_THEN
   `module r (hom_module r (M:B group#(A->B->B),(N:C group#(A->C->C))))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_HOM_MODULE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL;
               MATCH_MP MODULE_SMUL_GEN
                (ASSUME `module r (hom_module r (M:B group#(A->B->B),
                                                (N:C group#(A->C->C))))`)] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    HOM_MODULE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  REWRITE_TAC[HOM_MODULE_ID; HOM_MODULE_INV] THEN
  SUBGOAL_THEN `!x:B. x IN s ==> x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `submodule r (N:C group#(A->C->C)) t` THEN
  UNDISCH_TAC `module r (N:C group#(A->C->C))` THEN
  SPEC_TAC(`N:C group#(A->C->C)`,`N:C group#(A->C->C)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`G:C group`; `g:A->C->C`] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_CLOSED o
    CONJ (ASSUME `module r (G:C group,(g:A->C->C))`)) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

let SUBMODULE_HOM_MODULE_VANISHING = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) s.
        module r M /\ module r N /\ s SUBSET group_carrier(FST M)
        ==> submodule r (hom_module r (M,N))
             {f | f IN group_carrier(FST(hom_module r (M,N))) /\
                  !x. x IN s ==> f x = group_id(FST N)}`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[] THEN
  SUBGOAL_THEN
   `module r (hom_module r (M:B group#(A->B->B),(N:C group#(A->C->C))))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_HOM_MODULE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL;
               MATCH_MP MODULE_SMUL_GEN
                (ASSUME `module r (hom_module r (M:B group#(A->B->B),
                                                (N:C group#(A->C->C))))`)] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    HOM_MODULE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  REWRITE_TAC[HOM_MODULE_ID; HOM_MODULE_INV] THEN
  SUBGOAL_THEN `!x:B. x IN s ==> x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> SND (N:C group#(A->C->C)) a (group_id(FST N)) = group_id(FST N)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `module r (N:C group#(A->C->C))` THEN
    SPEC_TAC(`N:C group#(A->C->C)`,`N:C group#(A->C->C)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN MESON_TAC[MODULE_SMUL_ID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID]);;

let MODULE_SPAN_INSERT_SUBMODULE = prove
 (`!r G (e:A->B->B) N x.
        module r (G,e) /\ submodule r (G,e) N /\ x IN group_carrier G
        ==> !z. z IN module_span r (G,e) (x INSERT N) <=>
                ?a w. a IN ring_carrier r /\ w IN N /\
                      z = group_mul G (e a x) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`;
                 `x:B`] MODULE_SPAN_INSERT) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `N:B->bool`]
    MODULE_SPAN_EQ_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let MODULE_SPAN_DELETE_UNIT_RELATION = prove
 (`!r G (e:A->B->B) s c a.
        module r (G,e) /\ FINITE s /\ s SUBSET group_carrier G /\
        (!x. x IN s ==> c x IN ring_carrier r) /\
        group_sum G s (\x. e (c x) x) = group_id G /\
        a IN s /\ ring_unit r (c a)
        ==> module_span r (G,e) (s DELETE a) = module_span r (G,e) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  SIMP_TAC[MODULE_SPAN_MONO; DELETE_SUBSET] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
  ABBREV_TAC `n = module_span (r:A ring) (G,e:A->B->B) (s DELETE (a:B))` THEN
  SUBGOAL_THEN `submodule (r:A ring) (G,e:A->B->B) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN s /\ ~(x = a) ==> x IN n` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "n" THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:B = a` THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "smul"))))) THEN
  SUBGOAL_THEN `(c:B->A) a IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) (c a) a IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_sum G (s DELETE a) (\x. (e:A->B->B) (c x) x) IN n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[] (ISPEC `\z:B. z IN n` GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[IN_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G (s DELETE a) (\x. (e:A->B->B) (c x) x) IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `a:B`; `s DELETE (a:B)`;
                 `\x. (e:A->B->B) (c x) x`] ABELIAN_GROUP_SUM_CLAUSES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_SIMP_TAC[INSERT_DELETE; IN_DELETE; FINITE_RESTRICT; FINITE_DELETE] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[GSYM GROUP_RINV_EQ] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `a = (e:A->B->B) (ring_inv r (c a)) (e (c a) a)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th); MATCH_MP MODULE_1_SMUL th;
                   RING_INV; RING_MUL_LINV]);
    ALL_TAC] THEN
  USE_THEN "smul" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
                     rator(lhs(concl th)) = `group_inv (G:B group)`)) THEN
  ASM_SIMP_TAC[]);;

let FINITELY_GENERATED_MODULE_SPAN_INSERT = prove
 (`!r G (e:A->B->B).
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        ~trivial_group G
        ==> ?n x. submodule r (G,e) n /\ x IN group_carrier G /\ ~(x IN n) /\
                  module_span r (G,e) (x INSERT n) = group_carrier G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC)
                    ASSUME_TAC)) THEN
  UNDISCH_TAC
   `module_span r (G:B group,e:A->B->B) g = group_carrier G` THEN
  UNDISCH_TAC `(g:B->bool) SUBSET group_carrier G` THEN
  UNDISCH_TAC `FINITE(g:B->bool)` THEN
  SPEC_TAC(`g:B->bool`,`g:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[EMPTY_SUBSET] THEN DISCH_TAC THEN
    UNDISCH_TAC `~trivial_group(G:B group)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    REWRITE_TAC[TRIVIAL_GROUP_SUBSET] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `h:B->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `module_span r (G:B group,e:A->B->B) h = group_carrier G` THENL
   [REMOVE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->bool`]
    MODULE_SPAN_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`module_span r (G:B group,e:A->B->B) h`; `y:B`] THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(module_span r (G:B group,e:A->B->B) h = group_carrier G)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
    UNDISCH_TAC
     `module_span r (G:B group,e:A->B->B) (y INSERT h) = group_carrier G` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN ASM SET_TAC[];
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
    UNDISCH_TAC
     `module_span r (G:B group,e:A->B->B) (y INSERT h) = group_carrier G` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN ASM SET_TAC[]]);;

let FINITELY_GENERATED_MODULE_CYCLIC_QUOTIENT = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finitely_generated_module r M /\ ~trivial_group(FST M)
        ==> ?n j. submodule r M n /\ proper_ideal r j /\
                  isomorphic_module r
                   (quotient_module (ring_module r) j,quotient_module M n)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITELY_GENERATED_MODULE_SPAN_INSERT) THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:B->bool`; `x:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n:B->bool`; `{a | a IN ring_carrier r /\ (e:A->B->B) a x IN n}`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[PROPER_IDEAL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`; `x:B`]
        RING_IDEAL_MODULE_CONDUCTOR) THEN
      ASM_REWRITE_TAC[FST; SND];
      REWRITE_TAC[IN_ELIM_THM; RING_1] THEN MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism r (ring_module r,quotient_module (G,e) n)
      (\a:A. right_coset G n ((e:A->B->B) a x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\a:A. right_coset G n ((e:A->B->B) a x)) =
        right_coset G n o (\a. e a x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(G:B group,e:A->B->B)` THEN CONJ_TAC THENL
       [REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism;
                    RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
        MODULE_ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
          MODULE_EPIMORPHISM_RIGHT_COSET) THEN
        ASM_SIMP_TAC[MODULE_EPIMORPHISM_GEN]];
      ALL_TAC] THEN
    REWRITE_TAC[ring_module; quotient_module; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `c:B->bool` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(e:A->B->B) a x` THEN ASM_REWRITE_TAC[] THEN
      MODULE_ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `x:B`]
      MODULE_SPAN_INSERT_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(e:A->B->B) a x IN group_carrier G /\ (w:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MODULE_ASM_SIMP_TAC[]; ASM_SMT_TAC[subgroup_of; SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G ((e:A->B->B) a x) w = group_mul G w (e a x)`
    SUBST1_TAC THENL [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (ring_additive_group r,FST(quotient_module (G,e) n))
      (\a:A. right_coset G n ((e:A->B->B) a x)) =
    {a | a IN ring_carrier r /\ e a x IN n}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; RING_ADDITIVE_GROUP; quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_additive_group r:A group`; `ring_mul r:A->A->A`;
    `FST(quotient_module (G:B group,e:A->B->B) n):(B->bool)group`;
    `SND(quotient_module (G:B group,e:A->B->B) n):A->(B->bool)->(B->bool)`;
    `\a:A. right_coset G n ((e:A->B->B) a x)`]
   FIRST_MODULE_EPIMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[PAIR; GSYM ring_module; MODULE_RING_MODULE] THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Linear independence (genuine, via finite linear combinations, so correct  *)
(* over any ring), bases and dimension; over a nontrivial ring an            *)
(* independent set does not contain 0; the standard basis of a free module   *)
(* is a basis over any ring; injective homomorphisms reflect independence,   *)
(* and bases lift through epimorphisms. A finite independent set b gives an  *)
(* isomorphism of free_module r b onto its span                              *)
(* (MODULE_ISOMORPHISM_FREE_MODULE_SPAN), and onto M when b is a basis       *)
(* (MODULE_ISOMORPHISM_FREE_MODULE_BASIS); for a ring t with a finite basis  *)
(* b over a subring K, the coordinates of y are in K, additive and K-linear  *)
(* in y, and y is the sum of its coordinates times the basis elements        *)
(* (SUBRING_BASIS_COORDINATES); so a homomorphism can be prescribed          *)
(* arbitrarily on a finite basis (MODULE_BASIS_HOMOMORPHISM_EXISTS), and     *)
(* Hom(V,-) is exact for V with a finite basis                               *)
(* (HOM_MODULE_SHORT_EXACT_FREE). Isomorphisms carry bases to bases          *)
(* (MODULE_BASIS_ISOMORPHIC_IMAGE_GEN, with the pair form                    *)
(* MODULE_BASIS_ISOMORPHIC_IMAGE as an instance).                            *)
(* ------------------------------------------------------------------------- *)

let module_independent = new_definition
 `module_independent r (G:B group,e:A->B->B) s <=>
        s SUBSET group_carrier G /\
        !t c. FINITE t /\ t SUBSET s /\
              (!x. x IN t ==> c x IN ring_carrier r) /\
              group_sum G t (\x. e (c x) x) = group_id G
              ==> !x. x IN t ==> c x = ring_0 r`;;

let module_basis = new_definition
 `module_basis r (G:B group,e:A->B->B) s <=>
        module_independent r (G,e) s /\
        module_span r (G,e) s = group_carrier G`;;

let module_dimension = new_definition
 `module_dimension r (G:B group,e:A->B->B) =
        @n. !b. module_basis r (G,e) b ==> b HAS_SIZE n`;;

let MODULE_INDEPENDENT_IMP_SUBSET = prove
 (`!r G (e:A->B->B) s.
        module_independent r (G,e) s ==> s SUBSET group_carrier G`,
  SIMP_TAC[module_independent]);;

let MODULE_BASIS_SUBSET = prove
 (`!r G (e:A->B->B) b.
        module_basis r (G,e) b ==> b SUBSET group_carrier G`,
  REWRITE_TAC[module_basis] THEN MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]);;

let MODULE_INDEPENDENT_MONO = prove
 (`!r (M:B group#(A->B->B)) s t.
        module_independent r M s /\ t SUBSET s
        ==> module_independent r M t`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_independent] THEN MESON_TAC[SUBSET_TRANS]);;

let MODULE_INDEPENDENT_EMPTY = prove
 (`!r (M:B group#(A->B->B)). module_independent r M {}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_independent; EMPTY_SUBSET; SUBSET_EMPTY] THEN
  MESON_TAC[NOT_IN_EMPTY]);;

let MODULE_INDEPENDENT_NONZERO = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M /\ ~trivial_ring r /\ module_independent r M s
        ==> ~(group_id(FST M) IN s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`] THEN
  REWRITE_TAC[module_independent] THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`{group_id G:B}`; `\x:B. ring_1 r:A`]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL_ID) THEN
  ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2;
               RING_1; GROUP_SUM_SING; GROUP_ID] THEN
  ASM_MESON_TAC[TRIVIAL_RING_10]);;

let MODULE_SPAN_FREE_MODULE_BASIS = prove
 (`!(r:A ring) (k:K->bool).
        module_span r (free_module r k) (IMAGE (free_module_basis r k) k) =
        group_carrier(FST(free_module r k))`,
  REPEAT GEN_TAC THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         MODULE_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_BASIS_IN_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_EXPANSION)) THEN
  REWRITE_TAC[FREE_MODULE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o C MATCH_MP (ASSUME
   `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))`)) THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k` o
              MATCH_MP SUBMODULE_MODULE_SPAN) THEN
  REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
   `\y:K->A. y IN module_span r
      (sum_group k (\i:K. ring_additive_group(r:A ring)),
       (\a (x:K->A). RESTRICTION k (\i. ring_mul r a (x i))))
      (IMAGE (free_module_basis r k) k)` GROUP_SUM_CLOSED)) THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `i:K` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o
    SPECL [`(x:K->A) i`; `free_module_basis (r:A ring) (k:K->bool) i`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))` THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC(SET_RULE `!s. (x:K->A) IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k` THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM SET_TAC[]]);;

let FREE_MODULE_BASIS_INJECTIVE = prove
 (`!(r:A ring) (k:K->bool) i j.
        ~(ring_1 r = ring_0 r) /\ i IN k /\ j IN k /\
        free_module_basis r k i = free_module_basis r k j
        ==> i = j`,
  REWRITE_TAC[free_module_basis; RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let MODULE_INDEPENDENT_FREE_MODULE_BASIS = prove
 (`!(r:A ring) (k:K->bool).
        module_independent r (free_module r k)
                           (IMAGE (free_module_basis r k) k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         MODULE_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_BASIS_IN_FREE_MODULE)) THEN
  REWRITE_TAC[FREE_MODULE; module_independent] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:(K->A)->bool`; `c:(K->A)->A`] THEN STRIP_TAC THEN
  X_GEN_TAC `y:K->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?j:K. j IN k /\ y = free_module_basis (r:A ring) k j`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `group_sum (sum_group k (\i:K. ring_additive_group (r:A ring))) t
      (\x:K->A. RESTRICTION k (\i. ring_mul r (c x) (x i))) =
    group_id (sum_group k (\i. ring_additive_group r))` THEN
  DISCH_THEN(MP_TAC o AP_TERM `\z:K->A. z j`) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`sum_group k (\i:K. ring_additive_group(r:A ring))`;
                 `ring_additive_group(r:A ring)`; `\z:K->A. z j`;
                 `t:(K->A)->bool`;
                 `\x:K->A. RESTRICTION k
                             (\i:K. ring_mul (r:A ring) (c x) (x i))`]
                GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ABELIAN_SUM_GROUP; ABELIAN_RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_SUM_PROJECTION; FINITE_RESTRICT] THEN
    X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o BETA_RULE o
      SPECL [`(c:(K->A)->A) x`; `x:K->A`] o MATCH_MP MODULE_SMUL) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  REWRITE_TAC[o_DEF; SUM_GROUP_CLAUSES] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `group_sum (ring_additive_group r) t
      (\x:K->A. ring_mul (r:A ring) (c x) (x j)) =
    group_sum (ring_additive_group r) {free_module_basis r k j}
      (\x:K->A. ring_mul (r:A ring) (c x) (x j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?i:K. i IN k /\ x = free_module_basis (r:A ring) k i`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(j:K = i)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:K->A) j = ring_0 r` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[free_module_basis; RESTRICTION]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:(K->A)->A) x IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_MUL_RZERO] THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_SUM_SING; RING_ADDITIVE_GROUP] THEN
  SUBGOAL_THEN `(c:(K->A)->A) (free_module_basis r k j) IN ring_carrier r`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `free_module_basis (r:A ring) (k:K->bool) j j = ring_1 r`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[free_module_basis; RESTRICTION];
    ASM_SIMP_TAC[RING_MUL_RID]]);;

let MODULE_BASIS_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        module_basis r (free_module r k) (IMAGE (free_module_basis r k) k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`]
         MODULE_INDEPENDENT_FREE_MODULE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_SPAN_FREE_MODULE_BASIS) THEN
  REWRITE_TAC[FREE_MODULE; module_basis] THEN SIMP_TAC[]);;

let CARD_IMAGE_FREE_MODULE_BASIS = prove
 (`!(r:A ring) (k:K->bool).
        ~(ring_1 r = ring_0 r) /\ FINITE k
        ==> IMAGE (free_module_basis r k) k HAS_SIZE CARD k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_SIZE] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_MESON_TAC[FREE_MODULE_BASIS_INJECTIVE]);;

let MODULE_INDEPENDENT_INJECTIVE_PREIMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f s.
        module r (G,e) /\ module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) f /\
        s SUBSET group_carrier G /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        module_independent r (G',e') (IMAGE f s)
        ==> module_independent r (G,e) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q /\ r ==> s <=> p /\ q /\ ~s ==> ~r`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
   [module_independent]) THEN
  ASM_REWRITE_TAC[module_independent] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN t ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN t ==> (@z. z IN t /\ (f:B->C) z = f x) = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(G:B group) /\ abelian_group(G':C group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`G':C group`; `f:B->C`;
                 `\y. (e':A->C->C) ((c:B->A) (@z. z IN t /\ f z = y)) y`;
                 `t:B->bool`] GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`IMAGE (f:B->C) t`; `\y. (c:B->A) (@z. z IN t /\ (f:B->C) z = y)`]) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `group_sum G' t ((f:B->C) o (\x. (e:A->B->B) (c x) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `G':C group`; `f:B->C`; `t:B->bool`;
                 `\x. (e:A->B->B) (c x) x`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  MODULE_ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SIMP_TAC[]);;

let MODULE_EPIMORPHISM_LIFT_BASIS = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f c.
        module r (G,e) /\ module r (G',e') /\
        module_epimorphism r ((G,e),(G',e')) f /\
        module_basis r (G',e') c
        ==> ?b. b SUBSET group_carrier G /\ IMAGE f b = c /\
                (!x y. x IN b /\ y IN b /\ f x = f y ==> x = y) /\
                module_independent r (G,e) b /\
                IMAGE f (module_span r (G,e) b) = group_carrier G'`,
  REWRITE_TAC[module_epimorphism; group_epimorphism; module_basis] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
  SUBGOAL_THEN `!y. y IN c ==> ?x. x IN group_carrier G /\ (f:B->C) x = y`
  MP_TAC THENL
   [UNDISCH_TAC `IMAGE (f:B->C) (group_carrier G) = group_carrier G'` THEN
    UNDISCH_TAC `(c:C->bool) SUBSET group_carrier G'` THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `p:C->B` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `IMAGE (p:C->B) c SUBSET group_carrier G /\
                IMAGE (f:B->C) (IMAGE p c) = c`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (is_forall o concl)) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN IMAGE (p:C->B) c /\ y IN IMAGE p c /\ (f:B->C) x = f y
          ==> x = y`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (is_forall o concl)) THEN SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (p:C->B) c` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_INJECTIVE_PREIMAGE THEN
    MAP_EVERY EXISTS_TAC [`G':C group`; `e':A->C->C`; `f:B->C`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                   `e':A->C->C`; `f:B->C`; `IMAGE (p:C->B) c`]
      MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_ISOMORPHISM_FREE_MODULE_SPAN = prove
 (`!r G (e:A->B->B) b.
        module r (G,e) /\ FINITE b /\ module_independent r (G,e) b
        ==> module_isomorphism r
             (free_module r b,
              (subgroup_generated G (module_span r (G,e) b),e))
             (\c. group_sum G b (\x. e (c x) x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
  SUBGOAL_THEN `module_span r (G,(e:A->B->B)) b subgroup_of G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_SPAN; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_SPAN_FREE_MODULE_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `G:B group`; `e:A->B->B`;
                 `\x:B. x`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FREE_MODULE; module_isomorphism; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ; GROUP_ISOMORPHISM;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  MP_TAC(ISPECL [`sum_group b (\i:B. ring_additive_group(r:A ring))`;
                 `G:B group`; `\c. group_sum G b (\x. (e:A->B->B) (c x) x)`]
    GROUP_MONOMORPHISM_ALT) THEN
  ASM_REWRITE_TAC[group_monomorphism] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM] THEN
  X_GEN_TAC `c:B->A` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`b:B->bool`; `c:B->A`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_independent]) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RESTRICTION_UNIQUE]);;

let ISOMORPHIC_MODULE_FREE_MODULE_BASIS = prove
 (`!r (M:B group#(A->B->B)) b.
        module r M /\ FINITE b /\ module_basis r M b
        ==> isomorphic_module r (free_module r b,M)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_basis] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  MESON_TAC[ISOMORPHIC_MODULE_ISOMORPHISM]);;

let MODULE_ISOMORPHISM_FREE_MODULE_BASIS = prove
 (`!r (M:B group#(A->B->B)) b.
        module r M /\ FINITE b /\ module_basis r M b
        ==> module_isomorphism r (free_module r b,M)
             (\c. group_sum (FST M) b (\x. SND M (c x) x))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`] THEN
  REWRITE_TAC[module_basis] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_SPAN_FREE_MODULE_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `G:B group`; `e:A->B->B`;
                 `\x:B. x`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ASM_REWRITE_TAC[GSYM SUBSET] THEN
  REWRITE_TAC[FREE_MODULE; module_isomorphism; module_homomorphism; FST] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`sum_group b (\i:B. ring_additive_group(r:A ring))`;
                 `G:B group`; `\c. group_sum G b (\x. (e:A->B->B) (c x) x)`]
    GROUP_MONOMORPHISM_ALT) THEN
  ASM_REWRITE_TAC[group_monomorphism] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM] THEN
  X_GEN_TAC `c:B->A` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`b:B->bool`; `c:B->A`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_independent]) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RESTRICTION_UNIQUE]);;

let SUBRING_BASIS_COORDINATES = prove
 (`!(t:C ring) K b.
     K subring_of t /\ FINITE b /\
     module_basis (subring_generated t K)
       (algebra_module (subring_generated t K,t) (\x. x)) b
     ==> ?crd. (!y j. y IN ring_carrier t /\ j IN b ==> crd y j IN K) /\
               (!y y' j. y IN ring_carrier t /\ y' IN ring_carrier t /\ j IN b
                         ==> crd (ring_add t y y') j = ring_add t (crd y j)
                           (crd y' j)) /\
               (!a y j. a IN K /\ y IN ring_carrier t /\ j IN b
                        ==> crd (ring_mul t a y) j = ring_mul t a (crd y j)) /\
               (!y. y IN ring_carrier t ==> ring_sum t b
                (\j. ring_mul t (crd y j) j) = y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  SUBGOAL_THEN `module (subring_generated t K)
                (algebra_module (subring_generated t K,t) (\x:C. x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated t (K:C->bool)`;
                 `algebra_module (subring_generated t K,t) (\x:C. x)`;
                 `b:C->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated t (K:C->bool)`; `free_module
      (subring_generated t (K:C->bool)) (b:C->bool)`;
                 `algebra_module (subring_generated t K,t) (\x:C. x)`;
                 `\c. group_sum (FST(algebra_module (subring_generated t K,t)
                                     (\x:C. x))) b
                        (\x. SND(algebra_module (subring_generated t K,t)
                                 (\x:C. x)) (c x) x)`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `crd:C->C->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `crd:C->C->C` THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
                check (fun th ->
    rand(concl th) = `crd:C->C->C`)) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; CARRIER_FREE_MODULE;
                  FREE_MODULE_OPERATIONS;
                  IN_ELIM_THM] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  ASM_SIMP_TAC[GSYM GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; SUBRING_GENERATED]);;

let MODULE_BASIS_HOMOMORPHISM_EXISTS = prove
 (`!r G (e:A->B->B) H (e':A->C->C) b (v:B->C).
        module r (G,e) /\ module r (H,e') /\ FINITE b /\
        module_basis r (G,e) b /\ (!y. y IN b ==> v y IN group_carrier H)
        ==> ?h. module_homomorphism r ((G,e),(H,e')) h /\
                !y. y IN b ==> h y = v y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
                 `(G:B group,e:A->B->B)`;
                 `\c:B->A. group_sum G b (\x. (e:A->B->B) (c x) x)`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\x:B. group_sum H b (\i. (e':A->C->C) ((w:B->B->A) x i) (v i))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `free_module (r:A ring) (b:B->bool)`;
                   `(H:C group,e':A->C->C)`; `w:B->B->A`;
                   `\c:B->A. group_sum H b (\i. (e':A->C->C) (c i) (v i))`]
      MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FREE_MODULE;
                 MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(w:B->B->A) y = free_module_basis r b y` SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(w:B->B->A)
       (group_sum G b (\x. (e:A->B->B) (free_module_basis r b y x) x))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `G:B group`; `e:A->B->B`;
                     `\x:B. x`; `y:B`] GROUP_SUM_FREE_MODULE_BASIS) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]];
    MATCH_MP_TAC GROUP_SUM_FREE_MODULE_BASIS THEN ASM_REWRITE_TAC[]]);;

let HOM_MODULE_SHORT_EXACT_FREE = prove
 (`!r (V:C group#(A->C->C)) (M1:B group#(A->B->B)) (M2:D group#(A->D->D))
       (M3:E group#(A->E->E)) u v.
        module r V /\ (?b. FINITE b /\ module_basis r V b) /\
        module r M1 /\ module r M2 /\ module r M3 /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> short_exact_module_sequence r
             (hom_module r (V,M1),hom_module r (V,M2),hom_module r (V,M3))
             ((\f. RESTRICTION (group_carrier(FST V)) (u o f)),
              (\f. RESTRICTION (group_carrier(FST V)) (v o f)))`,
  (* The pair form of HOM_MODULE_POSTCOMPOSE (Library/modules.ml). *)
  let hom_post = prove
   (`!r (V:C group#(A->C->C)) (N:B group#(A->B->B)) (P:D group#(A->D->D))
      q. module r V /\ module r N /\ module r P /\
         module_homomorphism r (N,P) q
         ==> module_homomorphism r (hom_module r (V,N),hom_module r (V,P))
               (\f. RESTRICTION (group_carrier(FST V)) (q o f))`,
    REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
    MATCH_ACCEPT_TAC HOM_MODULE_POSTCOMPOSE)
  and lift = prove
   (`!r (V:C group#(A->C->C)) (b:C->bool) (N:B group#(A->B->B))
      (P:D group#(A->D->D)) w g.
        module r V /\ FINITE b /\ module_basis r V b /\ module r N /\
        module r P /\ module_homomorphism r (N,P) w /\
        module_homomorphism r (V,P) g /\
        (!x. x IN group_carrier(FST V)
             ==> g x IN IMAGE w (group_carrier(FST N)))
        ==> ?f. module_homomorphism r (V,N) f /\
                !x. x IN group_carrier(FST V) ==> w(f x) = g x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `b:C->bool`]
      MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `evb = \c:C->A. group_sum (FST(V:C group#(A->C->C))) b
                               (\x. SND V (c x) x)` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:C->bool)`;
                   `V:C group#(A->C->C)`; `evb:(C->A)->C`]
      MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `crd:C->(C->A)` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!c. c IN group_carrier(FST(free_module (r:A ring) (b:C->bool)))
          ==> (evb:(C->A)->C) c IN group_carrier(FST(V:C group#(A->C->C)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
                    MODULE_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(V:C group#(A->C->C)))
          ==> (crd:C->(C->A)) x IN group_carrier(FST(free_module r b))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
                    MODULE_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i IN b
          ==> ?n. n IN group_carrier(FST(N:B group#(A->B->B))) /\
                  (w:B->D) n =
                  (g:C->D)((evb:(C->A)->C)
                             (free_module_basis (r:A ring) (b:C->bool) i))`
    (LABEL_TAC "ex") THENL
     [ASM_SMT_TAC[IN_IMAGE; FREE_MODULE_BASIS_IN_FREE_MODULE]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `b:C->bool`; `FST(N:B group#(A->B->B))`;
      `SND(N:B group#(A->B->B))`;
      `\i:C. @n. n IN group_carrier(FST(N:B group#(A->B->B))) /\
                 (w:B->D) n =
                 (g:C->D)((evb:(C->A)->C)
                            (free_module_basis (r:A ring) (b:C->bool) i))`]
     FREE_MODULE_UNIVERSAL) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
      USE_THEN "ex" (fun th -> MP_TAC(SELECT_RULE
        (MP (SPEC `i:C` th) (ASSUME `(i:C) IN b`)))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:(C->A)->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!c. c IN group_carrier(FST(free_module (r:A ring) (b:C->bool)))
          ==> (w:B->D)((h:(C->A)->B) c) = (g:C->D)((evb:(C->A)->C) c)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `b:C->bool`; `P:D group#(A->D->D)`;
                     `(w:B->D) o (h:(C->A)->B)`;
                     `(g:C->D) o (evb:(C->A)->C)`]
        MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `N:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `V:C group#(A->C->C)` THEN
        ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
        X_GEN_TAC `i:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        USE_THEN "ex" (fun th -> MP_TAC(SELECT_RULE
          (MP (SPEC `i:C` th) (ASSUME `(i:C) IN b`)))) THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `(h:(C->A)->B) o (crd:C->(C->A))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `free_module (r:A ring) (b:C->bool)` THEN
      ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      ASM_SIMP_TAC[]]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC) MP_TAC)) THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_EXACTNESS_GEN;
              MODULE_MONOMORPHISM_GEN; MODULE_EPIMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uinj"))
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "ik")))
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "von"))))))) THEN
  SUBGOAL_THEN
   `module_homomorphism r (hom_module r (V,M1),hom_module r (V,M2))
      (\f. RESTRICTION (group_carrier(FST(V:C group#(A->C->C))))
             ((u:B->D) o f)) /\
    module_homomorphism r (hom_module r (V,M2),hom_module r (V,M3))
      (\f. RESTRICTION (group_carrier(FST V)) ((v:D->E) o f))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC hom_post THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `M1:B group#(A->B->B)`]
    HOM_MODULE_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `M2:D group#(A->D->D)`]
    HOM_MODULE_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `M3:E group#(A->E->E)`]
    HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  USE_THEN "ik" (MP_TAC o REWRITE_RULE[group_image; group_kernel]) THEN
  DISCH_THEN(LABEL_TAC "ik2") THEN
  REPEAT CONJ_TAC THENL
   [(* injective *)
    ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_EXTENSION; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`f:C->B`; `f':C->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(V:C group#(A->C->C)))` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `M1:B group#(A->B->B)`;
                   `f:C->B`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `M1:B group#(A->B->B)`;
                   `f':C->B`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    USE_THEN "uinj" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    (* image = kernel *)
    ASM_REWRITE_TAC[group_image; group_kernel; HOM_MODULE_ID] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:C->D` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `f:C->B` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
        EXISTS_TAC `(u:B->D) o (f:C->B)` THEN
        ASM_SIMP_TAC[RESTRICTION] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `M1:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
      MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`;
                     `M1:B group#(A->B->B)`; `f:C->B`]
        MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:C`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(u:B->D)((f:C->B) x) IN
        IMAGE u (group_carrier(FST(M1:B group#(A->B->B))))`
      MP_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "ik2" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `b:C->bool`;
                     `M1:B group#(A->B->B)`; `M2:D group#(A->D->D)`;
                     `u:B->D`; `g:C->D`] lift) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
        USE_THEN "ik2" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`;
                         `M2:D group#(A->D->D)`; `g:C->D`]
            MODULE_HOMOMORPHISM_IN_CARRIER) THEN
          ASM_SIMP_TAC[];
          FIRST_X_ASSUM(MP_TAC o C AP_THM `x:C` o check
           (fun th -> is_eq(concl th) &&
                      can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "RESTRICTION"))
                          (lhs(concl th)))) THEN
          ASM_REWRITE_TAC[RESTRICTION; o_THM]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `f0:C->B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `RESTRICTION (group_carrier(FST(V:C group#(A->C->C))))
                    (f0:C->B)` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN CONJ_TAC THENL
         [ASM_SMT_TAC[IN]; ALL_TAC] THEN
        X_GEN_TAC `x:C` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[o_THM; RESTRICTION];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
        EXISTS_TAC `f0:C->B` THEN ASM_SIMP_TAC[RESTRICTION]]];
    (* onto *)
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `h:C->E` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `f:C->D` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
      EXISTS_TAC `(v:D->E) o (f:C->D)` THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `M2:D group#(A->D->D)` THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `b:C->bool`;
                     `M2:D group#(A->D->D)`; `M3:E group#(A->E->E)`;
                     `v:D->E`; `h:C->E`] lift) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`;
                       `M3:E group#(A->E->E)`; `h:C->E`]
          MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `f0:C->D` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `RESTRICTION (group_carrier(FST(V:C group#(A->C->C))))
                    (f0:C->D)` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN CONJ_TAC THENL
         [ASM_SMT_TAC[IN]; ALL_TAC] THEN
        X_GEN_TAC `x:C` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[o_THM; RESTRICTION];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
        EXISTS_TAC `f0:C->D` THEN ASM_SIMP_TAC[RESTRICTION]]]]);;

let QUOTIENT_MODULE_BASIS = prove
 (`!r (P:B group#(A->B->B)) z b d.
        module r P /\ submodule r P z /\
        submodule r (subgroup_generated (FST P) z,SND P) b /\
        isomorphic_module r
          (quotient_module (subgroup_generated (FST P) z,SND P) b,
           free_module r {i:num | i < d})
        ==> ?c. (!i. i < d ==> c i IN z) /\
                (!x. x IN z
                     ==> ?a. (!i. i < d ==> a i IN ring_carrier r) /\
                             group_div (FST P) x
                               (group_sum (FST P) {i | i < d}
                                  (\i. SND P (a i) (c i))) IN b) /\
                (!a a'. (!i. i < d
                             ==> a i IN ring_carrier r /\
                                 a' i IN ring_carrier r) /\
                        group_div (FST P)
                          (group_sum (FST P) {i | i < d}
                             (\i. SND P (a i) (c i)))
                          (group_sum (FST P) {i | i < d}
                             (\i. SND P (a' i) (c i))) IN b
                        ==> !i. i < d ==> a i = a' i)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `z:B->bool`;
                       `b:B->bool`; `d:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `z:B->bool`]
    SUBMODULE_IMP_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (z:B->bool)`;
                 `e:A->B->B`; `b:B->bool`] SUBMODULE_IMP_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `z:B->bool`]
    CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `z:B->bool`]
    MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated G z,e):B group#(A->B->B)`;
                 `b:B->bool`] MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (z:B->bool)`;
                 `e:A->B->B`; `b:B->bool`]
    MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `quotient_module (subgroup_generated G z,e:A->B->B) (b:B->bool)`;
    `free_module (r:A ring) {i:num | i < d}`] ISOMORPHIC_MODULE_SYM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MODULE_FREE_MODULE]; ALL_TAC] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN; MODULE_ISOMORPHISM_GEN;
              GROUP_ISOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->A)->B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. i < d
        ==> ?x. x IN z /\
                right_coset (subgroup_generated G z) b x =
                (f:(num->A)->B->bool) (free_module_basis r {i:num | i < d} i)`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:(num->A)->B->bool) (free_module_basis r {i:num | i < d} i) IN
      group_carrier(FST(quotient_module (subgroup_generated G z,e:A->B->B)
                          (b:B->bool)))`
    MP_TAC THENL
     [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) &&
          can (find_term ((=) `f:(num->A)->B->bool`)) (concl th))) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM th]) o check (fun th -> is_eq(concl th) &&
          can (find_term ((=) `right_coset (subgroup_generated G (z:B->bool))
                                 (b:B->bool)`)) (concl th))) THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:num->B` (fun th ->
      MAP_EVERY (ASSUME_TAC o GEN `i:num` o DISCH `i:num < d`)
                (CONJUNCTS(UNDISCH(SPEC `i:num` th)))) o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC `c:num->B` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `!i. i < d ==> (c:num->B) i IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (!i. i < d ==> a i IN ring_carrier r)
        ==> group_sum G {i:num | i < d}
              (\i. (e:A->B->B) (a i) ((c:num->B) i)) IN z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `z:B->bool`]
      SUBMODULE_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC `\x:B. x IN z` GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
      (free_module r {i:num | i < d},(subgroup_generated G z,e))
      (\x. group_sum G {i | i < d} (\i. (e:A->B->B) (x i) ((c:num->B) i)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) {i:num | i < d}`;
                   `(G,e):B group#(A->B->B)`; `z:B->bool`;
                   `\x. group_sum G {i:num | i < d}
                          (\i. (e:A->B->B) (x i) ((c:num->B) i))`]
      MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_FREE_MODULE;
                  IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module r {i:num | i < d}))
        ==> right_coset (subgroup_generated G z) b
              (group_sum G {i | i < d}
                 (\i. (e:A->B->B) (x i) ((c:num->B) i))) =
            (f:(num->A)->B->bool) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `{i:num | i < d}`;
      `quotient_module (subgroup_generated G z,e:A->B->B) (b:B->bool)`;
      `right_coset (subgroup_generated G z) (b:B->bool) o
       (\x. group_sum G {i:num | i < d}
              (\i. (e:A->B->B) (x i) ((c:num->B) i)))`;
      `f:(num->A)->B->bool`] MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(subgroup_generated G z,e):B group#(A->B->B)` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `{i:num | i < d}`; `G:B group`;
                     `e:A->B->B`; `c:num->B`; `j:num`]
        GROUP_SUM_FREE_MODULE_BASIS) THEN
      ASM_SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?y. y IN group_carrier(FST(free_module r {i:num | i < d})) /\
          (f:(num->A)->B->bool) y = right_coset (subgroup_generated G z) b x`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `right_coset (subgroup_generated G z) b (x:B) IN
        group_carrier(FST(quotient_module (subgroup_generated G z,e:A->B->B)
                            (b:B->bool)))`
      MP_TAC THENL
       [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
          check (fun th -> is_eq(concl th) &&
            can (find_term ((=) `right_coset (subgroup_generated G (z:B->bool))
                                   (b:B->bool)`)) (concl th))) THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
          [SYM th]) o check (fun th -> is_eq(concl th) &&
            can (find_term ((=) `f:(num->A)->B->bool`)) (concl th))) THEN
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `y:num->A` THEN
    SUBGOAL_THEN `!i. i < d ==> (y:num->A) i IN ring_carrier r`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(y:num->A) IN
                   group_carrier(FST(free_module r {i:num | i < d}))` THEN
      SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`subgroup_generated G (z:B->bool)`; `b:B->bool`; `x:B`;
                   `group_sum G {i:num | i < d}
                      (\i. (e:A->B->B) ((y:num->A) i) ((c:num->B) i))`]
      RIGHT_COSET_EQ) THEN
    REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. i < d ==> (x:num->A) i IN ring_carrier r) /\
    (!i. i < d ==> (y:num->A) i IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION {i:num | i < d} (x:num->A) IN
    group_carrier(FST(free_module r {i | i < d})) /\
    RESTRICTION {i:num | i < d} (y:num->A) IN
    group_carrier(FST(free_module r {i | i < d}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. group_sum G {i:num | i < d}
          (\i. (e:A->B->B) (RESTRICTION {i | i < d} w i) ((c:num->B) i)) =
        group_sum G {i | i < d} (\i. e (w i) (c i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION {i:num | i < d} (x:num->A) = RESTRICTION {i | i < d} y`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(fun th -> X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(AP_THM th `i:num`)) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `f:(num->A)->B->bool`)) (concl th) &&
    not(can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "right_coset")) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `right_coset (subgroup_generated G z) b
      (group_sum G {i:num | i < d}
         (\i. (e:A->B->B) (RESTRICTION {i | i < d} (x:num->A) i)
                          ((c:num->B) i)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `f:(num->A)->B->bool`)) (concl th) &&
      can (find_term ((=) `group_sum:B group->(num->bool)->(num->B)->B`))
          (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `right_coset (subgroup_generated G z) b
      (group_sum G {i:num | i < d}
         (\i. (e:A->B->B) (RESTRICTION {i | i < d} (y:num->A) i)
                          ((c:num->B) i)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `f:(num->A)->B->bool`)) (concl th) &&
      can (find_term ((=) `group_sum:B group->(num->bool)->(num->B)->B`))
          (concl th))) THEN
    ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subgroup_generated G (z:B->bool)`; `b:B->bool`;
                 `group_sum G {i:num | i < d}
                    (\i. (e:A->B->B) ((x:num->A) i) ((c:num->B) i))`;
                 `group_sum G {i:num | i < d}
                    (\i. (e:A->B->B) ((y:num->A) i) ((c:num->B) i))`]
    RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[GROUP_DIV_SUBGROUP_GENERATED]);;

let SUBMODULE_FREE_MODULE_BASIS = prove
 (`!r (P:B group#(A->B->B)) z d.
        module r P /\ submodule r P z /\
        isomorphic_module r
          ((subgroup_generated (FST P) z,SND P),free_module r {i:num | i < d})
        ==> ?c. (!i. i < d ==> c i IN z) /\
                (!x. x IN z
                     ==> ?a. (!i. i < d ==> a i IN ring_carrier r) /\
                             x = group_sum (FST P) {i | i < d}
                                   (\i. SND P (a i) (c i))) /\
                (!a a'. (!i. i < d
                             ==> a i IN ring_carrier r /\
                                 a' i IN ring_carrier r) /\
                        group_sum (FST P) {i | i < d}
                          (\i. SND P (a i) (c i)) =
                        group_sum (FST P) {i | i < d}
                          (\i. SND P (a' i) (c i))
                        ==> !i. i < d ==> a i = a' i)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `z:B->bool`;
                       `d:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `z:B->bool`]
    SUBMODULE_IMP_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `z:B->bool`]
    CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `z:B->bool`]
    MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `z:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(G:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(subgroup_generated G z,e):B group#(A->B->B)`;
    `free_module (r:A ring) {i:num | i < d}`] ISOMORPHIC_MODULE_SYM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MODULE_FREE_MODULE]; ALL_TAC] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN; MODULE_ISOMORPHISM_GEN;
              GROUP_ISOMORPHISM; FST] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(num->A)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(free_module r {i:num | i < d}))
        ==> (h:(num->A)->B) y IN z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) && rand(concl th) = `z:B->bool` &&
                       is_comb(lhs(concl th)))) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\i. (h:(num->A)->B) (free_module_basis r {i:num | i < d} i)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. i < d
        ==> (h:(num->A)->B) (free_module_basis r {i:num | i < d} i) IN z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(free_module r {i:num | i < d}))
        ==> (h:(num->A)->B) y =
            group_sum G {i | i < d}
              (\i. (e:A->B->B) (y i)
                     (h(free_module_basis r {i:num | i < d} i)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `{i:num | i < d}`;
                   `subgroup_generated G (z:B->bool)`; `e:A->B->B`;
                   `h:(num->A)->B`; `y:num->A`]
      MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (z:B->bool)`; `G:B group`;
                   `\x:B. x`; `{i:num | i < d}`;
                   `\i. (e:A->B->B) ((y:num->A) i)
                          ((h:(num->A)->B)
                             (free_module_basis r {i:num | i < d} i))`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_INCLUSION;
                 FINITE_RESTRICT; FINITE_NUMSEG_LT; o_DEF; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_forall(snd(dest_forall(concl th))) &&
      can (find_term ((=) `e:A->B->B`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `(y:num->A) IN group_carrier(FST(free_module r {i:num | i < d}))` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?y. y IN group_carrier(FST(free_module r {i:num | i < d})) /\
          (h:(num->A)->B) y = x`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `(x:B) IN z`)) THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
                 [SYM th]) o
        check (fun th -> is_eq(concl th) && rand(concl th) = `z:B->bool` &&
                         is_comb(lhs(concl th)))) THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `y:num->A` THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(y:num->A) IN group_carrier(FST(free_module r {i:num | i < d}))` THEN
      REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN SIMP_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(h:(num->A)->B) y = x`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. (!i. i < d ==> b i IN ring_carrier r)
        ==> RESTRICTION {i:num | i < d} b IN
            group_carrier(FST(free_module r {i:num | i < d})) /\
            (h:(num->A)->B) (RESTRICTION {i:num | i < d} b) =
            group_sum G {i | i < d}
              (\i. (e:A->B->B) (b i)
                     (h(free_module_basis r {i:num | i < d} i)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:num->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION {i:num | i < d} (b:num->A) IN
      group_carrier(FST(free_module r {i:num | i < d}))`
    ASSUME_TAC THENL
     [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < d}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num->A`; `a':num->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION {i:num | i < d} (a:num->A) = RESTRICTION {i | i < d} a'`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_forall(snd(dest_forall(concl th))) &&
      can (find_term ((=) `h:(num->A)->B`)) (concl th) &&
      not(can (find_term ((=) `e:A->B->B`)) (concl th)))) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]]);;

let MODULE_BASIS_ISOMORPHIC_IMAGE_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f b.
        module r M /\ module r N /\ module_isomorphism r (M,N) f /\
        module_basis r M b
        ==> module_basis r N (IMAGE f b)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `b:B->bool`] THEN
  REWRITE_TAC[module_basis] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `e':A->C->C`; `f:B->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                 `(H:C group,(e':A->C->C))`; `f:B->C`]
    MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM; FST] THEN DISCH_TAC THEN
  SUBGOAL_THEN `IMAGE (f:B->C) b SUBSET group_carrier H` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`; `G:B group`;
                        `e:A->B->B`; `g:C->B`; `IMAGE (f:B->C) b`]
      MODULE_INDEPENDENT_INJECTIVE_PREIMAGE) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    SUBGOAL_THEN `IMAGE (g:C->B) (IMAGE f b) = b` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `IMAGE (\x:B. x) b` THEN CONJ_TAC THENL
       [MATCH_MP_TAC IMAGE_EQ THEN REWRITE_TAC[o_THM] THEN ASM SET_TAC[];
        REWRITE_TAC[IMAGE_ID]];
      ASM_REWRITE_TAC[FORALL_IN_IMAGE_2] THEN ASM SET_TAC[]];
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                   `e':A->C->C`; `f:B->C`; `b:B->bool`]
      MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `module_isomorphism (r:A ring)
                  ((G,(e:A->B->B)),(H,(e':A->C->C))) (f:B->C)` THEN
    SIMP_TAC[module_isomorphism; GROUP_ISOMORPHISM]]);;

let MODULE_BASIS_ISOMORPHIC_IMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f b.
        module r (G,e) /\ module r (G',e') /\
        module_isomorphism r ((G,e),(G',e')) f /\ module_basis r (G,e) b
        ==> module_basis r (G',e') (IMAGE f b)`,
  MESON_TAC[MODULE_BASIS_ISOMORPHIC_IMAGE_GEN]);;

(* ------------------------------------------------------------------------- *)
(* Further lemmas on spans: restriction to the carrier and to the scalar     *)
(* action on the carriers (MODULE_SPAN_EQ_SMUL), spans computed inside a     *)
(* submodule, spans in r as a module over itself (so r and r/j are finitely  *)
(* generated) and in an ideal of r, where they are the ideals generated, and *)
(* unions of chains and of directed families of submodules.                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_RESTRICT = prove
 (`!r G (e:A->B->B) s.
        module_span r (G,e) s = module_span r (G,e) (group_carrier G INTER s)`,
  REWRITE_TAC[module_span;
              SET_RULE `g INTER (g INTER s):B->bool = g INTER s`]);;

let MODULE_SPAN_EQ_SMUL = prove
 (`!r (M:B group#(A->B->B)) N s.
        FST M = FST N /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> SND M a x = SND N a x)
        ==> module_span r M s = module_span r N s`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':B group`; `e':A->B->B`;
    `s:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[module_span] THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; submodule] THEN
  X_GEN_TAC `t:B->bool` THEN
  ASM_CASES_TAC `(t:B->bool) subgroup_of G'` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier r /\ x IN t ==> (e:A->B->B) a x = e' a x`
  (fun th -> SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[subgroup_of; SUBSET]);;

let MODULE_SPAN_MINIMAL_EQ = prove
 (`!r G (e:A->B->B) s t.
        submodule r (G,e) t
        ==> (module_span r (G,e) s SUBSET t <=>
             group_carrier G INTER s SUBSET t)`,
  MESON_TAC[MODULE_SPAN_MINIMAL; MODULE_SPAN_SUPERSET_GEN; SUBSET_TRANS]);;

let MODULE_SPAN_SUBGROUP_GENERATED = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e) /\ submodule r (G,e) s /\ t SUBSET s
        ==> module_span r (subgroup_generated G s,e) t =
            module_span r (G,e) t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED; SUBMODULE_MODULE_SPAN;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
      MODULE_SPAN_SUPERSET_GEN) THEN
    ASM SET_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated G s:B group,
                    e:A->B->B)`;
                   `t:B->bool`] SUBMODULE_MODULE_SPAN) THEN
    ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED];
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G s:B group`;
                   `e:A->B->B`; `t:B->bool`] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM SET_TAC[]]);;

let FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) /\ submodule r (G,e) s
        ==> (finitely_generated_module r (subgroup_generated G s,e) <=>
             ?b. FINITE b /\ b SUBSET s /\ module_span r (G,e) b = s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q ==> (r <=> r')) ==> (p /\ q /\ r <=> p /\ q /\ r')`) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[MODULE_SPAN_SUBGROUP_GENERATED]);;

let MODULE_SPAN_RING_MODULE = prove
 (`!r s:A->bool. module_span r (ring_module r) s = ideal_generated r s`,
  REWRITE_TAC[ring_module; module_span; ideal_generated;
              REWRITE_RULE[ring_module] SUBMODULE_RING_MODULE;
              RING_ADDITIVE_GROUP]);;

let MODULE_SPAN_IDEAL_MODULE = prove
 (`!r m s:A->bool.
        ring_ideal r m /\ s SUBSET m
        ==> module_span r (subgroup_generated (ring_additive_group r) m,
                           ring_mul r) s =
            ideal_generated r s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBGROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_RING_IDEAL) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [SUBGOAL_THEN `ideal_generated r s SUBSET (m:A->bool)` ASSUME_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[submodule; SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ] THEN
      MESON_TAC[RING_IDEAL_IDEAL_GENERATED; RING_IDEAL_IMP_SUBGROUP;
                IN_RING_IDEAL_LMUL];
      MP_TAC(ISPECL [`r:A ring`; `s:A->bool`] IDEAL_GENERATED_INC) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; INTER_SUBSET]];
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`;
        `subgroup_generated (ring_additive_group r) (m:A->bool)`;
        `ring_mul (r:A ring)`; `s:A->bool`] MODULE_SPAN_SUPERSET) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      MP_TAC(ISPECL [`r:A ring`;
        `(subgroup_generated (ring_additive_group r) (m:A->bool),
          ring_mul (r:A ring))`; `s:A->bool`] SUBMODULE_MODULE_SPAN) THEN
      ASM_SIMP_TAC[submodule; SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ] THEN
      REWRITE_TAC[ring_ideal; subgroup_of; RING_ADDITIVE_GROUP] THEN
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]]]);;

let FINITELY_GENERATED_RING_MODULE = prove
 (`!r:A ring. finitely_generated_module r (ring_module r)`,
  GEN_TAC THEN REWRITE_TAC[ring_module; finitely_generated_module] THEN
  REWRITE_TAC[GSYM ring_module; MODULE_SPAN_RING_MODULE;
              RING_ADDITIVE_GROUP] THEN
  EXISTS_TAC `{ring_1 r:A}` THEN
  SIMP_TAC[FINITE_SING; SING_SUBSET; RING_1; IDEAL_GENERATED_SING_EQ_CARRIER;
           RING_UNIT_1]);;

let FINITELY_GENERATED_QUOTIENT_RING_MODULE = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> finitely_generated_module r (quotient_module (ring_module r) j)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITELY_GENERATED_QUOTIENT_MODULE THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                  FINITELY_GENERATED_RING_MODULE]);;

let SUBMODULE_UNIONS = prove
 (`!r (M:B group#(A->B->B)) u.
        ~(u = {}) /\ (!s. s IN u ==> submodule r M s) /\
        (!s t. s IN u /\ t IN u ==> s SUBSET t \/ t SUBSET s)
        ==> submodule r M (UNIONS u)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[submodule] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_UNIONS THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN_UNIONS] THEN ASM_MESON_TAC[IN_UNIONS]]);;

let SUBMODULE_UNIONS_DIRECTED = prove
 (`!r (M:B group#(A->B->B)) u.
        ~(u = {}) /\ (!s. s IN u ==> submodule r M s) /\
        (!s t. s IN u /\ t IN u ==> ?w. w IN u /\ s UNION t SUBSET w)
        ==> submodule r M (UNIONS u)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[submodule; subgroup_of; IN_UNIONS; SUBSET; IN_UNION;
              GSYM MEMBER_NOT_EMPTY] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Noetherian modules: every submodule is finitely generated. The chain      *)
(* conditions as for rings, closure under homomorphic images, submodules,    *)
(* quotients, extensions and products, and r is a Noetherian r-module        *)
(* exactly when it is a Noetherian ring.                                     *)
(* ------------------------------------------------------------------------- *)

let noetherian_module = new_definition
 `noetherian_module r (G:B group,e:A->B->B) <=>
        !s. submodule r (G,e) s
            ==> ?b. FINITE b /\ b SUBSET s /\ module_span r (G,e) b = s`;;

let NOETHERIAN_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (noetherian_module r M <=>
             WF(\s t. submodule r M s /\ submodule r M t /\
                      t PSUBSET s))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> ~q) /\ (p ==> q) ==> (p <=> q)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[noetherian_module; WF_DCHAIN; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?s:num->B->bool.
        (!n. FINITE(s n) /\ s n SUBSET j) /\
        (!n. module_span r (G,e) (s n) PSUBSET
             module_span r (G,(e:A->B->B)) (s(SUC n)))`
    STRIP_ASSUME_TAC THENL
     [ALL_TAC;
      EXISTS_TAC `\n. module_span r (G,(e:A->B->B)) ((s:num->B->bool) n)` THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]] THEN
    MATCH_MP_TAC DEPENDENT_CHOICE THEN
    CONJ_TAC THENL [MESON_TAC[EMPTY_SUBSET; FINITE_RULES]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `k:B->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?a:B. a IN j /\ ~(a IN module_span r (G,(e:A->B->B)) k)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `t SUBSET s /\ ~(t = s) ==> ?a:B. a IN s /\ ~(a IN t)`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `(a:B) INSERT k` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET; PSUBSET_ALT] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[];
      EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
      REWRITE_TAC[IN_INSERT] THEN
      ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]];
    REWRITE_TAC[noetherian_module; WF_DCHAIN; FORALL_AND_THM] THEN
    DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num->B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!m n. m <= n ==> (s:num->B->bool) m SUBSET s n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `UNIONS (IMAGE (s:num->B->bool) (:num))` o
      check (is_forall o concl)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SUBMODULE_UNIONS THEN
      REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_IMAGE_2; IN_UNIV] THEN
      ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY] THEN
      ASM_MESON_TAC[LE_CASES];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`IMAGE (s:num->B->bool) (:num)`; `k:B->bool`]
        FINITE_SUBSET_UNIONS_CHAIN) THEN
    ASM_REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE_2; IN_UNIV;
                    IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY; NOT_IMP] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LE_CASES]; ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:num->B->bool) (SUC m) SUBSET s(m)`
    MP_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    TRANS_TAC SUBSET_TRANS `UNIONS (IMAGE (s:num->B->bool) (:num))` THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]]);;

let NOETHERIAN_MODULE_EQ_ACC = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (noetherian_module r M <=>
             ~(?s. (!n. submodule r M (s n)) /\
                   (!n. s n PSUBSET s(n + 1))))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SIMP_TAC[NOETHERIAN_MODULE; WF_DCHAIN; ADD1] THEN MESON_TAC[]);;

let NOETHERIAN_MODULE_EQ_MAXIMAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (noetherian_module r M <=>
             !u. ~(u = {}) /\ (!s. s IN u ==> submodule r M s)
                 ==> ?k. k IN u /\ !s. s IN u ==> ~(k PSUBSET s))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SIMP_TAC[NOETHERIAN_MODULE; WF] THEN REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM SET_TAC[]);;

let NOETHERIAN_IMP_FINITELY_GENERATED_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ noetherian_module r M
        ==> finitely_generated_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[noetherian_module; finitely_generated_module] THEN
  MESON_TAC[SUBMODULE_CARRIER]);;

let NOETHERIAN_MODULE_FINITE = prove
 (`!r G (e:A->B->B).
        module r (G,e) /\ FINITE(group_carrier G)
        ==> noetherian_module r (G,e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[noetherian_module] THEN
  X_GEN_TAC `s:B->bool` THEN DISCH_TAC THEN EXISTS_TAC `s:B->bool` THEN
  ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF; SUBSET_REFL] THEN
  ASM_MESON_TAC[FINITE_SUBSET; SUBMODULE_IMP_SUBSET]);;

let NOETHERIAN_RING_MODULE = prove
 (`!r:A ring. noetherian_module r (ring_module r) <=> noetherian_ring r`,
  GEN_TAC THEN
  REWRITE_TAC[ring_module; noetherian_module; noetherian_ring;
              finitely_generated_ideal;
              REWRITE_RULE[ring_module] SUBMODULE_RING_MODULE;
              REWRITE_RULE[ring_module] MODULE_SPAN_RING_MODULE] THEN
  MATCH_MP_TAC(MESON[]
   `(!j:A->bool. P j ==> (Q j <=> R j))
    ==> ((!j. P j ==> Q j) <=> (!j. P j ==> R j))`) THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  EQ_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM SET_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[IDEAL_GENERATED_INC; SUBSET]]);;

let NOETHERIAN_MODULE_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\
        module_epimorphism r (M,N) f /\
        noetherian_module r M
        ==> noetherian_module r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[noetherian_module] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_epimorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  X_GEN_TAC `t:C->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `{x | x IN group_carrier G /\ (f:B->C) x IN t}`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `IMAGE (f:B->C) b` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`; `b:B->bool`]
        MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  ASM SET_TAC[]);;

let NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\
        module_monomorphism r (M,N) f /\
        noetherian_module r N
        ==> noetherian_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[noetherian_module] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_monomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_monomorphism]) THEN
  X_GEN_TAC `s:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (f:B->C) s`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[];
    REWRITE_TAC[EXISTS_FINITE_SUBSET_IMAGE]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`; `c:B->bool`]
        MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`]
        MODULE_SPAN_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let NOETHERIAN_MODULE_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        isomorphic_module r (M,N)
        ==> (noetherian_module r M <=> noetherian_module r N)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC NOETHERIAN_MODULE_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)`;
    MATCH_MP_TAC NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `(G':C group,e':A->C->C)`] THEN
  EXISTS_TAC `f:B->C` THEN
  ASM_SIMP_TAC[module_epimorphism; module_monomorphism;
               GROUP_ISOMORPHISM_IMP_EPIMORPHISM;
               GROUP_ISOMORPHISM_IMP_MONOMORPHISM]);;

let NOETHERIAN_MODULE_SHORT_EXACT_SEQUENCE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module r M /\ module r N /\ module r P /\
        short_exact_module_sequence r (M,N,P) (f,g)
        ==> (noetherian_module r N <=>
             noetherian_module r M /\ noetherian_module r P)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`; `G'':D group`;
    `e'':A->D->D`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[short_exact_module_sequence;
                  NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE;
                  NOETHERIAN_MODULE_EPIMORPHIC_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [short_exact_module_sequence; module_exactness; module_monomorphism;
    module_epimorphism; group_monomorphism; group_epimorphism]) THEN
  REWRITE_TAC[noetherian_module] THEN STRIP_TAC THEN
  X_GEN_TAC `s:C->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (g:C->D) s`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[];
    REWRITE_TAC[EXISTS_FINITE_SUBSET_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:C->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `{x | x IN group_carrier G /\ (f:B->C) x IN s}`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `IMAGE (f:B->C) c UNION d` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`; `G'':D group`;
                 `e'':A->D->D`; `g:C->D`; `d:C->bool`]
        MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`; `c:B->bool`]
        MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q) /\ (r /\ s ==> t) ==> (p ==> r) ==> (q ==> s) ==> t`) THEN
  CONJ_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G',e') (IMAGE (f:B->C) c) SUBSET
    module_span r (G',e') (IMAGE f c UNION d) /\
    module_span r (G',e') d SUBSET
    module_span r (G',(e':A->C->C)) (IMAGE f c UNION d) /\
    module_span r (G',e') d SUBSET s`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[]) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:C->D) x IN IMAGE g (module_span r (G',(e':A->C->C)) d)`
  MP_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:C) IN s /\ (x:C) IN s /\
                y IN group_carrier G' /\ x IN group_carrier G'`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_div G' x y IN group_kernel (G',G'') (g:C->D)`
  MP_TAC THENL
   [ASM_SIMP_TAC[group_kernel; IN_ELIM_THM; GROUP_DIV] THEN
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV
     (ASSUME `group_homomorphism (G',G'') (g:C->D)`)] THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check ((=) `group_kernel (G',G'') (g:C->D)` o rand o concl)) THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (STRIP_ASSUME_TAC o GSYM)) THEN
  SUBGOAL_THEN `(z:B) IN module_span r (G,(e:A->B->B)) c` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC IN_SUBGROUP_DIV THEN
    ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = group_mul G' (group_div G' x y) (y:C)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
                MATCH_MP MODULE_SPAN_CLOSED)] THEN
  ASM SET_TAC[]);;

let NOETHERIAN_MODULE_SUBMODULE_QUOTIENT = prove
 (`!r G (e:A->B->B) n.
        module r (G,e) /\ submodule r (G,e) n
        ==> (noetherian_module r (G,e) <=>
             noetherian_module r (subgroup_generated G n,e) /\
             noetherian_module r (quotient_module (G,e) n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
    MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[quotient_module] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC NOETHERIAN_MODULE_SHORT_EXACT_SEQUENCE THEN
  ASM_SMT_TAC[]);;

let NOETHERIAN_MODULE_SUBMODULE = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) /\ submodule r (G,e) s /\ noetherian_module r (G,e)
        ==> noetherian_module r (subgroup_generated G s,e)`,
  MESON_TAC[NOETHERIAN_MODULE_SUBMODULE_QUOTIENT]);;

let NOETHERIAN_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n /\ noetherian_module r M
        ==> noetherian_module r (quotient_module M n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MESON_TAC[NOETHERIAN_MODULE_SUBMODULE_QUOTIENT]);;

let NOETHERIAN_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> (noetherian_module r (prod_module M N) <=>
             noetherian_module r M /\ noetherian_module r N)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,
                  f:A->C->C)`] MODULE_PROD_MODULE) THEN
  ASM_REWRITE_TAC[prod_module] THEN DISCH_TAC THEN
  MATCH_MP_TAC NOETHERIAN_MODULE_SHORT_EXACT_SEQUENCE THEN
  MAP_EVERY EXISTS_TAC [`\x:B. x,group_id H:C`; `SND:B#C->C`] THEN
  ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE;
                  SHORT_EXACT_SEQUENCE_PROD_GROUP] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_SND;
              GROUP_HOMOMORPHISM_PAIRED; GROUP_HOMOMORPHISM_ID;
              GROUP_HOMOMORPHISM_TRIVIAL] THEN
  REWRITE_TAC[PROD_GROUP; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  MODULE_ASM_SIMP_TAC[MODULE_SMUL_ID]);;

let NOETHERIAN_MODULE_SUBMODULE_SUM = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e) /\ submodule r (G,e) s /\ submodule r (G,e) t /\
        noetherian_module r (subgroup_generated G s,e) /\
        noetherian_module r (subgroup_generated G t,e)
        ==> noetherian_module r
             (subgroup_generated G (group_setmul G s t),e)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `(prod_group (subgroup_generated G s) (subgroup_generated G t):(B#B)group,
     \a (x,y). (e:A->B->B) a x,e a y)`;
    `(subgroup_generated G (group_setmul G s t):B group,e:A->B->B)`;
    `\(x,y). group_mul G x y:B`] NOETHERIAN_MODULE_EPIMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated G s:B group,e:A->B->B)`;
                 `(subgroup_generated G t:B group,e:A->B->B)`]
      NOETHERIAN_PROD_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated G s:B group,e:A->B->B)`;
                 `(subgroup_generated G t:B group,e:A->B->B)`]
      MODULE_PROD_MODULE) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_GROUP_SETMUL; prod_module] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `s subgroup_of G /\ t subgroup_of G /\
                group_setmul G s t subgroup_of (G:B group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_GROUP_SETMUL];
    ALL_TAC] THEN
  REWRITE_TAC[module_epimorphism; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_EPIMORPHISM_INTO_SUBGROUP_EQ;
               GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GROUP_MUL] THEN DISCH_TAC THEN
  REWRITE_TAC[PROD_GROUP; FORALL_PAIR_THM; IN_CROSS] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                IN_CROSS; IN_ELIM_THM] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_MUL th)) THEN
    ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    REWRITE_TAC[group_setmul; EXTENSION; IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Over a Noetherian ring every finitely generated module is Noetherian,     *)
(* so submodules of finitely generated modules are finitely generated. Hence *)
(* Baer's lemma over the integers: a homomorphism into a divisible abelian   *)
(* group from a submodule of a finitely generated one extends to the whole   *)
(* group (MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE), and so does one along an    *)
(* injective map (MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE_INJECTIVE).           *)
(* ------------------------------------------------------------------------- *)

let NOETHERIAN_MODULE_SPAN_SING = prove
 (`!r G (e:A->B->B) x.
        noetherian_ring r /\ module r (G,e) /\ x IN group_carrier G
        ==> noetherian_module r
             (subgroup_generated G (module_span r (G,e) {x}),e)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `(ring_additive_group r:A group,ring_mul r:A->A->A)`;
    `(subgroup_generated G (module_span r (G,(e:A->B->B)) {x}):B group,
     e:A->B->B)`; `\a. (e:A->B->B) a x`]
      NOETHERIAN_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[ring_module] NOETHERIAN_RING_MODULE;
                  REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_MODULE_SPAN] THEN
  SUBGOAL_THEN `module_span r (G,(e:A->B->B)) {x} subgroup_of G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_SPAN; SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[module_epimorphism; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_EPIMORPHISM_INTO_SUBGROUP_EQ;
               GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
               GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT] THEN
  ASM_SIMP_TAC[MODULE_SPAN_SING; RING_ADDITIVE_GROUP; SIMPLE_IMAGE;
               SUBSET_REFL] THEN
  MODULE_ASM_SIMP_TAC[MODULE_MUL_SMUL]);;

let NOETHERIAN_MODULE_SPAN = prove
 (`!r G (e:A->B->B) b.
        noetherian_ring r /\ module r (G,e) /\ FINITE b
        ==> noetherian_module r
             (subgroup_generated G (module_span r (G,e) b),e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  ONCE_REWRITE_TAC[MODULE_SPAN_RESTRICT] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier G INTER b:B->bool) /\
    group_carrier G INTER b SUBSET group_carrier G`
  MP_TAC THENL [ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET]; ALL_TAC] THEN
  SPEC_TAC(`group_carrier G INTER b:B->bool`,`c:B->bool`) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SUBGOAL_THEN
   `!s. group_carrier(subgroup_generated G (module_span r (G,e) s)) =
        module_span r (G,(e:A->B->B)) s`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_SPAN; SUBMODULE_IMP_SUBGROUP;
                  CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC NOETHERIAN_MODULE_FINITE THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_MODULE_SPAN] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{group_id G:B}` THEN
    REWRITE_TAC[FINITE_SING] THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL] THEN SET_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `c:B->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[SET_RULE `(x:B) INSERT c = {x} UNION c`] THEN
    ASM_SIMP_TAC[MODULE_SPAN_UNION] THEN
    MATCH_MP_TAC NOETHERIAN_MODULE_SUBMODULE_SUM THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; NOETHERIAN_MODULE_SPAN_SING]]);;

let NOETHERIAN_MODULE_EQ_FINITELY_GENERATED = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M
        ==> (noetherian_module r M <=>
             finitely_generated_module r M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  ASM_SIMP_TAC[NOETHERIAN_IMP_FINITELY_GENERATED_MODULE] THEN
  REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    NOETHERIAN_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]);;

let FINITELY_GENERATED_MODULE_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) s.
        noetherian_ring r /\ module r M /\
        finitely_generated_module r M /\ submodule r M s
        ==> ?b. FINITE b /\ b SUBSET s /\ module_span r M b = s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED; noetherian_module]);;

let FINITELY_GENERATED_MODULE_SUBMODULE_SPAN = prove
 (`!r (M:B group#(A->B->B)) b s.
        noetherian_ring r /\ module r M /\ FINITE b /\
        submodule r M s /\ s SUBSET module_span r M b
        ==> ?c. FINITE c /\ c SUBSET s /\ module_span r M c = s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    NOETHERIAN_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[noetherian_module] THEN
  DISCH_THEN(MP_TAC o SPEC `s:B->bool`) THEN
  ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED; SUBMODULE_MODULE_SPAN] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module_span r (subgroup_generated G (module_span r (G,e) b),e) c =
    module_span r (G,(e:A->B->B)) c`
  (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC MODULE_SPAN_SUBGROUP_GENERATED THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN ASM SET_TAC[]);;

let MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE = prove
 (`!G (e:int->B->B) (H:C group) (f:int->C->C) n hn.
        module integer_ring (G,e) /\
        finitely_generated_module integer_ring (G,e) /\
        module integer_ring (H,f) /\
        (!c y. ~(c = &0) /\ y IN group_carrier H
               ==> ?z. z IN group_carrier H /\ f c z = y) /\
        submodule integer_ring (G,e) n /\
        module_homomorphism integer_ring ((subgroup_generated G n,e),(H,f)) hn
        ==> ?hg. module_homomorphism integer_ring ((G,e),(H,f)) hg /\
                 !z. z IN n ==> hg z = hn z`,
  let extend_cyclic = MODULE_HOMOMORPHISM_EXTEND_CYCLIC in
  REPEAT GEN_TAC THEN INTRO_TAC "MG FG MH DIV SN HN" THEN
  SUBGOAL_THEN `noetherian_module integer_ring (G:B group,(e:int->B->B))`
  MP_TAC THENL
   [ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED;
                  PID_IMP_NOETHERIAN_RING; PID_INTEGER_RING];
    ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_MAXIMAL]] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{s | submodule integer_ring (G,(e:int->B->B)) s /\ n SUBSET s /\
         ?hs. module_homomorphism integer_ring
                ((subgroup_generated G s,e),(H:C group,(f:int->C->C))) hs /\
              !z. z IN n ==> hs z = (hn:B->C) z}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [SIMP_TAC[] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `n:B->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    EXISTS_TAC `hn:B->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:B->bool` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `hk:B->C` STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC `k = group_carrier(G:B group)` THENL
   [EXISTS_TAC `hk:B->C` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_homomorphism integer_ring
        ((subgroup_generated G (k:B->bool),(e:int->B->B)),
         (H:C group,(f:int->C->C))) (hk:B->C)` THEN
    ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN group_carrier G /\ ~(x IN k)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET_ANTISYM; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(k:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN k ==> (hk:B->C) z IN group_carrier H) /\
    (!a z. a IN ring_carrier integer_ring /\ z IN k
           ==> hk((e:int->B->B) a z) = (f:int->C->C) a (hk z))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism integer_ring
        ((subgroup_generated G (k:B->bool),(e:int->B->B)),
         (H:C group,(f:int->C->C))) (hk:B->C)` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier integer_ring
        ==> (e:int->B->B) c x IN group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal integer_ring
     {c | c IN ring_carrier integer_ring /\ (e:int->B->B) c x IN k}`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBMODULE_RING_MODULE] THEN
    MP_TAC(ISPECL [`integer_ring`;
                   `ring_additive_group integer_ring:int group`;
                   `ring_mul integer_ring:int->int->int`; `G:B group`;
                   `e:int->B->B`; `\a:int. (e:int->B->B) a x`; `k:B->bool`]
      SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[module_homomorphism; ring_module] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT;
                   RING_ADDITIVE_GROUP] THEN
      ASM_SMT_TAC[MODULE_MUL_SMUL];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w. w IN group_carrier H /\
        !c. c IN ring_carrier integer_ring /\ (e:int->B->B) c x IN k
            ==> (hk:B->C)(e c x) = (f:int->C->C) c w`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `?d. ideal_generated integer_ring {d} =
          {c | c IN ring_carrier integer_ring /\ (e:int->B->B) c x IN k}`
    MP_TAC THENL
     [ASM_SMT_TAC[PID; principal_ideal; PID_INTEGER_RING]; ALL_TAC] THEN
    REWRITE_TAC[INTEGER_RING_IDEAL_GENERATED_SING; INTEGER_RING; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:int` (MP_TAC o GEN_REWRITE_RULE I
      [EXTENSION])) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "DD") THEN
    ASM_CASES_TAC `d:int = &0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      EXISTS_TAC `group_id H:C` THEN REWRITE_TAC[GROUP_ID] THEN
      X_GEN_TAC `c:int` THEN
      USE_THEN "DD" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[int_divides; INT_MUL_LZERO] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`integer_ring`; `G:B group`; `e:int->B->B`]
        MODULE_0_SMUL) THEN
      MP_TAC(ISPECL [`integer_ring`; `H:C group`; `f:int->C->C`]
        MODULE_0_SMUL) THEN
      ASM_REWRITE_TAC[INTEGER_RING] THEN
      DISCH_THEN(fun th -> SIMP_TAC[th; GROUP_ID]) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      UNDISCH_TAC
       `module_homomorphism integer_ring
          ((subgroup_generated G (k:B->bool),(e:int->B->B)),
           (H:C group,(f:int->C->C))) (hk:B->C)` THEN
      SIMP_TAC[module_homomorphism; group_homomorphism;
               CONJUNCT2 SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:int->B->B) d x IN k` ASSUME_TAC THENL
     [USE_THEN "DD" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[int_divides] THEN MESON_TAC[INT_MUL_RID];
      ALL_TAC] THEN
    USE_THEN "DIV" (fun th -> X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC
      (MP (SPECL [`d:int`; `(hk:B->C)((e:int->B->B) d x)`] th)
          (CONJ (ASSUME `~(d:int = &0)`)
                (MP (SPEC `(e:int->B->B) d x`
                      (ASSUME `!z. z IN k ==> (hk:B->C) z IN group_carrier H`))
                    (ASSUME `(e:int->B->B) d x IN k`))))) THEN
    EXISTS_TAC `w:C` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:int` THEN
    USE_THEN "DD" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:int` SUBST1_TAC) THEN
    ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
    MP_TAC(ISPECL [`integer_ring`; `G:B group`; `e:int->B->B`]
      MODULE_MUL_SMUL) THEN
    MP_TAC(ISPECL [`integer_ring`; `H:C group`; `f:int->C->C`]
      MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:B group`; `e:int->B->B`; `H:C group`;
                 `f:int->C->C`; `k:B->bool`; `hk:B->C`; `x:B`; `w:C`]
    extend_cyclic) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pg:B->C` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `group_setmul G k (module_span integer_ring (G,(e:int->B->B)) {x:B})` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term
                       ((=) `(PSUBSET):(B->bool)->(B->bool)->bool`))
                         (concl th))) THEN
  MATCH_MP_TAC(TAUT `p /\ q ==> (p ==> ~q) ==> r`) THEN
  SUBGOAL_THEN
   `(k:B->bool) SUBSET
    group_setmul G k (module_span integer_ring (G,(e:int->B->B)) {x:B}) /\
    x IN group_setmul G k (module_span integer_ring (G,e) {x})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`z:B`; `group_id G:B`] THEN
      ASM_SIMP_TAC[MODULE_SPAN_0] THEN
      ASM_SMT_TAC[GROUP_MUL_RID; SUBGROUP_OF_IMP_SUBSET; SUBSET];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:B`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; IN_SUBGROUP_ID] THEN
      MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ASM SET_TAC[];
    EXISTS_TAC `pg:B->C` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    ASM SET_TAC[]]);;

let MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE_INJECTIVE = prove
 (`!G (e:int->B->B) (H:C group) (eh:int->C->C) (R:D group) (er:int->D->D)
   f ph.
        module integer_ring (G,e) /\
        finitely_generated_module integer_ring (G,e) /\
        module integer_ring (H,eh) /\
        (!c y. ~(c = &0) /\ y IN group_carrier H
               ==> ?z. z IN group_carrier H /\ eh c z = y) /\
        module integer_ring (R,er) /\
        group_homomorphism(R,G) f /\
        (!x y. x IN group_carrier R /\ y IN group_carrier R /\ f x = f y
               ==> x = y) /\
        module_homomorphism integer_ring ((R,er),(H,eh)) ph
        ==> ?hg. module_homomorphism integer_ring ((G,e),(H,eh)) hg /\
                 !x. x IN group_carrier R ==> hg(f x) = ph x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
     ((R:D group,er:int->D->D),(G:B group,e:int->B->B)) f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule integer_ring (G:B group,e:int->B->B)
      (IMAGE (f:D->B) (group_carrier R))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `(R:D group,er:int->D->D)`;
                   `(G:B group,e:int->B->B)`; `f:D->B`;
                   `group_carrier(R:D group)`] SUBMODULE_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism integer_ring
     ((R:D group,er:int->D->D),
      (subgroup_generated G (IMAGE (f:D->B) (group_carrier R)),
       (e:int->B->B))) f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `(R:D group,er:int->D->D)`;
                   `(G:B group,e:int->B->B)`; `f:D->B`]
      MODULE_ISOMORPHISM_ONTO_IMAGE) THEN
    REWRITE_TAC[FST; SND; group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[module_monomorphism; group_monomorphism] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `R:D group`; `er:int->D->D`;
                 `subgroup_generated G (IMAGE (f:D->B) (group_carrier R))`;
                 `e:int->B->B`; `f:D->B`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->D` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:B group`; `e:int->B->B`; `H:C group`; `eh:int->C->C`;
                 `IMAGE (f:D->B) (group_carrier R)`; `(ph:D->C) o (g:B->D)`]
    MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(R:D group,er:int->D->D)` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `hg:B->C` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:D` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Finite products and direct sums of Noetherian modules are Noetherian.     *)
(* ------------------------------------------------------------------------- *)

let NOETHERIAN_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\
        (!i. i IN k ==> module r (M i) /\ noetherian_module r (M i))
        ==> noetherian_module r (product_module k M)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[FORALL_PAIR_FUN_THM; product_module; FST; SND; ETA_AX] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN DISCH_TAC THEN
    MATCH_MP_TAC NOETHERIAN_MODULE_FINITE THEN
    REWRITE_TAC[PRODUCT_GROUP; CARTESIAN_PRODUCT_EMPTY; FINITE_SING] THEN
    MP_TAC(ISPECL [`r:A ring`; `{}:K->bool`;
                   `\i. (G:K->B group) i,(e:K->A->B->B) i`]
      MODULE_PRODUCT_MODULE) THEN
    REWRITE_TAC[product_module; NOT_IN_EMPTY; ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`G:K->B group`; `e:K->A->B->B`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(product_group k (G:K->B group),
     \a x. RESTRICTION k (\j. (e:K->A->B->B) j a (x j)))`;
    `(product_group (i INSERT k) (G:K->B group),
     \a x. RESTRICTION (i INSERT k) (\j. (e:K->A->B->B) j a (x j)))`;
    `((G:K->B group) i,(e:K->A->B->B) i)`; `\x. RESTRICTION (i INSERT k)
           (\j. if j = i then group_id((G:K->B group) i) else x j)`;
    `\x:K->B. x i`] NOETHERIAN_MODULE_SHORT_EXACT_SEQUENCE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`;
                 `\j. (G:K->B group) j,(e:K->A->B->B) j`]
    MODULE_PRODUCT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `i INSERT k:K->bool`;
                 `\j. (G:K->B group) j,(e:K->A->B->B) j`]
    MODULE_PRODUCT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `i INSERT k:K->bool`;
                 `\j. (G:K->B group) j,(e:K->A->B->B) j`; `i:K`]
    MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  ASM_SIMP_TAC[product_module; FORALL_IN_INSERT; ETA_AX; IN_INSERT] THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE; SHORT_EXACT_SEQUENCE] THEN
  SUBGOAL_THEN
   `group_homomorphism (product_group k G,product_group (i INSERT k) G)
     (\x. RESTRICTION (i INSERT k)
           (\j. if j = i then group_id((G:K->B group) i) else x j))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_homomorphism; PRODUCT_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT;
                RESTRICTION_EXTENSION; FORALL_IN_INSERT] THEN
    SIMP_TAC[RESTRICTION; IN_INSERT; GROUP_ID] THEN
    SUBGOAL_THEN `!j:K. j IN k ==> ~(j = i)` (fun th -> SIMP_TAC[th]) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:K. j IN k ==> ~(j = i)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[module_homomorphism; group_monomorphism] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION;
                FORALL_IN_INSERT] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_INSERT] THEN
    MODULE_ASM_SIMP_TAC[MODULE_SMUL_ID];
    REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_EXTENSION; FORALL_IN_INSERT] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    EXISTS_TAC `k:K->bool` THEN
    EXISTS_TAC `\j. group_carrier((G:K->B group) j)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:K`) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[group_epimorphism] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]; ALL_TAC] THEN
    REWRITE_TAC[PRODUCT_GROUP; EXTENSION; IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:K->B` STRIP_ASSUME_TAC) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
      ASM_SMT_TAC[IN_INSERT];
      DISCH_TAC THEN
      EXISTS_TAC `RESTRICTION (i INSERT k)
                   (\j. if j = i then y else group_id((G:K->B group) j))` THEN
      REWRITE_TAC[RESTRICTION; IN_INSERT; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      ASM_SMT_TAC[GROUP_ID]];
    REWRITE_TAC[group_image; group_kernel] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
      REWRITE_TAC[RESTRICTION; IN_INSERT] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:K->B`) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; PRODUCT_GROUP] THEN
      X_GEN_TAC `z:K->B` THEN STRIP_TAC THEN
      EXISTS_TAC `RESTRICTION k (z:K->B)` THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
      ASM_SIMP_TAC[IN_INSERT; RESTRICTION_UNIQUE_ALT] THEN
      REWRITE_TAC[RESTRICTION; FORALL_IN_INSERT] THEN
      X_GEN_TAC `j:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]]);;

let NOETHERIAN_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\
        (!i. i IN k ==> module r (M i) /\ noetherian_module r (M i))
        ==> noetherian_module r (sum_module k M)`,
  SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE; NOETHERIAN_PRODUCT_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The product jM of an ideal and a submodule (for arbitrary pairs M,        *)
(* MODULE_IDEAL_PRODUCT_GEN), monotone in the ideal and in the submodule     *)
(* (MODULE_IDEAL_PRODUCT_MONO_IDEAL, MODULE_IDEAL_PRODUCT_MONO_SUBSET), the  *)
(* determinant trick in the form "if M is finitely generated and jM = M then *)
(* some a == 1 (mod j) has aM = 0" (Atiyah-Macdonald 2.5), relative to a     *)
(* submodule n and proved by induction on a generating set rather than with  *)
(* determinants, and Nakayama's lemma for ideals j with 1 + j consisting of  *)
(* units, which is the case of the Jacobson radical, and so for local rings. *)
(* Also the cosets of jM in terms of cosets of j. Elements of j(span b), for *)
(* b finite, are combinations of b with coefficients in j, and the elements  *)
(* of (a_1,...,a_n)N, for a submodule N, are the sums                        *)
(* a_1 u_1 + ... + a_n u_n with the u_i in N                                 *)
(* (MODULE_IDEAL_PRODUCT_GENERATED_REPRESENTATION). jM = 0 for j = {0},      *)
(* (j + (a))M = jM + aM, and the extension of an ideal along r -> r' is an   *)
(* ideal of r'. If kM != M and j SUBSET k then jM != M                       *)
(* (MODULE_IDEAL_PRODUCT_PROPER). For an algebra h: r -> s, jS lies in every *)
(* ideal of s containing the image of j, and contains that image             *)
(* (MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET, MODULE_IDEAL_PRODUCT_ALGEBRA_INC),  *)
(* and it is closed under multiplication by s                                *)
(* (MODULE_IDEAL_PRODUCT_ALGEBRA_MODULE_MUL).                                *)
(* ------------------------------------------------------------------------- *)

let module_ideal_product = new_definition
 `module_ideal_product r (G:B group,e:A->B->B) j s =
        module_span r (G,e) {e a x | a,x | a IN j /\ x IN s}`;;

let MODULE_IDEAL_PRODUCT_GEN = prove
 (`!r (M:B group#(A->B->B)) j s.
        module_ideal_product r M j s =
        module_span r M {SND M a x | a,x | a IN j /\ x IN s}`,
  REWRITE_TAC[FORALL_PAIR_THM; module_ideal_product]);;

let SUBMODULE_MODULE_IDEAL_PRODUCT = prove
 (`!r (M:B group#(A->B->B)) j s.
        module r M
        ==> submodule r M (module_ideal_product r M j s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SIMP_TAC[module_ideal_product; SUBMODULE_MODULE_SPAN]);;

let MODULE_IDEAL_PRODUCT_MINIMAL = prove
 (`!r G (e:A->B->B) j s t.
        submodule r (G,e) t /\ (!a x. a IN j /\ x IN s ==> e a x IN t)
        ==> module_ideal_product r (G,e) j s SUBSET t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_ideal_product] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]);;

let MODULE_IDEAL_PRODUCT_INC = prove
 (`!r G (e:A->B->B) j s a x.
        module r (G,e) /\ ring_ideal r j /\
        a IN j /\ x IN s /\ x IN group_carrier G
        ==> e a x IN module_ideal_product r (G,e) j s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_ideal_product] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let MODULE_IDEAL_PRODUCT_SUBSET = prove
 (`!r (M:B group#(A->B->B)) j s.
        module r M /\ ring_ideal r j /\ submodule r M s
        ==> module_ideal_product r M j s SUBSET s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
  ASM_SMT_TAC[submodule; RING_IDEAL_IMP_SUBSET; SUBSET]);;

let MODULE_IDEAL_PRODUCT_MONO_IDEAL = prove
 (`!r G (e:A->B->B) i l s.
        module r (G,e) /\ ring_ideal r l /\ i SUBSET l
        ==> module_ideal_product r (G,e) i s SUBSET
            module_ideal_product r (G,e) l s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_ideal_product] THEN
  MATCH_MP_TAC MODULE_SPAN_MONO THEN ASM SET_TAC[]);;

let MODULE_IDEAL_PRODUCT_MONO_SUBSET = prove
 (`!r G (e:A->B->B) j s t.
        s SUBSET t
        ==> module_ideal_product r (G,e) j s SUBSET
            module_ideal_product r (G,e) j t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_ideal_product] THEN
  MATCH_MP_TAC MODULE_SPAN_MONO THEN ASM SET_TAC[]);;

let MODULE_IDEAL_PRODUCT_SPAN_REPRESENTATION = prove
 (`!r G (e:A->B->B) j b x.
        module r (G,e) /\ ring_ideal r j /\ FINITE b /\
        b SUBSET group_carrier G /\
        x IN module_ideal_product r (G,e) j (module_span r (G,e) b)
        ==> ?c. (!z. c z IN j) /\ x = group_sum G b (\z. e (c z) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `!z:B. z IN b ==> z IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(b:B->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s c. s IN ring_carrier r /\ (!z. c z IN ring_carrier r)
          ==> (e:A->B->B) s (group_sum G b (\z. e (c z) z)) =
              group_sum G b (\z. e (ring_mul r s (c z)) z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:A`]
      GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) s`; `b:B->bool`;
                   `\z:B. (e:A->B->B) (c z) z`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,e) j (module_span r (G,e) b) SUBSET
    {x | x IN group_carrier G /\
         ?c. (!z. c z IN j) /\ x = group_sum G b (\z. (e:A->B->B) (c z) z)}`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[GROUP_ID];
      EXISTS_TAC `\z:B. ring_0 r:A` THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_0] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_SUM_EQ_ID THEN MODULE_ASM_SIMP_TAC[];
      X_GEN_TAC `y:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      EXISTS_TAC `\z. ring_neg r ((c:B->A) z)` THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_NEG] THEN
      CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `group_sum G b (\z. group_inv G ((e:A->B->B) ((c:B->A) z) z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN MODULE_ASM_SIMP_TAC[];
    MATCH_MP_TAC ABELIAN_GROUP_SUM_INV THEN
    MODULE_ASM_SIMP_TAC[FINITE_RESTRICT]];
      MAP_EVERY X_GEN_TAC [`y:B`; `w:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `d:B->A` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      EXISTS_TAC `\z. ring_add r ((c:B->A) z) (d z)` THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_ADD] THEN
      CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `group_sum G b (\z. group_mul G ((e:A->B->B) ((c:B->A) z) z)
                                   (e ((d:B->A) z) z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN MODULE_ASM_SIMP_TAC[];
    MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
    MODULE_ASM_SIMP_TAC[FINITE_RESTRICT]];
      MAP_EVERY X_GEN_TAC [`s:A`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC))) THEN
      MODULE_ASM_SIMP_TAC[] THEN
      EXISTS_TAC `\z. ring_mul r s ((c:B->A) z)` THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_LMUL]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:A`; `m:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_SPAN_FREE_MODULE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> UNDISCH_TAC
    `(m:B) IN module_span r (G,(e:A->B->B)) b` THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_IMAGE; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `m = group_sum G b
         (\z. (e:A->B->B) ((\z. if z IN b then (d:B->A) z else ring_0 r) z) z)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. (\z. if z IN b then (d:B->A) z else ring_0 r) z IN
                      ring_carrier r`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM] THEN
  EXISTS_TAC `\z. ring_mul r s (if z IN b then (d:B->A) z else ring_0 r)` THEN
  REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]);;

let MODULE_IDEAL_PRODUCT_GENERATED_REPRESENTATION = prove
 (`!r (M:B group#(A->B->B)) k (a:K->A) s x.
        module r M /\ submodule r M s /\ FINITE k /\
        (!i. i IN k ==> a i IN ring_carrier r) /\
        x IN module_ideal_product r M (ideal_generated r (IMAGE a k)) s
        ==> ?u. (!i. i IN k ==> u i IN s) /\
                x = group_sum (FST M) k (\i. SND M (a i) (u i))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `k:K->bool`;
                       `a:K->A`; `s:B->bool`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[submodule; subgroup_of] o
    check (fun th -> concl th = `submodule (r:A ring) (G,(e:A->B->B))
      (s:B->bool)`)) THEN
  SUBGOAL_THEN `!y:B. y IN s ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `t = {y:B | y IN group_carrier G /\
               ?u. (!i:K. i IN k ==> u i IN s) /\
                   y = group_sum G k (\i. (e:A->B->B) (a i) (u i))}` THEN
  SUBGOAL_THEN
   `!u:K->B. (!i. i IN k ==> u i IN s)
             ==> group_sum G k (\i. (e:A->B->B) (a i) (u i)) IN t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[GROUP_SUM] THEN EXISTS_TAC `u:K->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule (r:A ring) (G,(e:A->B->B)) (t:B->bool)` ASSUME_TAC
  THENL
   [REWRITE_TAC[submodule; subgroup_of] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "t" THEN SET_TAC[];
      SUBGOAL_THEN
       `group_id G = group_sum G k (\i. (e:A->B->B) ((a:K->A) i) (group_id G))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
        MODULE_ASM_SIMP_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `u:K->B` STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      EXISTS_TAC `\i. group_inv G ((u:K->B) i)` THEN ASM_SIMP_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `group_sum G k (\i. group_inv G ((e:A->B->B) (a i) ((u:K->B) i)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN MODULE_ASM_SIMP_TAC[];
        MATCH_MP_TAC ABELIAN_GROUP_SUM_INV THEN
        MODULE_ASM_SIMP_TAC[FINITE_RESTRICT]];
      EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`y:B`; `w:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:K->B` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `v:K->B` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      EXISTS_TAC `\i. group_mul G ((u:K->B) i) (v i)` THEN ASM_SIMP_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `group_sum G k (\i. group_mul G ((e:A->B->B) (a i) ((u:K->B) i))
                                      (e (a i) (v i)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN MODULE_ASM_SIMP_TAC[];
        MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
        MODULE_ASM_SIMP_TAC[FINITE_RESTRICT]];
      EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:A`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `u:K->B` STRIP_ASSUME_TAC))) THEN
      MODULE_ASM_SIMP_TAC[] THEN
      EXISTS_TAC `\i. (e:A->B->B) c ((u:K->B) i)` THEN ASM_SIMP_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `group_sum G k (\i. (e:A->B->B) c (e (a i) ((u:K->B) i)))` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:A`]
          GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) c`; `k:K->bool`;
                       `\i. (e:A->B->B) (a i) ((u:K->B) i)`]
          GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
        ASM_REWRITE_TAC[] THEN
        MODULE_ASM_SIMP_TAC[FINITE_RESTRICT] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th; o_DEF]);
        MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL
          (ASSUME `module r (G,(e:A->B->B))`))] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[submodule; subgroup_of] o
    check (fun th -> concl th = `submodule (r:A ring) (G,(e:A->B->B))
      (t:B->bool)`)) THEN
  SUBGOAL_THEN
   `ideal_generated r (IMAGE (a:K->A) k) SUBSET
    {c | c IN ring_carrier r /\ !w. w IN s ==> (e:A->B->B) c w IN t}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(e:A->B->B) (a i) w =
        group_sum G k (\l:K. e (a l) (if l = i then w else group_id G))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `group_sum G {i:K} (\l:K. (e:A->B->B) (a l)
            (if l = i then w else group_id G))` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[GROUP_SUM_SING] THEN MODULE_ASM_SIMP_TAC[];
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
          ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN
          REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[]];
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `group_sum (G:B group) (k:K->bool)`)) (concl th)
            &&
          can (find_term ((=) `t:B->bool`)) (concl th))) THEN
        X_GEN_TAC `l:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
      MODULE_ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (G,(e:A->B->B))
      (ideal_generated r (IMAGE (a:K->A) k)) (s:B->bool) SUBSET (t:B->bool)`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `w:B`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `ideal_generated r (IMAGE (a:K->A) k) SUBSET
      {c | c IN ring_carrier r /\ !w. w IN s ==> (e:A->B->B) c w IN t}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `x:B` o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[]]);;

let MODULE_IDEAL_PRODUCT_ZERO = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) /\ s SUBSET group_carrier G
        ==> module_ideal_product r (G,e) {ring_0 r} s = {group_id G}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; IN_SING] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; MODULE_ASM_SIMP_TAC[]];
    REWRITE_TAC[SING_SUBSET] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `{ring_0 r:A}`;
                   `s:B->bool`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[submodule; subgroup_of]]);;

let MODULE_IDEAL_PRODUCT_INSERT = prove
 (`!r G (e:A->B->B) j a.
        module r (G,e) /\ ring_ideal r j /\ a IN ring_carrier r
        ==> module_ideal_product r (G,e) (ideal_generated r (a INSERT j))
                                 (group_carrier G) =
            group_setmul G (module_ideal_product r (G,e) j (group_carrier G))
                           (IMAGE (e a) (group_carrier G))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = group_setmul G
                   (module_ideal_product r (G,e) j (group_carrier G))
                   (IMAGE ((e:A->B->B) a) (group_carrier G))` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC SUBMODULE_SETMUL_IMAGE_SMUL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)
      subgroup_of G /\
    IMAGE (e a) (group_carrier G) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_IDEAL_PRODUCT;
                  SUBMODULE_IMAGE_SMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,(e:A->B->B)) j (group_carrier G) SUBSET t /\
    IMAGE (e a) (group_carrier G) SUBSET t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[GROUP_SETMUL_INC]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) INSERT j SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ideal_generated r ((a:A) INSERT j) SUBSET
      {c | c IN ring_carrier r /\
           !x. x IN group_carrier G ==> (e:A->B->B) c x IN t}`
    MP_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[RING_IDEAL_MODULE_COLON] THEN
      REWRITE_TAC[INSERT_SUBSET; SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        UNDISCH_TAC `IMAGE ((e:A->B->B) a) (group_carrier G) SUBSET t` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        X_GEN_TAC `d:A` THEN DISCH_TAC THEN CONJ_TAC THENL
         [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        UNDISCH_TAC
         `module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)
          SUBSET t` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    SUBGOAL_THEN
     `ideal_generated r ((a:A) INSERT j) subgroup_of ring_additive_group r`
    ASSUME_TAC THENL
     [MESON_TAC[RING_IDEAL_IDEAL_GENERATED; RING_IDEAL_IMP_SUBGROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                   `ideal_generated r ((a:A) INSERT j)`;
                   `group_carrier G:B->bool`]
           SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(x:B) IN module_ideal_product (r:A ring) (G,(e:A->B->B))
                              j (group_carrier G)`
      THEN SPEC_TAC(`x:B`,`x:B`) THEN REWRITE_TAC[GSYM SUBSET] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[];
      UNDISCH_TAC `(y:B) IN IMAGE ((e:A->B->B) a) (group_carrier G)` THEN
      REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[]]]);;

let RING_IDEAL_MODULE_IDEAL_PRODUCT_ALGEBRA = prove
 (`!r r' (f:A->B) j.
        ring_homomorphism(r,r') f /\ ring_ideal r j
        ==> ring_ideal r'
             (module_ideal_product r (algebra_module (r,r') f) j
                                   (ring_carrier r'))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
  ABBREV_TAC
   `t = module_ideal_product r
         (ring_additive_group r',(\a y. ring_mul r' ((f:A->B) a) y)) j
         (ring_carrier r')` THEN
  SUBGOAL_THEN
   `submodule r (ring_additive_group r',(\a y. ring_mul r' ((f:A->B) a) y)) t`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r':B group`;
                 `\a y. ring_mul r' ((f:A->B) a) y`; `t:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r ==> (f:A->B) a IN ring_carrier r'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_ideal; SUBSET] THEN
  MAP_EVERY X_GEN_TAC [`z:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `t SUBSET {y | y IN ring_carrier r' /\ ring_mul r' z y IN (t:B->bool)}`
  MP_TAC THENL
   [ALL_TAC; ASM SET_TAC[]] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_NEG; RING_ADD; RING_MUL;
                 RING_MUL_RNEG; RING_ADD_LDISTRIB] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul r' z (ring_mul r' ((f:A->B) a) x) =
      ring_mul r' (f a) (ring_mul r' z x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_AC]; ASM_SIMP_TAC[RING_MUL]];
    MAP_EVERY X_GEN_TAC [`a:A`; `w:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `ring_mul r' z (ring_mul r' ((f:A->B) a) w) =
      ring_mul r' (f a) (ring_mul r' z w)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_AC]; ALL_TAC] THEN
    EXPAND_TAC "t" THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r':B group`;
                   `\a y. ring_mul r' ((f:A->B) a) y`; `j:A->bool`;
                   `ring_carrier r':B->bool`; `a:A`; `ring_mul r' z w:B`]
      MODULE_IDEAL_PRODUCT_INC) THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_MUL]]);;

let MODULE_IDEAL_PRODUCT_PROPER = prove
 (`!r (M:B group#(A->B->B)) j k.
        module r M /\ ring_ideal r k /\ j SUBSET k /\
        ~(module_ideal_product r M k (group_carrier(FST M)) =
          group_carrier(FST M))
        ==> ~(module_ideal_product r M j (group_carrier(FST M)) =
              group_carrier(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`; `k:A->bool`] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(module_ideal_product (r:A ring) (G:B group,e:A->B->B) k
                   (group_carrier G) = group_carrier G)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_SUBSET; SUBMODULE_CARRIER];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    REWRITE_TAC[module_ideal_product] THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN
    UNDISCH_TAC `(j:A->bool) SUBSET k` THEN SET_TAC[]]);;

let MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET = prove
 (`!r s (h:A->B) j n.
        ring_homomorphism(r,s) h /\ ring_ideal s n /\
        (!a. a IN j ==> h a IN n)
        ==> module_ideal_product r (algebra_module (r,s) h) j (ring_carrier s)
            SUBSET n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[algebra_module] THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `n:B->bool`] SUBMODULE_RING_MODULE) THEN
    ASM_REWRITE_TAC[ring_module; submodule] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[]]);;

let MODULE_IDEAL_PRODUCT_ALGEBRA_INC = prove
 (`!r s (h:A->B) j a.
        ring_homomorphism(r,s) h /\ ring_ideal r j /\ a IN j
        ==> h a IN module_ideal_product r (algebra_module (r,s) h) j
                                         (ring_carrier s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group s:B group`;
                 `\a x. ring_mul s ((h:A->B) a) x`; `j:A->bool`;
                 `ring_carrier s:B->bool`; `a:A`; `ring_1 s:B`]
    MODULE_IDEAL_PRODUCT_INC) THEN
  ASM_SIMP_TAC[REWRITE_RULE[algebra_module] MODULE_ALGEBRA_MODULE; RING_1;
               RING_ADDITIVE_GROUP; RING_MUL_RID; algebra_module]);;

let MODULE_IDEAL_PRODUCT_ALGEBRA_MODULE_MUL = prove
 (`!r s (h:A->B) j b x.
        ring_homomorphism(r,s) h /\ ring_ideal r j /\ b IN ring_carrier s /\
        x IN module_ideal_product r (algebra_module (r,s) h) j (ring_carrier s)
        ==> ring_mul s b x IN
            module_ideal_product r (algebra_module (r,s) h) j (ring_carrier s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `P = module_ideal_product r (algebra_module (r:A ring,s:B ring) h) j
          (ring_carrier s)` THEN
  SUBGOAL_THEN `submodule r (algebra_module (r:A ring,s:B ring) h) (P:B->bool)`
  MP_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC SUBMODULE_MODULE_IDEAL_PRODUCT THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE];
    REWRITE_TAC[algebra_module; submodule; subgroup_of;
                RING_ADDITIVE_GROUP] THEN
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r
    (ring_additive_group s,(\a x. ring_mul s ((h:A->B) a) x))
      j (ring_carrier s) = P`
  ASSUME_TAC THENL
  [EXPAND_TAC "P" THEN REWRITE_TAC[algebra_module]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:B->bool) SUBSET
                {x | x IN ring_carrier s /\ ring_mul s b x IN P}`
  MP_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
    check (fun th -> try rand(concl th) = `P:B->bool` &&
                         is_comb(lhand(concl th)) with Failure _ -> false)) THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
  CONJ_TAC THENL
   [(REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP; SUBSET;
                 IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RNEG; RING_ADD_LDISTRIB; RING_NEG;
               RING_ADD; RING_MUL; RING_0]) THEN
    (MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `ring_mul s (b:B) (ring_mul s ((h:A->B) a) y) = ring_mul s (h a)
    (ring_mul s b y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r (x:B) y z. x IN ring_carrier r /\ y IN ring_carrier r /\
                    z IN ring_carrier r
                    ==> ring_mul r x (ring_mul r y z) =
                        ring_mul r y (ring_mul r x z)`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);
    (MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN STRIP_TAC THEN
     REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `ring_mul s (b:B) (ring_mul s ((h:A->B) a) y) = ring_mul s (h a)
    (ring_mul s b y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r (x:B) y z. x IN ring_carrier r /\ y IN ring_carrier r /\
                    z IN ring_carrier r
                    ==> ring_mul r x (ring_mul r y z) =
                        ring_mul r y (ring_mul r x z)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "P" THEN REWRITE_TAC[algebra_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group(s:B ring)`;
                 `\a:A x:B. ring_mul s (h a) x`; `j:A->bool`;
                 `ring_carrier(s:B ring)`; `a:A`; `ring_mul s (b:B) y`]
    MODULE_IDEAL_PRODUCT_INC) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module])]);;

let SUBMODULE_IDEAL_SMUL = prove
 (`!r G (e:A->B->B) j x.
        module r (G,e) /\ ring_ideal r j /\ x IN group_carrier G
        ==> submodule r (G,e) {e a x | a IN j}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  REWRITE_TAC[submodule; SIMPLE_IMAGE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_additive_group r:A group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT;
                 RING_IDEAL_IMP_SUBGROUP];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_mul r c a:A` THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_LMUL] THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
    ASM SET_TAC[]]);;

let SUBMODULE_SMUL_PREIMAGE = prove
 (`!r G (e:A->B->B) a t.
        module r (G,e) /\ a IN ring_carrier r /\ submodule r (G,e) t
        ==> submodule r (G,e) {x | x IN group_carrier G /\ e a x IN t}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `G:B group` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`b:A`; `x:B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) a (e b x) = e b (e a x)` SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [submodule]) THEN
      ASM_REWRITE_TAC[]]]);;

let MODULE_DETERMINANT_TRICK_RELATIVE = prove
 (`!r G (e:A->B->B) j b n.
        module r (G,e) /\ ring_ideal r j /\ FINITE b /\
        submodule r (G,e) n /\ b SUBSET group_carrier G /\
        module_span r (G,e) b SUBSET
        group_setmul G n
          (module_ideal_product r (G,e) j (module_span r (G,e) b))
        ==> ?a. a IN ring_carrier r /\ ring_sub r a (ring_1 r) IN j /\
                !x. x IN module_span r (G,e) b ==> e a x IN n`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [X_GEN_TAC `n:B->bool` THEN REPEAT DISCH_TAC THEN
    EXISTS_TAC `ring_1 r:A` THEN
    SIMP_TAC[RING_1; RING_SUB_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `module_span r (G,(e:A->B->B)) {} SUBSET {group_id G}`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
      REWRITE_TAC[SUBSET; IN_SING] THEN
      DISCH_THEN(fun th -> X_GEN_TAC `y:B` THEN
        DISCH_THEN(SUBST1_TAC o MATCH_MP th)) THEN
      MODULE_ASM_SIMP_TAC[RING_1; GROUP_ID] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
      SIMP_TAC[subgroup_of]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `b:B->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  X_GEN_TAC `n:B->bool` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN module_span r (G,(e:A->B->B)) (x INSERT b) <=>
        ?c z. c IN ring_carrier r /\ z IN module_span r (G,e) b /\
              y = group_mul G (e c x) z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (G,(e:A->B->B)) {e c x | c IN ring_carrier r} /\
    submodule r (G,e) {e c x | c IN j} /\
    submodule r (G,e) (module_span r (G,e) b) /\
    submodule r (G,e) (module_ideal_product r (G,e) j (module_span r (G,e) b))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_IDEAL_SMUL; SUBMODULE_MODULE_SPAN;
                 SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`]
      MODULE_SPAN_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. submodule r (G,e) s /\ submodule r (G,(e:A->B->B)) t
          ==> submodule r (G,e) (group_setmul G s t) /\
              s SUBSET group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_GROUP_SETMUL; SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,e) b SUBSET module_span r (G,(e:A->B->B)) (x INSERT b) /\
    x IN module_span r (G,e) (x INSERT b)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN module_span r (G,e) (x INSERT b)
        ==> ?u w. u IN n /\
                  w IN module_ideal_product r (G,e) j
                         (module_span r (G,(e:A->B->B)) (x INSERT b)) /\
                  y = group_mul G u w`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_GROUP_SETMUL] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,e) j (module_span r (G,e) (x INSERT b)) SUBSET
    group_setmul G {(e:A->B->B) c x | c IN ring_carrier r}
     (module_ideal_product r (G,e) j (module_span r (G,e) b))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `z:B`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[IN_GROUP_SETMUL; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(z:B) IN group_carrier G /\ (a:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`(e:A->B->B) (ring_mul r a c) x`; `(e:A->B->B) a z`] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `ring_mul r a c:A` THEN ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[];
      MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `group_setmul G n {(e:A->B->B) c x | c IN ring_carrier r}` o
    check (can (find_term ((=) `ring_1 (r:A ring)`)) o concl)) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (is_forall o concl) o
      check (can (find_term ((=) `group_mul (G:B group)`)) o concl)) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(w:B) IN group_setmul G {(e:A->B->B) c x | c IN ring_carrier r}
       (module_ideal_product r (G,e) j (module_span r (G,e) b))`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_GROUP_SETMUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B` (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`group_mul G u v:B`; `t:B`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`u:B`; `v:B`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_MESON_TAC[SUBSET]];
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!s t. s subgroup_of (G:B group) /\ t subgroup_of G
          ==> s SUBSET group_setmul G s t /\ t SUBSET group_setmul G s t`
  (LABEL_TAC "pad") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_GROUP_SETMUL] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THENL
     [MAP_EVERY EXISTS_TAC [`y:B`; `group_id G:B`];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `y:B`]] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET; GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G n {(e:A->B->B) c x | c IN ring_carrier r} subgroup_of G /\
    group_setmul G n {(e:A->B->B) c x | c IN j} subgroup_of G /\
    n subgroup_of G /\ {(e:A->B->B) c x | c IN ring_carrier r} subgroup_of G /\
    {(e:A->B->B) c x | c IN j} subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN module_span r (G,e) (x INSERT b)
        ==> (e:A->B->B) a y IN
            group_setmul G n {(e:A->B->B) c x | c IN ring_carrier r}`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(z:B) IN group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
        MATCH_MP MODULE_SPAN_CLOSED) THEN
      EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(e:A->B->B) a (e c x) IN {e c x | c IN ring_carrier r}`
    MP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_mul r a c:A` THEN
      ASM_SIMP_TAC[RING_MUL] THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
      USE_THEN "pad" (MP_TAC o SPECL
       [`n:B->bool`; `{(e:A->B->B) c x | c IN ring_carrier r}`]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) a x IN group_setmul G n {(e:A->B->B) c x | c IN j}`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `x:B` o check (can (find_term
     ((=) `module_ideal_product:A ring->B group#(A->B->B)->(A->bool)->
                                (B->bool)->B->bool`)) o concl) o
     check (is_forall o concl)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `w:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "xuw"))))) THEN
    SUBGOAL_THEN `(u:B) IN group_carrier G /\ (w:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET];
        FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
          MATCH_MP MODULE_SPAN_CLOSED) THEN
        EXISTS_TAC `{(e:A->B->B) a y | a,y | a IN j /\
                     y IN module_span r (G,e) (x INSERT b)}` THEN
        REWRITE_TAC[GSYM module_ideal_product] THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REMOVE_THEN "xuw" (fun th ->
      SUBGOAL_THEN `(e:A->B->B) a x = group_mul G (e a u) (e a w)`
      SUBST1_TAC THENL [REWRITE_TAC[th] THEN MODULE_ASM_SIMP_TAC[];
                        ALL_TAC]) THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!s. s SUBSET t /\ (x:B) IN s ==> x IN t`) THEN
      EXISTS_TAC `n:B->bool` THEN CONJ_TAC THENL
       [USE_THEN "pad" (MP_TAC o SPECL
         [`n:B->bool`; `{(e:A->B->B) c x | c IN j}`]) THEN
        ASM_SIMP_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [submodule] o
          check ((=) `submodule r (G,(e:A->B->B)) n` o concl)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product r (G,e) j (module_span r (G,e) (x INSERT b))
      SUBSET {y | y IN group_carrier G /\
                  (e:A->B->B) a y IN group_setmul G n {e c x | c IN j}}`
    MP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[]] THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `y:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier r /\ (y:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
        MATCH_MP MODULE_SPAN_CLOSED) THEN
      EXISTS_TAC `(x:B) INSERT b` THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) a (e c y) = e c (e a y)` SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->B->B) a y IN
      group_setmul G n {(e:A->B->B) c x | c IN ring_carrier r}`
    MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `(e:A->B->B) a`)) (concl th) &&
        can (find_term ((=) `x INSERT (b:B->bool)`)) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_GROUP_SETMUL; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':B` (X_CHOOSE_THEN `v':B` MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) (LABEL_TAC "ay"))) THEN
    SUBGOAL_THEN `(u':B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`(e:A->B->B) c u'`; `(e:A->B->B) (ring_mul r c d) x`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [submodule] o
          check ((=) `submodule r (G,(e:A->B->B)) n` o concl)) THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_mul r c d:A` THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_RMUL];
      REMOVE_THEN "ay" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_SETMUL; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:B` (X_CHOOSE_THEN `q:B` MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) (LABEL_TAC "ax"))) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier r /\ (u2:B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) (ring_sub r a c) x = u2` ASSUME_TAC THENL
   [MODULE_ASM_SIMP_TAC[MODULE_SUB_SMUL] THEN
    REMOVE_THEN "ax" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e:A->B->B) c x IN group_carrier G` ASSUME_TAC THENL
     [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_RID; GROUP_INV];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul r (ring_sub r a c) a:A` THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_RULE
     `ring_sub r (ring_mul r (ring_sub r a c) a) (ring_1 r) =
      ring_sub r
       (ring_mul r (ring_sub r a (ring_1 r)) (ring_add r a (ring_1 r)))
                 (ring_mul r c a):A`] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_RMUL; RING_ADD; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN module_span r (G,(e:A->B->B)) (x INSERT b)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
      MATCH_MP MODULE_SPAN_CLOSED) THEN
    EXISTS_TAC `(x:B) INSERT b` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) a y IN
    group_setmul G n {(e:A->B->B) c x | c IN ring_carrier r}`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(e:A->B->B) a`)) (concl th) &&
      can (find_term ((=) `x INSERT (b:B->bool)`)) (concl th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_SETMUL; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u3:B` (X_CHOOSE_THEN `v3:B` MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN `(u3:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) (ring_mul r (ring_sub r a c) a) y =
    group_mul G (e (ring_sub r a c) u3) (e d u2)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_sub r a c) (e a y)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G ((e:A->B->B) (ring_sub r a c) u3)
                  (e (ring_sub r a c) (e d x))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_MUL th)) THEN
      ASM_SIMP_TAC[RING_SUB] THEN MODULE_ASM_SIMP_TAC[];
      ALL_TAC] THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) d (e (ring_sub r a c) x)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
      ASM_SIMP_TAC[RING_SUB];
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [submodule] o
      check ((=) `submodule r (G,(e:A->B->B)) n` o concl)) THEN
    ASM_SIMP_TAC[RING_SUB]]);;

let MODULE_DETERMINANT_TRICK = prove
 (`!r G (e:A->B->B) j.
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        ring_ideal r j /\
        module_ideal_product r (G,e) j (group_carrier G) = group_carrier G
        ==> ?a. a IN ring_carrier r /\ ring_sub r a (ring_1 r) IN j /\
                !x. x IN group_carrier G ==> e a x = group_id G`,
  REWRITE_TAC[finitely_generated_module] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                 `s:B->bool`; `{group_id G:B}`]
    MODULE_DETERMINANT_TRICK_RELATIVE) THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL; GROUP_SETMUL_LID; SUBSET_REFL; IN_SING]);;

let MODULE_NAKAYAMA = prove
 (`!r G (e:A->B->B) j n.
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        ring_ideal r j /\
        (!a. a IN j ==> ring_unit r (ring_add r (ring_1 r) a)) /\
        submodule r (G,e) n /\
        group_setmul G n (module_ideal_product r (G,e) j (group_carrier G)) =
        group_carrier G
        ==> n = group_carrier G`,
  REWRITE_TAC[finitely_generated_module] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                 `s:B->bool`; `n:B->bool`]
    MODULE_DETERMINANT_TRICK_RELATIVE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit r (a:A)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub r a (ring_1 r):A`) THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_add r (ring_1 r) (ring_sub r a (ring_1 r)):A = a`];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `x = (e:A->B->B) (ring_inv r a) (e a x)` SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r (ring_inv r a) a) x` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LINV] THEN MODULE_ASM_SIMP_TAC[];
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
      ASM_SIMP_TAC[RING_INV]];
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [submodule] o
      check ((=) `submodule r (G,(e:A->B->B)) n` o concl)) THEN
    ASM_SIMP_TAC[RING_INV]]);;

let MODULE_NAKAYAMA_TRIVIAL = prove
 (`!r G (e:A->B->B) j.
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        ring_ideal r j /\
        (!a. a IN j ==> ring_unit r (ring_add r (ring_1 r) a)) /\
        module_ideal_product r (G,e) j (group_carrier G) = group_carrier G
        ==> group_carrier G = {group_id G}`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULE_NAKAYAMA THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`; `j:A->bool`] THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL; GROUP_SETMUL_LID; SUBSET_REFL]);;

let MODULE_NAKAYAMA_LOCAL = prove
 (`!r G (e:A->B->B) n.
        local_ring r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) n /\
        group_setmul G n
         (module_ideal_product r (G,e)
           {a | a IN ring_carrier r /\ ~ring_unit r a} (group_carrier G)) =
        group_carrier G
        ==> n = group_carrier G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_NAKAYAMA THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `e:A->B->B`;
    `{a:A | a IN ring_carrier r /\ ~ring_unit r a}`] THEN
  ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS; IN_ELIM_THM] THEN
  ASM_MESON_TAC[LOCAL_RING_UNIT_ADD_NONUNIT]);;

let MODULE_IDEAL_PRODUCT_RIGHT_COSET_SMUL = prove
 (`!r G (e:A->B->B) j a x.
        module r (G,e) /\ ring_ideal r j /\
        a IN ring_carrier r /\ x IN group_carrier G
        ==> group_setmul G (module_ideal_product r (G,e) j (group_carrier G))
              (IMAGE (\b. e b x) (right_coset (ring_additive_group r) j a)) =
            right_coset G (module_ideal_product r (G,e) j (group_carrier G))
                        (e a x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `n = module_ideal_product r (G:B group,e:A->B->B) j (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!b. b IN j ==> (e:A->B->B) (ring_add r b a) x =
                   group_mul G (e b x) (e a x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_ADD_SMUL th)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\b. (e:A->B->B) b x) (right_coset (ring_additive_group r) j a) =
    right_coset G (IMAGE (\b. e b x) j) (e a x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[right_coset; group_setmul; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[right_coset] THEN
  SUBGOAL_THEN
   `IMAGE (\b. (e:A->B->B) b x) j SUBSET n /\
    ~(IMAGE (\b. (e:A->B->B) b x) j = {})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "n" THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IMAGE_EQ_EMPTY] THEN
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBGROUP; SUBGROUP_OF_IMP_NONEMPTY]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SETMUL_ASSOC o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET] THEN CONJ_TAC THENL
     [ASM SET_TAC[];
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `IMAGE (\b. (e:A->B->B) b x) j`]
                GROUP_SETMUL_RSUBSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The torsion submodule over an integral domain; torsion of free modules,   *)
(* of cyclic modules and of finite direct sums; and if M is isomorphic to    *)
(* P x N with P torsion-free and N torsion then M/torsion(M) is isomorphic   *)
(* to P. Nonzero scalars cancel in a torsion-free module, and in any module  *)
(* over a field. A unit scalar kills only 0.                                 *)
(* ------------------------------------------------------------------------- *)

let module_torsion = new_definition
 `module_torsion (r:A ring) (G:B group,e:A->B->B) =
        {x | x IN group_carrier G /\
             ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                 e a x = group_id G}`;;

let SUBMODULE_MODULE_TORSION = prove
 (`!r (M:B group#(A->B->B)).
        integral_domain r /\ module r M
        ==> submodule r M (module_torsion r M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[integral_domain] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[submodule; subgroup_of; module_torsion; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; EXISTS_TAC `a:A`] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) c (e a x)` THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
      ASM_REWRITE_TAC[];
      MODULE_ASM_SIMP_TAC[]]] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ID] THEN EXISTS_TAC `ring_1 r:A` THEN
    ASM_REWRITE_TAC[RING_1] THEN MODULE_ASM_SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN EXISTS_TAC `a:A` THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[GROUP_INV_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN EXISTS_TAC `ring_mul r a b:A` THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) (ring_mul r a b) x = group_id G /\
    e (ring_mul r a b) y = group_id G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r b a) x` THEN CONJ_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[RING_MUL_SYM];
        MODULE_ASM_SIMP_TAC[]];
      MODULE_ASM_SIMP_TAC[]];
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL th; GROUP_MUL_LID; GROUP_ID;
                   RING_MUL])]);;

let MODULE_TORSION_QUOTIENT_MODULE_TORSION = prove
 (`!r (M:B group#(A->B->B)).
        integral_domain r /\ module r M
        ==> module_torsion r
             (quotient_module M (module_torsion r M)) =
            {module_torsion r M}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = module_torsion r (G:B group,e:A->B->B)` THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_TORSION]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(t:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module; module_torsion] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `c:B->bool` THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
      UNDISCH_TAC
       `group_setmul G t (IMAGE ((e:A->B->B) a) (right_coset G t x)) = t` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(e:A->B->B) a x IN group_carrier G` ASSUME_TAC THENL
       [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN
      EXPAND_TAC "t" THEN REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_mul r b a:A` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[integral_domain]) THEN
      ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[RING_MUL]; MODULE_ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `right_coset G t (group_id G:B) = t` ASSUME_TAC THENL
       [ASM_MESON_TAC[RIGHT_COSET_ID; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `group_id G:B` THEN ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
      EXISTS_TAC `ring_1 r:A` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[integral_domain]) THEN
      ASM_REWRITE_TAC[RING_1] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [GSYM(ASSUME
       `right_coset G t (group_id G:B) = t`)] THEN
      ASM_SIMP_TAC[GROUP_ID; RING_1] THEN MODULE_ASM_SIMP_TAC[GROUP_ID]]);;

let MODULE_TORSION_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        integral_domain r
        ==> module_torsion r (free_module r k) =
            {group_id(FST(free_module r k))}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FREE_MODULE; FST] THEN
  REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:K->A` THEN EQ_TAC THENL
   [REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RESTRICTION_EXTENSION]) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RESTRICTION_UNIQUE];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; RING_1] THEN
    SIMP_TAC[RESTRICTION; RING_MUL_LID; RING_0] THEN
    ASM_MESON_TAC[integral_domain]]);;

let MODULE_TORSION_QUOTIENT_RING = prove
 (`!(r:A ring) a.
        a IN ring_carrier r /\ ~(a = ring_0 r)
        ==> module_torsion r
             (quotient_module (ring_module r) (ideal_generated r {a})) =
            group_carrier
             (FST(quotient_module (ring_module r) (ideal_generated r {a})))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `ideal_generated r {a:A}`; `a:A`]
    QUOTIENT_MODULE_SMUL_TRIVIAL) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  REWRITE_TAC[SUBMODULE_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[RING_MUL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_module; quotient_module; FST; SND] THEN DISCH_TAC THEN
  REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `c:A->bool` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `a:A` THEN ASM_SIMP_TAC[]);;

let MODULE_TORSION_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        integral_domain r /\ FINITE k /\
        (!i. i IN k ==> module r (M i) /\
                        module_torsion r (M i) = group_carrier(FST(M i)))
        ==> module_torsion r (sum_module k M) =
            group_carrier(FST(sum_module k M))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN
  REWRITE_TAC[sum_module; FST; SND; ETA_AX] THEN STRIP_TAC THEN
  REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:K->B` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[SUM_GROUP_CLAUSES]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                (e:K->A->B->B) i a (x i) = group_id(G i)`
  MP_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o
      check (free_in `module_torsion:A ring->B group#(A->B->B)->B->bool` o
             concl)) THEN
    ASM_REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(x:K->B) i` o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  X_GEN_TAC `a:K->A` THEN DISCH_TAC THEN
  EXISTS_TAC `ring_product r k (a:K->A)` THEN REWRITE_TAC[RING_PRODUCT] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `module r ((G:K->B group) i,(e:K->A->B->B) i) /\
                (a:K->A) i IN ring_carrier r /\
                (x:K->B) i IN group_carrier(G i)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:K->A`; `{i:K}`; `k:K->bool`]
    RING_DIVIDES_PRODUCT_SUBSET) THEN
  ASM_SIMP_TAC[SING_SUBSET; RING_PRODUCT_SING] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul r ((a:K->A) i) d = ring_mul r d (a i)` SUBST1_TAC
  THENL [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[]);;

let ISOMORPHIC_QUOTIENT_MODULE_TORSION = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) (N:D group#(A->D->D)).
        module r M /\ module r P /\ module r N /\
        module_torsion r P = {group_id(FST P)} /\
        module_torsion r N = group_carrier(FST N) /\
        isomorphic_module r (M,prod_module P N)
        ==> isomorphic_module r (quotient_module M (module_torsion r M),P)`,
  let incross = prove
   (`!(p:C#D) s t. p IN s CROSS t <=> FST p IN s /\ SND p IN t`,
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `P:C group`; `d:A->C->C`;
    `H:D group`; `f:A->D->D`] THEN
  REWRITE_TAC[prod_module; isomorphic_module; module_isomorphism;
              module_homomorphism; LAMBDA_PAIR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `g:B->C#D`
     STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G
         ==> FST((g:B->C#D) x) IN group_carrier P /\
             SND(g x) IN group_carrier H) /\
    g(group_id G) = (group_id P,group_id H) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G /\ g x = g y
           ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_isomorphism (G,prod_group P H) (g:B->C#D)` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE; PROD_GROUP; incross] THEN
    SIMP_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (G,P) (FST o (g:B->C#D)) =
    module_torsion (r:A ring) (G,(e:A->B->B))`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[group_kernel; module_torsion; EXTENSION; IN_ELIM_THM;
                o_THM] THEN
    X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN group_carrier G` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `SND((g:B->C#D) x) IN module_torsion (r:A ring) (H,f)`
      MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MODULE_ASM_SIMP_TAC[GROUP_ID; PAIR_EQ];
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `FST((g:B->C#D) x) IN module_torsion (r:A ring) (P,d)`
      MP_TAC THENL
       [ALL_TAC; ASM_REWRITE_TAC[IN_SING]] THEN
      REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `x:B`] o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC FIRST_MODULE_EPIMORPHISM_THEOREM THEN
  ASM_REWRITE_TAC[module_epimorphism; module_homomorphism; o_THM] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `prod_group (P:C group) (H:D group)` THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_FST];
    MATCH_MP_TAC GROUP_EPIMORPHISM_COMPOSE THEN
    EXISTS_TAC `prod_group (P:C group) (H:D group)` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM; GROUP_EPIMORPHISM_FST]]);;

let MODULE_TORSION_FREE_SMUL_CANCEL = prove
 (`!r (M:B group#(A->B->B)) a x y.
        module r M /\ module_torsion r M = {group_id(FST M)} /\
        a IN ring_carrier r /\ ~(a = ring_0 r) /\
        x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
        SND M a x = SND M a y
        ==> x = y`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_torsion] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `a:A`; `x:B`; `y:B`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_div G x y:B` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_EQ_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL_DIV) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN MODULE_NORM_TAC[GROUP_DIV_REFL]);;

let FIELD_MODULE_SMUL_EQ_ID = prove
 (`!r G (e:A->B->B) a x.
        field r /\ module r (G,e) /\
        a IN ring_carrier r /\ ~(a = ring_0 r) /\ x IN group_carrier G /\
        e a x = group_id G
        ==> x = group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL_ID) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_MUL_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_1_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r (ring_inv r a) a) x` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_LINV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV]);;

let MODULE_SMUL_UNIT_EQ_ID = prove
 (`!r (M:B group#(A->B->B)) u x.
        module r M /\ ring_unit r u /\ x IN group_carrier(FST M)
        ==> (SND M u x = group_id(FST M) <=> x = group_id(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `u:A`; `x:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ ring_inv r u IN ring_carrier r /\
    ring_mul r (ring_inv r u) u = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_INV; RING_MUL_LINV; ring_unit]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL [ALL_TAC; MODULE_ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_inv r u:A`; `u:A`; `x:B`]) THEN
  ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Change of rings: multiplication by t on s seen as an r-module via a ring  *)
(* homomorphism h, restriction of scalars for homomorphisms, reduction of    *)
(* free modules along h, and a module killed by an ideal j as a module over  *)
(* r/j, where a coset acts through any of its elements. Finite generation is *)
(* preserved by restricting scalars along h when s is a finitely generated   *)
(* r-module. Submodules stay submodules when the scalars are restricted, and *)
(* along a ring epimorphism a span is the same over r as over s              *)
(* (MODULE_SPAN_RING_EPIMORPHISM). Left and right multiplication by an       *)
(* element of s are r-linear on the algebra module                           *)
(* (MODULE_HOMOMORPHISM_ALGEBRA_MUL, MODULE_HOMOMORPHISM_ALGEBRA_MUL_RIGHT). *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL = prove
 (`!r s (h:A->C) t.
        ring_homomorphism(r,s) h /\ t IN ring_carrier s
        ==> module_homomorphism r
             (algebra_module (r,s) h,algebra_module (r,s) h) (ring_mul s t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[algebra_module; module_homomorphism; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_ALGEBRA_MUL = prove
 (`!r s (h:A->B) w.
        ring_homomorphism(r,s) h /\ w IN ring_carrier s
        ==> module_homomorphism r
             (algebra_module (r,s) h,algebra_module (r,s) h)
             (\x. ring_mul s w x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN `a:A` o DISCH `a IN ring_carrier(r:A ring)` o
    MATCH_MP RING_HOMOMORPHISM_IN_CARRIER o
    C CONJ (ASSUME `a IN ring_carrier(r:A ring)`)) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ALGEBRA_MODULE; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB] THEN
  ASM_SIMP_TAC[RING_MUL_AC]);;

let MODULE_HOMOMORPHISM_ALGEBRA_MUL_RIGHT = prove
 (`!r s (h:A->B) w.
        ring_homomorphism(r,s) h /\ w IN ring_carrier s
        ==> module_homomorphism r
             (algebra_module (r,s) h,algebra_module (r,s) h)
             (\x. ring_mul s x w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN `a:A` o DISCH `a IN ring_carrier(r:A ring)` o
    MATCH_MP RING_HOMOMORPHISM_IN_CARRIER o
    C CONJ (ASSUME `a IN ring_carrier(r:A ring)`)) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ALGEBRA_MODULE; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[RING_MUL_AC]);;

let MODULE_HOMOMORPHISM_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) G (e:C->B->B) G' (e':C->D->D) f.
        ring_homomorphism(r,s) h /\ module_homomorphism s ((G,e),(G',e')) f
        ==> module_homomorphism r ((G,\a. e (h a)),(G',\a. e' (h a))) f`,
  REWRITE_TAC[ring_homomorphism; module_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let SUBMODULE_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) G (e:C->B->B) n.
        ring_homomorphism(r,s) h /\ submodule s (G,e) n
        ==> submodule r (G,\a. e (h a)) n`,
  REWRITE_TAC[submodule; ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

let MODULE_SPAN_RING_EPIMORPHISM = prove
 (`!r s (h:A->C) (P:B group#(C->B->B)) t.
        ring_epimorphism(r,s) h
        ==> module_span r (FST P,\a. SND P (h a)) t = module_span s P t`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  REWRITE_TAC[ring_epimorphism; module_span; submodule] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `u:B->bool` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
  MESON_TAC[]);;

let MODULE_HOMOMORPHISM_FREE_MODULE_REDUCE = prove
 (`!r s (h:A->C) (k:K->bool).
        ring_homomorphism(r,s) h
        ==> module_homomorphism r
             (free_module r k,
              (FST(free_module s k),\a. SND(free_module s k) (h a)))
             (\x. RESTRICTION k (\i. h(x i)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FREE_MODULE; module_homomorphism; group_homomorphism;
              SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM; IN_CARTESIAN_PRODUCT; FST; SND] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
              RESTRICTION_EXTENSION] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_SIMP_TAC[RESTRICTION; RING_NEG; RING_ADD; RING_MUL; RING_0] THEN
  X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i | i IN k /\ ~((x:K->A) i = ring_0 r)}` THEN
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let coset_action = new_definition
 `coset_action (e:A->B->B) = \(c:A->bool) x. e (@a. a IN c) x`;;

let COSET_ACTION_RING_COSET = prove
 (`!r j G (e:A->B->B) a x.
        ring_ideal r j /\ module r (G,e) /\
        a IN ring_carrier r /\ x IN group_carrier G /\
        (!b. b IN j ==> e b x = group_id G)
        ==> coset_action e (ring_coset r j a) x = e a x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[coset_action] THEN
  SUBGOAL_THEN
   `?h:A. h IN j /\ (@b. b IN ring_coset r j a) = ring_add r a h`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\b:A. b IN ring_coset r j a`; `a:A`] SELECT_AX) THEN
    REWRITE_TAC[ring_coset; IN_ELIM_THM] THEN ANTS_TAC THENL
     [EXISTS_TAC `ring_0 r:A` THEN
      ASM_SIMP_TAC[RING_ADD_RZERO; IN_RING_IDEAL_0];
      MESON_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(h:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[GROUP_MUL_RID]);;

let MODULE_COSET_ACTION = prove
 (`!r j G (e:A->B->B).
        ring_ideal r j /\ module r (G,e) /\
        (!a x. a IN j /\ x IN group_carrier G ==> e a x = group_id G)
        ==> module (quotient_ring r j) (G,coset_action e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier r /\ x IN group_carrier G
          ==> coset_action (e:A->B->B) (ring_coset r j a) x = e a x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COSET_ACTION_RING_COSET THEN
    EXISTS_TAC `G:B group` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[module_def] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_1; RING_1] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_ADD; QUOTIENT_RING_MUL; RING_ADD; RING_MUL;
               GROUP_MUL] THEN
  MODULE_ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_COSET_ACTION = prove
 (`!r j G (e:A->B->B) H (f:A->C->C) h.
        ring_ideal r j /\ module r (G,e) /\ module r (H,f) /\
        (!a x. a IN j /\ x IN group_carrier G ==> e a x = group_id G) /\
        (!a y. a IN j /\ y IN group_carrier H ==> f a y = group_id H) /\
        module_homomorphism r ((G,e),(H,f)) h
        ==> module_homomorphism (quotient_ring r j)
             ((G,coset_action e),(H,coset_action f)) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
  ASM_REWRITE_TAC[module_homomorphism] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ; RIGHT_FORALL_IMP_THM;
               FORALL_IN_GSPEC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:B->C) x IN group_carrier H` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `G:B group`; `e:A->B->B`;
                 `a:A`; `x:B`] COSET_ACTION_RING_COSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `H:C group`; `f:A->C->C`;
                 `a:A`; `(h:B->C) x`] COSET_ACTION_RING_COSET) THEN
  ASM_SIMP_TAC[]);;

let MODULE_ISOMORPHISM_COSET_ACTION = prove
 (`!r j G (e:A->B->B) H (f:A->C->C) h.
        ring_ideal r j /\ module r (G,e) /\ module r (H,f) /\
        (!a x. a IN j /\ x IN group_carrier G ==> e a x = group_id G) /\
        (!a y. a IN j /\ y IN group_carrier H ==> f a y = group_id H) /\
        module_isomorphism r ((G,e),(H,f)) h
        ==> module_isomorphism (quotient_ring r j)
             ((G,coset_action e),(H,coset_action f)) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_isomorphism] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COSET_ACTION THEN
  ASM_REWRITE_TAC[]);;

let ISOMORPHIC_MODULE_COSET_ACTION = prove
 (`!r j G (e:A->B->B) H (f:A->C->C).
        ring_ideal r j /\ module r (G,e) /\ module r (H,f) /\
        (!a x. a IN j /\ x IN group_carrier G ==> e a x = group_id G) /\
        (!a y. a IN j /\ y IN group_carrier H ==> f a y = group_id H) /\
        isomorphic_module r ((G,e),(H,f))
        ==> isomorphic_module (quotient_ring r j)
             ((G,coset_action e),(H,coset_action f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_module] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `h:B->C` THEN STRIP_TAC THEN EXISTS_TAC `h:B->C` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_COSET_ACTION THEN ASM_REWRITE_TAC[]);;
let FINITELY_GENERATED_MODULE_RESTRICT_SCALARS = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)).
        ring_homomorphism(r,s) h /\
        finitely_generated_module r (algebra_module (r,s) h) /\
        module s M /\ finitely_generated_module s M
        ==> finitely_generated_module r (FST M,\a. SND M (h a))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`] THEN
  REWRITE_TAC[finitely_generated_module; algebra_module;
              RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `module (r:A ring) (G:C group,\a. (e:B->C->C) ((h:A->B) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{(e:B->C->C) x y | x IN b /\ y IN c}` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`e:B->C->C`; `b:B->bool`; `\x:B. (c:C->bool)`]
                  FINITE_PRODUCT_DEPENDENT) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = module_span (r:A ring) (G:C group,\a. (e:B->C->C) ((h:A->B) a))
          {e x y | x IN b /\ y IN c}` THEN
  SUBGOAL_THEN `submodule (r:A ring) (G:C group,\a. (e:B->C->C) ((h:A->B) a)) S`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:C group`; `\a. (e:B->C->C) ((h:A->B) a)`;
                 `S:C->bool`] SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y. x IN ring_carrier s /\ y IN c ==> (e:B->C->C) x y IN S`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_carrier s SUBSET
      {x | x IN ring_carrier s /\ !y. y IN c ==> (e:B->C->C) x y IN S}`
    MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) &&
                       rand(concl th) = `ring_carrier(s:B ring)`)) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP; SUBSET;
                  IN_ELIM_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE
       [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
      MODULE_NORM_TAC[];
      REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET; IN_INTER; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
      MP_TAC(ISPECL [`r:A ring`; `G:C group`; `\a. (e:B->C->C) ((h:A->B) a)`;
                     `{(e:B->C->C) x y | x IN b /\ y IN c}`]
                    MODULE_SPAN_SUPERSET_GEN) THEN
      REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`] MODULE_SMUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x z. x IN ring_carrier s /\ z IN S ==> (e:B->C->C) x z IN S`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!x. x IN ring_carrier s
          ==> S SUBSET {z | z IN group_carrier G /\ (e:B->C->C) x z IN S}`
    MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) && rand(concl th) = `S:C->bool`)) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE
       [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
      MODULE_NORM_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `z:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier s /\ (y:C) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(b:B->bool) SUBSET ring_carrier s`;
      UNDISCH_TAC `(c:C->bool) SUBSET group_carrier G`] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B->C->C) x (e u y) = e (ring_mul s x u) y` SUBST1_TAC THENL
   [MODULE_NORM_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `c:C->bool`)) (concl th) && is_forall(concl th))) THEN
    ASM_SIMP_TAC[RING_MUL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier G SUBSET (S:C->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
      check (fun th ->
      is_eq(concl th) && rand(concl th) = `group_carrier(G:C group)` &&
      can (find_term ((=) `c:C->bool`)) (concl th))) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[submodule] THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `\a. (e:B->C->C) ((h:A->B) a)`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `y:C` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:C) = (e:B->C->C) (ring_1 s) y` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MODULE_NORM_TAC[];
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `c:C->bool`)) (concl th) &&
          is_forall(concl th))) THEN
        ASM_REWRITE_TAC[RING_1]]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* M/jM as a module over r/j. module_mod_ideal r M j is M/jM with the        *)
(* r/j-action coset_action, and MODULE_MOD_IDEAL_SPAN says that s spans M    *)
(* modulo jM exactly when its image spans M/jM over r/j.                     *)
(* ------------------------------------------------------------------------- *)

let module_mod_ideal = new_definition
 `module_mod_ideal r (M:B group#(A->B->B)) j =
        quotient_group (FST M)
         (module_ideal_product r M j (group_carrier(FST M))),
        coset_action
         (\a c. group_setmul (FST M)
                  (module_ideal_product r M j (group_carrier(FST M)))
                  (IMAGE (SND M a) c))`;;

let MODULE_MOD_IDEAL = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ ring_ideal r j
        ==> module (quotient_ring r j) (module_mod_ideal r M j)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_mod_ideal] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `n = module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `quotient_group G (n:B->bool)`;
                 `\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c)`]
         MODULE_COSET_ACTION) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `n:B->bool`]
      MODULE_QUOTIENT_MODULE) THEN
    ASM_REWRITE_TAC[quotient_module];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `c:B->bool`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `(e:A->B->B) a x`]
    RIGHT_COSET_EQ_SUBGROUP) THEN
  MODULE_ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[normal_subgroup_of]; DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "n" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
  ASM_REWRITE_TAC[]);;

let MODULE_MOD_IDEAL_ACTION = prove
 (`!r G (e:A->B->B) j b x.
        module r (G,e) /\ ring_ideal r j /\
        b IN ring_carrier r /\ x IN group_carrier G
        ==> SND(module_mod_ideal r (G,e) j) (ring_coset r j b)
             (right_coset G (module_ideal_product r (G,e) j (group_carrier G))
                          x) =
            right_coset G (module_ideal_product r (G,e) j (group_carrier G))
                        (e b x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_mod_ideal; FST; SND] THEN
  ABBREV_TAC
   `n = module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `quotient_group G (n:B->bool)`;
                 `\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c)`;
                 `b:A`; `right_coset G n (x:B)`] COSET_ACTION_RING_COSET) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `n:B->bool`]
        MODULE_QUOTIENT_MODULE) THEN
      ASM_REWRITE_TAC[quotient_module];
      ALL_TAC] THEN
    CONJ_TAC THENL [EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `(e:A->B->B) c x`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    MODULE_ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[normal_subgroup_of]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "n" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

let MODULE_MOD_IDEAL_SPAN = prove
 (`!r G (e:A->B->B) j s.
        module r (G,e) /\ ring_ideal r j /\ s SUBSET group_carrier G
        ==> (module_span (quotient_ring r j) (module_mod_ideal r (G,e) j)
              (IMAGE (right_coset G
                       (module_ideal_product r (G,e) j (group_carrier G))) s) =
             group_carrier(FST(module_mod_ideal r (G,e) j)) <=>
             group_setmul G (module_span r (G,e) s)
               (module_ideal_product r (G,e) j (group_carrier G)) =
             group_carrier G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `j:A->bool`]
    MODULE_MOD_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`]
    MODULE_MOD_IDEAL_ACTION) THEN
  ASM_REWRITE_TAC[module_mod_ideal; FST; SND] THEN
  ABBREV_TAC
   `n = module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)` THEN
  ABBREV_TAC
   `E = coset_action (\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c))` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G
          ==> right_coset G n x IN group_carrier(quotient_group G n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,quotient_group G n) (right_coset G (n:B->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. submodule (quotient_ring r j)
          (quotient_group G (n:B->bool),
           (E:(A->bool)->(B->bool)->(B->bool))) t <=>
        t subgroup_of quotient_group G n /\
        !b u. b IN ring_carrier r /\ u IN t
              ==> E (ring_coset r j b) u IN t`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[submodule; QUOTIENT_RING_CARRIER] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
      ASM_SIMP_TAC[SUBMODULE_GROUP_SETMUL; SUBMODULE_MODULE_SPAN];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `right_coset G n (x:B) IN
      IMAGE (right_coset G n) (module_span r (G,(e:A->B->B)) s)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`;
        `quotient_group G (n:B->bool)`;
        `E:(A->bool)->(B->bool)->(B->bool)`;
        `IMAGE (right_coset G (n:B->bool)) s`;
        `IMAGE (right_coset G (n:B->bool))
               (module_span r (G,(e:A->B->B)) s)`] MODULE_SPAN_MINIMAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
            EXISTS_TAC `G:B group` THEN
            ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_SPAN];
            REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
            X_GEN_TAC `b:A` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN
            DISCH_TAC THEN
            SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
             [ASM_SMT_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
            ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
            ASM_SMT_TAC[SUBMODULE_MODULE_SPAN; submodule]];
          MATCH_MP_TAC(SET_RULE
           `(t:B->bool) SUBSET u
            ==> ((k:(B->bool)->bool) INTER IMAGE (f:B->B->bool) t) SUBSET
                IMAGE f u`) THEN
          MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[]];
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `x:B`; `y:B`]
        RIGHT_COSET_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`y:B`; `group_div G x (y:B)`] THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS `group_mul G (group_div G x y) (y:B)` THEN
      CONJ_TAC THENL
       [W(fun (asl,w) -> let th = GROUP_RULE w in
          MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC[]));
        UNDISCH_TAC `abelian_group (G:B group)` THEN
        REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_DIV]]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`;
                   `quotient_group G (n:B->bool)`;
                   `E:(A->bool)->(B->bool)->(B->bool)`;
                   `IMAGE (right_coset G (n:B->bool)) s`]
      MODULE_SPAN_SUBSET) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = module_span (quotient_ring r j)
         (quotient_group G n,(E:(A->bool)->(B->bool)->(B->bool)))
         (IMAGE (right_coset G (n:B->bool)) s)` THEN
  SUBGOAL_THEN
   `submodule (quotient_ring r j)
      (quotient_group G n,(E:(A->bool)->(B->bool)->(B->bool))) W`
  MP_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `submodule r (G,(e:A->B->B))
      {y | y IN group_carrier G /\ right_coset G (n:B->bool) y IN W}`
  ASSUME_TAC THENL
   [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `quotient_group G (n:B->bool)` THEN
      ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`b:A`; `x:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `right_coset G n ((e:A->B->B) b x) =
        (E:(A->bool)->(B->bool)->(B->bool)) (ring_coset r j b)
          (right_coset G n x)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,(e:A->B->B)) s SUBSET
    {y | y IN group_carrier G /\ right_coset G (n:B->bool) y IN W} /\
    n SUBSET
    {y | y IN group_carrier G /\ right_coset G (n:B->bool) y IN W}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "W" THEN
      MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`;
        `quotient_group G (n:B->bool)`;
        `E:(A->bool)->(B->bool)->(B->bool)`;
        `IMAGE (right_coset G (n:B->bool)) s`] MODULE_SPAN_SUPERSET) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ASM_REWRITE_TAC[]] THEN
      MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `y:B`]
        RIGHT_COSET_EQ_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `group_id(quotient_group G n) = (n:B->bool)`
       (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[QUOTIENT_GROUP]; ALL_TAC] THEN
      ASM_SMT_TAC[subgroup_of]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G (module_span r (G,(e:A->B->B)) s) n SUBSET
    {y | y IN group_carrier G /\ right_coset G (n:B->bool) y IN W}`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o check
     (fun th -> can (find_term ((=) `W:(B->bool)->bool`)) (concl th) &&
                name_of(fst(strip_comb(concl th))) = "submodule")) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM SET_TAC[];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_IN_GSPEC] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Group-level lemmas. A group homomorphism maps the carrier into the        *)
(* carrier (GROUP_HOMOMORPHISM_VALUE_IN_CARRIER). In an abelian group        *)
(* (a/b)(c/d) = (ac)/(bd) (ABELIAN_GROUP_MUL_DIV_DIV). A sum over s of a     *)
(* function that is the identity off one index i IN s is its value at i      *)
(* (GROUP_SUM_DELTA, and GROUP_SUM_EQ_DELTA for the summand if g = i then f  *)
(* g; RING_SUM_DELTA_GEN below is the form for rings).                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_VALUE_IN_CARRIER = prove
 (`!G H (f:A->B) x.
        group_homomorphism(G,H) f /\ x IN group_carrier G
        ==> f x IN group_carrier H`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]);;

let ABELIAN_GROUP_MUL_DIV_DIV = prove
 (`!G a b c d:A.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G
        ==> group_mul G (group_div G a b) (group_div G c d) =
            group_div G (group_mul G a c) (group_mul G b d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ; ABELIAN_GROUP_MUL_AC] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV;
               GROUP_MUL]);;

let GROUP_SUM_DELTA = prove
 (`!G s (i:K) (x:A).
        i IN s /\ x IN group_carrier G
        ==> group_sum G s (\j. if j = i then x else group_id G) = x`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G {i:K} (\j. if j = i then x:A else group_id G)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    ASM_SIMP_TAC[SING_SUBSET; IN_SING];
    ASM_REWRITE_TAC[GROUP_SUM_SING]]);;

let GROUP_SUM_EQ_DELTA = prove
 (`!(A:C group) (s:K->bool) z (ff:K->C).
        z IN s /\ ff z IN group_carrier A
        ==> group_sum A s (\g. if g = z then ff g else group_id A) = ff z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`A:C group`;
    `s:K->bool`;
    `{z:K}`;
    `\g:K. if g = z then (ff:K->C) g else group_id A`] GROUP_SUM_SUPERSET) THEN
  ASM_SIMP_TAC[SING_SUBSET; IN_SING] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_REWRITE_TAC[GROUP_SUM_SING]);;

(* ------------------------------------------------------------------------- *)
(* Ring-level lemmas, candidates for ringtheory.ml. For an ideal j,          *)
(* aR + j = (a) + j in the ring module (RING_MODULE_SETMUL_IDEAL).           *)
(* ring_quotient_lift r j f is the map r/j -> r' induced by a ring           *)
(* homomorphism f that kills j (RING_QUOTIENT_LIFT: QUOTIENT_RING_UNIVERSAL  *)
(* with its witness named); for the kernel of f it is a monomorphism         *)
(* (RING_MONOMORPHISM_QUOTIENT_LIFT_KERNEL). In any ring with p = 0, p       *)
(* prime, (x + y)^p = x^p + y^p (RING_FRESHMAN_PRIME), and so for the powers *)
(* p^n (RING_FRESHMAN_PRIME_POW), so the x with x^p = 0 form a subgroup of   *)
(* the additive group (RING_NILPOTENT_SUBGROUP). A sum of a function that is *)
(* 0 off one index is its value there (RING_SUM_DELTA_GEN), and for          *)
(* orthogonal idempotents t_a summing to 1 and ring homomorphisms f_a, x |-> *)
(* sum_a t_a f_a(x) is a ring homomorphism                                   *)
(* (RING_HOMOMORPHISM_IDEMPOTENT_SUM). A homomorphism from a field of        *)
(* characteristic 0 to a nontrivial ring gives characteristic 0              *)
(* (RING_CHAR_EQ_0_FIELD_HOMOMORPHISM). A sum over i < d m is a double sum   *)
(* over k < d and j < m, with i = k m + j (RING_SUM_DIV_MOD). If each of     *)
(* finitely many conditions holds for some element of a multiplicative       *)
(* system s, and stays true when that element is multiplied by one of s,     *)
(* then one element of s meets them all (RING_MULTSYS_FINITE_COMMON). A      *)
(* composite of ring epimorphisms with finitely generated kernels has a      *)
(* finitely generated kernel (FINITELY_GENERATED_IDEAL_RING_KERNEL_COMPOSE). *)
(* For an ideal j and x in r, the a with x a IN j form an ideal              *)
(* (RING_IDEAL_COLON_ELEMENT).                                               *)
(* ------------------------------------------------------------------------- *)

let RING_MODULE_SETMUL_IDEAL = prove
 (`!r j a:A.
        ring_ideal r j /\ a IN ring_carrier r
        ==> group_setmul (FST(ring_module r)) j
             (IMAGE (SND(ring_module r) a)
                    (group_carrier(FST(ring_module r)))) =
            ideal_generated r (a INSERT j)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EXTENSION; IN_IDEAL_GENERATED_INSERT_IDEAL] THEN
  REWRITE_TAC[ring_module; FST; SND; group_setmul; RING_ADDITIVE_GROUP;
              IN_ELIM_THM; IN_IMAGE] THEN
  ASM_MESON_TAC[RING_ADD_SYM; RING_MUL; RING_IDEAL_IMP_SUBSET; SUBSET]);;

let ring_quotient_lift = new_definition
 `ring_quotient_lift (r:A ring) j (f:A->B) =
        RESTRICTION (ring_carrier(quotient_ring r j))
          (\c. f(@x. x IN ring_carrier r /\ ring_coset r j x = c))`;;

let RING_QUOTIENT_LIFT = prove
 (`!r r' j (f:A->B).
        ring_homomorphism(r,r') f /\ ring_ideal r j /\
        (!x. x IN j ==> f x = ring_0 r')
        ==> ring_homomorphism(quotient_ring r j,r')
                             (ring_quotient_lift r j f) /\
            !x. x IN ring_carrier r
                ==> ring_quotient_lift r j f (ring_coset r j x) = f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier r
        ==> ring_quotient_lift r j (f:A->B) (ring_coset r j x) = f x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ring_quotient_lift; RESTRICTION; QUOTIENT_RING] THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    SUBGOAL_THEN
     `?y:A. y IN ring_carrier r /\ ring_coset r j y = ring_coset r j x`
     (MP_TAC o SELECT_RULE) THENL
     [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`@y:A. y IN ring_carrier r /\ ring_coset r j y = ring_coset r j x`,
             `y:A`) THEN
    X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `y:A`; `x:A`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->B)(ring_sub r y x) = ring_0 r'` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    SUBGOAL_THEN `(f:A->B) x IN ring_carrier r' /\ f y IN ring_carrier r'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB_EQ_0]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:A->bool`; `f:A->B`]
         QUOTIENT_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `g:(A->bool)->B` THEN
  ASM_SIMP_TAC[QUOTIENT_RING; FORALL_IN_GSPEC]);;

let RING_QUOTIENT_LIFT_EQ = prove
 (`!(r:A ring) j (f:A->B) g.
        ring_ideal r j /\ (!x. x IN ring_carrier r ==> f x = g x)
        ==> ring_quotient_lift r j f = ring_quotient_lift r j g`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `y:A->bool` THEN REWRITE_TAC[ring_quotient_lift; RESTRICTION] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `?x:A. x IN ring_carrier r /\ ring_coset r j x = y` MP_TAC
  THENL
   [UNDISCH_TAC `(y:A->bool) IN ring_carrier(quotient_ring r j)` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN MESON_TAC[];
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]]);;

let RING_MONOMORPHISM_QUOTIENT_LIFT_KERNEL = prove
 (`!r r' (f:A->B).
     ring_homomorphism(r,r') f
     ==> ring_monomorphism(quotient_ring r (ring_kernel(r,r') f),r')
           (ring_quotient_lift r (ring_kernel(r,r') f) f) /\
         !x. x IN ring_carrier r
             ==> ring_quotient_lift r (ring_kernel(r,r') f) f (ring_coset r
                 (ring_kernel(r,r') f) x) = f x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_RING_KERNEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `ring_kernel(r,r') (f:A->B)`;
      `f:A->B`] RING_QUOTIENT_LIFT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ring_monomorphism; QUOTIENT_RING_CARRIER;
      IMP_CONJ; RIGHT_FORALL_IMP_THM;
                              FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_COSET_EQ] THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
               (ASSUME `ring_homomorphism(r,r') (f:A->B)`)] THEN
  SUBGOAL_THEN `(f:A->B) x IN ring_carrier r' /\ f y IN ring_carrier r'`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
       `r:A ring` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_SUB_EQ_0]]);;

let RING_FRESHMAN_PRIME = prove
 (`!r p (x:A) y.
        prime p /\ ring_of_num r p = ring_0 r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_pow r (ring_add r x y) p =
            ring_add r (ring_pow r x p) (ring_pow r y p)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `trivial_ring (r:A ring)` THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [trivial_ring]) THEN
    MATCH_MP_TAC(SET_RULE
     `a IN s /\ b IN s ==> s = {z:A} ==> a = b`) THEN
    ASM_SIMP_TAC[RING_POW; RING_ADD];
    SUBGOAL_THEN `ring_char(r:A ring) = p`
     (fun th -> SUBST1_TAC(SYM th) THEN ASSUME_TAC th) THENL
     [UNDISCH_TAC `ring_of_num (r:A ring) p = ring_0 r` THEN
      REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      UNDISCH_TAC `prime p` THEN REWRITE_TAC[prime] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_char(r:A ring)` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
      ASM_REWRITE_TAC[RING_CHAR_EQ_1];
      MATCH_MP_TAC RING_BINOMIAL_FRESHMAN THEN ASM_REWRITE_TAC[]]]);;

let RING_FRESHMAN_PRIME_POW = prove
 (`!r p n (x:A) y.
     prime p /\ ring_of_num r p = ring_0 r /\ x IN ring_carrier r /\ y IN
       ring_carrier r
     ==> ring_pow r (ring_add r x y) (p EXP n) =
         ring_add r (ring_pow r x (p EXP n)) (ring_pow r y (p EXP n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL [ASM_SIMP_TAC[EXP; RING_POW_1; RING_ADD]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM RING_POW_POW; RING_ADD; RING_POW; RING_FRESHMAN_PRIME]);;

let RING_NILPOTENT_SUBGROUP = prove
 (`!(r:A ring) p.
        prime p /\ ring_of_num r p = ring_0 r
        ==> {x | x IN ring_carrier r /\ ring_pow r x p = ring_0 r} subgroup_of
            ring_additive_group r`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_POW_ZERO; PRIME_IMP_NZ;
               RING_POW_NEG; RING_NEG_0; COND_ID; RING_FRESHMAN_PRIME;
               RING_ADD_LZERO]);;

let RING_SUM_DELTA_GEN = prove
 (`!r s (i:K) (f:K->A).
        ring_sum r s (\j. if j = i then f j else ring_0 r) =
        (if i IN s /\ f i IN ring_carrier r then f i else ring_0 r) /\
        ring_sum r s (\j. if i = j then f j else ring_0 r) =
        (if i IN s /\ f i IN ring_carrier r then f i else ring_0 r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM RING_SUM_DELTA] THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let RING_HOMOMORPHISM_IDEMPOTENT_SUM = prove
 (`!s w k (t:K->D) (f:K->B->D).
        FINITE k /\
        (!a. a IN k ==> t a IN ring_carrier w) /\
        (!a b. a IN k /\ b IN k
               ==> ring_mul w (t a) (t b) = if a = b then t a else ring_0 w) /\
        ring_sum w k t = ring_1 w /\
        (!a. a IN k ==> ring_homomorphism(s,w) (f a))
        ==> ring_homomorphism(s,w)
              (\x. ring_sum w k (\a. ring_mul w (t a) (f a x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!a x. a IN k /\ x IN ring_carrier s
           ==> (f:K->B->D) a x IN ring_carrier w) /\
    (!a. a IN k ==> f a (ring_0 s) = ring_0 w) /\
    (!a. a IN k ==> f a (ring_1 s) = ring_1 w) /\
    (!a x. a IN k /\ x IN ring_carrier s
           ==> f a (ring_neg s x) = ring_neg w (f a x)) /\
    (!a x y. a IN k /\ x IN ring_carrier s /\ y IN ring_carrier s
             ==> f a (ring_add s x y) = ring_add w (f a x) (f a y)) /\
    (!a x y. a IN k /\ x IN ring_carrier s /\ y IN ring_carrier s
             ==> f a (ring_mul s x y) = ring_mul w (f a x) (f a y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `!a:K. a IN k ==> ring_homomorphism(s,w) ((f:K->B->D) a)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; RING_SUM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    TRANS_TAC EQ_TRANS `ring_sum w k (t:K->D)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_RID];
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w k (\a:K. ring_neg w (ring_mul w (t a) ((f:K->B->D) a x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_RNEG];
      ASM_SIMP_TAC[RING_SUM_NEG; RING_MUL]];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w k (\a:K. ring_add w (ring_mul w (t a) ((f:K->B->D) a x))
                                     (ring_mul w (t a) (f a y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_ADD_LDISTRIB];
      ASM_SIMP_TAC[RING_SUM_ADD; RING_MUL]];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w k (\a:K. ring_sum w k (\b.
        ring_mul w (ring_mul w (t a) ((f:K->B->D) a x))
                   (ring_mul w (t b) (f b y))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum w k (\b:K. if a = b
                            then ring_mul w (t a)
                                   (ring_mul w ((f:K->B->D) a x) (f b y))
                            else ring_0 w)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_SUM_DELTA_GEN; RING_MUL];
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `ring_mul w (ring_mul w (t a) ((f:K->B->D) a x))
                     (ring_mul w (t b) (f b y)) =
          ring_mul w (ring_mul w (t a) (t b)) (ring_mul w (f a x) (f b y))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC(GEN_ALL(RING_RULE
           `ring_mul (r:D ring) (ring_mul r a x) (ring_mul r b y) =
            ring_mul r (ring_mul r a b) (ring_mul r x y)`)) THEN
          ASM_SIMP_TAC[];
          ASM_SIMP_TAC[]] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL]];
      TRANS_TAC EQ_TRANS
       `ring_sum w k (\a:K. ring_mul w (ring_mul w (t a) ((f:K->B->D) a x))
                      (ring_sum w k (\b. ring_mul w (t b) (f b y))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_LMUL THEN
        ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC RING_SUM_RMUL THEN ASM_SIMP_TAC[RING_MUL; RING_SUM]]]]);;

let RING_CHAR_EQ_0_FIELD_HOMOMORPHISM = prove
 (`!k l (u:A->B).
        field k /\ ring_homomorphism(k,l) u /\ ~(trivial_ring l) /\
        ring_char k = 0
        ==> ring_char l = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `u:A->B`]
    FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_CHAR_EQ_0]) THEN
  REWRITE_TAC[RING_CHAR_EQ_0] THEN MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `n:num` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
    th)]) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [GSYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_OF_NUM; RING_0]);;

let RING_SUM_DIV_MOD = prove
 (`!r (f:num->A) d m.
        ring_sum r {i | i < d * m} f =
        ring_sum r {k | k < d}
         (\k. ring_sum r {j | j < m} (\j. f(k * m + j)))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN X_GEN_TAC `m:num` THENL
   [REWRITE_TAC[MULT_CLAUSES; LT; EMPTY_GSPEC; RING_SUM_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{i | i < SUC d * m} =
    {i | i < d * m} UNION IMAGE (\j. d * m + j) {j | j < m}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM; MULT_CLAUSES] THEN
    X_GEN_TAC `i:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `i < d * m:num` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `i - d * m:num` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `{k | k < SUC d} = d INSERT {k | k < d}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o
    rand o lhand o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC;
                  DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; RING_SUM; IN_ELIM_THM;
               LT_REFL; o_DEF] THEN
  MATCH_MP_TAC RING_ADD_SYM THEN REWRITE_TAC[RING_SUM]);;

let RING_MULTSYS_FINITE_COMMON = prove
 (`!r s (P:A->K->bool) k.
        ring_multsys r s /\ FINITE k /\
        (!i. i IN k ==> ?u. u IN s /\ P u i) /\
        (!u v i. u IN s /\ v IN s /\ P u i ==> P (ring_mul r v u) i)
        ==> ?u. u IN s /\ !i. i IN k ==> P u i`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 2 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  UNDISCH_TAC `FINITE(k:K->bool)` THEN SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN ASM_MESON_TAC[RING_MULTSYS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `k:K->bool`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "H") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [USE_THEN "H" MP_TAC THEN MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  USE_THEN "H" (MP_TAC o SPEC `j:K`) THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul r v u:A` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  X_GEN_TAC `i:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `ring_mul r v u:A = ring_mul r u v` SUBST1_TAC THENL
   [ASM_MESON_TAC[RING_MUL_SYM; RING_MULTSYS]; ASM_SIMP_TAC[]]);;

let FINITELY_GENERATED_IDEAL_RING_KERNEL_COMPOSE = prove
 (`!r s t (f:A->B) (g:B->C).
        ring_epimorphism(r,s) f /\ ring_epimorphism(s,t) g /\
        finitely_generated_ideal r (ring_kernel(r,s) f) /\
        finitely_generated_ideal s (ring_kernel(s,t) g)
        ==> finitely_generated_ideal r (ring_kernel(r,t) (g o f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_ideal] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `ps:A->bool` STRIP_ASSUME_TAC)
                    (X_CHOOSE_THEN `qs:B->bool` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ring_epimorphism] o
    check (fun th -> rand(concl th) = t))) [`f:A->B`; `g:B->C`] THEN
  SUBGOAL_THEN `?qs':A->bool. FINITE qs' /\ qs' SUBSET ring_carrier r /\
                              qs = IMAGE (f:A->B) qs'`
  (X_CHOOSE_THEN `qs':A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
   [REWRITE_TAC[GSYM FINITE_SUBSET_IMAGE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,t) ((g:B->C) o (f:A->B))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B) (ideal_generated r qs') = ring_kernel(s,t) (g:B->C)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      lhand(concl th) = `ideal_generated s (IMAGE (f:A->B) qs')`)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ps ==> (f:A->B) x = ring_0 s` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_kernel(r,s) (f:A->B)` MP_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        lhand(concl th) = `ideal_generated r (ps:A->bool)`)) THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
      SIMP_TAC[ring_kernel; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN qs' ==> (g:B->C) ((f:A->B) x) = ring_0 t`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->B) x IN ring_kernel(s,t) (g:B->C)` MP_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        lhand(concl th) = `ideal_generated s (IMAGE (f:A->B) qs')`)) THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      SIMP_TAC[ring_kernel; IN_ELIM_THM]];
    ALL_TAC] THEN
  EXISTS_TAC `(ps:A->bool) UNION qs'` THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; ring_kernel; IN_ELIM_THM; o_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    (CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism(s,t) (g:B->C)`)];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->B) x IN IMAGE f (ideal_generated r qs')` MP_TAC THENL
   [ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `qs':A->bool`] IDEAL_GENERATED_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub r x y IN ideal_generated r (ps:A->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      lhand(concl th) = `ideal_generated r (ps:A->bool)`)) THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
     (ASSUME `ring_homomorphism(r,s) (f:A->B)`)] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x:A = ring_add r (ring_sub r x y) y` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_RULE `ring_add (r:A ring) (ring_sub r x y) y = x`];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  MP_TAC(ISPECL [`r:A ring`; `ps:A->bool`; `(ps:A->bool) UNION qs'`]
    IDEAL_GENERATED_MONO) THEN
  MP_TAC(ISPECL [`r:A ring`; `qs':A->bool`; `(ps:A->bool) UNION qs'`]
    IDEAL_GENERATED_MONO) THEN
  REWRITE_TAC[SUBSET_UNION] THEN ASM SET_TAC[]);;

let RING_IDEAL_COLON_ELEMENT = prove
 (`!r j x:A.
        ring_ideal r j /\ x IN ring_carrier r
        ==> ring_ideal r {a | a IN ring_carrier r /\ ring_mul r x a IN j}`,
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL; RING_MUL_RZERO;
               RING_MUL_RNEG; RING_ADD_LDISTRIB] THEN
  SUBGOAL_THEN
   `ring_mul r x (ring_mul r x' y) = ring_mul r x' (ring_mul r x y):A`
  SUBST1_TAC THENL
   [ASM_MESON_TAC[RING_MUL_ASSOC; RING_MUL_SYM]; ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Supplements: an abelian group as a module over the integers (zmodule) and *)
(* module isomorphisms as group isomorphisms.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An abelian group as a module over the integers.                           *)
(* ------------------------------------------------------------------------- *)

let zmodule = new_definition
 `zmodule (G:A group) = (G,\n x. group_zpow G x n)`;;

let ZMODULE = prove
 (`(!G:A group. FST(zmodule G) = G) /\
   (!G:A group. SND(zmodule G) = \n x. group_zpow G x n)`,
  REWRITE_TAC[zmodule]);;

let MODULE_ZMODULE = prove
 (`!G:A group. module integer_ring (zmodule G) <=> abelian_group G`,
  GEN_TAC THEN REWRITE_TAC[zmodule] THEN
  MESON_TAC[MODULE_INTEGER_RING_ZPOW; MODULE_IMP_ABELIAN_GROUP]);;

let MODULE_HOMOMORPHISM_ZMODULE = prove
 (`!G (H:B group) (f:A->B).
        module_homomorphism integer_ring (zmodule G,zmodule H) f <=>
        group_homomorphism (G,H) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zmodule; module_homomorphism] THEN
  SMT_TAC[GROUP_HOMOMORPHISM_ZPOW]);;

let MODULE_ISOMORPHISM_ZMODULE = prove
 (`!G (H:B group) (f:A->B).
        module_isomorphism integer_ring (zmodule G,zmodule H) f <=>
        group_isomorphism (G,H) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[zmodule] MODULE_HOMOMORPHISM_ZMODULE;
              zmodule; module_isomorphism] THEN
  MESON_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* A module isomorphism is a group isomorphism of the underlying groups.     *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f ==> group_isomorphism(FST M,FST N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_isomorphism; FST] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Restriction of scalars, semilinear maps, finite free modules,             *)
(* coordinatewise maps of free modules and isomorphic copies of modules.     *)
(*                                                                           *)
(* restrict_scalars h M = (FST M,\a. SND M (h a)) is the restriction of      *)
(* scalars of an s-module M along a ring homomorphism h from r to s;         *)
(* h-semilinear maps are the module homomorphisms into it.                   *)
(* finite_free_module r M says that M has a finite basis; its rank is        *)
(* module_dimension r M (see Library/linear_algebra.ml) and its standard     *)
(* model is free_module r {i | i < n}. free_module_map k h x = RESTRICTION k *)
(* (h o x) is the coordinatewise map of free modules along                   *)
(* h. Main results: MODULE_BASIS_RESTRICT_SCALARS (bases through a tower),   *)
(* FINITE_FREE_MODULE_EQ_ISOMORPHIC, MODULE_BASIS_MOD_IDEAL (a basis of M    *)
(* gives a basis of M/jM over r/j), FINITE_FREE_MODULE_PRODUCT_MODULE and    *)
(* ISOMORPHIC_COPY_OF_MODULE.                                                *)
(* ========================================================================= *)


(* ------------------------------------------------------------------------- *)
(* Restriction of scalars along a ring homomorphism h from r to s:           *)
(* restrict_scalars h M is the s-module M with a in r acting as h(a).        *)
(* Modules, submodules, homomorphisms and isomorphisms over s stay so over r *)
(* (the _GEN forms of MODULE_RESTRICT_SCALARS and its companions, which      *)
(* spell the structure out); the r-span lies inside the s-span and equals it *)
(* when h is onto (MODULE_SPAN_RESTRICT_SCALARS). Restriction along the      *)
(* identity does nothing, restrictions compose (RESTRICT_SCALARS_COMPOSE),   *)
(* and restricting ring_module s or an algebra module gives an algebra       *)
(* module.                                                                   *)
(* ------------------------------------------------------------------------- *)

let restrict_scalars = new_definition
 `restrict_scalars (h:A->C) (M:B group#(C->B->B)) = (FST M,\a. SND M (h a))`;;

let RESTRICT_SCALARS = prove
 (`!(h:A->C) (M:B group#(C->B->B)).
        FST(restrict_scalars h M) = FST M /\
        SND(restrict_scalars h M) = (\a. SND M (h a))`,
  REWRITE_TAC[restrict_scalars]);;

let RESTRICT_SCALARS_PAIR = prove
 (`!(h:A->C) (G:B group) (e:C->B->B).
        restrict_scalars h (G,e) = (G,\a. e (h a))`,
  REWRITE_TAC[restrict_scalars]);;

let RESTRICT_SCALARS_ID = prove
 (`(!M:B group#(A->B->B). restrict_scalars (\a. a) M = M) /\
   (!M:B group#(A->B->B). restrict_scalars I M = M)`,
  REWRITE_TAC[restrict_scalars; I_THM; ETA_AX]);;

let RESTRICT_SCALARS_COMPOSE = prove
 (`!(h:A->C) (k:C->D) (M:B group#(D->B->B)).
        restrict_scalars h (restrict_scalars k M) =
        restrict_scalars (k o h) M`,
  REWRITE_TAC[restrict_scalars; o_THM]);;

let RESTRICT_SCALARS_RING_MODULE = prove
 (`!(r:A ring) (s:C ring) (h:A->C).
        restrict_scalars h (ring_module s) = algebra_module (r,s) h`,
  REWRITE_TAC[restrict_scalars; ring_module; algebra_module; ETA_AX]);;

let RESTRICT_SCALARS_ALGEBRA_MODULE = prove
 (`!(r:A ring) (s:C ring) (t:D ring) (h:A->C) (k:C->D).
        restrict_scalars h (algebra_module (s,t) k) =
        algebra_module (r,t) (k o h)`,
  REWRITE_TAC[restrict_scalars; algebra_module; o_THM]);;

let MODULE_RESTRICT_SCALARS_GEN = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)).
        ring_homomorphism(r,s) h /\ module s M
        ==> module r (restrict_scalars h M)`,
  REWRITE_TAC[FORALL_PAIR_THM; RESTRICT_SCALARS_PAIR] THEN
  MESON_TAC[MODULE_RESTRICT_SCALARS]);;

let SUBMODULE_RESTRICT_SCALARS_GEN = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) n.
        ring_homomorphism(r,s) h /\ submodule s M n
        ==> submodule r (restrict_scalars h M) n`,
  REWRITE_TAC[FORALL_PAIR_THM; RESTRICT_SCALARS_PAIR] THEN
  MESON_TAC[SUBMODULE_RESTRICT_SCALARS]);;

let MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) (N:D group#(C->D->D)) f.
        ring_homomorphism(r,s) h /\ module_homomorphism s (M,N) f
        ==> module_homomorphism r
             (restrict_scalars h M,restrict_scalars h N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; RESTRICT_SCALARS_PAIR] THEN
  SMT_TAC[MODULE_HOMOMORPHISM_RESTRICT_SCALARS]);;

let MODULE_ISOMORPHISM_RESTRICT_SCALARS_GEN = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) (N:D group#(C->D->D)) f.
        ring_homomorphism(r,s) h /\ module_isomorphism s (M,N) f
        ==> module_isomorphism r
             (restrict_scalars h M,restrict_scalars h N) f`,
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; RESTRICT_SCALARS] THEN
  MESON_TAC[MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN]);;

let ISOMORPHIC_MODULE_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) (N:D group#(C->D->D)).
        ring_homomorphism(r,s) h /\ isomorphic_module s (M,N)
        ==> isomorphic_module r (restrict_scalars h M,restrict_scalars h N)`,
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  MESON_TAC[MODULE_ISOMORPHISM_RESTRICT_SCALARS_GEN]);;

let MODULE_SPAN_RESTRICT_SCALARS_SUBSET = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) t.
        ring_homomorphism(r,s) h /\ module s M
        ==> module_span r (restrict_scalars h M) t SUBSET module_span s M t`,
  REWRITE_TAC[FORALL_PAIR_THM; RESTRICT_SCALARS_PAIR] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:C ring` THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN]]);;

let MODULE_SPAN_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) t.
        ring_epimorphism(r,s) h
        ==> module_span r (restrict_scalars h M) t = module_span s M t`,
  REWRITE_TAC[restrict_scalars; MODULE_SPAN_RING_EPIMORPHISM]);;

let FINITELY_GENERATED_MODULE_RESTRICT_SCALARS_GEN = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)).
        ring_homomorphism(r,s) h /\
        finitely_generated_module r (algebra_module (r,s) h) /\
        module s M /\ finitely_generated_module s M
        ==> finitely_generated_module r (restrict_scalars h M)`,
  REWRITE_TAC[restrict_scalars; FINITELY_GENERATED_MODULE_RESTRICT_SCALARS]);;

(* ------------------------------------------------------------------------- *)
(* Semilinear maps. An h-semilinear map f from an r-module M to an s-module  *)
(* N, additive with f(a x) = h(a) f(x), is a module homomorphism from M to   *)
(* restrict_scalars h N (MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS);         *)
(* composites are semilinear along the composite                             *)
(* (MODULE_HOMOMORPHISM_RESTRICT_SCALARS_COMPOSE), and a ring homomorphism q *)
(* of algebras over a square of rings, q o h = h' o p on r, is p-semilinear  *)
(* between the algebra modules                                               *)
(* (MODULE_HOMOMORPHISM_ALGEBRA_MODULE_SEMILINEAR).                          *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS = prove
 (`!r (h:A->C) (M:B group#(A->B->B)) (N:D group#(C->D->D)) f.
        module_homomorphism r (M,restrict_scalars h N) f <=>
        group_homomorphism (FST M,FST N) f /\
        !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
              ==> f(SND M a x) = SND N (h a) (f x)`,
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; RESTRICT_SCALARS]);;

let MODULE_HOMOMORPHISM_RESTRICT_SCALARS_COMPOSE = prove
 (`!r s (h:A->C) (k:C->E) (M:B group#(A->B->B)) (N:D group#(C->D->D))
     (P:F group#(E->F->F)) f g.
        ring_homomorphism(r,s) h /\
        module_homomorphism r (M,restrict_scalars h N) f /\
        module_homomorphism s (N,restrict_scalars k P) g
        ==> module_homomorphism r (M,restrict_scalars (k o h) P) (g o f)`,
  REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS; o_THM] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; group_homomorphism; SUBSET;
                FUN_IN_IMAGE]);;

let MODULE_HOMOMORPHISM_ALGEBRA_MODULE_SEMILINEAR = prove
 (`!r s (r':K ring) s' (h:A->C) (h':K->L) (p:A->K) (q:C->L).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,s') q /\
        (!a. a IN ring_carrier r ==> q(h a) = h'(p a))
        ==> module_homomorphism r
             (algebra_module (r,s) h,
              restrict_scalars p (algebra_module (r',s') h')) q`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS; ALGEBRA_MODULE] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_MUL th) o lhand o snd)) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Bases through a tower. If c is a finite basis of s over r (via h) and b a *)
(* finite basis of the s-module M, the products x y for x in c and y in b    *)
(* form a basis of restrict_scalars h M over r, and (x,y) |-> x y is         *)
(* injective on c x b (MODULE_BASIS_RESTRICT_SCALARS). The spanning half     *)
(* needs neither finiteness nor independence                                 *)
(* (MODULE_SPAN_RESTRICT_SCALARS_PRODUCT, the argument of                    *)
(* FINITELY_GENERATED_MODULE_RESTRICT_SCALARS); independence comes from the  *)
(* coefficients of a double sum (RESTRICT_SCALARS_BASIS_COEFFICIENTS).       *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_RESTRICT_SCALARS_PRODUCT = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) b c.
        ring_homomorphism(r,s) h /\ module s M /\
        b SUBSET ring_carrier s /\
        module_span r (algebra_module (r,s) h) b = ring_carrier s /\
        c SUBSET group_carrier(FST M) /\
        module_span s M c = group_carrier(FST M)
        ==> module_span r (restrict_scalars h M)
             {SND M x y | x IN b /\ y IN c} =
            group_carrier(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; RESTRICT_SCALARS_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`;
    `b:B->bool`; `c:C->bool`] THEN
  REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (r:A ring) (G:C group,\a. (e:B->C->C) ((h:A->B) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = module_span (r:A ring) (G:C group,\a. (e:B->C->C) ((h:A->B) a))
          {e x y | x IN b /\ y IN c}` THEN
  SUBGOAL_THEN `submodule (r:A ring) (G:C group,\a. (e:B->C->C) ((h:A->B) a)) S`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:C group`; `\a. (e:B->C->C) ((h:A->B) a)`;
                 `S:C->bool`] SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y. x IN ring_carrier s /\ y IN c ==> (e:B->C->C) x y IN S`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_carrier s SUBSET
      {x | x IN ring_carrier s /\ !y. y IN c ==> (e:B->C->C) x y IN S}`
    MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) &&
                       rand(concl th) = `ring_carrier(s:B ring)`)) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP; SUBSET;
                  IN_ELIM_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE
       [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
      MODULE_NORM_TAC[];
      REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET; IN_INTER; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
      MP_TAC(ISPECL [`r:A ring`; `G:C group`; `\a. (e:B->C->C) ((h:A->B) a)`;
                     `{(e:B->C->C) x y | x IN b /\ y IN c}`]
                    MODULE_SPAN_SUPERSET_GEN) THEN
      REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`] MODULE_SMUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x z. x IN ring_carrier s /\ z IN S ==> (e:B->C->C) x z IN S`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!x. x IN ring_carrier s
          ==> S SUBSET {z | z IN group_carrier G /\ (e:B->C->C) x z IN S}`
    MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) && rand(concl th) = `S:C->bool`)) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE
       [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
      MODULE_NORM_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `z:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier s /\ (y:C) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(b:B->bool) SUBSET ring_carrier s`;
      UNDISCH_TAC `(c:C->bool) SUBSET group_carrier G`] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B->C->C) x (e u y) = e (ring_mul s x u) y` SUBST1_TAC THENL
   [MODULE_NORM_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `c:C->bool`)) (concl th) && is_forall(concl th))) THEN
    ASM_SIMP_TAC[RING_MUL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier G SUBSET (S:C->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
      check (fun th ->
      is_eq(concl th) && rand(concl th) = `group_carrier(G:C group)` &&
      can (find_term ((=) `c:C->bool`)) (concl th))) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[submodule] THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `\a. (e:B->C->C) ((h:A->B) a)`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `y:C` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:C) = (e:B->C->C) (ring_1 s) y` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MODULE_NORM_TAC[];
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          can (find_term ((=) `c:C->bool`)) (concl th) &&
          is_forall(concl th))) THEN
        ASM_REWRITE_TAC[RING_1]]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET]);;

let RESTRICT_SCALARS_BASIS_COEFFICIENTS = prove
 (`!r s (h:A->C) G (e:C->B->B) c b d.
        ring_homomorphism(r,s) h /\ module s (G,e) /\
        module_basis r (algebra_module (r,s) h) c /\ FINITE c /\
        module_basis s (G,e) b /\ FINITE b /\
        (!x y. x IN c /\ y IN b ==> d x y IN ring_carrier r) /\
        group_sum G b (\y. group_sum G c (\x. e (h (d x y)) (e x y))) =
        group_id G
        ==> !x y. x IN c /\ y IN b ==> d x y = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_module]) THEN
  SUBGOAL_THEN `(c:C->bool) SUBSET ring_carrier s /\
                (b:B->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET;
                  RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN
   `!x y. (x:C) IN c /\ (y:B) IN b ==> (h:A->C) (d x y) IN ring_carrier s`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN b
        ==> group_sum G c (\x. (e:C->B->B) ((h:A->C) (d x y)) (e x y)) =
            e (ring_sum s c (\x. ring_mul s (h (d x y)) x)) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) MODULE_RING_SUM_SMUL o rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(h:A->C) (d (x:C) (y:B)) IN ring_carrier s /\ x IN ring_carrier s /\
      y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. (y:B) IN b
        ==> ring_sum s c (\x:C. ring_mul s ((h:A->C) ((d:C->B->A) x y)) x) =
            ring_0 s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`b:B->bool`;
      `\y:B. ring_sum (s:C ring) c
               (\x:C. ring_mul s ((h:A->C) ((d:C->B->A) x y)) x)`] o
     CONJUNCT2 o CONJUNCT1 o REWRITE_RULE[module_basis; module_independent] o
     check (fun th -> rand(concl th) = `b:B->bool`)) THEN
    REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUM] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`c:C->bool`; `\x:C. (d:C->B->A) x y`] o
    CONJUNCT2 o CONJUNCT1 o REWRITE_RULE[module_basis; module_independent] o
    check (fun th -> rand(concl th) = `c:C->bool`)) THEN
  REWRITE_TAC[SUBSET_REFL] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP]);;

let MODULE_BASIS_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) c b.
        ring_homomorphism(r,s) h /\ module s M /\
        module_basis r (algebra_module (r,s) h) c /\ FINITE c /\
        module_basis s M b /\ FINITE b
        ==> module_basis r (restrict_scalars h M)
             {SND M x y | x IN c /\ y IN b} /\
            (!x y x' y'. x IN c /\ y IN b /\ x' IN c /\ y' IN b /\
                         SND M x y = SND M x' y'
                         ==> x = x' /\ y = y')`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
                       `e:C->B->B`; `c:C->bool`; `b:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(c:C->bool) SUBSET ring_carrier s /\
                (b:B->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_module]) THEN
    ASM_SMT_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET;
                  RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN c /\ y IN b ==> (e:C->B->B) x y IN group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RESTRICT_SCALARS_PAIR; module_basis; module_independent];
    ALL_TAC] THENL
   [CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                     `(G:B group,e:C->B->B)`; `c:C->bool`; `b:B->bool`]
        MODULE_SPAN_RESTRICT_SCALARS_PRODUCT) THEN
      REWRITE_TAC[FST; SND; RESTRICT_SCALARS_PAIR] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[module_basis; algebra_module;
                                  RING_ADDITIVE_GROUP]) THEN
      ASM_REWRITE_TAC[algebra_module]] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:B->bool`; `d:B->A`] THEN
    REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`X:B->C`; `Y:B->B`] THEN DISCH_TAC THEN
    DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
      `e:C->B->B`; `c:C->bool`; `b:B->bool`;
      `\x y. if (y,x) IN IMAGE (\z. (Y:B->B) z,(X:B->C) z) t
             then (d:B->A) (e x y) else ring_0 r`]
      RESTRICT_SCALARS_BASIS_COEFFICIENTS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `(y:B,x:C) IN IMAGE (\z. (Y:B->B) z,(X:B->C) z) t` THEN
        REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN ASM_SMT_TAC[];
        ALL_TAC];
      DISCH_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(X:B->C) z`; `(Y:B->B) z`]) THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `((Y:B->B) z,(X:B->C) z) IN IMAGE (\z. Y z,X z) t`
        (fun th -> REWRITE_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[]] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
    MP_TAC(ISPECL [`G:B group`; `b:B->bool`; `\y:B. (c:C->bool)`;
      `\y x. (e:C->B->B) ((h:A->C)
         (if (y,x) IN IMAGE (\z. (Y:B->B) z,(X:B->C) z) t
          then (d:B->A) (e x y) else ring_0 r)) (e x y)`]
      ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`y:B`; `x:C`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL
        (ASSUME `module (s:C ring) (G:B group,e:C->B->B)`)) THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(y:B,x:C) IN IMAGE (\z. (Y:B->B) z,(X:B->C) z) t` THEN
      REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN ASM_SMT_TAC[];
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G (IMAGE (\z. (Y:B->B) z,(X:B->C) z) t)
       (\(i,j). (e:C->B->B) ((h:A->C)
          (if (i,j) IN IMAGE (\z. Y z,X z) t then (d:B->A) (e j i)
           else ring_0 r)) (e j i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
        REWRITE_TAC[FORALL_PAIR_THM] THEN
        MAP_EVERY X_GEN_TAC [`i:B`; `j:C`] THEN
        CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
        REWRITE_TAC[IN_ELIM_PAIR_THM] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
        MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
          (ASSUME `module (s:C ring) (G:B group,e:C->B->B)`)) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
      (fun th -> rand(concl th) = `group_id(G:B group)` &&
                 can (find_term ((=) `t:B->bool`)) (concl th))) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    SUBGOAL_THEN `((Y:B->B) z,(X:B->C) z) IN IMAGE (\z. Y z,X z) t`
      (fun th -> REWRITE_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:B`; `x':C`; `y':B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:C) IN ring_carrier s /\ (x':C) IN ring_carrier s /\
                (y:B) IN group_carrier G /\ (y':B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `trivial_ring(s:C ring)` THENL
   [SUBGOAL_THEN `!z:B. z IN group_carrier G ==> z = group_id G` MP_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(e:C->B->B) (ring_1 s) z` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL
          (ASSUME `module (s:C ring) (G:B group,e:C->B->B)`)) THEN
        ASM_REWRITE_TAC[];
        RULE_ASSUM_TAC(REWRITE_RULE[TRIVIAL_RING_10]) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
          (ASSUME `module (s:C ring) (G:B group,e:C->B->B)`)) THEN
        ASM_REWRITE_TAC[]];
      RULE_ASSUM_TAC(REWRITE_RULE[trivial_ring]) THEN
      ASM_SMT_TAC[IN_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~trivial_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_FROM_TRIVIAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) = y'` SUBST_ALL_TAC THENL
   [ASM_CASES_TAC `(y:B) = y'` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x:C = ring_0 s` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL
       [`{y:B,y'}`; `\z:B. if z = y then (x:C) else ring_neg s x'`] o
       CONJUNCT2 o CONJUNCT1 o REWRITE_RULE[module_basis; module_independent] o
       check (fun th -> rand(concl th) = `b:B->bool`)) THEN
      ANTS_TAC THENL
       [ALL_TAC;
        DISCH_THEN(MP_TAC o SPEC `y:B`) THEN REWRITE_TAC[IN_INSERT]] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[FINITE_INSERT; FINITE_SING];
        ASM SET_TAC[];
        REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_NEG];
        ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FINITE_SING;
                   GROUP_SUM_SING; IN_SING] THEN
      MODULE_ASM_SIMP_TAC[RING_NEG; GROUP_MUL_RINV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
                   `c:C->bool`] MODULE_INDEPENDENT_NONZERO) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->C)) c` THEN
      REWRITE_TAC[algebra_module; module_basis] THEN SIMP_TAC[];
      UNDISCH_TAC `(x:C) IN c` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`{y':B}`; `\z:B. ring_sub s (x:C) x'`] o
    CONJUNCT2 o CONJUNCT1 o REWRITE_RULE[module_basis; module_independent] o
    check (fun th -> rand(concl th) = `b:B->bool`)) THEN
  ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; IN_SING; RING_SUB; GROUP_SUM_SING;
               RING_SUB_EQ_0] THEN
  ANTS_TAC THENL [MODULE_ASM_SIMP_TAC[GROUP_DIV_REFL; RING_SUB]; MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finite free modules. finite_free_module r M means that M has a finite     *)
(* basis. Free modules on finite sets, r itself and trivial modules are      *)
(* finite free, the property passes along isomorphisms, and a module is      *)
(* finite free exactly when it is isomorphic to free_module r {i | i < n}    *)
(* for some n (FINITE_FREE_MODULE_EQ_ISOMORPHIC). Free modules on finite     *)
(* sets of the same size are isomorphic (ISOMORPHIC_FREE_MODULE_CARD) and    *)
(* r^m x r^n is r^(m+n) (ISOMORPHIC_FREE_MODULE_PROD_MODULE), so finite      *)
(* products of finite free modules are finite free. For an ideal j the       *)
(* images of a finite basis of M form a basis of M/jM over r/j, injectively  *)
(* when j is proper (MODULE_BASIS_MOD_IDEAL), since the elements of jM have  *)
(* coordinates in j (MODULE_IDEAL_PRODUCT_BASIS_COEFFICIENTS). A finite free *)
(* module over a finite free algebra is finite free over the base            *)
(* (FINITE_FREE_MODULE_RESTRICT_SCALARS).                                    *)
(* ------------------------------------------------------------------------- *)

let finite_free_module = new_definition
 `finite_free_module (r:A ring) (M:B group#(A->B->B)) <=>
        ?b. FINITE b /\ module_basis r M b`;;

let FINITE_FREE_MODULE_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k ==> finite_free_module r (free_module r k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_free_module] THEN
  EXISTS_TAC `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; MODULE_BASIS_FREE_MODULE]);;

let FINITE_FREE_MODULE_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\ isomorphic_module r (M,N) /\
        finite_free_module r M
        ==> finite_free_module r N`,
  REWRITE_TAC[finite_free_module; ISOMORPHIC_MODULE_GEN] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `IMAGE (f:B->C) b` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  ASM_MESON_TAC[MODULE_BASIS_ISOMORPHIC_IMAGE_GEN]);;

let FINITE_FREE_MODULE_IMP_FINITELY_GENERATED = prove
 (`!r (M:B group#(A->B->B)).
        finite_free_module r M ==> finitely_generated_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM; finite_free_module; finitely_generated_module;
              module_basis] THEN
  MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]);;

let FINITE_FREE_MODULE_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ trivial_group(FST M) ==> finite_free_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; finite_free_module] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN EXISTS_TAC `{}:B->bool` THEN
  REWRITE_TAC[FINITE_EMPTY; module_basis; MODULE_INDEPENDENT_EMPTY] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [trivial_group]) THEN
  REWRITE_TAC[SING_SUBSET] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `{}:B->bool`]
    SUBMODULE_MODULE_SPAN) THEN
  ASM_SIMP_TAC[submodule; subgroup_of]);;

let FINITE_FREE_MODULE_RING_MODULE = prove
 (`!r:A ring. finite_free_module r (ring_module r)`,
  GEN_TAC THEN MATCH_MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) {one}`]
    FINITE_FREE_MODULE_ISOMORPHIC) THEN
  SIMP_TAC[MODULE_FREE_MODULE; MODULE_RING_MODULE; FINITE_SING;
           FINITE_FREE_MODULE_FREE_MODULE] THEN
  MP_TAC(ISPECL [`r:A ring`; `one`; `\i:1. ring_module (r:A ring)`]
    ISOMORPHIC_SUM_MODULE_SING) THEN
  REWRITE_TAC[free_module]);;

let ISOMORPHIC_FREE_MODULE_CARD = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool).
        FINITE k /\ FINITE l /\ CARD k = CARD l
        ==> isomorphic_module r (free_module r k,free_module r l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K->bool`; `l:L->bool`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:K->L`; `g:L->K`] THEN STRIP_TAC THEN
  REWRITE_TAC[free_module] THEN
  MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
  MAP_EVERY EXISTS_TAC [`f:K->L`; `g:L->K`] THEN
  ASM_REWRITE_TAC[ISOMORPHIC_MODULE_REFL]);;

let FINITE_FREE_MODULE_EQ_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (finite_free_module r M <=>
             ?n. isomorphic_module r (free_module r {i:num | i < n},M))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[finite_free_module; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `b:B->bool` THEN STRIP_TAC THEN
    EXISTS_TAC `CARD(b:B->bool)` THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `free_module (r:A ring) {i:num | i < CARD(b:B->bool)}`;
      `free_module (r:A ring) (b:B->bool)`] ISOMORPHIC_MODULE_TRANS) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISOMORPHIC_FREE_MODULE_CARD THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
      MATCH_MP_TAC ISOMORPHIC_MODULE_FREE_MODULE_BASIS THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) {i:num | i < n}`]
      FINITE_FREE_MODULE_ISOMORPHIC) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_FREE_MODULE_FREE_MODULE;
                 FINITE_NUMSEG_LT]]);;

let ISOMORPHIC_FREE_MODULE_PROD_MODULE = prove
 (`!(r:A ring) m n.
        isomorphic_module r
         (free_module r {i:num | i < m + n},
          prod_module (free_module r {i:num | i < m})
                      (free_module r {i:num | i < n}))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{i:num | i < m + n} =
    {i:num | i < m} UNION IMAGE (\i. m + i) {i:num | i < n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:num` THEN ASM_CASES_TAC `(x:num) < m` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_ARITH_TAC;
      EQ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `x - m:num` THEN ASM_ARITH_TAC;
        STRIP_TAC THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `free_module (r:A ring)
       ({i:num | i < m} UNION IMAGE (\i. m + i) {i:num | i < n})`;
    `prod_module (free_module (r:A ring) {i:num | i < m})
                 (free_module r (IMAGE (\i. m + i) {i:num | i < n}))`]
   ISOMORPHIC_MODULE_TRANS) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[free_module] THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_DISJOINT_UNION THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    ARITH_TAC;
    MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULE THEN
    REWRITE_TAC[ISOMORPHIC_MODULE_REFL] THEN
    MATCH_MP_TAC ISOMORPHIC_FREE_MODULE_CARD THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC]);;

let FINITE_FREE_MODULE_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        finite_free_module r M /\ finite_free_module r N
        ==> finite_free_module r (prod_module M N)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `module r (M:B group#(A->B->B))` THEN
  ASM_CASES_TAC `module r (N:C group#(A->C->C))` THEN
  ASM_SIMP_TAC[FINITE_FREE_MODULE_EQ_ISOMORPHIC; MODULE_PROD_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) (X_CHOOSE_TAC `n:num`)) THEN
  EXISTS_TAC `m + n:num` THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) {i:num | i < m + n}`;
    `prod_module (free_module (r:A ring) {i:num | i < m})
                 (free_module r {i:num | i < n})`] ISOMORPHIC_MODULE_TRANS) THEN
  REWRITE_TAC[ISOMORPHIC_FREE_MODULE_PROD_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULE THEN ASM_REWRITE_TAC[]);;

let FINITE_FREE_MODULE_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\
        (!i. i IN k ==> module r (M i) /\ finite_free_module r (M i))
        ==> finite_free_module r (product_module k M)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [X_GEN_TAC `M:K->B group#(A->B->B)` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_FREE_MODULE_TRIVIAL THEN
    ASM_SIMP_TAC[MODULE_PRODUCT_MODULE; NOT_IN_EMPTY] THEN
    REWRITE_TAC[product_module; TRIVIAL_PRODUCT_GROUP; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `k:K->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `M:K->B group#(A->B->B)` THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `prod_module ((M:K->B group#(A->B->B)) a) (product_module k M)`]
   FINITE_FREE_MODULE_ISOMORPHIC) THEN
  SUBGOAL_THEN
   `module r (product_module (a INSERT k) (M:K->B group#(A->B->B))) /\
    module r (product_module k (M:K->B group#(A->B->B)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
    ASM_SIMP_TAC[FORALL_IN_INSERT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE; FINITE_FREE_MODULE_PROD_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE; ISOMORPHIC_PRODUCT_MODULE_INSERT]);;

let MODULE_IDEAL_PRODUCT_BASIS_COEFFICIENTS = prove
 (`!r (M:B group#(A->B->B)) j b t a.
        module r M /\ ring_ideal r j /\ module_basis r M b /\ FINITE b /\
        t SUBSET b /\ (!x. x IN t ==> a x IN ring_carrier r) /\
        group_sum (FST M) t (\x. SND M (a x) x) IN
        module_ideal_product r M j (group_carrier(FST M))
        ==> !x. x IN t ==> a x IN j`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                       `b:B->bool`; `t:B->bool`; `a:B->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ABBREV_TAC `ph = \c:B->A. group_sum G b (\x. (e:A->B->B) (c x) x)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
                 `(G:B group,e:A->B->B)`; `ph:(B->A)->B`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:B->B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,e) j (group_carrier G) SUBSET
    {y | y IN group_carrier G /\
         (ps:B->B->A) y IN {c | c IN group_carrier(FST(free_module r b)) /\
                                !i. i IN b ==> c i IN j}}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
               `FST(free_module (r:A ring) (b:B->bool))`;
               `SND(free_module (r:A ring) (b:B->bool))`; `ps:B->B->A`;
               `{c | c IN group_carrier(FST(free_module r b)) /\
                     !i. i IN b ==> (c:B->A) i IN j}`]
        SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBMODULE_FREE_MODULE_COORDINATES] THEN
      ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; FST;
      SND; group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL];
      MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:B->bool)`]
        MODULE_SMUL_GEN) THEN
      REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN SIMP_TAC[RESTRICTION] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SMT_TAC[FREE_MODULE_COORDINATE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `c0 = RESTRICTION b (\x:B. if x IN t then (a:B->A) x else ring_0 r)` THEN
  SUBGOAL_THEN `(c0:B->A) IN group_carrier(FST(free_module r b))`
  ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ph:(B->A)->B) c0 = group_sum G t (\x. (e:A->B->B) (a x) x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G b (\x. (e:A->B->B) (if x IN t then a x else ring_0 r) x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN EXPAND_TAC "c0" THEN
      SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G t (\x. (e:A->B->B) (if x IN t then a x else ring_0 r) x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[MODULE_0_SMUL; SUBSET];
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `module_ideal_product r (G,e) j (group_carrier G) SUBSET
    {y | y IN group_carrier G /\
         (ps:B->B->A) y IN
         {c | c IN group_carrier (FST (free_module r b)) /\
              (!i. i IN b ==> c i IN j)}}` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `(ph:(B->A)->B) c0`) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT2) THEN EXPAND_TAC "c0" THEN
  SUBGOAL_THEN `(x:B) IN b` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_SIMP_TAC[RESTRICTION]]);;

let MODULE_BASIS_MOD_IDEAL = prove
 (`!r (M:B group#(A->B->B)) j b.
        module r M /\ ring_ideal r j /\ module_basis r M b /\ FINITE b
        ==> module_basis (quotient_ring r j) (module_mod_ideal r M j)
             (IMAGE (right_coset (FST M)
                      (module_ideal_product r M j (group_carrier(FST M)))) b) /\
            (proper_ideal r j
             ==> !x y. x IN b /\ y IN b /\
                       right_coset (FST M)
                        (module_ideal_product r M j (group_carrier(FST M))) x =
                       right_coset (FST M)
                        (module_ideal_product r M j (group_carrier(FST M))) y
                       ==> x = y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                       `b:B->bool`] THEN
  STRIP_TAC THEN
  ABBREV_TAC `n = module_ideal_product r (G,e:A->B->B) j (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G,e:A->B->B) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FST(module_mod_ideal r (G,e:A->B->B) j) = quotient_group G n`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[module_mod_ideal]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[PROPER_IDEAL] THEN STRIP_TAC] THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[module_basis; module_independent] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC];
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                     `b:B->bool`] MODULE_MOD_IDEAL_SPAN) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[module_basis]) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[group_setmul] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[GROUP_MUL; subgroup_of; SUBSET];
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        MAP_EVERY EXISTS_TAC [`x:B`; `group_id G:B`] THEN
        ASM_SMT_TAC[GROUP_MUL_RID; subgroup_of]]] THEN
    MAP_EVERY X_GEN_TAC [`t:(B->bool)->bool`; `c:(B->bool)->(A->bool)`] THEN
    REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `X:(B->bool)->B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `a:(B->bool)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. z IN t
          ==> SND (module_mod_ideal r (G,e) j) ((c:(B->bool)->(A->bool)) z) z =
              right_coset G n ((e:A->B->B) (a z) ((X:(B->bool)->B) z))`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(a:(B->bool)->A) z IN ring_carrier r /\
        (c:(B->bool)->(A->bool)) z = ring_coset r j (a z) /\
        z = right_coset G n ((X:(B->bool)->B) z) /\ X z IN b`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      FIRST_ASSUM(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                     `(a:(B->bool)->A) z`; `(X:(B->bool)->B) z`]
        MODULE_MOD_IDEAL_ACTION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum (quotient_group G n) t
       (\x. SND (module_mod_ideal r (G,e) j)
                ((c:(B->bool)->(A->bool)) x) x) =
      right_coset G n
       (group_sum G t (\z. (e:A->B->B) (a z) ((X:(B->bool)->B) z)))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `group_sum (quotient_group G n) t
         (\z. right_coset G n ((e:A->B->B) (a z) ((X:(B->bool)->B) z)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:B group`; `quotient_group G (n:B->bool)`;
                     `right_coset G (n:B->bool)`; `t:(B->bool)->bool`;
                     `\z. (e:A->B->B) (a z) ((X:(B->bool)->B) z)`]
        GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; GROUP_HOMOMORPHISM_RIGHT_COSET;
                   FINITE_RESTRICT; o_DEF] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SMT_TAC[MODULE_SMUL; SUBSET];
        DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; GROUP_SUM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_sum G t (\z. (e:A->B->B) (a z) ((X:(B->bool)->B) z)) =
      group_sum G (IMAGE X t)
       (\x. e ((a:(B->bool)->A) (right_coset G n x)) x)`
    ASSUME_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[o_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`;
      `b:B->bool`; `IMAGE (X:(B->bool)->B) t`;
      `\x. (a:(B->bool)->A) (right_coset G n x)`]
      MODULE_IDEAL_PRODUCT_BASIS_COEFFICIENTS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    X_GEN_TAC `z:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `(a:(B->bool)->A) z`]
      RING_COSET_EQ_IDEAL) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `x:B = y` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_div G x (y:B) IN n` ASSUME_TAC THENL
     [ASM_MESON_TAC[RIGHT_COSET_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G {x,y}
       (\z. (e:A->B->B) (if z = x then ring_1 r else ring_neg r (ring_1 r))
                        z) =
      group_div G x y`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FINITE_SING;
                   GROUP_SUM_SING; IN_SING] THEN
      MODULE_ASM_SIMP_TAC[RING_1; RING_NEG; group_div];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[FST; SND] (ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
      `j:A->bool`; `b:B->bool`; `{x:B,y}`;
      `\z:B. if z = x then ring_1 r else ring_neg r (ring_1 r:A)`]
      MODULE_IDEAL_PRODUCT_BASIS_COEFFICIENTS)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN SIMP_TAC[RING_1; RING_NEG];
      DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[IN_INSERT]]]);;

let FINITE_FREE_MODULE_MOD_IDEAL = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ ring_ideal r j /\ finite_free_module r M
        ==> finite_free_module (quotient_ring r j) (module_mod_ideal r M j)`,
  REWRITE_TAC[finite_free_module] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `IMAGE (right_coset (FST(M:B group#(A->B->B)))
            (module_ideal_product (r:A ring) M j (group_carrier(FST M))))
          (b:B->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `j:A->bool`; `b:B->bool`]
    MODULE_BASIS_MOD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let FINITE_FREE_MODULE_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)).
        ring_homomorphism(r,s) h /\ module s M /\
        finite_free_module r (algebra_module (r,s) h) /\
        finite_free_module s M
        ==> finite_free_module r (restrict_scalars h M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_free_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC)
                     (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `{SND (M:B group#(C->B->B)) x y | (x:C) IN c /\ (y:B) IN b}` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`SND(M:B group#(C->B->B))`; `c:C->bool`;
                   `\x:C. (b:B->bool)`] FINITE_PRODUCT_DEPENDENT) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(C->B->B)`;
                   `c:C->bool`; `b:B->bool`] MODULE_BASIS_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* ------------------------------------------------------------------------- *)
(* Coordinatewise maps of free modules. free_module_map k h x = RESTRICTION  *)
(* k (h o x) applies h to each coordinate. Along a ring homomorphism it is   *)
(* an h-semilinear map from free_module r k to free_module s k               *)
(* (MODULE_HOMOMORPHISM_FREE_MODULE_MAP; it is the map of                    *)
(* MODULE_HOMOMORPHISM_FREE_MODULE_REDUCE), it sends basis vectors to basis  *)
(* vectors (FREE_MODULE_MAP_BASIS), and it respects identities and           *)
(* composition.                                                              *)
(* ------------------------------------------------------------------------- *)

let free_module_map = new_definition
 `free_module_map (k:K->bool) (h:A->B) (x:K->A) = RESTRICTION k (h o x)`;;

let FREE_MODULE_MAP = prove
 (`!(k:K->bool) (h:A->B) x.
        EXTENSIONAL k (free_module_map k h x) /\
        !i. i IN k ==> free_module_map k h x i = h(x i)`,
  REWRITE_TAC[free_module_map; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION; o_THM]);;

let MODULE_HOMOMORPHISM_FREE_MODULE_MAP = prove
 (`!r s (h:A->B) (k:K->bool).
        ring_homomorphism(r,s) h
        ==> module_homomorphism r
             (free_module r k,restrict_scalars h (free_module s k))
             (free_module_map k h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[restrict_scalars] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `k:K->bool`]
    MODULE_HOMOMORPHISM_FREE_MODULE_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; free_module_map; o_DEF]);;

let FREE_MODULE_MAP_IN_CARRIER = prove
 (`!r s (h:A->B) (k:K->bool) x.
        ring_homomorphism(r,s) h /\
        x IN group_carrier(FST(free_module r k))
        ==> free_module_map k h x IN group_carrier(FST(free_module s k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:K->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_FREE_MODULE_MAP) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let FREE_MODULE_MAP_ID = prove
 (`!(r:A ring) (k:K->bool) x.
        x IN group_carrier(FST(free_module r k))
        ==> free_module_map k (\a. a) x = x /\ free_module_map k I x = x`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; free_module_map] THEN
  REWRITE_TAC[I_O_ID; RESTRICTION_FIXPOINT; IN] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN SIMP_TAC[RESTRICTION_FIXPOINT; IN]);;

let FREE_MODULE_MAP_COMPOSE = prove
 (`!(k:K->bool) (h:A->B) (g:B->C) x.
        free_module_map k (g o h) x =
        free_module_map k g (free_module_map k h x)`,
  REWRITE_TAC[free_module_map; FUN_EQ_THM; RESTRICTION; o_THM] THEN
  MESON_TAC[]);;

let FREE_MODULE_MAP_BASIS = prove
 (`!r s (h:A->B) (k:K->bool) i.
        ring_homomorphism(r,s) h
        ==> free_module_map k h (free_module_basis r k i) =
            free_module_basis s k i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[free_module_map; free_module_basis; FUN_EQ_THM; RESTRICTION;
              o_THM] THEN
  X_GEN_TAC `j:K` THEN ASM_CASES_TAC `(j:K) IN k` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphic copies. An injective map on the carrier carries a module       *)
(* structure to an isomorphic module on its image                            *)
(* (ISOMORPHIC_TRANSPORT_OF_MODULE), so a module has an isomorphic copy on   *)
(* any set of the same cardinality, at any type (ISOMORPHIC_COPY_OF_MODULE,  *)
(* as ISOMORPHIC_COPY_OF_GROUP and ISOMORPHIC_COPY_OF_RING).                 *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_TRANSPORT_OF_MODULE = prove
 (`!(f:B->C) r (M:B group#(A->B->B)).
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
               f x = f y ==> x = y)
        ==> ?N. module_isomorphism r (M,N) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INJECTIVE_ON_LEFT_INVERSE; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `g:C->B` THEN DISCH_TAC THEN
  ABBREV_TAC `s = IMAGE (f:B->C) (group_carrier(FST(M:B group#(A->B->B))))` THEN
  MP_TAC(ISPECL
   [`f:B->C`; `g:C->B`; `FST(M:B group#(A->B->B))`; `s:C->bool`;
    `(f:B->C) (group_id(FST(M:B group#(A->B->B))))`;
    `\x. (f:B->C) (group_inv (FST(M:B group#(A->B->B))) ((g:C->B) x))`;
    `\x y. (f:B->C) (group_mul (FST(M:B group#(A->B->B))) ((g:C->B) x)
                                                         (g y))`]
   CREATE_ISOMORPHIC_COPY_OF_GROUP) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; GROUP_ID];
    ALL_TAC] THEN
  ABBREV_TAC
   `H = group(s:C->bool,
              (f:B->C) (group_id(FST(M:B group#(A->B->B)))),
              (\x. f (group_inv (FST M) ((g:C->B) x))),
              (\x y. f (group_mul (FST M) (g x) (g y))))` THEN
  STRIP_TAC THEN
  EXISTS_TAC `(H:C group,
               \a y. (f:B->C) (SND(M:B group#(A->B->B)) a ((g:C->B) y)))` THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN; FST; SND] THEN
  ASM_SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM;
                GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let ISOMORPHIC_COPY_OF_MODULE = prove
 (`!r (M:B group#(A->B->B)) (s:C->bool).
        (?N. group_carrier(FST N) = s /\ isomorphic_module r (M,N)) <=>
        group_carrier(FST M) =_c s`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[ISOMORPHIC_MODULE_GEN; MODULE_ISOMORPHISM_GEN] THEN
    MESON_TAC[ISOMORPHIC_GROUP_CARD_EQ; isomorphic_group];
    REWRITE_TAC[EQ_C_BIJECTIONS; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`f:B->C`; `g:C->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B->C`; `r:A ring`; `M:B group#(A->B->B)`]
    ISOMORPHIC_TRANSPORT_OF_MODULE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:C group#(A->C->C)` THEN
  DISCH_TAC THEN REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [MODULE_ISOMORPHISM_GEN]) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM SET_TAC[]);;

(* ========================================================================= *)
(* Supplements. Forms of earlier theorems for a module M that is not         *)
(* given as a pair (G,e), the kernel criterion for module monomorphisms,     *)
(* the inverse of a module homomorphism, scalar multiples of a fixed         *)
(* element as a homomorphism from the ring, and the elements of the span     *)
(* of a family as sums over the whole family.                                *)
(* ========================================================================= *)

let MODULE_IMP_ABELIAN_GROUP_GEN = prove
 (`!r (M:B group#(A->B->B)). module r M ==> abelian_group(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_IMP_ABELIAN_GROUP]);;

let MODULE_EPIMORPHISM_IMP_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_epimorphism r (M,N) f ==> module_homomorphism r (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_epimorphism] THEN SIMP_TAC[]);;

let MODULE_MONOMORPHISM_ALT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_monomorphism r (M,N) f <=>
        module_homomorphism r (M,N) f /\
        !x. x IN group_carrier(FST M) /\ f x = group_id(FST N)
            ==> x = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_monomorphism; FST] THEN
  SMT_TAC[GROUP_MONOMORPHISM_ALT;
            MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

let SUBMODULE_GROUP_KERNEL_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\ module_homomorphism r (M,N) f
        ==> submodule r M (group_kernel (FST M,FST N) f)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MESON_TAC[SUBMODULE_GROUP_KERNEL]);;

let SUBMODULE_GROUP_IMAGE_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\ module_homomorphism r (M,N) f
        ==> submodule r N (group_image (FST M,FST N) f)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MESON_TAC[SUBMODULE_GROUP_IMAGE]);;

let MODULE_SPAN_MINIMAL_GEN = prove
 (`!r (M:B group#(A->B->B)) s t.
        submodule r M t /\ group_carrier(FST M) INTER s SUBSET t
        ==> module_span r M s SUBSET t`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_SPAN_MINIMAL]);;

let IN_MODULE_SPAN_SUPERSET_GEN = prove
 (`!r (M:B group#(A->B->B)) s x.
        s SUBSET group_carrier(FST M) /\ x IN s ==> x IN module_span r M s`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; IN_MODULE_SPAN_SUPERSET]);;

let MODULE_HOMOMORPHISM_GROUP_INV = prove
 (`!r G (e:A->B->B) P (g:A->C->C) f.
        module r (P,g) /\ module_homomorphism r ((G,e),(P,g)) f
        ==> module_homomorphism r ((G,e),(P,g)) (\x. group_inv P (f x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(\x:B. group_inv (P:C group) (f x)) = group_inv P o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `P:C group` THEN
    ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION] THEN
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[MODULE_SMUL_INV; group_homomorphism; SUBSET; IN_IMAGE]]);;

let MODULE_HOMOMORPHISM_GROUP_INV_GEN = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) f.
        module r P /\ module_homomorphism r (M,P) f
        ==> module_homomorphism r (M,P) (\x. group_inv (FST P) (f x))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_HOMOMORPHISM_GROUP_INV]);;

let MODULE_HOMOMORPHISM_RING_MODULE_SMUL = prove
 (`!r (M:B group#(A->B->B)) m.
        module r M /\ m IN group_carrier(FST M)
        ==> module_homomorphism r (ring_module r,M) (\a. SND M a m)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `m:B`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  MODULE_ASM_SIMP_TAC[]);;

let MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL = prove
 (`!r G (e:A->B->B) (h:K->B) u z.
        module r (G,e) /\
        (!i. i IN u ==> h i IN group_carrier G) /\
        z IN module_span r (G,e) (IMAGE h u)
        ==> ?c. (!i. i IN u ==> c i IN ring_carrier r) /\
                z = group_sum G u (\i. e (c i) (h i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `IMAGE (h:K->B) u`;
                 `z:B`] MODULE_SPAN_FINITARY) THEN
  ASM_REWRITE_TAC[SUBSET_IMAGE_INJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `v:K->bool` STRIP_ASSUME_TAC)
     ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `FINITE(v:K->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `IMAGE (h:K->B) v`]
    MODULE_SPAN_FREE_MODULE_IMAGE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:B` o REWRITE_RULE[EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i:K. if i IN v then (c:B->A) ((h:K->B) i) else ring_0 r` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (v:K->bool)
     (\i. (e:A->B->B) (if i IN v then (c:B->A) ((h:K->B) i) else ring_0 r)
                      (h i))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `h:K->B`; `\x:B. (e:A->B->B) (c x) x`;
                   `v:K->bool`] GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[o_THM];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_0_SMUL) THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Supplements: the span of the empty                                        *)
(* set, cancellation of a nonzero vector in a scalar equation over a field,  *)
(* and monomorphisms followed by isomorphisms.                               *)
(* ========================================================================= *)

let MODULE_SPAN_EMPTY = prove
 (`!r G (e:A->B->B).
        module r (G,e) ==> module_span r (G,e) {} = {group_id G}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
    REWRITE_TAC[SING_SUBSET] THEN
    FIRST_ASSUM(MP_TAC o SPEC `{}:B->bool` o
                MATCH_MP SUBMODULE_MODULE_SPAN) THEN
    SIMP_TAC[submodule; subgroup_of]]);;

let MODULE_SMUL_RCANCEL = prove
 (`!k G (e:A->B->B) a b x.
        field k /\ module k (G,e) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        x IN group_carrier G /\ ~(x = group_id G) /\ e a x = e b x
        ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_CASES_TAC `ring_sub k a b:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `ring_sub k a b:A`;
                 `x:B`] FIELD_MODULE_SMUL_EQ_ID) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`] MODULE_SUB_SMUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  ASM_SIMP_TAC[GROUP_DIV_REFL]);;

let MODULE_MONOMORPHISM_COMPOSE_ISOMORPHISM = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) f g.
     module_monomorphism r (M,N) f /\ module_isomorphism r (N,P) g
     ==> module_monomorphism r (M,P) (g o f)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_monomorphism; module_isomorphism] THEN
  SMT_TAC[MODULE_HOMOMORPHISM_COMPOSE; GROUP_MONOMORPHISM_COMPOSE;
            GROUP_ISOMORPHISM_IMP_MONOMORPHISM]);;

let MODULE_MONOMORPHISM_EXISTS_ISOMORPHIC = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (P:D group#(A->D->D)) (g:B->C).
     module_monomorphism r (M,N) g /\ isomorphic_module r (N,P)
     ==> ?h. module_monomorphism r (M,P) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `f:C->D`)) THEN
  EXISTS_TAC `(f:C->D) o (g:B->C)` THEN
  MATCH_MP_TAC MODULE_MONOMORPHISM_COMPOSE_ISOMORPHISM THEN
  EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The map of quotient modules induced by a module homomorphism that maps    *)
(* one submodule into another, on cosets through chosen representatives,     *)
(* and the closure of a submodule under scalars for a module that is not     *)
(* given as a pair (both moved here from Library/group_cohomology.ml).       *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_QUOTIENT_MAP = prove
 (`!r G (e:A->B->B) n G' (e':A->C->C) n' f.
        module r (G,e) /\ submodule r (G,e) n /\
        module r (G',e') /\ submodule r (G',e') n' /\
        module_homomorphism r ((G,e),(G',e')) f /\
        (!x. x IN n ==> f x IN n')
        ==> module_homomorphism r
             (quotient_module (G,e) n,quotient_module (G',e') n')
             (\X. right_coset G' n' (f(@x. x IN X))) /\
            !x. x IN group_carrier G
                ==> right_coset G' n' (f(@y. y IN right_coset G n x)) =
                    right_coset G' n' (f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`; `n':C->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`; `n':C->bool`]
                SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
                MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`]
                MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(n:B->bool) normal_subgroup_of G /\ (n':C->bool) normal_subgroup_of G'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [module_homomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
   check (fun th -> fst(strip_comb(concl th)) = `module_homomorphism:A ring->
     (B group#(A->B->B))#(C group#(A->C->C))->(B->C)->bool`)) THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G
          ==> right_coset G' n' ((f:B->C)(@y. y IN right_coset G n x)) =
              right_coset G' n' (f x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ABBREV_TAC `y = @y:B. y IN right_coset G n x` THEN
    SUBGOAL_THEN `(y:B) IN right_coset G n x` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:B` THEN
      ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[RIGHT_COSET; SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G y (group_inv G x) IN (n:B->bool)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; group_div] THEN
    SUBGOAL_THEN
     `group_mul G' ((f:B->C) y) (group_inv G' (f x)) =
      f(group_mul G y (group_inv G x))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[quotient_module; module_homomorphism; GROUP_HOMOMORPHISM;
              SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC; GROUP_SETMUL_RIGHT_COSET;
               GROUP_MUL] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  EXISTS_TAC `(f:B->C) x` THEN ASM_SIMP_TAC[]);;

let SUBMODULE_SMUL_GEN = prove
 (`!r (M:B group#(A->B->B)) s.
        submodule r M s
        ==> !a x. a IN ring_carrier r /\ x IN s ==> SND M a x IN s`,
  REWRITE_TAC[FORALL_PAIR_THM; submodule; SND] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Supplements.                                                              *)
(* ------------------------------------------------------------------------- *)

let MODULE_TORSION_POW_FINITE = prove
 (`!(r:A ring) (G:B group) e a n.
        module r (G,e) /\ a IN ring_carrier r /\
        FINITE {x | x IN group_carrier G /\ e a x = group_id G}
        ==> FINITE {x | x IN group_carrier G /\
                        e (ring_pow r a n) x = group_id G}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{group_id(G:B group)}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING; ring_pow] THEN
    ASM_MESON_TAC[MODULE_1_SMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{x | x IN group_carrier G /\
                   (e:A->B->B) (ring_pow r a n) x IN
                   {y | y IN group_carrier G /\ e a y = group_id G}}` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM; ring_pow] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    MODULE_ASM_SIMP_TAC[RING_POW]] THEN
  MATCH_MP_TAC FINITE_FINITE_PREIMAGE_GENERAL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `?x0. x0 IN group_carrier G /\ (e:A->B->B) (ring_pow r a n) x0 = y`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC);
    SUBGOAL_THEN
     `{x | x IN group_carrier G /\ (e:A->B->B) (ring_pow r a n) x = y} = {}`
     (fun th -> REWRITE_TAC[th; FINITE_EMPTY]) THEN
    ASM SET_TAC[]] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (group_mul G (x0:B))
     {x | x IN group_carrier G /\
          (e:A->B->B) (ring_pow r a n) x = group_id G}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  EXISTS_TAC `group_mul G (group_inv G x0) (x:B)` THEN
  MODULE_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                      GROUP_MUL_LID; GROUP_MUL_LINV; RING_POW]);;

let FREE_MODULE_BASIS_IN_FREE_MODULE_GEN = prove
 (`!(r:A ring) (k:K->bool) i.
        free_module_basis r k i IN group_carrier(FST(free_module r k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; free_module_basis] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[RESTRICTION] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:K}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[]]);;

let MODULE_SPAN_INC_CARRIER = prove
 (`!(r:A ring) (M:B group#(A->B->B)) s x.
        x IN group_carrier(FST M) /\ x IN s ==> x IN module_span r M s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p1:B group`; `p2:A->B->B`; `s:B->bool`]
    MODULE_SPAN_SUPERSET_GEN) THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let MODULE_GROUP_SUM_DELTA = prove
 (`!(r:A ring) G (e:A->B->B) s y.
        module r (G,e) /\ s SUBSET group_carrier G /\ y IN s
        ==> group_sum G s (\z. e (if z = y then ring_1 r else ring_0 r) z) =
            y`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  TRANS_TAC EQ_TRANS
   `group_sum G s (\z:B. if z = y then y else group_id G)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th;
                                       MATCH_MP MODULE_0_SMUL th]);
    MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_SIMP_TAC[]]);;

let MODULE_TRIVIAL_RING_CARRIER = prove
 (`!(r:A ring) (M:B group#(A->B->B)).
        module r M /\ trivial_ring r
        ==> group_carrier(FST M) = {group_id(FST M)}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; TRIVIAL_RING_10] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_SING] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [DISCH_TAC THEN TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_1 r) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_MESON_TAC[MODULE_1_SMUL];
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MODULE_0_SMUL]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]]);;

let MODULE_BASIS_TRIVIAL_RING = prove
 (`!(r:A ring) (M:B group#(A->B->B)) x.
        module r M /\ trivial_ring r /\ x IN group_carrier(FST M)
        ==> module_basis r M {x}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    MODULE_TRIVIAL_RING_CARRIER) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  REWRITE_TAC[module_basis; module_independent] THEN REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    UNDISCH_TAC `trivial_ring(r:A ring)` THEN REWRITE_TAC[trivial_ring] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; IN_SING]) THEN MESON_TAC[];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_SUBSET THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{x:B}` THEN CONJ_TAC THENL
       [ASM SET_TAC[];
        MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM SET_TAC[]]]]);;

let MODULE_SPAN_SCALAR_CLOSED_SUBGROUP = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (t0:B->bool).
        module r (G,e) /\ t0 SUBSET group_carrier G /\
        (!c x. c IN ring_carrier r /\ x IN t0 ==> e c x IN t0)
        ==> module_span r (G,e) t0 =
            group_carrier(subgroup_generated G t0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    REWRITE_TAC[SUBGROUP_GENERATED_SUBSET_CARRIER] THEN
    REWRITE_TAC[submodule; SUBGROUP_SUBGROUP_GENERATED] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_homomorphism (G,G) ((e:A->B->B) c)` ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[MODULE_SMUL; MODULE_SMUL_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) c`; `t0:B->bool`]
      SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s:B->bool. (e:A->B->B) c x IN s`) THEN
    BETA_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (y:B) IN s ==> y IN t`) THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[MODULE_SPAN_SUPERSET] THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    EXISTS_TAC `r:A ring` THEN EXISTS_TAC `e:A->B->B` THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[]]);;

let MODULE_EXACTNESS_TRIVIAL_SURJECTIVE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
     module_exactness r (M,N,P) (f,g) /\ trivial_group(FST P)
     ==> IMAGE f (group_carrier(FST M)) = group_carrier(FST N)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
      [MODULE_EXACTNESS_GEN]) THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) SUBST1_TAC)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [trivial_group]) THEN
  SIMP_TAC[IN_SING; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

let FINITE_DUAL_MODULE_FIELD = prove
 (`!(r:A ring) (M:B group#(A->B->B)).
     field r /\ module r M /\ FINITE(group_carrier(FST M))
     ==> FINITE(group_carrier(FST(dual_module r M)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `FINITE(ring_carrier(r:A ring))` THENL
   [REWRITE_TAC[DUAL_MODULE_GEN] THEN MATCH_MP_TAC FINITE_HOM_MODULE THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; FST] THEN
    ASM_REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier G = {group_id G:B}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `x:B` THEN
    EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]]
    THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~FINITE(ring_carrier(r:A ring))` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{a | a IN ring_carrier r /\ (e:A->B->B) a x IN group_carrier G}` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\a:A. (e:A->B->B) a x`; `group_carrier G:B->bool`;
                     `ring_carrier r:A->bool`] FINITE_IMAGE_INJ_GENERAL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(e:A->B->B) b x IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[MODULE_SMUL]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                     `ring_sub r a b:A`; `x:B`] FIELD_MODULE_SMUL_EQ_ID) THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0; MODULE_SUB_SMUL; GROUP_DIV_REFL];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[MODULE_SMUL]];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{RESTRICTION (group_carrier G) (\x:B. ring_0 (r:A ring))}` THEN
  REWRITE_TAC[FINITE_SING] THEN
  ASM_SIMP_TAC[DUAL_MODULE; FST; SUBSET; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `f:B->A` THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `{group_id G:B}` THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; IN_SING; FORALL_UNWIND_THM2;
                  RESTRICTION] THEN
  UNDISCH_TAC
   `module_homomorphism r ((G:B group,e:A->B->B),ring_module r) (f:B->A)` THEN
  REWRITE_TAC[module_homomorphism; ring_module; group_homomorphism] THEN
  SIMP_TAC[RING_ADDITIVE_GROUP]);;

let MODULE_HOMOMORPHISM_RING_SUM_FUNCTIONALS = prove
 (`!r (M:B group#(A->B->B)) (W:I->bool) f.
        FINITE W /\
        (!v. v IN W ==> module_homomorphism r (M,ring_module r) (f v))
        ==> module_homomorphism r (M,ring_module r)
              (\x. ring_sum r W (\v. f v x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!v x. v IN W /\ x IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (f:I->B->A) v x IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:I`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B` o MATCH_MP
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
    ring_module; FST; SND; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; ring_module; FST;
              SND; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE; RING_SUM] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum r W (\v. ring_add r ((f:I->B->A) v x) (f v y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_ADD THEN ASM_SIMP_TAC[]];
    TRANS_TAC EQ_TRANS
     `ring_sum r W (\v. ring_mul r a ((f:I->B->A) v x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[]]]);;

let GROUP_KERNEL_INTO_PRODUCT_MODULE = prove
 (`!(H:B group#(A->B->B)) (W:I->bool) (Z:I->C group#(A->C->C)) f.
        group_kernel (FST H,FST(product_module W Z))
                     (\x. RESTRICTION W (\v. f v x)) =
        {x | x IN group_carrier(FST H) /\
             !v. v IN W ==> f v x = group_id(FST(Z v))}`,
  REWRITE_TAC[group_kernel; product_module; PRODUCT_GROUP; FST; EXTENSION;
              IN_ELIM_THM; RESTRICTION_EXTENSION]);;

let HOM_MODULE_PREPOSTCOMPOSE = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) (N:D group#(A->D->D))
    (N':E group#(A->E->E)) q u.
     module r M /\ module r M' /\ module r N /\ module r N' /\
     module_homomorphism r (M',M) q /\ module_homomorphism r (N,N') u
     ==> module_homomorphism r (hom_module r (M,N),hom_module r (M',N'))
           (\f. RESTRICTION (group_carrier(FST M')) (u o f o q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:D group#(A->D->D)`]
    HOM_MODULE_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `M':C group#(A->C->C)`; `N':E group#(A->E->E)`]
    HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M':C group#(A->C->C)))
        ==> (q:C->B) x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier(FST(N:D group#(A->D->D))) /\ y IN
     group_carrier(FST N)
           ==> (u:D->E)(group_mul (FST N) x y) =
               group_mul (FST(N':E group#(A->E->E))) (u x) (u y)) /\
    (!a x. a IN ring_carrier(r:A ring) /\ x IN group_carrier(FST N)
           ==> u(SND N a x) = SND N' a (u x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r (N:D group#(A->D->D),N':E group#(A->E->E)) u` THEN
    SIMP_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:B->D` THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
    EXISTS_TAC `(u:D->E) o (f:B->D) o (q:C->B)` THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `N:D group#(A->D->D)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B->D`; `g:B->D`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (f:B->D) x IN group_carrier(FST(N:D group#(A->D->D))) /\
              (g:B->D) x IN group_carrier(FST N)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:C` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:B->D`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (f:B->D) x IN group_carrier(FST(N:D group#(A->D->D)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:C` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let HOM_MODULE_POSTCOMPOSE_ISOMORPHISM = prove
 (`!r (V:C group#(A->C->C)) (M:B group#(A->B->B)) (N:D group#(A->D->D)) u.
     module r V /\ module r M /\ module r N /\ module_isomorphism r (M,N) u
     ==> module_isomorphism r (hom_module r (V,M),hom_module r (V,N))
           (\f. RESTRICTION (group_carrier(FST V)) (u o f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                 `u:B->D`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:D->B` STRIP_ASSUME_TAC)
      THEN
  SUBGOAL_THEN `module_homomorphism r ((M:B group#(A->B->B)),(N:D
      group#(A->D->D))) u /\
                module_homomorphism r (N,M) (w:D->B)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `!f:C->B. f o (\z:C. z) = f` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r (hom_module r ((V:C group#(A->C->C)),(M:B
       group#(A->B->B))),
                           hom_module r (V,(N:D group#(A->D->D))))
      (\f. RESTRICTION (group_carrier(FST V)) ((u:B->D) o f))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `V:C group#(A->C->C)`;
                   `M:B group#(A->B->B)`; `N:D group#(A->D->D)`; `\z:C. z`;
                       `u:B->D`]
      HOM_MODULE_PREPOSTCOMPOSE) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `M:B group#(A->B->B)`]
         HOM_MODULE_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `N:D group#(A->D->D)`]
         HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cN")
      (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cM")
      (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cM" SUBST1_TAC THEN USE_THEN "cN" SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN CONJ_TAC
        THENL
     [X_GEN_TAC `f:C->B` THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
      EXISTS_TAC `(u:B->D) o (f:C->B)` THEN ASM_SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `g:C->D` THEN STRIP_TAC THEN
      EXISTS_TAC `RESTRICTION (group_carrier(FST(V:C group#(A->C->C))))
          ((w:D->B) o (g:C->D))` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(g:C->D) IN EXTENSIONAL
        (group_carrier(FST(V:C group#(A->C->C))))` THEN
        REWRITE_TAC[IN_EXTENSIONAL; FUN_EQ_THM; RESTRICTION; o_THM] THEN
        DISCH_TAC THEN X_GEN_TAC `v:C` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]
            THEN
        CONV_TAC SYM_CONV THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          (try type_of(fst(dest_forall(concl th))) = `:D` with Failure _ ->
           false) &&
          can (find_term (fun t -> t = `u:B->D`)) (concl th))) THEN
        ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
        EXISTS_TAC `(w:D->B) o (g:C->D)` THEN ASM_SIMP_TAC[RESTRICTION] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `N:D group#(A->D->D)` THEN ASM_REWRITE_TAC[]]];
    MAP_EVERY X_GEN_TAC [`f1:C->B`; `f2:C->B`] THEN STRIP_TAC THEN
    UNDISCH_TAC `(f1:C->B) IN EXTENSIONAL
        (group_carrier(FST(V:C group#(A->C->C))))` THEN
    UNDISCH_TAC `(f2:C->B) IN EXTENSIONAL
        (group_carrier(FST(V:C group#(A->C->C))))` THEN
    REWRITE_TAC[IN_EXTENSIONAL] THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:C` THEN
    ASM_CASES_TAC `(v:C) IN group_carrier(FST(V:C group#(A->C->C)))` THEN
        ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `RESTRICTION (group_carrier(FST(V:C group#(A->C->C))))
        ((u:B->D) o (f1:C->B)) =
                 RESTRICTION (group_carrier(FST V)) (u o (f2:C->B))` THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `v:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `w:D->B`) THEN
    SUBGOAL_THEN `(f1:C->B) v IN group_carrier(FST(M:B group#(A->B->B))) /\
                  (f2:C->B) v IN group_carrier(FST M)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_PRODUCT_MODULE_MAP = prove
 (`!r k (M:K->B group#(A->B->B)) (N:K->C group#(A->C->C)) (f:K->B->C).
        (!i. i IN k ==> module_homomorphism r (M i,N i) (f i))
        ==> module_homomorphism r (product_module k M,product_module k N)
              (\x. RESTRICTION k (\i. f i (x i))) /\
            ((!i. i IN k
                  ==> IMAGE (f i) (group_carrier(FST(M i))) =
                      group_carrier(FST(N i)))
             ==> IMAGE (\x. RESTRICTION k (\i. f i (x i)))
                   (group_carrier(FST(product_module k M))) =
                 group_carrier(FST(product_module k N)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `product_module k (M:K->B group#(A->B->B))`;
                   `N:K->C group#(A->C->C)`;
                   `\i x. (f:K->B->C) i ((x:K->B) i)`; `k:K->bool`]
      MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\x:K->B. (f:K->B->C) i (x i)) = f i o (\x. x i)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(M:K->B group#(A->B->B)) i` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!i x. i IN k /\ x IN group_carrier(FST((M:K->B group#(A->B->B)) i))
          ==> (f:K->B->C) i x IN group_carrier(FST((N:K->C group#(A->C->C)) i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "module_homomorphism"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; cartesian_product; IN_ELIM_THM] THEN
    SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; cartesian_product; IN_ELIM_THM] THEN
  X_GEN_TAC `y:K->C` THEN STRIP_TAC THEN
  EXISTS_TAC
   `RESTRICTION k (\i. @x. x IN group_carrier(FST((M:K->B group#(A->B->B)) i))
       /\
                           (f:K->B->C) i x = (y:K->C) i)` THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> ?x. x IN group_carrier(FST((M:K->B group#(A->B->B)) i)) /\
                (f:K->B->C) i x = (y:K->C) i`
  MP_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "IMAGE"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `(y:K->C) i`) THEN ASM_SIMP_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN `i:K` o DISCH `(i:K) IN k` o SELECT_RULE o
    UNDISCH o SPEC `i:K`) THEN
  DISCH_TAC THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `i:K` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `EXTENSIONAL k (y:K->C)` THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; IN] THEN ASM_MESON_TAC[IN]);;

let MODULE_ISOMORPHISM_SUBQUOTIENTS = prove
 (`!r (X:C group#(A->C->C)) (Y:B group#(A->B->B)) fi k1 s1 k2 s2.
        module r X /\ module r Y /\ module_isomorphism r (X,Y) fi /\
        submodule r X k1 /\ submodule r X s1 /\ s1 SUBSET k1 /\
        submodule r Y k2 /\ submodule r Y s2 /\ s2 SUBSET k2 /\
        IMAGE fi k1 = k2 /\ IMAGE fi s1 = s2
        ==> ?f. module_isomorphism r
                 (quotient_module (subgroup_generated (FST X) k1,SND X) s1,
                  quotient_module (subgroup_generated (FST Y) k2,SND Y) s2) f`,
  (REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:C group`; `e:A->C->C`; `H:B group`;
                       `e':A->B->B`; `fi:C->B`; `k1:C->bool`; `s1:C->bool`;
                       `k2:B->bool`; `s2:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module r (subgroup_generated G k1,(e:A->C->C)) /\
                module r (subgroup_generated H k2,(e':A->B->B))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (subgroup_generated H k2,(e':A->B->B)) s2`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
    `k1 SUBSET group_carrier(G:C group) /\ k2 SUBSET group_carrier(H:B group) /\
                s2 SUBSET group_carrier H`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[submodule; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (G:C group) k1) = k1 /\
                group_carrier(subgroup_generated (H:B group) k2) = k2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[submodule; CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  ABBREV_TAC `ps = \x. right_coset (subgroup_generated (H:B group) k2) s2
                         ((fi:C->B) x)` THEN
  SUBGOAL_THEN
   `module_homomorphism r ((subgroup_generated G k1,(e:A->C->C)),
                           quotient_module
                             (subgroup_generated H k2,(e':A->B->B)) s2)
                        (ps:C->B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN
    SUBGOAL_THEN
      `(\x. right_coset (subgroup_generated (H:B group) k2) s2 ((fi:C->B) x)) =
                  right_coset (subgroup_generated H k2) s2 o fi`
                    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(subgroup_generated (H:B group) k2,(e':A->B->B))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
      [`r:A ring`;
       `(subgroup_generated (G:C group) k1,(e:A->C->C))`;
       `(H:B group,(e':A->B->B))`;
       `k2:B->bool`;
       `fi:C->B`]
        MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `(G:C group,(e:A->C->C))`;
                       `(H:B group,(e':A->B->B))`; `k1:C->bool`; `fi:C->B`]
          MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
        REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SMT_TAC[module_isomorphism];
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_EPIMORPHISM_RIGHT_COSET o
        CONJ (ASSUME `module r (subgroup_generated H k2,(e':A->B->B))`)) THEN
      REWRITE_TAC[MODULE_EPIMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC]) THEN
  (REWRITE_TAC[GSYM ISOMORPHIC_MODULE_GEN] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (G:C group) k1`;
    `e:A->C->C`;
    `FST(quotient_module (subgroup_generated (H:B group) k2,(e':A->B->B)) s2)`;
    `SND(quotient_module (subgroup_generated (H:B group) k2,(e':A->B->B)) s2)`;
    `ps:C->B->bool`] FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `abelian_group(subgroup_generated (H:B group) k2)`
     ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(s2:B->bool) normal_subgroup_of subgroup_generated H k2`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[QUOTIENT_MODULE_ALT] THEN
  SUBGOAL_THEN
   `group_kernel (subgroup_generated (G:C group) k1,
                  quotient_group (subgroup_generated (H:B group) k2) s2) ps
                  = s1`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_kernel; QUOTIENT_GROUP_ID] THEN EXPAND_TAC "ps" THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:C` THEN
    ASM_CASES_TAC `(x:C) IN k1` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC; ASM SET_TAC[]] THEN
    SUBGOAL_THEN `(fi:C->B) x IN group_carrier(subgroup_generated H k2)`
      ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (H:B group) k2`;
      `s2:B->bool`;
      `(fi:C->B) x`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ANTS_TAC THENL
    [ASM_SMT_TAC[normal_subgroup_of]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o
                  check (fun th -> try
                           fst(dest_const(fst(strip_comb(concl th)))) =
                           "module_isomorphism" with _ -> false)) THEN
    REWRITE_TAC[module_isomorphism; group_isomorphism; group_isomorphisms] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o
                  check (fun th -> concl th = `IMAGE (fi:C->B) s1 = s2`)) THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `x:C = y` (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[SUBSET; submodule; SUBGROUP_OF_IMP_SUBSET];
      DISCH_TAC THEN EXISTS_TAC `x:C` THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `group_image (subgroup_generated (G:C group) k1,
                 quotient_group (subgroup_generated (H:B group) k2) s2) ps =
    group_carrier(quotient_group (subgroup_generated H k2) s2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_image; QUOTIENT_GROUP] THEN EXPAND_TAC "ps" THEN
    UNDISCH_TAC `IMAGE (fi:C->B) k1 = k2` THEN SET_TAC[];
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]]));;

let MODULE_HOMOMORPHISM_IDEMPOTENT_COMPLEMENT = prove
 (`!r (G:B group) (e:A->B->B) (ep:B->B).
     module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) ep /\
     (!x. x IN group_carrier G ==> ep(ep x) = ep x)
     ==> submodule r (G,e) {x | x IN group_carrier G /\ ep x = group_id G} /\
         submodule r (G,e) {x | x IN group_carrier G /\ ep x = x} /\
         {x | x IN group_carrier G /\ ep x = group_id G} INTER
         {x | x IN group_carrier G /\ ep x = x} = {group_id G} /\
         group_setmul G {x | x IN group_carrier G /\ ep x = group_id G}
           {x | x IN group_carrier G /\ ep x = x} = group_carrier G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [module_homomorphism]) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                   `e:A->B->B`; `ep:B->B`] SUBMODULE_GROUP_KERNEL) THEN
    ASM_REWRITE_TAC[group_kernel];
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `(G:B group,e:A->B->B)`; `ep:B->B`; `\x:B. x`]
      SUBMODULE_EQUALIZER) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; FST];
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      ASM_MESON_TAC[GROUP_HOMOMORPHISM_OF_ID; GROUP_ID]];
    REWRITE_TAC[group_setmul; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `z:B` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      DISCH_TAC THEN
      SUBGOAL_THEN `(ep:B->B) z IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`group_div G z ((ep:B->B) z)`; `(ep:B->B) z`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_DIV];
        MP_TAC(ISPECL [`G:B group`; `G:B group`; `ep:B->B`]
          GROUP_HOMOMORPHISM_DIV) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`z:B`; `(ep:B->B) z`]) THEN
        ASM_SIMP_TAC[GROUP_DIV_REFL];
        FIRST_ASSUM ACCEPT_TAC;
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_RID]]]]);;

let SUBMODULE_ALGEBRA_MODULE_DIVIDES = prove
 (`!r y (v:A->D) q.
        ring_homomorphism(r,y) v /\ q IN ring_carrier y
        ==> submodule r (algebra_module (r,y) v) {w | ring_divides y q w}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`y:D ring`; `q:D`] IDEAL_GENERATED_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`y:D ring`; `ideal_generated y {q:D}`]
    SUBMODULE_RING_MODULE) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; ring_module; algebra_module;
              submodule] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let MODULE_SPAN_SEMILINEAR_IMAGE_SUBSET = prove
 (`!r r' (g:A->C) (M:B group#(A->B->B)) (N:D group#(C->D->D)) (f:B->D) s.
        ring_homomorphism(r,r') g /\ module r M /\ module r' N /\
        group_homomorphism(FST M,FST N) f /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> f(SND M a x) = SND N (g a) (f x)) /\
        s SUBSET group_carrier(FST M)
        ==> IMAGE f (module_span r M s) SUBSET module_span r' N (IMAGE f s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (FST(N:D group#(C->D->D)),\a. SND N ((g:A->C) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `r':C ring` THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:B->D) (module_span r M s) =
    module_span r (FST(N:D group#(C->D->D)),\a. SND N ((g:A->C) a))
                (IMAGE f s)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_RESTRICT_SCALARS THEN EXISTS_TAC `r':C ring` THEN
    ASM_SIMP_TAC[PAIR; SUBMODULE_MODULE_SPAN];
    MP_TAC(ISPECL [`r':C ring`; `FST(N:D group#(C->D->D))`;
                   `SND(N:D group#(C->D->D))`; `IMAGE (f:B->D) s`]
           MODULE_SPAN_SUPERSET_GEN) THEN
    REWRITE_TAC[PAIR]]);;

let QUOTIENT_RING_MODULE_OPERATIONS = prove
 (`!(l:L ring) j.
        ring_ideal l j
        ==> (!a. a IN ring_carrier l
                 ==> right_coset (ring_additive_group l) j a =
                     ring_coset l j a) /\
            group_carrier(FST(quotient_module (ring_module l) j)) =
            ring_carrier(quotient_ring l j) /\
            group_id(FST(quotient_module (ring_module l) j)) =
            ring_0(quotient_ring l j) /\
            (!u v. u IN ring_carrier(quotient_ring l j) /\
                   v IN ring_carrier(quotient_ring l j)
                   ==> group_mul (FST(quotient_module (ring_module l) j)) u v =
                       ring_add (quotient_ring l j) u v) /\
            (!c u. c IN ring_carrier l /\ u IN ring_carrier(quotient_ring l j)
                   ==> SND(quotient_module (ring_module l) j) c u =
                       ring_mul (quotient_ring l j) (ring_coset l j c) u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier l
        ==> right_coset (ring_additive_group l) j a = ring_coset (l:L ring) j a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:L` THEN DISCH_TAC THEN
    REWRITE_TAC[right_coset; ring_coset; group_setmul; RING_ADDITIVE_GROUP] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `z:L` THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `x':L`; EXISTS_TAC `x':L` THEN EXISTS_TAC `a:L`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_ADD_SYM THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `j:L->bool`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(FST(quotient_module (ring_module l) j)) =
    ring_carrier(quotient_ring (l:L ring) j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ; RIGHT_FORALL_IMP_THM;
               FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `a:L` THEN DISCH_TAC THEN X_GEN_TAC `b:L` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_ADD; RING_ADD] THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_coset"
                                 with _ -> false)) (concl th) &&
        length(fst(strip_forall(concl th))) = 1
      then ASSUME_TAC(GSYM th) else failwith "no") THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB_REFL; IN_RING_IDEAL_0];
    X_GEN_TAC `c:L` THEN DISCH_TAC THEN X_GEN_TAC `a:L` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_MUL; RING_MUL] THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_coset"
                                 with _ -> false)) (concl th) &&
        length(fst(strip_forall(concl th))) = 1
      then ASSUME_TAC(GSYM th) else failwith "no") THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB_REFL; IN_RING_IDEAL_0]]);;

let MODULE_HOMOMORPHISM_GROUP_SUM_POINTWISE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (u:I->B->C) s.
        module r M /\ module r N /\ FINITE s /\
        (!i. i IN s ==> module_homomorphism r (M,N) (u i))
        ==> module_homomorphism r (M,N) (\y. group_sum (FST N) s (\i. u i y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i0:I`; `t:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `(u:I->B->C) i0`;
                 `\y. group_sum (FST(N:C group#(A->C->C))) t
                  (\i. (u:I->B->C) i y)`]
    MODULE_HOMOMORPHISM_GROUP_MUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`;
                 `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
                 `\y. group_mul (FST N) ((u:I->B->C) i0 y)
                        (group_sum (FST(N:C group#(A->C->C))) t (\i. u i y))`;
                 `\y. group_sum (FST(N:C group#(A->C->C))) (i0 INSERT t)
                        (\i. (u:I->B->C) i y)`]
    MODULE_HOMOMORPHISM_EQ) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`FST(N:C group#(A->C->C))`; `i0:I`; `t:I->bool`;
                 `\i. (u:I->B->C) i y`] ABELIAN_GROUP_SUM_CLAUSES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:I->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:I->B->C) i0 y IN group_carrier(FST(N:C group#(A->C->C)))`
    (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]);;

let MODULE_ISOMORPHISM_FINITE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f
        ==> (FINITE(group_carrier(FST M)) <=> FINITE(group_carrier(FST N)))`,
  REWRITE_TAC[FORALL_PAIR_THM; module_isomorphism; FST] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISOMORPHIC_GROUP_FINITENESS THEN
  REWRITE_TAC[isomorphic_group] THEN ASM_MESON_TAC[]);;

let MODULE_ISOMORPHISM_RING_MODULE_BIJ = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) x.
        module r (G,e) /\ x IN group_carrier G /\
        BIJ (\a. e a x) (ring_carrier r) (group_carrier G)
        ==> module_isomorphism r (ring_module r,(G,e)) (\a. e a x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `x:B`]
        MODULE_HOMOMORPHISM_RING_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  UNDISCH_TAC `BIJ (\a. (e:A->B->B) a x) (ring_carrier r) (group_carrier G)`
  THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN SET_TAC[]);;

let HOM_MODULE_IMP_MODULE_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\
        f IN group_carrier(FST(hom_module r (M,N)))
        ==> module_homomorphism r (M,N) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(f:B->C) IN group_carrier(FST(hom_module r
                 ((M:B group#(A->B->B)),(N:C group#(A->C->C)))))` THEN
  ASM_SIMP_TAC[HOM_MODULE_GEN; IN_ELIM_THM]);;

let MODULE_BASIS_SING_ISOMORPHISM = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) x.
        module r (G,e) /\ module_basis r (G,e) {x}
        ==> module_isomorphism r (ring_module r,(G,e)) (\a. e a x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_basis; module_independent] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `x:B`]
        MODULE_HOMOMORPHISM_RING_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`]
          MODULE_SPAN_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SIMPLE_IMAGE];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`{x:B}`; `\y:B. ring_sub r a b:A`]) THEN
    ASM_SIMP_TAC[FINITE_SING; SUBSET_REFL; IN_SING; FORALL_UNWIND_THM2;
                 RING_SUB; GROUP_SUM_SING] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th;
                                       MATCH_MP MODULE_SMUL th; RING_SUB]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th;
                                       GROUP_DIV_REFL; RING_SUB_EQ_0])]);;

let MODULE_ISOMORPHISM_FREE_MODULE_INDEXED_BASIS = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) (e:K->B).
        module r M /\ FINITE k /\
        (!i j. i IN k /\ j IN k /\ e i = e j ==> i = j) /\
        module_basis r M (IMAGE e k)
        ==> module_isomorphism r (free_module r k,M)
             (\c. group_sum (FST M) k (\i. SND M (c i) (e i)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `sm:A->B->B`; `k:K->bool`; `e:K->B`] THEN
  REWRITE_TAC[module_basis; module_independent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")) ASSUME_TAC)))) THEN
  REMOVE_THEN "inj"
   (MP_TAC o GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  DISCH_THEN(X_CHOOSE_TAC `ginv:B->K`) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,sm:A->B->B)`; `k:K->bool`;
                 `e:K->B`] MODULE_ISOMORPHISM_FREE_MODULE_SUM) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `IMAGE (e:K->B) k SUBSET group_carrier(G:B group)` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN
  REMOVE_THEN "ind" (MP_TAC o SPECL
   [`IMAGE (e:K->B) k`; `(x:K->A) o (ginv:B->K)`]) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET_REFL; FORALL_IN_IMAGE; o_THM] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  MP_TAC(ISPECL [`G:B group`; `e:K->B`;
                 `\y:B. (sm:A->B->B) ((x:K->A) ((ginv:B->K) y)) y`;
                 `k:K->bool`] GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM]);;

let MODULE_ISOMORPHISM_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) (M':D group#(C->D->D)) f.
        ring_homomorphism(r,s) h /\ module_isomorphism s (M,M') f
        ==> module_isomorphism r ((FST M,\a. SND M (h a)),
                                  (FST M',\a. SND M' (h a))) f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_isomorphism] THEN
  SMT_TAC[MODULE_HOMOMORPHISM_RESTRICT_SCALARS]);;

let MODULE_SMUL_ID_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !a. a IN ring_carrier r
                ==> SND M a (group_id(FST M)) = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_SMUL_ID]);;

let MODULE_SMUL_UNIT_EQ_GEN = prove
 (`!r (M:B group#(A->B->B)) u x y.
        module r M /\ ring_unit r u /\
        x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
        ==> (SND M u x = SND M u y <=> x = y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `u:A`; `x:B`; `y:B`] THEN
  STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `u:A`]
    GROUP_ISOMORPHISM_MODULE_SMUL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[group_monomorphism] THEN ASM_MESON_TAC[]);;

let FREE_MODULE_GROUP_SUM_BASIS = prove
 (`!(r:A ring) (k:K->bool) c.
        FINITE k /\ (!i. i IN k ==> c i IN ring_carrier r)
        ==> group_sum (FST(free_module r k)) k
              (\i. SND(free_module r k) (c i) (free_module_basis r k i)) =
            RESTRICTION k c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> SND(free_module r k) ((c:K->A) i) (free_module_basis r k i) IN
            group_carrier(FST(free_module r k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
                   `SND(free_module (r:A ring) (k:K->bool))`] MODULE_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `y:K` THEN
  ASM_CASES_TAC `(y:K) IN k` THENL
   [ASM_SIMP_TAC[FREE_MODULE_GROUP_SUM_APPLY; RESTRICTION] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r k (\i. ring_mul r (free_module_basis r k y i)
                    ((c:K->A) i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `free_module_basis r k i (y:K) =
                    free_module_basis (r:A ring) k y i`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[free_module_basis; RESTRICTION] THEN MESON_TAC[];
        MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC FREE_MODULE_COORDINATE THEN EXISTS_TAC `k:K->bool` THEN
        ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]];
      MATCH_MP_TAC RING_SUM_FREE_MODULE_BASIS_MUL THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`FST(free_module (r:A ring) (k:K->bool))`; `k:K->bool`;
      `\i. SND(free_module r k) ((c:K->A) i) (free_module_basis r k i)`]
      GROUP_SUM) THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM;
      MESON[IN] `!s (f:K->A). EXTENSIONAL s f <=> f IN EXTENSIONAL s`;
      IN_EXTENSIONAL] THEN
    ASM_SMT_TAC[]]);;

let SHORT_EXACT_MODULE_SEQUENCE_ISOMORPHISMS = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
    u v (N1:E group#(A->E->E)) (N2:L group#(A->L->L))
    (N3:Q group#(A->Q->Q)) h1 f2 h2 f3.
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        module_isomorphism r (N1,M1) h1 /\
        module_isomorphism r (M2,N2) f2 /\
        module_isomorphism r (N2,M2) h2 /\
        (!x. x IN group_carrier(FST M2) ==> h2(f2 x) = x) /\
        (!y. y IN group_carrier(FST N2) ==> f2(h2 y) = y) /\
        module_isomorphism r (M3,N3) f3
        ==> short_exact_module_sequence r (N1,N2,N3)
              (f2 o u o h1,f3 o v o h2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_MONOMORPHISM_GEN;
              MODULE_EPIMORPHISM_GEN; MODULE_EXACTNESS_GEN;
              MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM; group_image;
              group_kernel] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
      (N1:E group#(A->E->E),N2:L group#(A->L->L))
      ((f2:C->L) o (u:B->C) o (h1:E->B)) /\
    module_homomorphism r (N2,N3:Q group#(A->Q->Q))
      ((f3:D->Q) o (v:C->D) o (h2:L->C))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `M2:C group#(A->C->C)`; EXISTS_TAC `M3:D group#(A->D->D)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `M1:B group#(A->B->B)`; EXISTS_TAC `M2:C group#(A->C->C)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN] THEN
  MAP_EVERY (fun t ->
    MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (ASSUME t)) THEN DISCH_TAC)
   [`module_homomorphism (r:A ring)
      (N1:E group#(A->E->E),M1:B group#(A->B->B)) (h1:E->B)`;
    `module_homomorphism (r:A ring)
      (M1:B group#(A->B->B),M2:C group#(A->C->C)) (u:B->C)`;
    `module_homomorphism (r:A ring)
      (M2:C group#(A->C->C),M3:D group#(A->D->D)) (v:C->D)`;
    `module_homomorphism (r:A ring)
      (M2:C group#(A->C->C),N2:L group#(A->L->L)) (f2:C->L)`;
    `module_homomorphism (r:A ring)
      (N2:L group#(A->L->L),M2:C group#(A->C->C)) (h2:L->C)`;
    `module_homomorphism (r:A ring)
      (M3:D group#(A->D->D),N3:Q group#(A->Q->Q)) (f3:D->Q)`] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [group_homomorphism]
   (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN (ASSUME
     `module_homomorphism (r:A ring)
       (M3:D group#(A->D->D),N3:Q group#(A->Q->Q)) (f3:D->Q)`))))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[IMAGE_o] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      lhand(concl th) = `IMAGE (h1:E->B) (group_carrier(FST(N1:E
          group#(A->E->E))))`)) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      lhand(concl th) = `IMAGE (u:B->C) (group_carrier(FST(M1:B
          group#(A->B->B))))`)) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:L` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:C` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC THEN EXISTS_TAC `(h2:L->C) y` THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `f3:D->Q`)) (concl th) && is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2)) THEN
      ASM_SIMP_TAC[GROUP_ID]];
    REWRITE_TAC[IMAGE_o] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      lhand(concl th) = `IMAGE (h2:L->C) (group_carrier(FST(N2:L
          group#(A->L->L))))`)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Exactness of a pair of maps depends only on their values on the carriers. *)
(* ------------------------------------------------------------------------- *)

let MODULE_EXACTNESS_EQ_CARRIER = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    f g f' g'.
        module r M /\ module r N /\
        module_exactness r (M,N,P) (f,g) /\
        (!x. x IN group_carrier(FST M) ==> f' x = f x) /\
        (!y. y IN group_carrier(FST N) ==> g' y = g y)
        ==> module_exactness r (M,N,P) (f',g')`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_EXACTNESS_GEN; FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN ASM_SMT_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Supplements: general lemmas.                                              *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_MODULE_EQ = prove
 (`!k (M:K->B group#(A->B->B)) M'.
        (!i. i IN k ==> M' i = M i)
        ==> product_module k M' = product_module k M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[product_module; PAIR_EQ] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_GROUP_EQ THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Supplements: the isomorphism of a quotient ring by the kernel of an       *)
(* epimorphism (compare RING_MONOMORPHISM_QUOTIENT_LIFT_KERNEL); the group   *)
(* of a quotient module; mutually inverse homomorphisms are isomorphisms;    *)
(* products of module isomorphisms; multiplication by a unit is bijective;   *)
(* an integral domain is torsion-free as a module over itself; a module with *)
(* a finite basis is finitely generated; and the middle term of an exact     *)
(* sequence with Noetherian ends is Noetherian                               *)
(* (NOETHERIAN_MODULE_SHORT_EXACT_SEQUENCE without the conditions at the     *)
(* ends).                                                                    *)
(* ------------------------------------------------------------------------- *)

let RING_ISOMORPHISM_QUOTIENT_LIFT_KERNEL = prove
 (`!r r' (f:R->B).
        ring_epimorphism(r,r') f
        ==> ring_isomorphism
             (quotient_ring r (ring_kernel (r,r') f),r')
             (ring_quotient_lift r (ring_kernel (r,r') f) f) /\
            !x. x IN ring_carrier r
                ==> ring_quotient_lift r (ring_kernel (r,r') f) f
                      (ring_coset r (ring_kernel (r,r') f) x) = f x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:R ring`; `r':B ring`; `ring_kernel (r,r') (f:R->B)`;
                 `f:R->B`] RING_QUOTIENT_LIFT) THEN
  ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
  ANTS_TAC THENL [SIMP_TAC[ring_kernel; IN_ELIM_THM]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[RING_ISOMORPHISM] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_RING_KERNEL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_epimorphism]) THEN
    MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[o_THM];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:R` THEN DISCH_TAC THEN X_GEN_TAC `y:R` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_RING_KERNEL; IN_RING_KERNEL_SUB]]);;

let FST_QUOTIENT_MODULE = prove
 (`!(M:B group#(A->B->B)) n. FST(quotient_module M n) = quotient_group (FST
       M) n`,
  REWRITE_TAC[QUOTIENT_MODULE_ALT; FST]);;

let MODULE_ISOMORPHISM_INVERSE_PAIR = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module_homomorphism r (M,N) f /\ module_homomorphism r (N,M) g /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = x) /\
        (!y. y IN group_carrier(FST N) ==> f(g y) = y)
        ==> module_isomorphism r (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_isomorphism;
              group_isomorphism; group_isomorphisms; FST; SND] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `g:C->B` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

let MODULE_ISOMORPHISM_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)) (N:K->C group#(A->C->C)) (f:K->B->C).
        (!i. i IN k
             ==> module r (M i) /\ module r (N i) /\
                 module_isomorphism r (M i,N i) (f i))
        ==> module_isomorphism r (product_module k M,product_module k N)
             (\z. RESTRICTION k (\i. f i (z i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?g. !i. i IN k
            ==> module_isomorphism r ((N:K->C group#(A->C->C)) i,
                                      (M:K->B group#(A->B->B)) i) (g i) /\
                (!x. x IN group_carrier(FST(M i))
                     ==> g i ((f:K->B->C) i x) = x) /\
                (!y. y IN group_carrier(FST(N i)) ==> f i (g i y) = y)`
  (X_CHOOSE_TAC `g:K->C->B`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(M1:K->B group#(A->B->B)) (N1:K->C group#(A->C->C)) (f1:K->B->C).
        (!i. i IN k ==> module_homomorphism r (M1 i,N1 i) (f1 i))
        ==> module_homomorphism r (product_module k M1,product_module k N1)
             (\z. RESTRICTION k (\i. f1 i (z i)))`
  (LABEL_TAC "hom") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `product_module k (M1:K->B group#(A->B->B))`;
                   `N1:K->C group#(A->C->C)`;
                   `\i (z:K->B). (f1:K->B->C) i (z i)`; `k:K->bool`]
      MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `product_module k (M1:K->B group#(A->B->B))`;
                   `(M1:K->B group#(A->B->B)) i`;
                   `(N1:K->C group#(A->C->C)) i`; `\z:K->B. z i`;
                   `(f1:K->B->C) i`] MODULE_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(M1:K->C group#(A->C->C)) (N1:K->B group#(A->B->B)) (f1:K->C->B).
        (!i. i IN k ==> module_homomorphism r (M1 i,N1 i) (f1 i))
        ==> module_homomorphism r (product_module k M1,product_module k N1)
             (\z. RESTRICTION k (\i. f1 i (z i)))`
  (LABEL_TAC "hom2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `product_module k (M1:K->C group#(A->C->C))`;
                   `N1:K->B group#(A->B->B)`;
                   `\i (z:K->C). (f1:K->C->B) i (z i)`; `k:K->bool`]
      MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `product_module k (M1:K->C group#(A->C->C))`;
                   `(M1:K->C group#(A->C->C)) i`;
                   `(N1:K->B group#(A->B->B)) i`; `\z:K->C. z i`;
                   `(f1:K->C->B) i`] MODULE_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `product_module k (M:K->B group#(A->B->B))`;
                 `product_module k (N:K->C group#(A->C->C))`;
                 `\z. RESTRICTION k (\i. (f:K->B->C) i (z i))`;
                 `\z. RESTRICTION k (\i. (g:K->C->B) i (z i))`]
    MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "hom" MATCH_MP_TAC THEN
    ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    USE_THEN "hom2" MATCH_MP_TAC THEN
    ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
    X_GEN_TAC `z:K->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`k:K->bool`;
      `\i:K. group_carrier(FST((M:K->B group#(A->B->B)) i))`] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
    ASM_SIMP_TAC[RESTRICTION];
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
    X_GEN_TAC `z:K->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`k:K->bool`;
      `\i:K. group_carrier(FST((N:K->C group#(A->C->C)) i))`] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

let MODULE_UNIT_SMUL_BIJECTIVE = prove
 (`!(l:L ring) (H:C group) (t:L->C->C) u.
        module l (H,t) /\ ring_unit l u
        ==> !y. y IN group_carrier H
                ==> ?!z. z IN group_carrier H /\ t u z = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:C. x IN group_carrier H ==> t (ring_1 l:L) x = x`
  ASSUME_TAC THENL [ASM_SMT_TAC[module_def]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:L) IN ring_carrier l /\ ring_inv l u IN ring_carrier l /\
                ring_mul l u (ring_inv l u) = ring_1 l /\
                ring_mul l (ring_inv l u) u = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV;
                  RING_MUL_LINV];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `(t:L->C->C) (ring_inv l u) y` THEN
    ASM_SMT_TAC[MODULE_SMUL; MODULE_MUL_SMUL];
    MAP_EVERY X_GEN_TAC [`z1:C`; `z2:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!z:C. z IN group_carrier H
                        ==> z = (t:L->C->C) (ring_inv l u) (t u z)`
     (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_SMT_TAC[MODULE_MUL_SMUL]]);;

let MODULE_TORSION_RING_MODULE_INTEGRAL_DOMAIN = prove
 (`!r:A ring.
        integral_domain r ==> module_torsion r (ring_module r) = {ring_0 r}`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ring_module; module_torsion; FST; SND; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
    EXISTS_TAC `ring_1(r:A ring)` THEN
    ASM_MESON_TAC[integral_domain; RING_1; RING_MUL_RZERO; RING_0]]);;

let MODULE_BASIS_IMP_FINITELY_GENERATED = prove
 (`!r (M:B group#(A->B->B)) b.
        FINITE b /\ module_basis r M b ==> finitely_generated_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM; finitely_generated_module; module_basis;
    module_independent] THEN
  MESON_TAC[]);;

let NOETHERIAN_MODULE_EXACT_MIDDLE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) a b.
        module r M /\ module r N /\ module r P /\
        module_homomorphism r (M,N) a /\ module_homomorphism r (N,P) b /\
        group_kernel (FST N,FST P) b SUBSET group_image (FST M,FST N) a /\
        noetherian_module r M /\ noetherian_module r P
        ==> noetherian_module r N`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `a:B->C`; `b:C->D`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule (r:A ring) (G2,(e2:A->C->C)) (group_kernel (G2,G3) (b:C->D)) /\
    submodule r (G3,(e3:A->D->D)) (group_image (G2,G3) (b:C->D)) /\
    submodule r (G2,e2) (group_image (G1,G2) (a:B->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_GROUP_KERNEL; SUBMODULE_GROUP_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G2 (group_kernel (G2,G3) (b:C->D))) =
    group_kernel (G2,G3) b /\
    group_carrier(subgroup_generated G3 (group_image (G2,G3) (b:C->D))) =
    group_image (G2,G3) b /\
    group_carrier(subgroup_generated G2 (group_image (G1,G2) (a:B->C))) =
    group_image (G1,G2) a`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST [MATCH_MP_TAC SUBGROUP_GROUP_KERNEL; MATCH_MP_TAC
      SUBGROUP_GROUP_IMAGE] THEN
    ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[FST; SND] (ISPECL
   [`r:A ring`; `G2:C group,(e2:A->C->C)`; `G3:D group,(e3:A->D->D)`;
    `group_image (G2,G3) (b:C->D)`; `b:C->D`]
   MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[group_image; SUBSET_REFL]; DISCH_TAC] THEN
  MP_TAC(REWRITE_RULE[FST; SND] (ISPECL
   [`r:A ring`; `G2:C group,(e2:A->C->C)`;
    `group_kernel (G2,G3) (b:C->D)`]
   MODULE_MONOMORPHISM_SUBMODULE_INCLUSION)) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated G2 (group_kernel (G2,G3) (b:C->D)),(e2:A->C->C)`;
    `G2:C group,(e2:A->C->C)`;
    `subgroup_generated G3 (group_image (G2,G3) (b:C->D)),(e3:A->D->D)`;
    `\x:C. x`; `b:C->D`] NOETHERIAN_MODULE_SHORT_EXACT_SEQUENCE) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; NOETHERIAN_MODULE_SUBMODULE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[short_exact_module_sequence; module_exactness] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[module_monomorphism]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[group_image; IMAGE_ID] THEN
      REWRITE_TAC[group_kernel; CONJUNCT2 SUBGROUP_GENERATED];
      ASM_REWRITE_TAC[module_epimorphism; group_epimorphism] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
      REWRITE_TAC[group_image]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`subgroup_generated G2 (group_image (G1,G2) (a:B->C)),(e2:A->C->C)`;
    `\x:C. x`] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE] THEN CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[FST; SND] (ISPECL
     [`r:A ring`;
      `subgroup_generated G2 (group_image (G1,G2) (a:B->C)),(e2:A->C->C)`;
      `group_kernel (G2,G3) (b:C->D)`]
     MODULE_MONOMORPHISM_SUBMODULE_INCLUSION)) THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  MATCH_MP_TAC NOETHERIAN_MODULE_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`G1:B group,(e1:A->B->B)`; `a:B->C`] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
  MP_TAC(REWRITE_RULE[FST; SND] (ISPECL
   [`r:A ring`; `G1:B group,(e1:A->B->B)`; `G2:C group,(e2:A->C->C)`;
    `group_image (G1,G2) (a:B->C)`; `a:B->C`]
   MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[group_image; SUBSET_REFL]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[module_epimorphism; group_epimorphism] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[module_homomorphism];
    REWRITE_TAC[group_image]]);;

(* ------------------------------------------------------------------------- *)
(* Supplements: submodules of a product module that consist of restrictions, *)
(* and isomorphisms. A set s of total functions on the index type that is    *)
(* closed under 0, sums and scalar multiples gives the submodule             *)
(* {RESTRICTION k f | f IN s} of a product module on k, and a module         *)
(* homomorphism with trivial kernel that is onto is an isomorphism.          *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_PRODUCT_MODULE_RESTRICTIONS = prove
 (`!r k (M:K->B group#(A->B->B)) s.
        (!i. i IN k ==> module r (M i)) /\
        (!f i. f IN s /\ i IN k ==> f i IN group_carrier(FST(M i))) /\
        (\i. group_id(FST(M i))) IN s /\
        (!f g. f IN s /\ g IN s
               ==> (\i. group_mul (FST(M i)) (f i) (g i)) IN s) /\
        (!a f. a IN ring_carrier r /\ f IN s ==> (\i. SND(M i) a (f i)) IN s)
        ==> submodule r (product_module k M) {RESTRICTION k f | f IN s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBMODULE_GEN; product_module; FST; SND; subgroup_of;
              PRODUCT_GROUP] THEN
  REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\i:K. group_id(FST((M:K->B group#(A->B->B)) i))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\i:K. SND((M:K->B group#(A->B->B)) i) (ring_neg r (ring_1 r)) (f i)` THEN
    ASM_SIMP_TAC[RING_NEG; RING_1] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:K` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `module r (FST((M:K->B group#(A->B->B)) i),SND(M i))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[PAIR]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_NEG_SMUL th; MATCH_MP MODULE_1_SMUL th;
                   RING_1]);
    X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
    X_GEN_TAC `g:K->B` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\i:K. group_mul (FST((M:K->B group#(A->B->B)) i)) (f i) (g i)` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
    EXISTS_TAC `\i:K. SND((M:K->B group#(A->B->B)) i) a (f i)` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION]]);;

let MODULE_ISOMORPHISM_KERNEL_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_homomorphism r (M,N) f /\
        (!x. x IN group_carrier(FST M) /\ f x = group_id(FST N)
             ==> x = group_id(FST M)) /\
        (!y. y IN group_carrier(FST N)
             ==> ?x. x IN group_carrier(FST M) /\ f x = y)
        ==> module_isomorphism r (M,N) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GSYM GROUP_MONOMORPHISM_EPIMORPHISM;
                  GROUP_MONOMORPHISM_ALT; group_epimorphism] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Supplements: the common kernel of a set of module homomorphisms is a      *)
(* submodule.                                                                *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_COMMON_KERNEL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) s.
        module r M /\ module r N /\
        (!f. f IN s ==> module_homomorphism r (M,N) f)
        ==> submodule r M
             {x | x IN group_carrier(FST M) /\
                  !f. f IN s ==> f x = group_id(FST N)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(FST M) /\
         !f. f IN s ==> (f:B->C) x = group_id(FST N)} =
    INTERS (group_carrier(FST(M:B group#(A->B->B))) INSERT
            {group_kernel (FST M,FST(N:C group#(A->C->C))) f | f IN s})`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTERS_INSERT; INTERS_GSPEC; group_kernel] THEN SET_TAC[];
    MATCH_MP_TAC SUBMODULE_INTERS THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[SUBMODULE_GROUP_KERNEL_GEN] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] SUBMODULE_CARRIER) THEN
    ASM_REWRITE_TAC[PAIR]]);;
