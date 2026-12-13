(* ========================================================================= *)
(* The l-adic Tate module of an abelian group and the Tate-level Weil        *)
(* pairings on Pic0. New constants: tate_module g p (the subgroup of the     *)
(* product group of the sequences x with x n killed by p^n and p * x (n+1) = *)
(* x n, in the multiplicative notation of HOL groups; IN_TATE_MODULE for an  *)
(* abelian g) and padic_appr p n x (for x in padic_integer_ring p = Z_p, the *)
(* natural number m < p^n whose coset modulo p^n is the n-th component of x; *)
(* PADIC_APPR, and PADIC_APPR_EQ: two p-adic integers are equal when all     *)
(* their approximations are; PADIC_APPR_MUL: the approximation of a product  *)
(* is the product of the approximations modulo p^n; PADIC_APPR_ADD,          *)
(* PADIC_APPR_0, PADIC_APPR_SUC, PADIC_OF_APPR and                           *)
(* PADIC_INTEGER_EQ_FROM_ROOT_POWERS) and tate_module_smul g p a x (the      *)
(* action of a in Z_p on the Tate module, (a x) n = x n ^ padic_appr p n a   *)
(* in the multiplicative notation; TATE_MODULE_SMUL).                        *)
(* CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_ADJOINT: if e, e' are pairings on the *)
(* Tate modules of Pic0 of l and l' with values in Z_p that induce every     *)
(* divisorial Weil pairing of level p^n through a primitive p^n-th root of   *)
(* unity zeta n, and s, t are homomorphisms of the Picard groups adjoint for *)
(* every such level pairing, then the Tate-level maps of s and t are adjoint *)
(* for e and e'. Route: at each level both sides give the same power of zeta *)
(* n, so their approximations agree (RING_POW_EQ_LT), and PADIC_APPR_EQ.     *)
(* CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_CORRESPONDENCE: for a curve l over an *)
(* algebraically closed field k of characteristic 0 with a transcendental    *)
(* generator and maps j1, j2 of l into l' as in                              *)
(* CURVE_DIVISORIAL_WEIL_PAIRING_CORRESPONDENCE, the Tate-level maps of the  *)
(* correspondences push_j2 o pull_j1 and push_j1 o pull_j2                   *)
(* (CURVE_PIC0_CORRESPONDENCE) are adjoint for e. Route:                     *)
(* CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_ADJOINT with l' = l,                  *)
(* CURVE_DIVISORIAL_WEIL_PAIRING_CORRESPONDENCE at each level and            *)
(* CURVE_DIVISORIAL_WEIL_PAIRING_UNIQUE (two divisorial Weil pairings of one *)
(* level agree on torsion pairs).                                            *)
(* CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_SEMILINEAR: for such a curve and      *)
(* pairing e, compatible automorphisms s of l and t of k (as in              *)
(* CURVE_DIVISORIAL_WEIL_PAIRING_SEMILINEAR) with t (zeta n) = zeta n ^      *)
(* padic_appr p n chi for all n, the Tate-level action r of s (at each level *)
(* the divisor map frag_extend (frag_of o IMAGE s) on cosets) gives e (r a)  *)
(* (r b) = chi * e a b in Z_p. Route:                                        *)
(* CURVE_DIVISORIAL_WEIL_PAIRING_SEMILINEAR at each level,                   *)
(* CURVE_PIC0_IMAGE_HOMOMORPHISM, RING_POW_EQ_GEN, PADIC_APPR_MUL and        *)
(* PADIC_APPR_EQ. CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS: for such a     *)
(* curve, a prime p and compatible primitive p^n-th roots of unity zeta n    *)
(* there is a pairing e on the Tate module of Pic0 with values in Z_p,       *)
(* additive and Z_p-linear (tate_module_smul) in each argument, inducing     *)
(* every divisorial Weil pairing of level p^n through zeta n, with e b a =   *)
(* -(e a b), and nondegenerate. It carries the hypothesis that Pic0 is       *)
(* divisible in exactly the instance of                                      *)
(* CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_CHAR_ZERO, used only for the      *)
(* nondegeneracy. Route: CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_CHAR_ZERO at   *)
(* each level, the level compatibility                                       *)
(* CURVE_DIVISORIAL_WEIL_PAIRING_TATE_LEVEL_POW and _TATE_LOG_CONG,          *)
(* PADIC_OF_APPR (CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS_GEN),           *)
(* PADIC_INTEGER_EQ_FROM_ROOT_POWERS for the algebraic laws and              *)
(* TATE_MODULE_LIFT for the nondegeneracy.                                   *)
(* CURVE_PIC0_RATIONAL_TATE_MODULE_FIXED_FIELD with the new constants        *)
(* rational_tate_module g p (the Q_p-module (padic_number_field p) of the    *)
(* sequences y of p-power torsion elements of g with y (n+1)^p = y n;        *)
(* IN_RATIONAL_TATE_MODULE for an abelian g) and rational_galois_rep act s   *)
(* (the componentwise action): for a finite group G of automorphisms of l    *)
(* over k with fixed field l0 = subfield_generated l (fixed_field l G),      *)
(* there is an injective Q_p-linear map f of the rational Tate modules of    *)
(* Pic0 over l0 into Pic0 over l whose range is the G-invariant part and     *)
(* which is compatible with the Galois representations of s on l and t on l0 *)
(* when s and t agree on the fixed field (the action on Pic0 is IMAGE        *)
(* (frag_extend (frag_of o IMAGE s))). Route: the pullback P and pushforward *)
(* Q of Pic0 along l0 -> l (CURVE_PIC0_PULLBACK_PUSHFORWARD_SEPARABLE: Q (P  *)
(* x) = x^CARD G, with CURVE_FIXED_FIELD_SETUP from ARTIN_FIXED_FIELD), P (Q *)
(* x) = x^CARD G on invariant classes (CURVE_DIVISOR_GALOIS_SUM), the        *)
(* invariance of pulled-back classes (CURVE_PIC0_PULLBACK_IMAGE), and the    *)
(* descent lemmas RATIONAL_TATE_MODULE_DESCENT_MONO and _DESCENT_IMAGE (N-th *)
(* roots and torsion-freeness in the rational Tate module).                  *)
(* TATE_MODULE_MAP_EXISTS: a group homomorphism f of abelian groups induces  *)
(* a homomorphism t of Tate modules, compatible with tate_module_smul, with  *)
(* t x n = f (x n), injective when f is injective. TATE_MODULE_POW_LIFT: if  *)
(* every set of p^n-torsion elements is finite and each x n is f z for some  *)
(* z killed by p^(n+v), then some w in the Tate module has f (w n) = x n ^   *)
(* (p^v). Route: TATE_MODULE_FINITE_LIFT (Koenig's lemma for the finite sets *)
(* of p^n-torsion elements under the p-th power map, by its own recursion).  *)
(* TATE_MODULE_POW_DIVIDES: x in the Tate module is a p^n-th power of some y *)
(* in the Tate module if and only if x n = 1.                                *)
(* TATE_MODULE_REP_UNIPOTENT_FIXED: for an action of G on the abelian group  *)
(* g by homomorphisms and a subgroup s0 acting unipotently on torsion, if    *)
(* every tau in s0 is gamma^j * x^(l^m) * w^(l^m) with x, w in s0 for every  *)
(* m, then a z in the Tate module fixed by gamma is fixed by every tau in    *)
(* s0. Route: TATE_MODULE_POW, TATE_MODULE_COMPONENT_POW,                    *)
(* GROUP_ACTION_POW_FIXED and GROUP_ACTION_UNIPOTENT_POW.                    *)
(* TATE_MODULE_MEM_ROOT: x is in the Tate module if and only if every x n is *)
(* in g, x 0 = 1 and x (n + 1) ^ p = x n for every n. The file needs         *)
(* FLT/curveweilpair.ml (the divisorial Weil pairing) and                    *)
(* FLT/localfield.ml (padic_integer_ring).                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 71 theorems of this file are kept.  *)



needs "FLT/curveweilpair.ml";;
needs "FLT/localfield.ml";;

(* ------------------------------------------------------------------------- *)
(* The l-adic Tate module of an abelian group.                               *)
(* ------------------------------------------------------------------------- *)

let tate_module = new_definition
`tate_module (g:A group) p =
        subgroup_generated (product_group (:num) (\n:num. g))
         {x | !n. x n IN group_carrier g /\
                  group_pow g (x n) (p EXP n) = group_id g /\
                  group_pow g (x (SUC n)) p = x n}`;;

(* The membership condition of the Tate module.                              *)
let IN_TATE_MODULE = prove
 (`!(g:A group) p x.
        abelian_group g
        ==> (x IN group_carrier(tate_module g p) <=>
             !n. x n IN group_carrier g /\
                 group_pow g (x n) (p EXP n) = group_id g /\
                 group_pow g (x (SUC n)) p = x n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(tate_module (g:A group) p) =
    {x | !n. x n IN group_carrier g /\
             group_pow g (x n) (p EXP n) = group_id g /\
             group_pow g (x (SUC n)) p = x n}`
  SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM]] THEN
  REWRITE_TAC[tate_module] THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  REWRITE_TAC[subgroup_of; PRODUCT_GROUP; SUBSET; IN_ELIM_THM;
              cartesian_product; EXTENSIONAL; IN_UNIV; RESTRICTION] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[];
    SIMP_TAC[GROUP_ID; GROUP_POW_ID];
    SIMP_TAC[GROUP_INV; GSYM GROUP_INV_POW; GROUP_INV_ID];
    ASM_SIMP_TAC[GROUP_MUL; ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID; GROUP_ID]]);;

(* x is in the Tate module if and only if every x n is in g, x 0 = 1 and x   *)
(* (n + 1) ^ p = x n for every n.                                            *)
let TATE_MODULE_MEM_ROOT = prove
 (`!(g:A group) p x.
        abelian_group g
        ==> (x IN group_carrier(tate_module g p) <=>
             (!n. x n IN group_carrier g) /\ x 0 = group_id g /\
             (!n. group_pow g (x (SUC n)) p = x n))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IN_TATE_MODULE] THEN EQ_TAC THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[EXP] THEN
    MESON_TAC[GROUP_POW_1];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[EXP; GROUP_POW_1; GROUP_POW_MUL; GROUP_POW_ID]]);;

(* The multiplication and the identity of the Tate module are                *)
(* componentwise.                                                            *)
let TATE_MODULE_MUL_ID = prove
 (`!(g:A group) p x y.
        group_mul (tate_module g p) x y = (\n. group_mul g (x n) (y n)) /\
        group_id (tate_module g p) = (\n. group_id g)`,
  REWRITE_TAC[tate_module; SUBGROUP_GENERATED; PRODUCT_GROUP; FUN_EQ_THM;
              RESTRICTION; IN_UNIV]);;

(* The inverse of the Tate module is componentwise.                          *)
let TATE_MODULE_INV = prove
 (`!(g:A group) p x.
        group_inv (tate_module g p) x = (\n. group_inv g (x n))`,
  REWRITE_TAC[tate_module; SUBGROUP_GENERATED; PRODUCT_GROUP; FUN_EQ_THM;
              RESTRICTION; IN_UNIV]);;

(* Powers in the Tate module are componentwise.                              *)
let TATE_MODULE_POW = prove
 (`!(g:A group) p y k.
        group_pow (tate_module g p) y k = (\n. group_pow g (y n) k)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; TATE_MODULE_MUL_ID]);;

(* For x in the Tate module, x (k + m) ^ (p^m) = x k.                        *)
let TATE_MODULE_COMPONENT_POW = prove
 (`!(g:A group) p x k m.
        abelian_group g /\ x IN group_carrier(tate_module g p)
        ==> group_pow g (x (k + m)) (p EXP m) = x k`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `abelian_group(g:A group)` THEN
  ASM_SIMP_TAC[IN_TATE_MODULE] THEN DISCH_TAC THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ADD_CLAUSES; EXP; GROUP_POW_1] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_POW]);;

(* x in the Tate module is a p^n-th power of some y in the Tate module if    *)
(* and only if x n = 1.                                                      *)
let TATE_MODULE_POW_DIVIDES = prove
 (`!(g:A group) p n x.
        abelian_group g /\ x IN group_carrier(tate_module g p)
        ==> ((?y. y IN group_carrier(tate_module g p) /\
                  group_pow (tate_module g p) y (p EXP n) = x) <=>
             x n = group_id g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TATE_MODULE_POW] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:num->A`
     (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM))) THEN
    ASM_SIMP_TAC[IN_TATE_MODULE];
    DISCH_TAC THEN EXISTS_TAC `\k. (x:num->A) (k + n)` THEN
    SUBGOAL_THEN
     `!k. (x:num->A) k IN group_carrier g /\
          group_pow g (x k) (p EXP k) = group_id g /\
          group_pow g (x (SUC k)) p = x k`
    ASSUME_TAC THENL [ASM_SMT_TAC[IN_TATE_MODULE]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_TATE_MODULE; FUN_EQ_THM; TATE_MODULE_COMPONENT_POW;
                 ADD_CLAUSES] THEN
    X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `x:num->A`; `n:num`; `k:num`]
      TATE_MODULE_COMPONENT_POW) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ADD_SYM]]);;

(* In an abelian group in which every element has a p-th root, every         *)
(* element killed by p^n is the n-th component of an element of the Tate     *)
(* module.                                                                   *)
let TATE_MODULE_LIFT = prove
 (`!(g:A group) p n y.
        abelian_group g /\
        (!x. x IN group_carrier g
             ==> ?z. z IN group_carrier g /\ group_pow g z p = x) /\
        y IN group_carrier g /\ group_pow g y (p EXP n) = group_id g
        ==> ?b. b IN group_carrier(tate_module g p) /\ b n = y`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `f:A->A` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `!m. ITER m (f:A->A) y IN group_carrier g /\
        group_pow g (ITER m f y) (p EXP m) = y`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER; EXP; GROUP_POW_1; GSYM GROUP_POW_POW];
    ALL_TAC] THEN
  EXISTS_TAC `\m. group_pow g (ITER m (f:A->A) y) (p EXP n)` THEN
  ASM_SIMP_TAC[IN_TATE_MODULE; GROUP_POW] THEN X_GEN_TAC `m:num` THEN
  ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_POW; ITER]);;

(* ------------------------------------------------------------------------- *)
(* Approximations of p-adic integers.                                        *)
(* ------------------------------------------------------------------------- *)

let padic_appr = new_definition
`padic_appr p n (x:num->int->bool) = @m. m < p EXP n /\ &m IN x n`;;

let PADIC_APPR = prove
 (`!p n x.
        ~(p = 0) /\ x IN ring_carrier(padic_integer_ring p)
        ==> padic_appr p n x < p EXP n /\
            x n = ring_coset integer_ring
                   (ideal_generated integer_ring {&p pow n})
                   (&(padic_appr p n x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `j = ideal_generated integer_ring {&p pow n}` THEN
  SUBGOAL_THEN `ring_ideal integer_ring j` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `?a. (x:num->int->bool) n = ring_coset integer_ring j a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `x IN ring_carrier(padic_integer_ring p)` THEN
    EXPAND_TAC "j" THEN
    SIMP_TAC[padic_integer_ring; ADIC_COMPLETION_RING;
             RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_PRINCIPAL; INTEGER_RING;
             IN_UNIV; INTEGER_RING_POW; QUOTIENT_RING_CARRIER] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&p:int) pow n = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `padic_appr p n x < p EXP n /\ &(padic_appr p n x) IN x n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[padic_appr] THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(SPECL [`a:int`; `(&p:int) pow n`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN STRIP_TAC THEN
    EXISTS_TAC `num_of_int(a rem &p pow n)` THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT;
                 GSYM INT_OF_NUM_POW] THEN
    ASM_SIMP_TAC[IN_RING_COSET; RING_COSET_EQ; INTEGER_RING; IN_UNIV] THEN
    EXPAND_TAC "j" THEN
    SIMP_TAC[IDEAL_GENERATED_SING; INTEGER_RING; IN_UNIV; IN_ELIM_THM;
             ring_divides] THEN
    REWRITE_TAC[GSYM int_divides; ring_sub; INTEGER_RING] THEN
    UNDISCH_TAC `(a:int) = a div &p pow n * &p pow n + a rem &p pow n` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[GSYM IN_RING_COSET; INTEGER_RING; IN_UNIV] THEN
  ASM_MESON_TAC[]);;

let PADIC_APPR_EQ = prove
 (`!p x y.
        ~(p = 0) /\
        x IN ring_carrier(padic_integer_ring p) /\
        y IN ring_carrier(padic_integer_ring p)
        ==> (x = y <=> !n. padic_appr p n x = padic_appr p n y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(SPECL [`p:num`; `n:num`; `x:num->int->bool`] PADIC_APPR) THEN
  MP_TAC(SPECL [`p:num`; `n:num`; `y:num->int->bool`] PADIC_APPR) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* The approximation of a product of p-adic integers.                        *)
let PADIC_APPR_MUL = prove
 (`!p n x y.
        ~(p = 0) /\
        x IN ring_carrier(padic_integer_ring p) /\
        y IN ring_carrier(padic_integer_ring p)
        ==> padic_appr p n (ring_mul (padic_integer_ring p) x y) =
            (padic_appr p n x * padic_appr p n y) MOD (p EXP n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ideal_pow integer_ring (ideal_generated integer_ring {&p}) n =
    ideal_generated integer_ring {&p pow n}`
  ASSUME_TAC THENL
   [SIMP_TAC[IDEAL_POW_PRINCIPAL; INTEGER_RING; IN_UNIV; INTEGER_RING_POW];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n:num`; `x:num->int->bool`] PADIC_APPR) THEN
  MP_TAC(SPECL [`p:num`; `n:num`; `y:num->int->bool`] PADIC_APPR) THEN
  MP_TAC(SPECL [`p:num`; `n:num`;
    `ring_mul (padic_integer_ring p) x (y:num->int->bool)`] PADIC_APPR) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  ABBREV_TAC `a = padic_appr p n x` THEN
  ABBREV_TAC `b = padic_appr p n y` THEN
  ABBREV_TAC `c = padic_appr p n (ring_mul (padic_integer_ring p) x y)` THEN
  ABBREV_TAC `j = ideal_generated integer_ring {&p pow n}` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`;
    `x:num->int->bool`; `y:num->int->bool`; `n:num`; `&a:int`; `&b:int`]
    ADIC_COMPLETION_RING_MUL_COMPONENT) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[padic_integer_ring]) THEN
  ASM_REWRITE_TAC[GSYM padic_integer_ring; INTEGER_RING; IN_UNIV] THEN
  SUBGOAL_THEN `ring_ideal integer_ring j` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; INTEGER_RING; IN_UNIV] THEN
  EXPAND_TAC "j" THEN
  SIMP_TAC[IDEAL_GENERATED_SING; INTEGER_RING; IN_UNIV; IN_ELIM_THM;
           ring_divides] THEN
  REWRITE_TAC[GSYM int_divides; ring_sub; INTEGER_RING] THEN
  DISCH_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p EXP n` THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; CONG_RMOD] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

(* The components of a sum in an adic completion.                            *)
let ADIC_COMPLETION_RING_ADD_COMPONENT = prove
 (`!r (j:A->bool) x y n a b.
        x IN ring_carrier(adic_completion_ring r j) /\
        y IN ring_carrier(adic_completion_ring r j) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x n = ring_coset r (ideal_pow r j n) a /\
        y n = ring_coset r (ideal_pow r j n) b
        ==> ring_add (adic_completion_ring r j) x y n =
            ring_coset r (ideal_pow r j n) (ring_add r a b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  REWRITE_TAC[ring_homomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:num->A->bool`; `y:num->A->bool`] o
    last o butlast o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) n`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW; ring_homomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`] o last o butlast o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* The approximation of a sum of p-adic integers.                            *)
let PADIC_APPR_ADD = prove
 (`!p n x y.
        ~(p = 0) /\
        x IN ring_carrier(padic_integer_ring p) /\
        y IN ring_carrier(padic_integer_ring p)
        ==> padic_appr p n (ring_add (padic_integer_ring p) x y) =
            (padic_appr p n x + padic_appr p n y) MOD (p EXP n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ideal_pow integer_ring (ideal_generated integer_ring {&p}) n =
    ideal_generated integer_ring {&p pow n}`
  ASSUME_TAC THENL
   [SIMP_TAC[IDEAL_POW_PRINCIPAL; INTEGER_RING; IN_UNIV; INTEGER_RING_POW];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n:num`; `x:num->int->bool`] PADIC_APPR) THEN
  MP_TAC(SPECL [`p:num`; `n:num`; `y:num->int->bool`] PADIC_APPR) THEN
  MP_TAC(SPECL [`p:num`; `n:num`;
    `ring_add (padic_integer_ring p) x (y:num->int->bool)`] PADIC_APPR) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  ABBREV_TAC `a = padic_appr p n x` THEN
  ABBREV_TAC `b = padic_appr p n y` THEN
  ABBREV_TAC `c = padic_appr p n (ring_add (padic_integer_ring p) x y)` THEN
  ABBREV_TAC `j = ideal_generated integer_ring {&p pow n}` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`;
    `x:num->int->bool`; `y:num->int->bool`; `n:num`; `&a:int`; `&b:int`]
    ADIC_COMPLETION_RING_ADD_COMPONENT) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[padic_integer_ring]) THEN
  ASM_REWRITE_TAC[GSYM padic_integer_ring; INTEGER_RING; IN_UNIV] THEN
  SUBGOAL_THEN `ring_ideal integer_ring j` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; INTEGER_RING; IN_UNIV] THEN
  EXPAND_TAC "j" THEN
  SIMP_TAC[IDEAL_GENERATED_SING; INTEGER_RING; IN_UNIV; IN_ELIM_THM;
           ring_divides] THEN
  REWRITE_TAC[GSYM int_divides; ring_sub; INTEGER_RING] THEN
  DISCH_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p EXP n` THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; CONG_RMOD] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_POW] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

(* The approximations of the p-adic integer 0 are 0.                         *)
let PADIC_APPR_0 = prove
 (`!p n. ~(p = 0) ==> padic_appr p n (ring_0(padic_integer_ring p)) = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `ring_0(padic_integer_ring p)`]
   PADIC_APPR) THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `ring_0(padic_integer_ring p)`;
                 `ring_0(padic_integer_ring p)`] PADIC_APPR_ADD) THEN
  SUBGOAL_THEN
   `ring_add (padic_integer_ring p) (ring_0 (padic_integer_ring p))
             (ring_0 (padic_integer_ring p)) = ring_0 (padic_integer_ring p)`
  SUBST1_TAC THENL [SIMP_TAC[RING_ADD_LZERO; RING_0]; ALL_TAC] THEN
  REWRITE_TAC[RING_0] THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`padic_appr p n (ring_0(padic_integer_ring p))`,`a:num`) THEN
  GEN_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a + a:num`; `p EXP n`] MOD_CASES) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* Consecutive approximations of a p-adic integer are congruent.             *)
let PADIC_APPR_SUC = prove
 (`!p n x.
        ~(p = 0) /\ x IN ring_carrier(padic_integer_ring p)
        ==> (padic_appr p (SUC n) x == padic_appr p n x) (mod (p EXP n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:num->int->bool) (SUC n) SUBSET x n` MP_TAC THENL
   [UNDISCH_TAC `x IN ring_carrier(padic_integer_ring p)` THEN
    SIMP_TAC[padic_integer_ring; ADIC_COMPLETION_RING;
             RING_IDEAL_IDEAL_GENERATED; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n:num`; `x:num->int->bool`] PADIC_APPR) THEN
  MP_TAC(SPECL [`p:num`; `SUC n`; `x:num->int->bool`] PADIC_APPR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c1 = padic_appr p (SUC n) x` THEN
  ABBREV_TAC `c0 = padic_appr p n x` THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(x:num->int->bool) (SUC n) SUBSET x n` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `&c1:int`) THEN
  SIMP_TAC[IN_RING_COSET; RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED;
           INTEGER_RING; IN_UNIV; IDEAL_GENERATED_SING; IN_ELIM_THM;
           ring_divides] THEN
  REWRITE_TAC[GSYM int_divides; ring_sub; INTEGER_RING; num_congruent;
              GSYM INT_OF_NUM_POW; INT_ADD_RINV;
              INTEGER_RULE `!x:int. x divides &0`] THEN
  CONV_TAC INTEGER_RULE);;

(* A p-adic integer with prescribed compatible approximations.               *)
let PADIC_OF_APPR = prove
 (`!p f. ~(p = 0) /\ (!n. f n < p EXP n) /\
         (!n. (f (SUC n) == f n) (mod (p EXP n)))
         ==> ?x. x IN ring_carrier(padic_integer_ring p) /\
                 !n. padic_appr p n x = f n`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\n. ring_coset integer_ring
                   (ideal_generated integer_ring {&p pow n}) (&(f n):int)` THEN
  MATCH_MP_TAC(TAUT `!a b. a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [SIMP_TAC[padic_integer_ring; ADIC_COMPLETION_RING;
             RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_PRINCIPAL; INTEGER_RING;
             IN_UNIV; INTEGER_RING_POW; QUOTIENT_RING_CARRIER] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `n:num` THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    SIMP_TAC[SUBSET; IN_RING_COSET; RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED;
             INTEGER_RING; IN_UNIV; IDEAL_GENERATED_SING; IN_ELIM_THM;
             ring_divides] THEN
    REWRITE_TAC[GSYM int_divides; ring_sub; INTEGER_RING] THEN
    UNDISCH_THEN `!n. (f (SUC n) == f n) (mod (p EXP n))`
     (MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_POW; INT_POW] THEN
    CONV_TAC INTEGER_RULE;
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`p:num`; `n:num`;
      `\n. ring_coset integer_ring
            (ideal_generated integer_ring {&p pow n}) (&(f n):int)`]
      PADIC_APPR) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`padic_appr p n (\n. ring_coset integer_ring
            (ideal_generated integer_ring {&p pow n}) (&(f n):int))`,
             `m:num`) THEN
    X_GEN_TAC `m:num` THEN
    SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED; INTEGER_RING;
             IN_UNIV; IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides] THEN
    REWRITE_TAC[GSYM int_divides; ring_sub; INTEGER_RING] THEN STRIP_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p EXP n` THEN
    ASM_REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_POW] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE]);;

(* padic_appr of the image of a natural number m is m MOD p^n.               *)
let PADIC_APPR_RING_OF_NUM = prove
 (`!p n m. prime p
           ==> padic_appr p n (ring_of_num (padic_integer_ring p) m) =
               m MOD (p EXP n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `n:num`;
                 `ring_of_num (padic_integer_ring p) m`] PADIC_APPR) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN
   `ring_of_num (padic_integer_ring p) m = padic_integer_map p (&m)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(MP_TAC o SPEC `m:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[INTEGER_RING_OF_NUM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `a = padic_appr p n (padic_integer_map p (&m))` THEN
  REWRITE_TAC[padic_integer_map; adic_completion_ring_map] THEN
  SIMP_TAC[IDEAL_POW_PRINCIPAL; INTEGER_RING; IN_UNIV; INTEGER_RING_POW] THEN
  SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED; INTEGER_RING;
           IN_UNIV] THEN
  SIMP_TAC[IDEAL_GENERATED_SING; INTEGER_RING; IN_UNIV; IN_ELIM_THM;
           ring_divides] THEN
  REWRITE_TAC[GSYM int_divides; ring_sub; INTEGER_RING] THEN
  STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p EXP n` THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; CONG_RMOD] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_POW] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

(* RING_POW_MOD_ORDER with the order given as N.                             *)
let RING_POW_MOD_ORDER_EQ = prove
 (`!r (z:A) m N.
        z IN ring_carrier r /\ ring_order r z = N /\ ~(N = 0)
        ==> ring_pow r z (m MOD N) = ring_pow r z m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `m MOD N`; `m:num`] RING_POW_EQ_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONG_LMOD; CONG_REFL]);;

(* Every root of unity of the order of z is a power of z.                    *)
let RING_PRIMITIVE_ROOT_POWER = prove
 (`!r (z:A) x.
        integral_domain r /\ z IN ring_carrier r /\ ~(ring_order r z = 0) /\
        x IN ring_carrier r /\ ring_pow r x (ring_order r z) = ring_1 r
        ==> ?m. m < ring_order r z /\ ring_pow r z m = x`,
  REPEAT GEN_TAC THEN ABBREV_TAC `N = ring_order r (z:A)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:num`]
    INTEGRAL_DOMAIN_ROOTS_OF_UNITY_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_pow r (z:A) N = ring_1 r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `z:A`; `N:num`] RING_ORDER_DIVIDES) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `x:A` th) THEN
    MP_TAC(SPEC `z:A` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  SUBGOAL_THEN `ring_order r (g:A) = N /\ coprime(j,N)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `g:A`; `j:num`] RING_ORDER_POW_GEN) THEN
    MP_TAC(ISPECL [`r:A ring`; `g:A`; `N:num`] RING_ORDER_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_order r (g:A)`,`d:num`) THEN GEN_TAC THEN
    ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_MESON_TAC[DIVIDES_ONE; COPRIME_0];
      DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `d:num = N` SUBST_ALL_TAC THENL
       [MP_TAC(SPECL [`d:num`; `gcd(d:num,j)`] DIV_LE) THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `N = N DIV gcd(N,j)` THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[DIV_EQ_SELF] THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`j:num`; `1`; `N:num`] CONG_SOLVE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
  EXISTS_TAC `(i * k) MOD N` THEN ASM_REWRITE_TAC[MOD_LT_EQ] THEN
  SUBGOAL_THEN `((i * k) MOD N == i * k) (mod N)` MP_TAC THENL
   [REWRITE_TAC[CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
  SPEC_TAC(`(i * k) MOD N`,`m:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_THEN `ring_pow r (g:A) k = x` (SUBST1_TAC o SYM) THEN
  UNDISCH_THEN `ring_pow r (g:A) j = z` (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_POW_POW; RING_POW_EQ_GEN] THEN
  UNDISCH_TAC `(j * i == 1) (mod N)` THEN
  UNDISCH_TAC `(m:num == i * k) (mod N)` THEN CONV_TAC NUMBER_RULE);;

(* Two p-adic integers are equal when they give the same powers zeta n ^     *)
(* padic_appr p n of primitive p^n-th roots of unity zeta n for all n.       *)
let PADIC_INTEGER_EQ_FROM_ROOT_POWERS = prove
 (`!(k:A ring) p zeta a b.
        ~(p = 0) /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        a IN ring_carrier(padic_integer_ring p) /\
        b IN ring_carrier(padic_integer_ring p) /\
        (!n. ring_pow k (zeta n) (padic_appr p n a) =
             ring_pow k (zeta n) (padic_appr p n b))
        ==> a = b`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PADIC_APPR_EQ] THEN
  X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[RING_POW_EQ_GEN; EXP_EQ_0; CONG; MOD_LT; PADIC_APPR]);;

(* Approximations of a p-adic integer agree modulo p^m from level m on.      *)
let PADIC_APPR_CONG = prove
 (`!p m n x.
        ~(p = 0) /\ x IN ring_carrier(padic_integer_ring p) /\ m <= n
        ==> (padic_appr p n x == padic_appr p m x) (mod (p EXP m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN SPEC_TAC(`d:num`,`d:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; CONG_REFL] THEN
  MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `padic_appr p (m + d) x` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
  EXISTS_TAC `p EXP (m + d)` THEN
  ASM_SIMP_TAC[PADIC_APPR_SUC; EXP_ADD; DIVIDES_RMUL; DIVIDES_REFL]);;

(* On an element killed by p^m and by p^n, the powers by the                 *)
(* approximations of level m and n of a p-adic integer agree.                *)
let GROUP_POW_PADIC_APPR_CONG = prove
 (`!g (x:A) p a m n.
        ~(p = 0) /\ x IN group_carrier g /\
        a IN ring_carrier(padic_integer_ring p) /\
        group_pow g x (p EXP m) = group_id g /\
        group_pow g x (p EXP n) = group_id g
        ==> group_pow g x (padic_appr p m a) =
            group_pow g x (padic_appr p n a)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
  MP_TAC(ARITH_RULE `m <= n:num \/ n <= m`) THEN STRIP_TAC THENL
   [ONCE_REWRITE_TAC[CONG_SYM] THEN MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
    EXISTS_TAC `p EXP m`;
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `p EXP n`] THEN
  ASM_SIMP_TAC[PADIC_APPR_CONG; GSYM GROUP_POW_EQ_ID]);;

(* A nonzero p-adic integer divides a power of p.                            *)
let PADIC_INTEGER_DIVIDES_P_POW = prove
 (`!p b. prime p /\ b IN ring_carrier(padic_integer_ring p) /\
         ~(b = ring_0(padic_integer_ring p))
         ==> ?n. ring_divides (padic_integer_ring p) b
                  (ring_of_num (padic_integer_ring p) (p EXP n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN
   `padic_integer_map p (&p) = ring_of_num (padic_integer_ring p) p`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`;
    `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`;
    `ideal_generated (padic_integer_ring p) {b:num->int->bool}`]
   DVR_IDEAL_MAXIMAL_POW) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
               SING_SUBSET; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `ring_of_num (padic_integer_ring p) p`; `n:num`]
    IDEAL_POW_PRINCIPAL) THEN
  REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `b:num->int->bool`;
    `ring_pow (padic_integer_ring p) (ring_of_num (padic_integer_ring p) p) n`]
    IDEALS_GENERATED_SING_EQ) THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_NUM; ring_associates; RING_OF_NUM_EXP] THEN
  ASM_MESON_TAC[]);;

(* Every p-adic number times some power of p is a p-adic integer.            *)
let PADIC_NUMBER_FIELD_PRESENTATION = prove
 (`!p c. prime p /\ c IN ring_carrier(padic_number_field p)
         ==> ?j a. a IN ring_carrier(padic_integer_ring p) /\
                   ring_mul (padic_number_field p) c
                    (ring_of_num (padic_number_field p) (p EXP j)) =
                   padic_integer_inclusion p a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_NUMBER_FIELD) THEN
  REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->int->bool`
   (X_CHOOSE_THEN `b:num->int->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`p:num`; `b:num->int->bool`] PADIC_INTEGER_DIVIDES_P_POW) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `w:num->int->bool` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `ring_mul (padic_integer_ring p) a w`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th])
    THEN
  SUBGOAL_THEN
   `padic_integer_inclusion p b IN ring_carrier(padic_number_field p) /\
    padic_integer_inclusion p w IN ring_carrier(padic_number_field p)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[ring_homomorphism; SUBSET;
     FORALL_IN_IMAGE] o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The Z_p-module structure of the Tate module.                              *)
(* ------------------------------------------------------------------------- *)

let tate_module_smul = new_definition
 `tate_module_smul (g:A group) p a x =
        (\n. group_pow g (x n) (padic_appr p n a))`;;

(* The action preserves the Tate module.                                     *)
let TATE_MODULE_SMUL = prove
 (`!(g:A group) p a x.
        abelian_group g /\ ~(p = 0) /\
        a IN ring_carrier(padic_integer_ring p) /\
        x IN group_carrier(tate_module g p)
        ==> tate_module_smul g p a x IN group_carrier(tate_module g p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `x IN group_carrier(tate_module (g:A group) p)` THEN
  ASM_SIMP_TAC[IN_TATE_MODULE; tate_module_smul] THEN
  DISCH_TAC THEN X_GEN_TAC `n:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `SUC n`) THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM GROUP_POW_POW] THEN
    ASM_SIMP_TAC[GROUP_POW_ID];
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM GROUP_POW_POW] THEN
    ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `p EXP n` THEN
    ASM_SIMP_TAC[PADIC_APPR_SUC; GSYM GROUP_POW_EQ_ID]]);;

(* A group homomorphism f of abelian groups induces a homomorphism t of Tate *)
(* modules, compatible with the Z_p-action tate_module_smul, with t x n = f  *)
(* (x n), and injective when f is injective.                                 *)
let TATE_MODULE_MAP_EXISTS = prove
 (`!(g:A group) (g':B group) p f.
        abelian_group g /\ abelian_group g' /\
        group_homomorphism (g,g') f
        ==> ?t. group_homomorphism (tate_module g p,tate_module g' p) t /\
                (!a x. x IN group_carrier(tate_module g p)
                       ==> t(tate_module_smul g p a x) =
                           tate_module_smul g' p a (t x)) /\
                (!x n. x IN group_carrier(tate_module g p)
                       ==> t x n = f(x n)) /\
                ((!x y. x IN group_carrier g /\ y IN group_carrier g /\
                        f x = f y ==> x = y)
                 ==> (!x y. x IN group_carrier(tate_module g p) /\
                            y IN group_carrier(tate_module g p) /\
                            t x = t y ==> x = y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GSYM o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  MP_TAC(ASSUME `group_homomorphism (g:A group,g':B group) f`) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  EXISTS_TAC `\(x:num->A) (n:num). (f:A->B)(x n)` THEN
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
               TATE_MODULE_MUL_ID; TATE_MODULE_INV; IN_TATE_MODULE;
               tate_module_smul; FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Adjointness of the Tate-level Weil pairings.                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_ADJOINT = prove
 (`!(k:A ring) (l:B ring) (l':C ring) (h:A->B) (h':A->C) p zeta e e' s t
   cs ct a b.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        field_extension (k,l') h' /\ curve_has_principal_divisors (k,l') h' /\
        prime p /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
               y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> e x y IN ring_carrier(padic_integer_ring p)) /\
        (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e x y))) /\
        (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l') h') p) /\
               y IN group_carrier(tate_module (curve_pic0 (k,l') h') p)
               ==> e' x y IN ring_carrier(padic_integer_ring p)) /\
        (!n w x y. curve_divisorial_weil_pairing (k,l') h' (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l') h') p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l') h') p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e' x y))) /\
        (!n. ?w. curve_divisorial_weil_pairing (k,l) h (p EXP n) w) /\
        (!n. ?w. curve_divisorial_weil_pairing (k,l') h' (p EXP n) w) /\
        group_homomorphism (curve_pic0 (k,l) h,curve_pic0 (k,l') h') s /\
        group_homomorphism (curve_pic0 (k,l') h',curve_pic0 (k,l) h) t /\
        (!n w w' x y.
            curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
            curve_divisorial_weil_pairing (k,l') h' (p EXP n) w' /\
            x IN group_carrier(curve_pic0 (k,l) h) /\
            group_pow (curve_pic0 (k,l) h) x (p EXP n) =
            group_id(curve_pic0 (k,l) h) /\
            y IN group_carrier(curve_pic0 (k,l') h') /\
            group_pow (curve_pic0 (k,l') h') y (p EXP n) =
            group_id(curve_pic0 (k,l') h')
            ==> w' (s x) y = w x (t y)) /\
        (!x n. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> cs x n = s (x n)) /\
        (!y n. y IN group_carrier(tate_module (curve_pic0 (k,l') h') p)
               ==> ct y n = t (y n)) /\
        a IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        b IN group_carrier(tate_module (curve_pic0 (k,l') h') p)
        ==> e' (cs a) b = e a (ct b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(curve_pic0 (k:A ring,l:B ring) h) /\
                abelian_group(curve_pic0 (k:A ring,l':C ring) h')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_CURVE_PIC0; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p:num = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (cs:(num->(B->bool)frag->bool)->num->(C->bool)frag->bool) a n =
        (s:((B->bool)frag->bool)->((C->bool)frag->bool))
        ((a:num->(B->bool)frag->bool) n) /\
        (ct:(num->(C->bool)frag->bool)->num->(B->bool)frag->bool) b n =
        (t:((C->bool)frag->bool)->((B->bool)frag->bool))
        ((b:num->(C->bool)frag->bool) n)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (a:num->(B->bool)frag->bool) n IN
        group_carrier(curve_pic0 (k:A ring,l:B ring) h) /\
        group_pow (curve_pic0 (k,l) h) (a n) (p EXP n) =
        group_id(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) (a (SUC n)) p = a n /\
        (b:num->(C->bool)frag->bool) n IN
        group_carrier(curve_pic0 (k:A ring,l':C ring) h') /\
        group_pow (curve_pic0 (k,l') h') (b n) (p EXP n) =
        group_id(curve_pic0 (k,l') h') /\
        group_pow (curve_pic0 (k,l') h') (b (SUC n)) p = b n`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(cs:(num->(B->bool)frag->bool)->num->(C->bool)frag->bool) a IN
    group_carrier(tate_module (curve_pic0 (k:A ring,l':C ring) h') p) /\
    (ct:(num->(C->bool)frag->bool)->num->(B->bool)frag->bool) b IN
    group_carrier(tate_module (curve_pic0 (k:A ring,l:B ring) h) p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_TATE_MODULE] THEN CONJ_TAC THEN X_GEN_TAC `n:num` THEN
    REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; group_homomorphism; SUBSET;
                  FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`;
    `(e':(num->(C->bool)frag->bool)->(num->(C->bool)frag->bool)->
         num->int->bool) (cs(a:num->(B->bool)frag->bool)) b`;
    `(e:(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->
         num->int->bool) a (ct(b:num->(C->bool)frag->bool))`]
    PADIC_APPR_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC
   `w':((C->bool)frag->bool)->((C->bool)frag->bool)->A` o SPEC `n:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC
   `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A` o SPEC `n:num`) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `(zeta:num->A) n`] RING_POW_EQ_LT) THEN
  ASM_SIMP_TAC[PADIC_APPR] THEN
  TRANS_TAC EQ_TRANS
   `(w':((C->bool)frag->bool)->((C->bool)frag->bool)->A)
    ((s:((B->bool)frag->bool)->((C->bool)frag->bool))
     ((a:num->(B->bool)frag->bool) n)) ((b:num->(C->bool)frag->bool) n)` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(w:((B->bool)frag->bool)->((B->bool)frag->bool)->A)
    ((a:num->(B->bool)frag->bool) n)
    ((t:((C->bool)frag->bool)->((B->bool)frag->bool))
     ((b:num->(C->bool)frag->bool) n))` THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Correspondences and the Tate-level Weil pairings.                         *)
(* ------------------------------------------------------------------------- *)

(* Two divisorial Weil pairings of one level agree on torsion pairs          *)
(* (the definition and CURVE_DIVISORIAL_WEIL_PAIRING_DATUM_PAIR).            *)
let CURVE_DIVISORIAL_WEIL_PAIRING_UNIQUE = prove
 (`!k l (h:A->B) n w w' x y.
        field_extension (k,l) h /\
        curve_divisorial_weil_pairing (k,l) h n w /\
        curve_divisorial_weil_pairing (k,l) h n w' /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> w x y = w' x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `x:(B->bool)frag->bool`; `x:(B->bool)frag->bool`;
    `y:(B->bool)frag->bool`] CURVE_DIVISORIAL_WEIL_PAIRING_DATUM_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXPAND_TAC ["x"; "y"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[curve_divisorial_weil_pairing]) THEN
  ASM_SMT_TAC[]);;

let CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_CORRESPONDENCE = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) p zeta e cs ct a b.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        field_extension (l,l') j1 /\ field_extension (l,l') j2 /\
        (!c. c IN ring_carrier k ==> j2(h c) = j1(h c)) /\
        curve_has_principal_divisors (k,l') (j1 o h) /\
        finite_extension (l,l') j1 /\ finite_extension (l,l') j2 /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j1 o h) w /\
                           !z. z IN ring_carrier l ==> (j1 z IN w <=> z IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j1
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j1 o h) w) =
                 extension_degree (l,l') j1 * curve_place_degree (k,l) h v) /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j2 o h) w /\
                           !z. z IN ring_carrier l ==> (j2 z IN w <=> z IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j2
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j2 o h) w) =
                 extension_degree (l,l') j2 * curve_place_degree (k,l) h v) /\
        (!d. d IN curve_principal_divisors (k,l') (j1 o h)
             ==> curve_divisor_pushforward (l,l') j1 d IN
                 curve_principal_divisors (k,l) h) /\
        (!d. d IN curve_principal_divisors (k,l') (j2 o h)
             ==> curve_divisor_pushforward (l,l') j2 d IN
                 curve_principal_divisors (k,l) h) /\
        prime p /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
               y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> e x y IN ring_carrier(padic_integer_ring p)) /\
        (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e x y))) /\
        (!a n. a IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> cs a n =
                 right_coset (free_abelian_group {v | curve_place (k,l) h v})
                  (curve_principal_divisors (k,l) h INTER
                   {z | curve_divisor_degree (k,l) h z = &0})
                  (curve_divisor_pushforward (l,l') j2
                    (curve_divisor_pullback (k,l,l') h j1 (@d. d IN a n)))) /\
        (!b n. b IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> ct b n =
                 right_coset (free_abelian_group {v | curve_place (k,l) h v})
                  (curve_principal_divisors (k,l) h INTER
                   {z | curve_divisor_degree (k,l) h z = &0})
                  (curve_divisor_pushforward (l,l') j1
                    (curve_divisor_pullback (k,l,l') h j2 (@d. d IN b n)))) /\
        a IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        b IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
        ==> e (cs a) b = e a (ct b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_has_principal_divisors (k:A ring,l:B ring) h /\ ~(p = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[curve_over; PRIME_IMP_NZ]; ALL_TAC] THEN
  ABBREV_TAC
   `s = \c:(B->bool)frag->bool.
          right_coset
           (free_abelian_group
             {v | curve_place (k:A ring,l:B ring) (h:A->B) v})
           (curve_principal_divisors (k,l) h INTER
            {z | curve_divisor_degree (k,l) h z = &0})
           (curve_divisor_pushforward (l,l':C ring) (j2:B->C)
             (curve_divisor_pullback (k,l,l') h (j1:B->C) (@d. d IN c)))` THEN
  ABBREV_TAC
   `t = \c:(B->bool)frag->bool.
          right_coset
           (free_abelian_group
             {v | curve_place (k:A ring,l:B ring) (h:A->B) v})
           (curve_principal_divisors (k,l) h INTER
            {z | curve_divisor_degree (k,l) h z = &0})
           (curve_divisor_pushforward (l,l':C ring) (j1:B->C)
             (curve_divisor_pullback (k,l,l') h (j2:B->C) (@d. d IN c)))` THEN
  SUBGOAL_THEN
   `group_homomorphism (curve_pic0 (k:A ring,l:B ring) h,curve_pic0 (k,l) h)
      (s:((B->bool)frag->bool)->(B->bool)frag->bool) /\
    group_homomorphism (curve_pic0 (k,l) h,curve_pic0 (k,l) h)
      (t:((B->bool)frag->bool)->(B->bool)frag->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                     `j2:B->C`] CURVE_PIC0_CORRESPONDENCE);
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                     `j1:B->C`] CURVE_PIC0_CORRESPONDENCE)] THEN
    ANTS_TAC THEN ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x n. x IN
           group_carrier(tate_module (curve_pic0 (k:A ring,l:B ring) h) p)
           ==> cs x n =
               (s:((B->bool)frag->bool)->(B->bool)frag->bool) (x n)) /\
    (!y n. y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
           ==> ct y n = (t:((B->bool)frag->bool)->(B->bool)frag->bool) (y n))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?w. curve_divisorial_weil_pairing (k:A ring,l:B ring) (h:A->B)
              (p EXP n) w`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_CHAR_ZERO THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n w w' x y.
      curve_divisorial_weil_pairing (k:A ring,l:B ring) (h:A->B)
        (p EXP n) w /\
      curve_divisorial_weil_pairing (k,l) h (p EXP n) w' /\
      x IN group_carrier(curve_pic0 (k,l) h) /\
      group_pow (curve_pic0 (k,l) h) x (p EXP n) =
      group_id(curve_pic0 (k,l) h) /\
      y IN group_carrier(curve_pic0 (k,l) h) /\
      group_pow (curve_pic0 (k,l) h) y (p EXP n) =
      group_id(curve_pic0 (k,l) h)
      ==> w' ((s:((B->bool)frag->bool)->(B->bool)frag->bool) x) y =
          w x ((t:((B->bool)frag->bool)->(B->bool)frag->bool) y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:((B->bool)frag->bool)->(B->bool)frag->bool) x IN
        group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
      group_pow (curve_pic0 (k,l) h) (s x) (p EXP n) =
        group_id(curve_pic0 (k,l) h) /\
      (t:((B->bool)frag->bool)->(B->bool)frag->bool) y IN
        group_carrier(curve_pic0 (k,l) h) /\
      group_pow (curve_pic0 (k,l) h) (t y) (p EXP n) =
        group_id(curve_pic0 (k,l) h)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      ASM_SMT_TAC[group_homomorphism; GROUP_HOMOMORPHISM_POW; SUBSET;
                    FUN_IN_IMAGE];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(w:((B->bool)frag->bool)->((B->bool)frag->bool)->A)
        ((s:((B->bool)frag->bool)->(B->bool)frag->bool) x) y` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[CURVE_DIVISORIAL_WEIL_PAIRING_UNIQUE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                   `j2:B->C`; `p EXP n`;
                   `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
                   `x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`;
                   `(s:((B->bool)frag->bool)->(B->bool)frag->bool) x`;
                   `(t:((B->bool)frag->bool)->(B->bool)frag->bool) y`]
      CURVE_DIVISORIAL_WEIL_PAIRING_CORRESPONDENCE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[EXP_EQ_0] THEN MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
      REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let fv s = find (fun v -> fst(dest_var v) = s)
                    (itlist (union o frees o concl o snd) asl (frees w)) in
    MP_TAC(ISPECL (map fv ["k"; "l"; "l"; "h"; "h"; "p"; "zeta"; "e"; "e";
                           "s"; "t"; "cs"; "ct"; "a"; "b"])
                  CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_ADJOINT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Semilinearity of the Tate-level Weil pairings.                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_SEMILINEAR = prove
 (`!k l (h:A->B) p zeta e s t chi r a b.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        prime p /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
               y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> e x y IN ring_carrier(padic_integer_ring p)) /\
        (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e x y))) /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        chi IN ring_carrier(padic_integer_ring p) /\
        (!n. t(zeta n) = ring_pow k (zeta n) (padic_appr p n chi)) /\
        (!x n. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> r x n = IMAGE (frag_extend (frag_of o IMAGE s)) (x n)) /\
        a IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        b IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
        ==> e (r a) (r b) = ring_mul (padic_integer_ring p) chi (e a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_has_principal_divisors (k:A ring,l:B ring) h /\ ~(p = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[curve_over; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(curve_pic0 (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_CURVE_PIC0; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?w. curve_divisorial_weil_pairing (k:A ring,l:B ring) (h:A->B)
             (p EXP n) w`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_CHAR_ZERO THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (t:A->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms];
    ALL_TAC] THEN
  ABBREV_TAC `f = IMAGE (frag_extend (frag_of o IMAGE (s:B->B)))` THEN
  SUBGOAL_THEN
   `group_homomorphism (curve_pic0 (k:A ring,l:B ring) h,curve_pic0 (k,l) h)
                       (f:((B->bool)frag->bool)->((B->bool)frag->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN
    EXISTS_TAC `t:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (a:num->(B->bool)frag->bool) n IN
        group_carrier(curve_pic0 (k:A ring,l:B ring) h) /\
        group_pow (curve_pic0 (k,l) h) (a n) (p EXP n) =
        group_id(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) (a (SUC n)) p = a n /\
        (b:num->(B->bool)frag->bool) n IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) (b n) (p EXP n) =
        group_id(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) (b (SUC n)) p = b n`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (r:(num->(B->bool)frag->bool)->num->(B->bool)frag->bool) a n =
        (f:((B->bool)frag->bool)->((B->bool)frag->bool)) (a n) /\
        r b n = f(b n)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:(num->(B->bool)frag->bool)->num->(B->bool)frag->bool) a IN
    group_carrier(tate_module (curve_pic0 (k:A ring,l:B ring) h) p) /\
    r b IN group_carrier(tate_module (curve_pic0 (k,l) h) p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_TATE_MODULE] THEN CONJ_TAC THEN X_GEN_TAC `n:num` THEN
    REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; group_homomorphism; SUBSET;
                  FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`;
    `(e:(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->
        num->int->bool) (r(a:num->(B->bool)frag->bool)) (r b)`;
    `ring_mul (padic_integer_ring p) chi
      ((e:(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->
          num->int->bool) a b)`]
    PADIC_APPR_EQ) THEN
  ASM_SIMP_TAC[RING_MUL; PADIC_APPR_MUL] THEN
  DISCH_THEN(K ALL_TAC) THEN X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC
   `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A` o SPEC `n:num`) THEN
  MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p EXP n` THEN
  ASM_SIMP_TAC[PADIC_APPR; MOD_LT_EQ; EXP_EQ_0; CONG_RMOD] THEN
  MP_TAC(ISPECL [`k:A ring`; `(zeta:num->A) n`] RING_POW_EQ_GEN) THEN
  ASM_SIMP_TAC[EXP_EQ_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  TRANS_TAC EQ_TRANS
   `(w:((B->bool)frag->bool)->((B->bool)frag->bool)->A)
    ((r:(num->(B->bool)frag->bool)->num->(B->bool)frag->bool) a n)
    (r b n)` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p EXP n`;
    `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`; `s:B->B`; `t:A->A`;
    `(a:num->(B->bool)frag->bool) n`; `(b:num->(B->bool)frag->bool) n`]
    CURVE_DIVISORIAL_WEIL_PAIRING_SEMILINEAR) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(w:((B->bool)frag->bool)->((B->bool)frag->bool)->A)
    ((a:num->(B->bool)frag->bool) n) ((b:num->(B->bool)frag->bool) n) =
    ring_pow k ((zeta:num->A) n)
     (padic_appr p n
       ((e:(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->
           num->int->bool) a b))`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(zeta:num->A) n IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `t:A->A`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_POW_POW]));;

(* ------------------------------------------------------------------------- *)
(* Existence of the Tate-level Weil pairing.                                 *)
(* ------------------------------------------------------------------------- *)

(* A divisorial Weil pairing on a power in the right argument.               *)
let CURVE_DIVISORIAL_WEIL_PAIRING_POW_RIGHT = prove
 (`!k l (h:A->B) n e x y m.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> e x (group_pow (curve_pic0 (k,l) h) y m) = ring_pow k (e x y) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THEN
  REWRITE_TAC[group_pow; ring_pow] THENL
   [ASM_SMT_TAC[CURVE_DIVISORIAL_WEIL_PAIRING_ID_RIGHT];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_MUL_RIGHT THEN
    EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[GROUP_POW] THEN
    ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID]]);;

(* A divisorial Weil pairing on a power in the left argument.                *)
let CURVE_DIVISORIAL_WEIL_PAIRING_POW_LEFT = prove
 (`!k l (h:A->B) n e x y m.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> e (group_pow (curve_pic0 (k,l) h) x m) y = ring_pow k (e x y) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THEN
  REWRITE_TAC[group_pow; ring_pow] THENL
   [ASM_SMT_TAC[CURVE_DIVISORIAL_WEIL_PAIRING_ID_LEFT];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT THEN
    EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[GROUP_POW] THEN
    ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID]]);;

(* The n-th component of an element of the Tate module of Pic0 is a class    *)
(* of Pic0 killed by p^n.                                                    *)
let CURVE_PIC0_TATE_MODULE_TORSION = prove
 (`!k l (h:A->B) p x n.
        field_extension (k,l) h /\
        x IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
        ==> x n IN group_carrier(curve_pic0 (k,l) h) /\
            group_pow (curve_pic0 (k,l) h) (x n) (p EXP n) =
            group_id(curve_pic0 (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`curve_pic0 (k:A ring,l:B ring) h`; `p:num`;
                 `x:num->(B->bool)frag->bool`] IN_TATE_MODULE) THEN
  ASM_SMT_TAC[ABELIAN_CURVE_PIC0; field_extension]);;

(* The level p^(n+1) pairing of the components n+1 of two elements of the    *)
(* Tate module, raised to the power p, is the level p^n pairing of their     *)
(* components n.                                                             *)
let CURVE_DIVISORIAL_WEIL_PAIRING_TATE_LEVEL_POW = prove
 (`!k l (h:A->B) p n w1 w0 x y.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        ~(p = 0) /\
        curve_divisorial_weil_pairing (k,l) h (p EXP SUC n) w1 /\
        curve_divisorial_weil_pairing (k,l) h (p EXP n) w0 /\
        x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
        ==> ring_pow k (w1 (x (SUC n)) (y (SUC n))) p = w0 (x n) (y n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(curve_pic0 (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_CURVE_PIC0; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`curve_pic0 (k:A ring,l:B ring) h`; `p:num`;
                 `x:num->(B->bool)frag->bool`] IN_TATE_MODULE) THEN
  MP_TAC(ISPECL [`curve_pic0 (k:A ring,l:B ring) h`; `p:num`;
                 `y:num->(B->bool)frag->bool`] IN_TATE_MODULE) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p EXP SUC n`;
    `w1:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `(x:num->(B->bool)frag->bool) (SUC n)`;
    `(y:num->(B->bool)frag->bool) (SUC n)`; `p:num`]
   CURVE_DIVISORIAL_WEIL_PAIRING_POW_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p EXP n`; `p:num`;
    `w1:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `w0:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `(x:num->(B->bool)frag->bool) (SUC n)`;
    `(y:num->(B->bool)frag->bool) n`]
   CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEVEL) THEN
  SUBGOAL_THEN `p EXP n * p = p EXP SUC n` SUBST1_TAC THENL
   [REWRITE_TAC[EXP; MULT_SYM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[EXP_EQ_0]);;

(* On classes killed by N, a divisorial Weil pairing of level N takes        *)
(* values z^m with m < N for a root of unity z of order N.                   *)
let CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_POW_EXISTS = prove
 (`!k l (h:A->B) N w X Y z.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h N w /\
        X IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) X N = group_id(curve_pic0 (k,l) h) /\
        Y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) Y N = group_id(curve_pic0 (k,l) h) /\
        z IN ring_carrier k /\ ring_order k z = N /\ ~(N = 0)
        ==> ?m. m < N /\ ring_pow k z m = w X Y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`;
    `(w:((B->bool)frag->bool)->((B->bool)frag->bool)->A) X Y`]
   RING_PRIMITIVE_ROOT_POWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `N:num`;
    `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `X:(B->bool)frag->bool`; `Y:(B->bool)frag->bool`]
   CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `N:num`;
    `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `X:(B->bool)frag->bool`; `Y:(B->bool)frag->bool`; `0`]
   CURVE_DIVISORIAL_WEIL_PAIRING_POW_RIGHT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `N:num`;
    `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `X:(B->bool)frag->bool`; `Y:(B->bool)frag->bool`; `N:num`]
   CURVE_DIVISORIAL_WEIL_PAIRING_POW_RIGHT) THEN
  ASM_REWRITE_TAC[GROUP_POW_0; RING_POW_0] THEN
  ASM_SMT_TAC[field_extension; FIELD_IMP_INTEGRAL_DOMAIN]);;

(* The exponents of the level p^(n+1) and level p^n pairings of the          *)
(* components of two elements of the Tate module (for zeta (n+1) and zeta    *)
(* n) are congruent modulo p^n.                                              *)
let CURVE_DIVISORIAL_WEIL_PAIRING_TATE_LOG_CONG = prove
 (`!k l (h:A->B) p n w1 w0 x y zeta m1 m0.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        ~(p = 0) /\
        curve_divisorial_weil_pairing (k,l) h (p EXP SUC n) w1 /\
        curve_divisorial_weil_pairing (k,l) h (p EXP n) w0 /\
        x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        y IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n /\
        zeta (SUC n) IN ring_carrier k /\
          ring_pow k (zeta (SUC n)) p = zeta n /\
        ring_pow k (zeta (SUC n)) m1 = w1 (x (SUC n)) (y (SUC n)) /\
        ring_pow k (zeta n) m0 = w0 (x n) (y n)
        ==> (m1 == m0) (mod (p EXP n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`; `n:num`;
    `w1:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `w0:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `x:num->(B->bool)frag->bool`; `y:num->(B->bool)frag->bool`]
   CURVE_DIVISORIAL_WEIL_PAIRING_TATE_LEVEL_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(zeta:num->A) n`; `m1:num`; `m0:num`]
   RING_POW_EQ_GEN) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `ring_pow k ((zeta:num->A) (SUC n)) p = zeta n` THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM RING_POW_POW]);;

(* A pairing e on the Tate module of Pic0 with values in Z_p that induces    *)
(* every divisorial Weil pairing of level p^n through zeta n (the level      *)
(* property of CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS), under hypotheses *)
(* weaker than those of that theorem.                                        *)
let CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS_GEN = prove
 (`!k l (h:A->B) p zeta.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        ~(p = 0) /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!n. ring_pow k (zeta (SUC n)) p = zeta n) /\
        (!n. ?w. curve_divisorial_weil_pairing (k,l) h (p EXP n) w)
        ==> ?e.
          (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                       y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                       ==> e x y IN ring_carrier(padic_integer_ring p)) /\
                (!n w x y.
                   curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e x y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC
   `W:num->((B->bool)frag->bool)->((B->bool)frag->bool)->A` o
   REWRITE_RULE[SKOLEM_THM]) THEN
  SUBGOAL_THEN `abelian_group(curve_pic0 (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_CURVE_PIC0; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x n. x IN group_carrier(tate_module (curve_pic0 (k:A ring,l:B ring) h) p)
          ==> x n IN group_carrier(curve_pic0 (k,l) h) /\
              group_pow (curve_pic0 (k,l) h) (x n) (p EXP n) =
              group_id(curve_pic0 (k,l) h)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`curve_pic0 (k:A ring,l:B ring) h`; `p:num`;
                   `x:num->(B->bool)frag->bool`] IN_TATE_MODULE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x y.
      x IN group_carrier(tate_module (curve_pic0 (k:A ring,l:B ring) h) p) /\
      y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
      ==> ?m. m < p EXP n /\ ring_pow k ((zeta:num->A) n) m = W n (x n) (y n)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
     MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_POW_EXISTS THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `L:num->(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->num` o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `!x y.
      x IN group_carrier(tate_module (curve_pic0 (k:A ring,l:B ring) h) p) /\
      y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
      ==> ?a. a IN ring_carrier(padic_integer_ring p) /\
              !n. padic_appr p n a = L n x y`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`;
     `\n. (L:num->(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->num)
          n x y`] PADIC_OF_APPR) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `n:num` THEN
      MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_TATE_LOG_CONG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`;
     `(W:num->((B->bool)frag->bool)->((B->bool)frag->bool)->A) (SUC n)`;
     `(W:num->((B->bool)frag->bool)->((B->bool)frag->bool)->A) n`;
     `x:num->(B->bool)frag->bool`; `y:num->(B->bool)frag->bool`;
     `zeta:num->A`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `e:(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->num->int->bool` o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC
   `e:(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->
     num->int->bool` THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `p EXP n`] THEN
  ASM_SIMP_TAC[]);;

(* A pairing with the level property is additive in the left argument.       *)
let CURVE_PIC0_TATE_WEIL_PAIRING_ADD_LEFT = prove
 (`!k l (h:A->B) p zeta e x x' y.
        field_extension (k,l) h /\ ~(p = 0) /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!n. ?w. curve_divisorial_weil_pairing (k,l) h (p EXP n) w) /\
        (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
               y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> e x y IN ring_carrier(padic_integer_ring p)) /\
        (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e x y))) /\
        x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        x' IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
        ==> e (group_mul (tate_module (curve_pic0 (k,l) h) p) x x') y =
            ring_add (padic_integer_ring p) (e x y) (e x' y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PADIC_INTEGER_EQ_FROM_ROOT_POWERS THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`; `zeta:num->A`] THEN
  ASM_SIMP_TAC[GROUP_MUL; RING_ADD] THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[PADIC_APPR_ADD; RING_POW_MOD_ORDER_EQ; RING_POW_ADD;
               EXP_EQ_0] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC
   `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A` o SPEC `n:num`) THEN
  SUBGOAL_THEN
   `group_mul (tate_module (curve_pic0 (k:A ring,l:B ring) h) p) x x' (n:num) =
    group_mul (curve_pic0 (k,l) h) (x n) (x' n)`
  ASSUME_TAC THENL [REWRITE_TAC[TATE_MODULE_MUL_ID]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`n:num`;
      `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
      `group_mul (tate_module (curve_pic0 (k:A ring,l:B ring) h) p) x x'`;
      `y:num->(B->bool)frag->bool`] th) THEN
    MP_TAC(SPECL [`n:num`;
      `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
      `x:num->(B->bool)frag->bool`; `y:num->(B->bool)frag->bool`] th) THEN
    MP_TAC(SPECL [`n:num`;
      `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
      `x':num->(B->bool)frag->bool`; `y:num->(B->bool)frag->bool`] th)) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT THEN
  EXISTS_TAC `p EXP n` THEN ASM_SIMP_TAC[CURVE_PIC0_TATE_MODULE_TORSION] THEN
  ASM_MESON_TAC[CURVE_PIC0_TATE_MODULE_TORSION]);;

(* A pairing with the level property is additive in the right argument.      *)
let CURVE_PIC0_TATE_WEIL_PAIRING_ADD_RIGHT = prove
 (`!k l (h:A->B) p zeta e x y y'.
        field_extension (k,l) h /\ ~(p = 0) /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!n. ?w. curve_divisorial_weil_pairing (k,l) h (p EXP n) w) /\
        (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
               y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> e x y IN ring_carrier(padic_integer_ring p)) /\
        (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e x y))) /\
        x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        y IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        y' IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
        ==> e x (group_mul (tate_module (curve_pic0 (k,l) h) p) y y') =
            ring_add (padic_integer_ring p) (e x y) (e x y')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PADIC_INTEGER_EQ_FROM_ROOT_POWERS THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`; `zeta:num->A`] THEN
  ASM_SIMP_TAC[GROUP_MUL; RING_ADD] THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[PADIC_APPR_ADD; RING_POW_MOD_ORDER_EQ; RING_POW_ADD;
               EXP_EQ_0] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC
   `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A` o SPEC `n:num`) THEN
  SUBGOAL_THEN
   `group_mul (tate_module (curve_pic0 (k:A ring,l:B ring) h) p) y y' (n:num) =
    group_mul (curve_pic0 (k,l) h) (y n) (y' n)`
  ASSUME_TAC THENL [REWRITE_TAC[TATE_MODULE_MUL_ID]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`n:num`;
      `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
      `x:num->(B->bool)frag->bool`;
      `group_mul (tate_module (curve_pic0 (k:A ring,l:B ring) h) p)
        y y'`] th) THEN
    MP_TAC(SPECL [`n:num`;
      `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
      `x:num->(B->bool)frag->bool`; `y:num->(B->bool)frag->bool`] th) THEN
    MP_TAC(SPECL [`n:num`;
      `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
      `x:num->(B->bool)frag->bool`; `y':num->(B->bool)frag->bool`] th)) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_MUL_RIGHT THEN
  EXISTS_TAC `p EXP n` THEN ASM_SIMP_TAC[CURVE_PIC0_TATE_MODULE_TORSION] THEN
  ASM_MESON_TAC[CURVE_PIC0_TATE_MODULE_TORSION]);;

(* A pairing with the level property is Z_p-linear for                       *)
(* tate_module_smul in the left argument.                                    *)
let CURVE_PIC0_TATE_WEIL_PAIRING_SMUL_LEFT = prove
 (`!k l (h:A->B) p zeta e a x y.
        field_extension (k,l) h /\ ~(p = 0) /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!n. ?w. curve_divisorial_weil_pairing (k,l) h (p EXP n) w) /\
        (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
               y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> e x y IN ring_carrier(padic_integer_ring p)) /\
        (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e x y))) /\
        a IN ring_carrier(padic_integer_ring p) /\
        x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
        ==> e (tate_module_smul (curve_pic0 (k,l) h) p a x) y =
            ring_mul (padic_integer_ring p) a (e x y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(curve_pic0 (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_CURVE_PIC0; field_extension]; ALL_TAC] THEN
  MATCH_MP_TAC PADIC_INTEGER_EQ_FROM_ROOT_POWERS THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`; `zeta:num->A`] THEN
  ASM_SIMP_TAC[TATE_MODULE_SMUL; RING_MUL] THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[PADIC_APPR_MUL; RING_POW_MOD_ORDER_EQ; EXP_EQ_0] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC
   `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A` o SPEC `n:num`) THEN
  SUBGOAL_THEN
   `tate_module_smul (curve_pic0 (k:A ring,l:B ring) h) p a x (n:num) =
    group_pow (curve_pic0 (k,l) h) (x n) (padic_appr p n a)`
  ASSUME_TAC THENL [REWRITE_TAC[tate_module_smul]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`n:num`;
      `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
      `tate_module_smul (curve_pic0 (k:A ring,l:B ring) h) p a x`;
      `y:num->(B->bool)frag->bool`] th) THEN
    MP_TAC(SPECL [`n:num`;
      `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
      `x:num->(B->bool)frag->bool`; `y:num->(B->bool)frag->bool`] th)) THEN
  ASM_SIMP_TAC[TATE_MODULE_SMUL] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_POW_LEFT THEN
  EXISTS_TAC `p EXP n` THEN ASM_SIMP_TAC[CURVE_PIC0_TATE_MODULE_TORSION] THEN
  ASM_MESON_TAC[CURVE_PIC0_TATE_MODULE_TORSION]);;

(* A pairing with the level property is Z_p-linear for                       *)
(* tate_module_smul in the right argument.                                   *)
let CURVE_PIC0_TATE_WEIL_PAIRING_SMUL_RIGHT = prove
 (`!k l (h:A->B) p zeta e a x y.
        field_extension (k,l) h /\ ~(p = 0) /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!n. ?w. curve_divisorial_weil_pairing (k,l) h (p EXP n) w) /\
        (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
               y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> e x y IN ring_carrier(padic_integer_ring p)) /\
        (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e x y))) /\
        a IN ring_carrier(padic_integer_ring p) /\
        x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
        ==> e x (tate_module_smul (curve_pic0 (k,l) h) p a y) =
            ring_mul (padic_integer_ring p) a (e x y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(curve_pic0 (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_CURVE_PIC0; field_extension]; ALL_TAC] THEN
  MATCH_MP_TAC PADIC_INTEGER_EQ_FROM_ROOT_POWERS THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`; `zeta:num->A`] THEN
  ASM_SIMP_TAC[TATE_MODULE_SMUL; RING_MUL] THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[PADIC_APPR_MUL; RING_POW_MOD_ORDER_EQ; EXP_EQ_0] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC
   `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A` o SPEC `n:num`) THEN
  SUBGOAL_THEN
   `tate_module_smul (curve_pic0 (k:A ring,l:B ring) h) p a y (n:num) =
    group_pow (curve_pic0 (k,l) h) (y n) (padic_appr p n a)`
  ASSUME_TAC THENL [REWRITE_TAC[tate_module_smul]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`n:num`;
      `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
      `x:num->(B->bool)frag->bool`;
      `tate_module_smul (curve_pic0 (k:A ring,l:B ring) h) p a y`] th) THEN
    MP_TAC(SPECL [`n:num`;
      `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
      `x:num->(B->bool)frag->bool`; `y:num->(B->bool)frag->bool`] th)) THEN
  ASM_SIMP_TAC[TATE_MODULE_SMUL] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_POW_RIGHT THEN
  EXISTS_TAC `p EXP n` THEN ASM_SIMP_TAC[CURVE_PIC0_TATE_MODULE_TORSION] THEN
  ASM_MESON_TAC[CURVE_PIC0_TATE_MODULE_TORSION]);;

(* A pairing with the level property is antisymmetric.                       *)
let CURVE_PIC0_TATE_WEIL_PAIRING_ANTISYM = prove
 (`!k l (h:A->B) p zeta e x y.
        field_extension (k,l) h /\ ~(p = 0) /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!n. ?w. curve_divisorial_weil_pairing (k,l) h (p EXP n) w) /\
        (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
               y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> e x y IN ring_carrier(padic_integer_ring p)) /\
        (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e x y))) /\
        x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
        ==> e y x = ring_neg (padic_integer_ring p) (e x y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add (padic_integer_ring p)
     ((e:(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->
       num->int->bool)
      x y) (e y x) = ring_0 (padic_integer_ring p)`
  MP_TAC THENL
   [MATCH_MP_TAC PADIC_INTEGER_EQ_FROM_ROOT_POWERS THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`; `zeta:num->A`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_0] THEN X_GEN_TAC `n:num` THEN
    ASM_SIMP_TAC[PADIC_APPR_ADD; PADIC_APPR_0; RING_POW_MOD_ORDER_EQ;
                 RING_POW_ADD; RING_POW_0; EXP_EQ_0] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC
     `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A` o SPEC `n:num`) THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`n:num`;
        `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
        `x:num->(B->bool)frag->bool`; `y:num->(B->bool)frag->bool`] th) THEN
      MP_TAC(SPECL [`n:num`;
        `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
        `y:num->(B->bool)frag->bool`; `x:num->(B->bool)frag->bool`] th)) THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_SWAP THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `p EXP n`] THEN
      ASM_SIMP_TAC[CURVE_PIC0_TATE_MODULE_TORSION] THEN
    ASM_MESON_TAC[CURVE_PIC0_TATE_MODULE_TORSION];
    ASM_SIMP_TAC[RING_ADD_EQ_0] THEN MESON_TAC[]]);;

(* A pairing with the level property is nondegenerate in the left argument   *)
(* for a curve as in CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS (by          *)
(* CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_CHAR_ZERO, with the divisibility  *)
(* hypothesis, and TATE_MODULE_LIFT).                                        *)
let CURVE_PIC0_TATE_WEIL_PAIRING_NONDEGENERATE = prove
 (`!k l (h:A->B) p zeta e x.
        field_extension (k,l) h /\ ~(p = 0) /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!n. ?w. curve_divisorial_weil_pairing (k,l) h (p EXP n) w) /\
        (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
               y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> e x y IN ring_carrier(padic_integer_ring p)) /\
        (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e x y))) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_has_principal_divisors (k,l) h /\
        (!l2 (h2:A->B).
            field_extension (k,l2) h2 /\
            (?z. z IN ring_carrier l2 /\ transcendental_over (k,l2) h2 z /\
                 finite_extension
                  (subfield_generated l2
                    (z INSERT IMAGE h2 (ring_carrier k)),l2) I)
            ==> !m x. ~(m = &0) /\ x IN group_carrier(curve_pic0 (k,l2) h2)
                      ==> ?y. y IN group_carrier(curve_pic0 (k,l2) h2) /\
                              group_zpow (curve_pic0 (k,l2) h2) y m = x) /\
        x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        (!y. y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
             ==> e x y = ring_0 (padic_integer_ring p))
        ==> x = group_id(tate_module (curve_pic0 (k,l) h) p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(curve_pic0 (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_CURVE_PIC0; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(curve_pic0 (k:A ring,l:B ring) h)
        ==> ?c'. c' IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) c' p = c`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`l:B ring`; `h:A->B`]) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `&p:int`) THEN
    ASM_SIMP_TAC[INT_OF_NUM_EQ; GROUP_ZPOW_POW] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[TATE_MODULE_MUL_ID] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC
   `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A` o SPEC `n:num`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p EXP n`;
    `w:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `{c | c IN group_carrier(curve_pic0 (k:A ring,l:B ring) h) /\
          group_pow (curve_pic0 (k,l) h) c (p EXP n) =
          group_id(curve_pic0 (k,l) h)}`]
   CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_CHAR_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(x:num->(B->bool)frag->bool) n`;
                             `group_id(curve_pic0 (k:A ring,l:B ring)
                               h)`]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`]
                CURVE_PIC0_TATE_MODULE_TORSION; GROUP_ID; GROUP_POW_ID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `c:(B->bool)frag->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`curve_pic0 (k:A ring,l:B ring) h`; `p:num`; `n:num`;
                 `c:(B->bool)frag->bool`] TATE_MODULE_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->(B->bool)frag->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[PADIC_APPR_0; RING_POW_0] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_ID_LEFT THEN
  EXISTS_TAC `p EXP n` THEN ASM_SIMP_TAC[CURVE_PIC0_TATE_MODULE_TORSION] THEN
  ASM_MESON_TAC[CURVE_PIC0_TATE_MODULE_TORSION]);;

(* It carries the hypothesis that Pic0 is divisible in the instance of       *)
(* CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_CHAR_ZERO.                        *)
let CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS = prove
 (`!k l (h:A->B) p zeta.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\
        (!l2 (h2:A->B).
            field_extension (k,l2) h2 /\
            (?z. z IN ring_carrier l2 /\ transcendental_over (k,l2) h2 z /\
                 finite_extension
                  (subfield_generated l2
                    (z INSERT IMAGE h2 (ring_carrier k)),l2) I)
            ==> !m x. ~(m = &0) /\ x IN group_carrier(curve_pic0 (k,l2) h2)
                      ==> ?y. y IN group_carrier(curve_pic0 (k,l2) h2) /\
                              group_zpow (curve_pic0 (k,l2) h2) y m = x) /\
        prime p /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!n. ring_pow k (zeta (SUC n)) p = zeta n)
        ==> ?e.
          (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e x y IN ring_carrier(padic_integer_ring p)) /\
          (!x x' y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            x' IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e (group_mul (tate_module (curve_pic0 (k,l) h) p) x x') y =
                ring_add (padic_integer_ring p) (e x y) (e x' y)) /\
          (!x y y'. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y' IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e x (group_mul (tate_module (curve_pic0 (k,l) h) p) y y') =
                ring_add (padic_integer_ring p) (e x y) (e x y')) /\
          (!a x y. a IN ring_carrier(padic_integer_ring p) /\
            x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e (tate_module_smul (curve_pic0 (k,l) h) p a x) y =
                ring_mul (padic_integer_ring p) a (e x y)) /\
          (!a x y. a IN ring_carrier(padic_integer_ring p) /\
            x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e x (tate_module_smul (curve_pic0 (k,l) h) p a y) =
                ring_mul (padic_integer_ring p) a (e x y)) /\
          (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
            x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> w (x n) (y n) =
                ring_pow k (zeta n) (padic_appr p n (e x y))) /\
          (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e y x = ring_neg (padic_integer_ring p) (e x y)) /\
          (!x. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            (!y. y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                 ==> e x y = ring_0 (padic_integer_ring p))
            ==> x = group_id(tate_module (curve_pic0 (k,l) h) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_has_principal_divisors (k:A ring,l:B ring) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_HAS_PRINCIPAL_DIVISORS_TRANSCENDENTAL THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?w. curve_divisorial_weil_pairing (k:A ring,l:B ring) h (p EXP n) w`
  ASSUME_TAC THENL
   [GEN_TAC THEN
     MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_CHAR_ZERO THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`; `zeta:num->A`]
   CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `e:(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->num->int->bool`
   STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `e:(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->
     num->int->bool` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_TATE_WEIL_PAIRING_ADD_LEFT THEN
     EXISTS_TAC `zeta:num->A` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PIC0_TATE_WEIL_PAIRING_ADD_RIGHT THEN
      EXISTS_TAC `zeta:num->A` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PIC0_TATE_WEIL_PAIRING_SMUL_LEFT THEN
      EXISTS_TAC `zeta:num->A` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PIC0_TATE_WEIL_PAIRING_SMUL_RIGHT THEN
      EXISTS_TAC `zeta:num->A` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PIC0_TATE_WEIL_PAIRING_ANTISYM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `zeta:num->A`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PIC0_TATE_WEIL_PAIRING_NONDEGENERATE THEN
    MAP_EVERY EXISTS_TAC
     [`zeta:num->A`;
      `e:(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->
        num->int->bool`] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The rational Tate module.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The rational Tate module Q_p tensor the Tate module, as the Q_p-module    *)
(* (padic_number_field p) of the sequences y of p-power torsion elements of  *)
(* g with p * y (n+1) = y n; x / p^j corresponds to \n. x (n + j). The       *)
(* scalar c acts as c = a / p^j with a in Z_p.                               *)
let rational_tate_module = new_definition
 `rational_tate_module (g:A group) p =
        subgroup_generated (product_group (:num) (\n:num. g))
         {y | (!n. y n IN group_carrier g /\
                   group_pow g (y (SUC n)) p = y n) /\
              ?k. group_pow g (y 0) (p EXP k) = group_id g},
        (\c (y:num->A) n.
            let j = @j. ?a. a IN ring_carrier(padic_integer_ring p) /\
                            ring_mul (padic_number_field p) c
                             (ring_of_num (padic_number_field p) (p EXP j)) =
                            padic_integer_inclusion p a in
            let a = @a. a IN ring_carrier(padic_integer_ring p) /\
                        ring_mul (padic_number_field p) c
                         (ring_of_num (padic_number_field p) (p EXP j)) =
                        padic_integer_inclusion p a in
            let k = @k. group_pow g (y 0) (p EXP k) = group_id g in
            group_pow g (y (n + j)) (padic_appr p (n + j + k) a))`;;

(* The action of s on the rational Tate module, componentwise from an action *)
(* act of s on g.                                                            *)
let rational_galois_rep = new_definition
 `rational_galois_rep (act:S->A->A) (s:S) = \(y:num->A) (n:num). act s (y n)`;;

(* The membership condition of the rational Tate module.                     *)
let IN_RATIONAL_TATE_MODULE = prove
 (`!(g:A group) p y.
        abelian_group g
        ==> (y IN group_carrier(FST(rational_tate_module g p)) <=>
             (!n. y n IN group_carrier g /\
                  group_pow g (y (SUC n)) p = y n) /\
             ?k. group_pow g (y 0) (p EXP k) = group_id g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(FST(rational_tate_module (g:A group) p)) =
    {y | (!n. y n IN group_carrier g /\
              group_pow g (y (SUC n)) p = y n) /\
         ?k. group_pow g (y 0) (p EXP k) = group_id g}`
  SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM]] THEN
  REWRITE_TAC[rational_tate_module] THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  REWRITE_TAC[subgroup_of; PRODUCT_GROUP; SUBSET; IN_ELIM_THM;
              cartesian_product; EXTENSIONAL; IN_UNIV; RESTRICTION] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[];
    SIMP_TAC[GROUP_ID];
    SIMP_TAC[GROUP_ID; GROUP_POW_ID];
    SIMP_TAC[GROUP_ID; GROUP_POW_ID];
    X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; GSYM GROUP_INV_POW] THEN EXISTS_TAC `k:num` THEN
    ASM_SIMP_TAC[GSYM GROUP_INV_POW; GROUP_INV_ID];
    X_GEN_TAC `x:num->A` THEN X_GEN_TAC `y:num->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:num`))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k2:num`))) THEN
    ASM_SIMP_TAC[GROUP_MUL; ABELIAN_GROUP_MUL_POW] THEN
    EXISTS_TAC `k1 + k2:num` THEN REWRITE_TAC[EXP_ADD] THEN
    SUBGOAL_THEN
     `group_pow g ((y:num->A) 0) (p EXP k1 * p EXP k2) = group_id g`
    MP_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_REWRITE_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID; GROUP_MUL_LID; GROUP_ID]]);;

(* The multiplication and the identity of the rational Tate module are       *)
(* componentwise.                                                            *)
let RATIONAL_TATE_MODULE_MUL_ID = prove
 (`!(g:A group) p x y.
        group_mul (FST(rational_tate_module g p)) x y =
        (\n. group_mul g (x n) (y n)) /\
        group_id (FST(rational_tate_module g p)) = (\n. group_id g)`,
  REWRITE_TAC[rational_tate_module; SUBGROUP_GENERATED; PRODUCT_GROUP;
              FUN_EQ_THM; RESTRICTION; IN_UNIV]);;

(* The components of an element of the rational Tate module are linked by    *)
(* p-th powers, and each is killed by a power of p.                          *)
let RATIONAL_TATE_MODULE_CHAIN = prove
 (`!(g:A group) p y m n k.
        abelian_group g /\
        y IN group_carrier(FST(rational_tate_module g p)) /\
        group_pow g (y 0) (p EXP k) = group_id g
        ==> group_pow g (y (n + m)) (p EXP m) = y n /\
            group_pow g (y n) (p EXP (n + k)) = group_id g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m n. group_pow g ((y:num->A) (n + m)) (p EXP m) = y n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ADD_CLAUSES; EXP; GROUP_POW_1] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL];
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `0`]) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; EXP_ADD; GROUP_POW_MUL]);;

(* A homomorphism of abelian groups maps the rational Tate module into the   *)
(* rational Tate module, componentwise.                                      *)
let RATIONAL_TATE_MODULE_MAP = prove
 (`!(g:A group) (g':B group) p f y.
        abelian_group g /\ abelian_group g' /\
        group_homomorphism (g,g') f /\
        y IN group_carrier(FST(rational_tate_module g p))
        ==> (\n. f(y n)) IN group_carrier(FST(rational_tate_module g' p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GSYM o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  UNDISCH_TAC `group_homomorphism (g:A group,g':B group) f` THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; EXISTS_TAC `k:num` THEN ASM_SIMP_TAC[]]);;

(* A group homomorphism of abelian groups induces a Q_p-linear map of        *)
(* rational Tate modules (componentwise).                                    *)
let RATIONAL_TATE_MODULE_HOMOMORPHISM = prove
 (`!(g:A group) (g':B group) p f.
        prime p /\ abelian_group g /\ abelian_group g' /\
        group_homomorphism (g,g') f
        ==> module_homomorphism (padic_number_field p)
             (rational_tate_module g p,rational_tate_module g' p)
             (\y n. f(y n))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o BINOP_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC
     THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RATIONAL_TATE_MODULE_MAP THEN
      EXISTS_TAC `g:A group` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RATIONAL_TATE_MODULE_MUL_ID; IN_RATIONAL_TATE_MODULE;
                   FUN_EQ_THM] THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[group_homomorphism; SUBSET;
        FORALL_IN_IMAGE]) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\n. (f:A->B) ((x:num->A) n)) IN group_carrier(FST(rational_tate_module g'
     p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RATIONAL_TATE_MODULE_MAP THEN EXISTS_TAC `g:A group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n J A K K'.
      A IN ring_carrier(padic_integer_ring p) /\
      group_pow g ((x:num->A) 0) (p EXP K) = group_id g /\
      group_pow g' ((f:A->B) (x 0)) (p EXP K') = group_id g'
      ==> f (group_pow g (x (n + J)) (padic_appr p (n + J + K) A)) =
          group_pow g' (f (x (n + J))) (padic_appr p (n + J + K') A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:num->A) (n + J) IN group_carrier g` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `x:num->A`; `0`; `n + J:num`;
                   `K:num`] RATIONAL_TATE_MODULE_CHAIN) THEN
    MP_TAC(ISPECL [`g':B group`; `p:num`; `\n. (f:A->B) ((x:num->A) n)`; `0`;
                   `n + J:num`; `K':num`] RATIONAL_TATE_MODULE_CHAIN) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th])
      THEN
    MATCH_MP_TAC GROUP_POW_PADIC_APPR_CONG THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]);
    ALL_TAC] THEN
  REWRITE_TAC[rational_tate_module; SND] THEN BETA_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP PADIC_NUMBER_FIELD_PRESENTATION
      (CONJ (ASSUME `prime p`) th))) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN MESON_TAC[];
    CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `x:num->A`]
      IN_RATIONAL_TATE_MODULE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL [`g':B group`; `p:num`; `\n. (f:A->B) ((x:num->A) n)`]
      IN_RATIONAL_TATE_MODULE) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN MESON_TAC[]]);;

(* Powers in the rational Tate module are componentwise.                     *)
let RATIONAL_TATE_MODULE_POW = prove
 (`!(g:A group) p y n.
        group_pow (FST(rational_tate_module g p)) y n =
        (\i. group_pow g (y i) n)`,
  REWRITE_TAC[rational_tate_module; GROUP_POW_SUBGROUP_GENERATED;
              GROUP_POW_PRODUCT_GROUP; FUN_EQ_THM; RESTRICTION; IN_UNIV]);;

(* The rational Tate module is torsion-free.                                 *)
let RATIONAL_TATE_MODULE_TORSION_FREE = prove
 (`!(g:A group) p y N.
        prime p /\ abelian_group g /\
        y IN group_carrier(FST(rational_tate_module g p)) /\ ~(N = 0) /\
        group_pow (FST(rational_tate_module g p)) y N =
        group_id(FST(rational_tate_module g p))
        ==> y = group_id(FST(rational_tate_module g p))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RATIONAL_TATE_MODULE_POW; RATIONAL_TATE_MODULE_MUL_ID] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `?k. group_pow g ((y:num->A) 0) (p EXP k) = group_id g`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:num->A) (n + N) IN group_carrier g` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `y:num->A`; `N:num`; `n:num`;
                 `k:num`] RATIONAL_TATE_MODULE_CHAIN) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `y:num->A`; `0`; `n + N:num`;
                 `k:num`] RATIONAL_TATE_MODULE_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> rand(concl th) = `(y:num->A) n`)) THEN
  SUBGOAL_THEN
   `group_element_order g ((y:num->A) (n + N)) divides N /\
    group_element_order g (y (n + N)) divides p EXP ((n + N) + k)`
  MP_TAC THENL [ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
  SPEC_TAC(`group_element_order g ((y:num->A) (n + N))`,`d:num`) THEN
  GEN_TAC THEN ASM_SIMP_TAC[DIVIDES_PRIMEPOW] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `i:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  DISCH_TAC THEN EXISTS_TAC `i:num` THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p EXP i`; `N:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `i:num` LT_POW2_REFL) THEN
  MP_TAC(SPECL [`2`; `p:num`; `i:num`] EXP_MONO_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

(* Shifting a sequence of the rational Tate module by one gives an element   *)
(* whose p-th power is the original one.                                     *)
let RATIONAL_TATE_MODULE_SHIFT = prove
 (`!(g:A group) p y.
        abelian_group g /\ y IN group_carrier(FST(rational_tate_module g p))
        ==> (\n. y (SUC n)) IN group_carrier(FST(rational_tate_module g p)) /\
            group_pow (FST(rational_tate_module g p)) (\n. y (SUC n)) p = y`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE; RATIONAL_TATE_MODULE_POW] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  EXISTS_TAC `SUC k` THEN ASM_SIMP_TAC[EXP; GROUP_POW_MUL]);;

(* N-th roots in the rational Tate module for N coprime to p.                *)
let RATIONAL_TATE_MODULE_COPRIME_ROOT = prove
 (`!(g:A group) p y N.
        prime p /\ abelian_group g /\ coprime(N,p) /\
        y IN group_carrier(FST(rational_tate_module g p))
        ==> ?z. z IN group_carrier(FST(rational_tate_module g p)) /\
                group_pow (FST(rational_tate_module g p)) z N = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?k. group_pow g ((y:num->A) 0) (p EXP k) = group_id g`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ?u. (N * u == 1) (mod (p EXP (n + k)))` MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONG_SOLVE THEN
    ASM_REWRITE_TAC[COPRIME_REXP];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `u:num->num`) THEN
  SUBGOAL_THEN
   `!n. (u (SUC n) * p == p * u n) (mod (p EXP (SUC n + k)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `SUC n`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[ADD_CLAUSES; EXP] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (y:num->A) n IN group_carrier g /\
        group_element_order g (y n) divides p EXP (n + k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(y:num->A) n IN group_carrier g` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID] THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `y:num->A`; `0`; `n:num`;
                   `k:num`] RATIONAL_TATE_MODULE_CHAIN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\n. group_pow g ((y:num->A) n) (u n)` THEN
  ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE; RATIONAL_TATE_MODULE_POW; GROUP_POW;
               FUN_EQ_THM; GROUP_POW_POW] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `(y:num->A) n = group_pow g (y (SUC n)) p` SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_POW; GROUP_POW_EQ] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
    EXISTS_TAC `p EXP (SUC n + k)` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `k:num` THEN ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    MATCH_MP_TAC DIVIDES_LMUL THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o SPEC `0`) THEN REWRITE_TAC[ADD_CLAUSES];
    X_GEN_TAC `n:num` THEN
    TRANS_TAC EQ_TRANS `group_pow g ((y:num->A) n) 1` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_EQ] THEN MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
      EXISTS_TAC `p EXP (n + k)` THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[GROUP_POW_1]]]);;

(* N-th roots exist in the rational Tate module for N nonzero.               *)
let RATIONAL_TATE_MODULE_ROOT = prove
 (`!(g:A group) p N y.
        prime p /\ abelian_group g /\ ~(N = 0) /\
        y IN group_carrier(FST(rational_tate_module g p))
        ==> ?z. z IN group_carrier(FST(rational_tate_module g p)) /\
                group_pow (FST(rational_tate_module g p)) z N = y`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `N:num` THEN
  DISCH_TAC THEN X_GEN_TAC `y:num->A` THEN STRIP_TAC THEN
  ASM_CASES_TAC `p divides N:num` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `M:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM] o
      check (is_neg o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `M:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN DISCH_TAC THEN
      MATCH_MP_TAC(ARITH_RULE `~(M = 0) /\ 2 * M <= p * M ==> M < p * M`) THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:num->A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\n. (w:num->A) (SUC n)` THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `w:num->A`]
      RATIONAL_TATE_MODULE_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_MUL];
    MATCH_MP_TAC RATIONAL_TATE_MODULE_COPRIME_ROOT THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]]);;

(* The rational Tate module of an abelian group is abelian.                  *)
let RATIONAL_TATE_MODULE_ABELIAN = prove
 (`!(g:A group) p.
        abelian_group g ==> abelian_group(FST(rational_tate_module g p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rational_tate_module] THEN
  MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
  ASM_REWRITE_TAC[ABELIAN_PRODUCT_GROUP]);;

(* N-th roots in the rational Tate module are unique.                        *)
let RATIONAL_TATE_MODULE_POW_EQ = prove
 (`!(g:A group) p x y N.
        prime p /\ abelian_group g /\
        x IN group_carrier(FST(rational_tate_module g p)) /\
        y IN group_carrier(FST(rational_tate_module g p)) /\ ~(N = 0) /\
        group_pow (FST(rational_tate_module g p)) x N =
        group_pow (FST(rational_tate_module g p)) y N
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`FST(rational_tate_module (g:A group) p)`; `x:num->A`;
                 `y:num->A`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RATIONAL_TATE_MODULE_TORSION_FREE THEN
  EXISTS_TAC `N:num` THEN
  ASM_SIMP_TAC[GROUP_DIV; group_div; ABELIAN_GROUP_MUL_POW; GROUP_INV;
               RATIONAL_TATE_MODULE_ABELIAN; GSYM GROUP_INV_POW;
               GROUP_MUL_RINV; GROUP_POW]);;
