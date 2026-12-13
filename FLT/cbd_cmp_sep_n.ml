(* ========================================================================= *)
(* The separation in n (the proof of the Langlands-Tunnell theorem: cyclic   *)
(* base change for GL2 by a cuspidal simple trace formula).                  *)
(*                                                                           *)
(* Setting: l over k a cyclic extension of number fields of prime degree d,  *)
(* sg a generator of its Galois group; levels Uk, Ul of the comparison with  *)
(* a prime u of k of Iwahori level that splits completely in l; xil a Hecke  *)
(* character of l invariant under sg; a comparison identity with the         *)
(* constant c0 for all pairs of matching test functions (the hypothesis of   *)
(* CMP_SEP_N). CMP_SEP_N: there is c1, not 0, such that for the two pairs of *)
(* the statement (a first pair whose components at the primes above u, and   *)
(* at u, are the regular Iwahori functions of exponent 0, and the pair of    *)
(* the level units) the twisted traces of the upper companions and the       *)
(* traces of the lower companions are summable over the classes and satisfy  *)
(* the identity with c1.                                                     *)
(*                                                                           *)
(* The proof. c1 = c0 * rho, rho the constant of CMP_FAMILY_STAR.            *)
(* For a prime w0 above u, the family of CMP_FAMILY_EXISTS replaces the      *)
(* exponent 0 at w0 and at u by n; its companions act on the class spaces as *)
(* the n-th power of the operator U after the companions of the first pair   *)
(* (CMP_FAMILY_ITER) and satisfy the comparison identity with c0 * rho for n *)
(* > n0 (CMP_FAMILY_STAR). On every class the traces of the family are the   *)
(* n-th sums of one finite block of located points                           *)
(* (CMP_IWAHORI_TRACE_EXPANSION): over k with the prime u and the identity,  *)
(* over l with the d primes above u and the twist by the inverse generator   *)
(* on a class that the twist keeps; a class that it does not keep has        *)
(* twisted traces 0 (CMP_UPPER_UNSTABLE). The masses of the blocks are       *)
(* bounded by the traces of the STF_HS_SUMMABLE families, so everything is   *)
(* summable, and SEP_EXP (in the form for blocks, after scaling the points   *)
(* by the square root of the norm of the common central value) gives the     *)
(* identity at n = 0, which is the statement.                                *)
(*                                                                           *)
(* In the order of the file:                                                 *)
(*  - general lemmas: unconditional sums over sets of pairs and sum types    *)
(*    (USUMMABLE_SQRT_MUL, USUMS_SIGMA, USUMS_INL_INR, USUMS_SIGMA_FINITE),  *)
(*    SEP_EXP for two families and for blocks (SEP_EXP_INL_INR,              *)
(*    SEP_EXP_BLOCKS), traces on subspaces of functions (TRACE_ON_EQ,        *)
(*    TRACE_ON_ZERO, TRACE_ON_COMPOSE_SYM);                                  *)
(*  - blocks of points located on the scale of a central value               *)
(*    (SEP_EXP_BLOCKS_SCALED), the abstract separation (CMPN_SEP_ABSTRACT)   *)
(*    and the bounds for the masses;                                         *)
(*  - class spaces, conv_op on them (CMPN_CONV_OP_STABLE_LINEAR), the twist  *)
(*    (CMPN_SIGMA_CLASS, CMPN_TWIST_IWAHORI), CMP_UPPER_UNSTABLE;            *)
(*  - the primes above u (CMPN_FIBRE_CYCLE), the central values              *)
(*    (CMPN_CENTRAL_TWIST, CMPN_CENTRAL_NORM), CMP_CENTRAL_VALUE;            *)
(*  - the companions as sums of pure test functions and their commutation    *)
(*    with the Iwahori operators (CMPN_COMPANION_TERMS,                      *)
(*    CMPN_CONV_OP_IWAHORI_COMMUTE);                                         *)
(*  - the convolution traces as traces of compositions and the expansion on  *)
(*    a class (CMPN_CONV_TRACE, CMPN_TWISTED_CONV_TRACE,                     *)
(*    CMPN_CLASS_EXPANSION, CMPN_LOWER_CLASS, CMPN_UPPER_CLASS);             *)
(*  - the two pairs of the statement, the members of the family, the blocks  *)
(*    of all classes (CMPN_UPPER_FAMILY, CMPN_LOWER_FAMILY), and CMP_SEP_N.  *)
(*                                                                           *)
(* The file uses STF_CONV_OP_VSUM, STF_LEVEL_UNIT_PURE_EXTEND                *)
(* (FLT/cbd_stf_testfn.ml); PRIME_FIBRE_GALOIS_CYCLE,                        *)
(* PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE (FLT/splitfibre.ml);               *)
(* CR_ARCH_PARTNER (FLT/cbd_real_partner.ml); STF_CONVOLUTION,               *)
(* STF_FLAT_TEST_FN (FLT/cbd_stf_convolution.ml);                            *)
(* CMP_ANN_PRIMES_OUTSIDE, CMP_LOWER_TERMS, CMP_LEVEL_SUPERSET               *)
(* (FLT/cbd_cmp_lower.ml); CMP_IWAHORI_TRACE_EXPANSION, CMP_FAMILY_ITER,     *)
(* CMP_FAMILY_EXISTS (FLT/cbd_cmp_regular.ml); CMP_FAMILY_STAR and 1 of its  *)
(* lemmas (FLT/cbd_cmp_family_star.ml); ANN_LOWER_ANNIHILATED                *)
(* (FLT/cbd_ann_lower_kernel.ml);                                            *)
(* REG_IWAHORI_OPERATORS, REG_IWAHORI_CHARACTER_UNRAMIFIED                   *)
(* (FLT/cbd_reg_eigen.ml); LS_TRANSPORT_IWAHORI                              *)
(* (FLT/cbd_split_transport_pure.ml); LS_K3 (FLT/cbd_split_k3_join.ml);      *)
(* STF_STABLE (FLT/cbd_stf_action.ml); STF_CLASS_ADJOINT                     *)
(* (FLT/cbd_stf_operator.ml); STF_CLASS_DISJOINT (FLT/cbd_stf_forms.ml);     *)
(* STF_HS_SUMMABLE (FLT/cbd_stf_trace.ml); STF_SIGMA_ACTION,                 *)
(* STF_SIGMA_CLASS, STF_PRIMES_ABOVE_STABLE (FLT/cbd_stf_twisted.ml);        *)
(* STF_CLASS_TWIST_UNITARY (FLT/cbd_stf_twisted_spectral.ml);                *)
(* GPS_CLASS_SUBSPACE (FLT/cbd_gps_class.ml); ORB_XI_MODULUS, ORB_FINITE_XI  *)
(* (FLT/cbd_orb_characters.ml).                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 77 of the 78 theorems of this file are kept.  *)

let cbd_cmp_sep_n_saved_tie = !type_invention_error;;
(* The definitions of FLT/cbd_defs.ml. Then unconditional sums,              *)
(* SEP_EXP, the additivity of conv_op, the uniformizer ideles.               *)
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/exponential_sums.ml";;
type_invention_error := false;;
needs "FLT/cbd_sep.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspliftconv.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
(* The lower companion, the regular family and its identity for large        *)
(* exponents.                                                                *)
type_invention_error := false;;
needs "FLT/cbd_cmp_lower.ml";;
type_invention_error := false;;
needs "FLT/cbd_cmp_regular.ml";;
type_invention_error := false;;
needs "FLT/cbd_cmp_family_star.ml";;
(* Test functions, unit factorizations, levels and their local groups.       *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* Convolutions of pure tensors and flats.                                   *)
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
(* The designated partner at the place C over R.                             *)
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
(* The primes above a split prime.                                           *)
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
(* STF_STABLE.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_stf_action.ml";;
(* LS_K3.                                                                    *)
type_invention_error := false;;
needs "FLT/cbd_split_k3_join.ml";;
(* STF_SIGMA_ACTION, STF_SIGMA_CLASS, STF_PRIMES_ABOVE_STABLE.               *)
type_invention_error := false;;
needs "FLT/cbd_stf_twisted.ml";;
(* LS_TRANSPORT_IWAHORI.                                                     *)
type_invention_error := false;;
needs "FLT/cbd_split_transport_pure.ml";;
(* ORB_XI_MODULUS, ORB_FINITE_XI.                                            *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
(* GPS_CLASS_SUBSPACE.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* REG_IWAHORI_OPERATORS, REG_IWAHORI_CHARACTER_UNRAMIFIED.                  *)
type_invention_error := false;;
needs "FLT/cbd_reg_eigen.ml";;
(* STF_CLASS_ADJOINT.                                                        *)
type_invention_error := false;;
needs "FLT/cbd_stf_operator.ml";;
(* STF_CLASS_DISJOINT.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_stf_forms.ml";;
(* STF_HS_SUMMABLE.                                                          *)
type_invention_error := false;;
needs "FLT/cbd_stf_trace.ml";;
(* ANN_LOWER_ANNIHILATED.                                                    *)
type_invention_error := false;;
needs "FLT/cbd_ann_lower_kernel.ml";;
(* STF_CLASS_TWIST_UNITARY.                                                  *)
type_invention_error := false;;
needs "FLT/cbd_stf_twisted_spectral.ml";;
type_invention_error := true;;

let cbd_cmp_sep_n_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The types of a point of GL2 of the adeles of k:A ring and of a function   *)
(* on it, and variables of these types (and of their instances over B) for   *)
(* the terms of tactics.                                                     *)

let cmpn_pt =
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;;
let cmpn_fn = mk_fun_ty cmpn_pt `:complex`;;
let cmpn_ptb = type_subst [`:B`,`:A`] cmpn_pt;;
let cmpn_fnb = type_subst [`:B`,`:A`] cmpn_fn;;
let cmpn_var (n:string) (ty:hol_type) = mk_var(n,ty);;

(* The free variable of a goal with a given name (for the instantiations of  *)
(* theorems with many variables of long types).                              *)

let cmpn_fv ((asl,w):goal) (n:string) =
  find (fun v -> fst(dest_var v) = n)
       (freesl (w :: map (concl o snd) asl));;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* Comparison with a multiple of a summable family.                          *)

let USUMMABLE_COMPARISON_CMUL = prove
 (`!(s:A->bool) (f:A->real^M) (h:A->real^N) c.
     family_summable s f /\ (!x. x IN s ==> norm(h x) <= c * norm(f x))
     ==> family_summable s h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:real`) ASSUME_TAC) THEN
  EXISTS_TAC `abs c * b` THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum t (\x:A. abs c * norm((f:A->real^M) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `c * norm((f:A->real^M) x)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      REAL_ARITH_TAC];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* Sums over the pairs (a,j) with a in s and j < m a: the fibre over a is a  *)
(* finite sum; summability from a bound of the finite sums of the masses of  *)
(* the fibres; the sum over the pairs is the sum over s of the finite sums.  *)

let USUM_SIGMA_FIBRE = prove
 (`!(s:A->bool) (m:A->num) (f:A#num->real^N) a.
     a IN s
     ==> family_sum
         {x | x IN {p | FST p IN s /\ SND p < m(FST p)} /\ FST x = a} f =
         vsum {j | j < m a} (\j. f(a,j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN {p:A#num | FST p IN s /\ SND p < m(FST p)} /\ FST x = a} =
    IMAGE (\j. (a,j)) {j | j < m a}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_IMAGE; IN_ELIM_THM;
                PAIR_EQ; FST; SND] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\j:num. (a:A,j)`; `{j:num | j < m(a:A)}`; `f:A#num->real^N`]
   FAMILY_SUM_REINDEX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[FAMILY_SUM_FINITE; FINITE_NUMSEG_LT; o_DEF]);;

let USUMMABLE_SIGMA = prove
 (`!(s:A->bool) (m:A->num) (f:A#num->real^N) b.
     (!t. FINITE t /\ t SUBSET s
          ==> sum t (\a. sum {j | j < m a} (\j. norm(f(a,j)))) <= b)
     ==> family_summable {p | FST p IN s /\ SND p < m(FST p)} f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`FST:A#num->A`; `{p:A#num | FST p IN s /\ SND p < m(FST p)}`;
    `s:A->bool`; `f:A#num->real^N`;
    `\a:A. sum {j | j < m a} (\j. norm((f:A#num->real^N)(a,j)))`;
    `b:real`] FAMILY_SUMMABLE_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `t:A#num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sub"))) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE (\j:num. (a:A,j)) {j | j < m a})
        (\p. norm((f:A#num->real^N) p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; NORM_POS_LE] THEN
    USE_THEN "sub" MP_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_IMAGE; IN_ELIM_THM;
                PAIR_EQ; FST; SND] THEN
    MESON_TAC[];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MP_TAC(ISPECL
     [`\j:num. (a:A,j)`; `\p. norm((f:A#num->real^N) p)`;
      `{j:num | j < m(a:A)}`] SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF]]);;

let USUMS_SIGMA = prove
 (`!(s:A->bool) (m:A->num) (f:A#num->real^N).
     family_summable {p | FST p IN s /\ SND p < m(FST p)} f
     ==> ((\a. vsum {j | j < m a} (\j. f(a,j)))
          family_sums (family_sum {p | FST p IN s /\ SND p < m(FST p)} f)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`FST:A#num->A`; `{p:A#num | FST p IN s /\ SND p < m(FST p)}`;
    `s:A->bool`; `f:A#num->real^N`] FAMILY_SUMS_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[IN_ELIM_THM]; DISCH_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC
   `\i:A. family_sum {x | x IN {p:A#num | FST p IN s /\ SND p < m(FST p)} /\
                    FST x = i} (f:A#num->real^N)` THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[USUM_SIGMA_FIBRE]);;

(* Sums over a disjoint union written with the two injections.               *)

let USUMS_INL_INR = prove
 (`!(s:A->bool) (t:B->bool) (f:A+B->real^N) l m.
     ((\a. f(INL a)) family_sums l) s /\ ((\b. f(INR b)) family_sums m) t
     ==> (f family_sums (l + m)) (IMAGE INL s UNION IMAGE INR t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC USUMS_UNION THEN
  SUBGOAL_THEN
   `(!x y. x IN s /\ y IN s /\ (INL x:A+B) = INL y ==> x = y) /\
    (!x y. x IN t /\ y IN t /\ (INR x:A+B) = INR y ==> x = y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "il") (LABEL_TAC "ir")) THENL
   [REWRITE_TAC[sum_INJECTIVE] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
    MESON_TAC[sum_DISTINCT];
    USE_THEN "il" (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUMS_REINDEX th]) THEN
    ASM_REWRITE_TAC[o_DEF];
    USE_THEN "ir" (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUMS_REINDEX th]) THEN
    ASM_REWRITE_TAC[o_DEF]]);;

let USUMMABLE_INL_INR = prove
 (`!(s:A->bool) (t:B->bool) (f:A+B->real^N).
     family_summable s (\a. f(INL a)) /\ family_summable t (\b. f(INR b))
     ==> family_summable (IMAGE INL s UNION IMAGE INR t) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x y. x IN s /\ y IN s /\ (INL x:A+B) = INL y ==> x = y) /\
    (!x y. x IN t /\ y IN t /\ (INR x:A+B) = INR y ==> x = y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "il") (LABEL_TAC "ir")) THENL
   [REWRITE_TAC[sum_INJECTIVE] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FAMILY_SUMMABLE_UNION] THEN
  REWRITE_TAC[] THEN
  USE_THEN "il" (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUMMABLE_REINDEX th])
  THEN
  USE_THEN "ir" (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUMMABLE_REINDEX th])
  THEN
  ASM_REWRITE_TAC[o_DEF]);;

(* A family over the pairs (y,z), y in a finite set, z in cl y, that sums to *)
(* a y over each cl y sums to the finite sum of the a y.                     *)

let USUMS_SIGMA_FINITE = prove
 (`!(cl:A->B->bool) (f:A#B->real^N) (a:A->real^N) xs.
     FINITE xs /\ (!y. y IN xs ==> ((\z. f(y,z)) family_sums (a y)) (cl y))
     ==> (f family_sums (vsum xs a)) {p | FST p IN xs /\ SND p IN cl(FST p)}`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `{p:A#B | FST p IN {} /\ SND p IN cl(FST p)} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]; ALL_TAC] THEN
    MP_TAC(ISPECL [`{}:A#B->bool`; `f:A#B->real^N`] FAMILY_SUMS_FINITE) THEN
    REWRITE_TAC[FINITE_EMPTY; VSUM_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y0:A`; `xs:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "fib") THEN
  SUBGOAL_THEN
   `{p:A#B | FST p IN y0 INSERT xs /\ SND p IN cl(FST p)} =
    IMAGE (\z. (y0,z)) (cl y0) UNION
    {p | FST p IN xs /\ SND p IN cl(FST p)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_UNION; IN_IMAGE; IN_ELIM_THM;
                IN_INSERT; PAIR_EQ; FST; SND] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN MATCH_MP_TAC USUMS_UNION THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; FORALL_PAIR_THM; IN_INTER; IN_IMAGE;
                IN_ELIM_THM; NOT_IN_EMPTY; PAIR_EQ; FST; SND] THEN
    ASM_MESON_TAC[];
    MP_TAC(ISPECL
     [`\z:B. (y0:A,z)`; `(cl:A->B->bool) y0`; `f:A#B->real^N`;
      `(a:A->real^N) y0`] FAMILY_SUMS_REINDEX) THEN
    ANTS_TAC THENL [SIMP_TAC[PAIR_EQ]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN USE_THEN "fib" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INSERT];
    USE_THEN "ih" MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "fib" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT]]);;

(* ========================================================================= *)
(* USUMS_SUMMABLE is FAMILY_SUMS_SUMMABLE of Multivariate/family_sums.ml.    *)
(* ========================================================================= *)

let USUMS_SUMMABLE = prove
 (`!(s:A->bool) (f:A->real^N) l. (f family_sums l) s ==> family_summable s f`,
  REWRITE_TAC[
              FAMILY_SUMS_SUMMABLE]);;

(* Blocks of exponentials: for points z a j of norm at most q and            *)
(* coefficients x a j (j < m a) whose masses have bounded finite sums over   *)
(* s, the terms x a j * z a j pow n are summable over the pairs, and their   *)
(* sum is the sum over s of the finite sums of the blocks.                   *)

let USUMS_SIGMA_POWERS = prove
 (`!(s:A->bool) (m:A->num) (z:A->num->complex) (x:A->num->complex) q b n.
     (!a j. a IN s /\ j < m a ==> norm(z a j) <= q) /\
     (!t. FINITE t /\ t SUBSET s
          ==> sum t (\a. sum {j | j < m a} (\j. norm(x a j))) <= b)
     ==> family_summable {p | FST p IN s /\ SND p < m(FST p)}
                   (\p. x (FST p) (SND p) * z (FST p) (SND p) pow n) /\
         ((\a. vsum {j | j < m a} (\j. x a j * z a j pow n))
          family_sums (family_sum {p | FST p IN s /\ SND p < m(FST p)}
                            (\p. x (FST p) (SND p) * z (FST p) (SND p) pow n)))
          s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "loc") (LABEL_TAC "mass")) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`{p:A#num | FST p IN s /\ SND p < m(FST p)}`;
      `\p:A#num. (x:A->num->complex) (FST p) (SND p)`;
      `\p:A#num. (x:A->num->complex) (FST p) (SND p) *
                 (z:A->num->complex) (FST p) (SND p) pow n`;
      `q pow n`] USUMMABLE_COMPARISON_CMUL) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC USUMMABLE_SIGMA THEN EXISTS_TAC `b:real` THEN
      ASM_REWRITE_TAC[FST; SND];
      REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `j:num`] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      USE_THEN "loc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`s:A->bool`; `m:A->num`;
      `\p:A#num. (x:A->num->complex) (FST p) (SND p) *
                 (z:A->num->complex) (FST p) (SND p) pow n`] USUMS_SIGMA) THEN
    ASM_REWRITE_TAC[FST; SND]]);;

(* ========================================================================= *)
(* The separation by exponentials for two families: if the sums of the n-th  *)
(* powers of two located families are proportional for all large n, so are   *)
(* the sums of the coefficients. (SEP_EXP on the disjoint union, the second  *)
(* family with the coefficients -- c * c2 j; then the sum over the union is  *)
(* regrouped over the points, where it vanishes.)                            *)
(* ========================================================================= *)

let SEP_EXP_INL_INR = prove
 (`!(i1:A->bool) (i2:B->bool) (c1:A->complex) (l1:A->complex)
    (c2:B->complex) (l2:B->complex) q w n0 c.
     norm w = &1 /\
     (!j. j IN i1
          ==> &1 / &2 < norm(l1 j) /\ norm(l1 j) <= q /\
              (norm(l1 j) pow 2 = q \/
               real(l1 j pow 2 / w) /\ &0 <= Re(l1 j pow 2 / w))) /\
     (!j. j IN i2
          ==> &1 / &2 < norm(l2 j) /\ norm(l2 j) <= q /\
              (norm(l2 j) pow 2 = q \/
               real(l2 j pow 2 / w) /\ &0 <= Re(l2 j pow 2 / w))) /\
     (!n. family_summable i1 (\j. c1 j * l1 j pow n)) /\
     (!n. family_summable i2 (\j. c2 j * l2 j pow n)) /\
     (!n. n0 < n
          ==> family_sum i1 (\j. c1 j * l1 j pow n) =
              c * family_sum i2 (\j. c2 j * l2 j pow n))
     ==> family_sum i1 c1 = c * family_sum i2 c2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "loc1")
   (CONJUNCTS_THEN2 (LABEL_TAC "loc2") (CONJUNCTS_THEN2 (LABEL_TAC "s1")
     (CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "fam")))))) THEN
  MP_TAC(ISPECL
   [`c1:A->complex`; `\j:B. --c * (c2:B->complex) j`] sum_RECURSION) THEN
  MP_TAC(ISPECL [`l1:A->complex`; `l2:B->complex`] sum_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pnt:A+B->complex` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `coef:A+B->complex` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `idx = IMAGE (INL:A->A+B) i1 UNION IMAGE (INR:B->A+B) i2` THEN
  SUBGOAL_THEN
   `!n. ((\u. coef u * pnt u pow n)
         family_sums (family_sum i1 (\j. (c1:A->complex) j * l1 j pow n) +
                      --c *
                          family_sum i2 (\j. (c2:B->complex) j * l2 j pow n)))
         (idx:A+B->bool)`
  (LABEL_TAC "un") THENL
   [X_GEN_TAC `n:num` THEN EXPAND_TAC "idx" THEN
    MATCH_MP_TAC USUMS_INL_INR THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC USUMS_USUM THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`i2:B->bool`; `\j:B. (c2:B->complex) j * l2 j pow n`;
        `family_sum i2 (\j:B. (c2:B->complex) j * l2 j pow n)`; `--c:complex`]
       FAMILY_SUMS_COMPLEX_LMUL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC USUMS_USUM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`idx:A+B->bool`; `coef:A+B->complex`; `pnt:A+B->complex`;
    `q:real`; `w:complex`; `n0 + 1`] SEP_EXP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "idx" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN GEN_TAC THEN
      DISCH_THEN(DISJ_CASES_THEN2
       (X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))
       (X_CHOOSE_THEN `b:B` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "un" (fun th ->
        ACCEPT_TAC(MATCH_MP USUMS_SUMMABLE (SPEC `n0 + 1` th)));
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `n0 < (n:num)` ASSUME_TAC THENL
       [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
      USE_THEN "un" (MP_TAC o SPEC `n:num`) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "fam" (MP_TAC o SPEC `n:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC COMPLEX_RING];
    DISCH_THEN(LABEL_TAC "pt")] THEN
  USE_THEN "un" (MP_TAC o SPEC `0`) THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_RID; ETA_AX] THEN
  DISCH_THEN(LABEL_TAC "u0") THEN
  SUBGOAL_THEN `family_sum (idx:A+B->bool) (coef:A+B->complex) = Cx(&0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`(:complex)`;
      `\y:complex. family_sum {u | u IN (idx:A+B->bool) /\ pnt u = y}
                        (coef:A+B->complex)`] FAMILY_SUMS_UNIQUE) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`pnt:A+B->complex`; `idx:A+B->bool`; `(:complex)`;
        `coef:A+B->complex`] FAMILY_SUMS_PARTITION) THEN
      REWRITE_TAC[IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "u0" (ACCEPT_TAC o MATCH_MP USUMS_SUMMABLE);
      MATCH_MP_TAC FAMILY_SUMS_EQ THEN EXISTS_TAC `\y:complex. Cx(&0)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM COMPLEX_VEC_0; FAMILY_SUMS_0]]];
    ALL_TAC] THEN
  USE_THEN "u0" (MP_TAC o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

(* The same for two families of finite blocks: s1 and s2 are index sets of   *)
(* blocks, the block a has m a located points z a j with coefficients        *)
(* x a j, and the masses of the blocks have bounded finite sums.             *)

let SEP_EXP_BLOCKS = prove
 (`!(s1:A->bool) (m1:A->num) (z1:A->num->complex) (x1:A->num->complex)
    (s2:B->bool) (m2:B->num) (z2:B->num->complex) (x2:B->num->complex)
    q w n0 b1 b2 c.
     norm w = &1 /\
     (!a j. a IN s1 /\ j < m1 a
            ==> &1 / &2 < norm(z1 a j) /\ norm(z1 a j) <= q /\
                (norm(z1 a j) pow 2 = q \/
                 real(z1 a j pow 2 / w) /\ &0 <= Re(z1 a j pow 2 / w))) /\
     (!a j. a IN s2 /\ j < m2 a
            ==> &1 / &2 < norm(z2 a j) /\ norm(z2 a j) <= q /\
                (norm(z2 a j) pow 2 = q \/
                 real(z2 a j pow 2 / w) /\ &0 <= Re(z2 a j pow 2 / w))) /\
     (!t. FINITE t /\ t SUBSET s1
          ==> sum t (\a. sum {j | j < m1 a} (\j. norm(x1 a j))) <= b1) /\
     (!t. FINITE t /\ t SUBSET s2
          ==> sum t (\a. sum {j | j < m2 a} (\j. norm(x2 a j))) <= b2) /\
     (!n. n0 < n
          ==> family_sum s1
              (\a. vsum {j | j < m1 a} (\j. x1 a j * z1 a j pow n)) =
              c * family_sum s2 (\a. vsum {j | j < m2 a}
                                    (\j. x2 a j * z2 a j pow n)))
     ==> family_sum s1 (\a. vsum {j | j < m1 a} (\j. x1 a j)) =
         c * family_sum s2 (\a. vsum {j | j < m2 a} (\j. x2 a j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "loc1")
   (CONJUNCTS_THEN2 (LABEL_TAC "loc2") (CONJUNCTS_THEN2 (LABEL_TAC "mass1")
     (CONJUNCTS_THEN2 (LABEL_TAC "mass2") (LABEL_TAC "fam")))))) THEN
  SUBGOAL_THEN
   `(!a j. a IN s1 /\ j < m1 a ==> norm((z1:A->num->complex) a j) <= q) /\
    (!a j. a IN s2 /\ j < m2 a ==> norm((z2:B->num->complex) a j) <= q)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "loc1" (MP_TAC o SPECL [`a:A`; `j:num`]);
      USE_THEN "loc2" (MP_TAC o SPECL [`a:B`; `j:num`])] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`s1:A->bool`; `m1:A->num`; `z1:A->num->complex`; `x1:A->num->complex`;
    `q:real`; `b1:real`; `n:num`] USUMS_SIGMA_POWERS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "p1") THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`s2:B->bool`; `m2:B->num`; `z2:B->num->complex`; `x2:B->num->complex`;
    `q:real`; `b2:real`; `n:num`] USUMS_SIGMA_POWERS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "p2") THEN
  SUBGOAL_THEN
   `!n. family_sum s1 (\a. vsum {j | j < m1 a}
                          (\j. (x1:A->num->complex) a j * z1 a j pow n)) =
        family_sum {p | FST p IN s1 /\ SND p < m1(FST p)}
             (\p. x1 (FST p) (SND p) * z1 (FST p) (SND p) pow n) /\
        family_sum s2 (\a. vsum {j | j < m2 a}
                          (\j. (x2:B->num->complex) a j * z2 a j pow n)) =
        family_sum {p | FST p IN s2 /\ SND p < m2(FST p)}
             (\p. x2 (FST p) (SND p) * z2 (FST p) (SND p) pow n)`
  (LABEL_TAC "sw") THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{p:A#num | FST p IN s1 /\ SND p < m1(FST p)}`;
    `{p:B#num | FST p IN s2 /\ SND p < m2(FST p)}`;
    `\p:A#num. (x1:A->num->complex) (FST p) (SND p)`;
    `\p:A#num. (z1:A->num->complex) (FST p) (SND p)`;
    `\p:B#num. (x2:B->num->complex) (FST p) (SND p)`;
    `\p:B#num. (z2:B->num->complex) (FST p) (SND p)`;
    `q:real`; `w:complex`; `n0:num`; `c:complex`] SEP_EXP_INL_INR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "sw" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "sw" (MP_TAC o SPEC `0`) THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_RID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* The trace of a map on a subspace W of functions: the module that          *)
(* trace_on takes (the submodule generated by W in the product module) has   *)
(* carrier W; the trace depends on the values of the map on W only; the      *)
(* trace of the zero map; trace(t1 o t2) = trace(t2 o t1) for stable         *)
(* linear maps.                                                              *)
(* ========================================================================= *)

let TRACE_ON_SUBSPACE_CARRIER = prove
 (`!(W:(B->complex)->bool).
     (\x. Cx(&0)) IN W /\
     (!u w. u IN W /\ w IN W ==> (\x. u x + w x) IN W) /\
     (!a u. u IN W ==> (\x. a * u x) IN W)
     ==> module complex_ring
           (submodule_generated complex_ring
              (product_module (:B) (\i:B. ring_module complex_ring)) W) /\
         group_carrier(FST(submodule_generated complex_ring
              (product_module (:B) (\i:B. ring_module complex_ring)) W)) =
         W /\
         group_id(FST(submodule_generated complex_ring
              (product_module (:B) (\i:B. ring_module complex_ring)) W)) =
         (\x. Cx(&0)) /\
         group_mul(FST(submodule_generated complex_ring
              (product_module (:B) (\i:B. ring_module complex_ring)) W)) =
         (\u w x. u x + w x) /\
         SND(submodule_generated complex_ring
              (product_module (:B) (\i:B. ring_module complex_ring)) W) =
         (\a u x. a * u x)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(FST(product_module (:B) (\i:B. ring_module complex_ring))) =
      (:B->complex) /\
    group_id(FST(product_module (:B) (\i:B. ring_module complex_ring))) =
      (\x:B. Cx(&0)) /\
    group_mul(FST(product_module (:B) (\i:B. ring_module complex_ring))) =
      (\(u:B->complex) w x. u x + w x) /\
    group_inv(FST(product_module (:B) (\i:B. ring_module complex_ring))) =
      (\(u:B->complex) x. --(u x)) /\
    SND(product_module (:B) (\i:B. ring_module complex_ring)) =
      (\(a:complex) (u:B->complex) x. a * u x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[product_module; PRODUCT_GROUP; RING_MODULE_FST_SND;
                RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; FST; SND] THEN
    REWRITE_TAC[RESTRICTION_UNIV; CARTESIAN_PRODUCT_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module complex_ring
      (product_module (:B) (\i:B. ring_module complex_ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; CARRIER_SUBMODULE_GENERATED;
               MODULE_SPAN_EQ_SELF; SUBMODULE_GENERATED] THEN
  MP_TAC(ISPECL
   [`FST(product_module (:B) (\i:B. ring_module complex_ring))`;
    `complex_ring`;
    `SND(product_module (:B) (\i:B. ring_module complex_ring))`;
    `W:(B->complex)->bool`] submodule) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[subgroup_of; SUBSET_UNIV; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `u:B->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x:B. --((u:B->complex) x)) = (\x. --Cx(&1) * u x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID];
    ASM_SIMP_TAC[]]);;

let TRACE_ON_EQ = prove
 (`!(W:(B->complex)->bool) (t1:(B->complex)->B->complex) t2.
     (\x. Cx(&0)) IN W /\
     (!u w. u IN W /\ w IN W ==> (\x. u x + w x) IN W) /\
     (!a u. u IN W ==> (\x. a * u x) IN W) /\
     (!u. u IN W ==> t1 u = t2 u)
     ==> trace_on W t1 = trace_on W t2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `W:(B->complex)->bool` TRACE_ON_SUBSPACE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[trace_on] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_TRACE_EQ THEN ASM_SIMP_TAC[]);;

let TRACE_ON_ZERO = prove
 (`!(W:(B->complex)->bool).
     (\x. Cx(&0)) IN W /\
     (!u w. u IN W /\ w IN W ==> (\x. u x + w x) IN W) /\
     (!a u. u IN W ==> (\x. a * u x) IN W)
     ==> trace_on W (\u x. Cx(&0)) = Cx(&0)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `W:(B->complex)->bool` TRACE_ON_SUBSPACE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[trace_on] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:(B->complex)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `submodule_generated complex_ring
       (product_module (:B) (\i:B. ring_module complex_ring))
       (W:(B->complex)->bool)`;
    `b:(B->complex)->bool`] MODULE_TRACE_ZERO) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN ACCEPT_TAC);;

let TRACE_ON_COMPOSE_SYM = prove
 (`!(W:(B->complex)->bool) (t1:(B->complex)->B->complex) t2.
     (\x. Cx(&0)) IN W /\
     (!u w. u IN W /\ w IN W ==> (\x. u x + w x) IN W) /\
     (!a u. u IN W ==> (\x. a * u x) IN W) /\
     is_stable_linear_on W t1 /\ is_stable_linear_on W t2
     ==> trace_on W (\u. t1(t2 u)) = trace_on W (\u. t2(t1 u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_stable_linear_on] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `W:(B->complex)->bool` TRACE_ON_SUBSPACE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[trace_on] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:(B->complex)->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `M = submodule_generated complex_ring
          (product_module (:B) (\i:B. ring_module complex_ring))
          (W:(B->complex)->bool)` THEN
  SUBGOAL_THEN
   `module_homomorphism complex_ring (M,M)
      (t1:(B->complex)->B->complex) /\
    module_homomorphism complex_ring (M,M)
      (t2:(B->complex)->B->complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`complex_ring`;
        `FST(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
        `SND(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
        `FST(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
        `SND(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
        `t1:(B->complex)->B->complex`] MODULE_HOMOMORPHISM_ALT);
      MP_TAC(ISPECL
       [`complex_ring`;
        `FST(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
        `SND(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
        `FST(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
        `SND(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
        `t2:(B->complex)->B->complex`] MODULE_HOMOMORPHISM_ALT)] THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `M:(B->complex)group#(complex->(B->complex)->(B->complex))`;
    `t1:(B->complex)->B->complex`; `t2:(B->complex)->B->complex`;
    `b:(B->complex)->bool`] MODULE_TRACE_COMPOSE_SYM) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN ACCEPT_TAC);;

(* ========================================================================= *)
(* Finite sums in a subspace of functions, and an additive map on the        *)
(* subspace applied to them.                                                 *)
(* ========================================================================= *)

let VSUM_NUMSEG_LT_SUBSPACE = prove
 (`!(W:(B->complex)->bool) (t:(B->complex)->B->complex) (f:num->B->complex).
     (\x. Cx(&0)) IN W /\
     (!u w. u IN W /\ w IN W ==> (\x. u x + w x) IN W) /\
     t (\x. Cx(&0)) = (\x. Cx(&0)) /\
     (!u w. u IN W /\ w IN W ==> t (\x. u x + w x) = (\x. t u x + t w x))
     ==> !m. (!j. j < m ==> f j IN W)
             ==> (\x. vsum {j | j < m} (\j. f j x)) IN W /\
                 t (\x. vsum {j | j < m} (\j. f j x)) =
                 (\x. vsum {j | j < m} (\j. t (f j) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zero") (CONJUNCTS_THEN2
   (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "t0")
     (LABEL_TAC "tadd")))) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[NUMSEG_CLAUSES_LT; VSUM_CLAUSES; COMPLEX_VEC_0];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `(f:num->B->complex) m IN W` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[NUMSEG_CLAUSES_LT; VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
           LT_REFL] THEN
  USE_THEN "add" (MP_TAC o SPECL
   [`(f:num->B->complex) m`;
    `\x:B. vsum {j | j < m} (\j. (f:num->B->complex) j x)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  USE_THEN "tadd" (MP_TAC o SPECL
   [`(f:num->B->complex) m`;
    `\x:B. vsum {j | j < m} (\j. (f:num->B->complex) j x)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The points of an expansion, scaled: with kap = sqrt(norm ce) and w = ce / *)
(* norm ce the location of CMP_IWAHORI_TRACE_EXPANSION for lam becomes the   *)
(* location of SEP_EXP for lam / kap.                                        *)
(* ========================================================================= *)

let CMPN_LOCATION_SCALE = prove
 (`!(ce:complex) (lam:complex) q.
     ~(ce = Cx(&0)) /\ &0 <= q /\
     &1 / &4 * norm ce < norm(lam) pow 2 /\
     norm(lam) pow 2 <= q pow 2 * norm ce /\
     (norm(lam) pow 2 = q * norm ce \/
      real(lam pow 2 / ce) /\ &0 <= Re(lam pow 2 / ce))
     ==> &1 / &2 < norm(lam / Cx(sqrt(norm ce))) /\
         norm(lam / Cx(sqrt(norm ce))) <= q /\
         (norm(lam / Cx(sqrt(norm ce))) pow 2 = q \/
          real((lam / Cx(sqrt(norm ce))) pow 2 / (ce / Cx(norm ce))) /\
          &0 <= Re((lam / Cx(sqrt(norm ce))) pow 2 / (ce / Cx(norm ce))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "dich"))))) THEN
  ABBREV_TAC `r = norm(ce:complex)` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  ABBREV_TAC `kp = sqrt r` THEN
  SUBGOAL_THEN `&0 < kp /\ kp pow 2 = r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kp" THEN
    ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(lam / Cx kp) = norm(lam:complex) / kp` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < kp` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(lam / Cx kp) pow 2 / (ce / Cx r) = lam pow 2 / ce`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `Cx kp pow 2 = Cx r /\ ~(Cx r = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[GSYM CX_POW; CX_INJ] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < r` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `~(ce = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= norm(lam:complex) / kp /\
    (norm(lam:complex) / kp) pow 2 = norm lam pow 2 / r`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE];
      REWRITE_TAC[REAL_POW_DIV] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `t = norm(lam:complex) / kp` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 / &4 < t pow 2 /\ t pow 2 <= q pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`2`; `t:real`; `&1 / &2`] REAL_POW_LE2) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MAP_EVERY UNDISCH_TAC
     [`&1 / &4 < t pow 2`; `t pow 2 = norm(lam:complex) pow 2 / r`] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`2`; `q:real`; `t:real`] REAL_POW_LT2) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    MAP_EVERY UNDISCH_TAC
     [`t pow 2 <= q pow 2`; `t pow 2 = norm(lam:complex) pow 2 / r`] THEN
    REAL_ARITH_TAC;
    USE_THEN "dich" DISJ_CASES_TAC THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REAL_FIELD `&0 < r ==> (q * r) / r = q`];
      DISJ2_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Blocks whose points are located on the scale of a central value ce: the   *)
(* points of a block are bounded, the block sums are summable with any       *)
(* function that agrees with them, and the separation holds for the points   *)
(* as they are (SEP_EXP_BLOCKS after scaling by sqrt(norm ce)).              *)
(* ========================================================================= *)

let CMPN_LOCATION_BOUND = prove
 (`!(ce:complex) (lam:complex) q.
     &0 <= q /\ norm(lam) pow 2 <= q pow 2 * norm ce
     ==> norm(lam) <= q * sqrt(norm ce)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN
  EXISTS_TAC `2` THEN REWRITE_TAC[ARITH] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LE THEN REWRITE_TAC[NORM_POS_LE];
    ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2; NORM_POS_LE]]);;

(* A function ft that agrees on s with the sums of the blocks (points of     *)
(* norm at most r, masses with bounded finite sums) is summable over s, and  *)
(* the block sums sum to family_sum s ft.                                    *)

let CMPN_BLOCKS_USUMS = prove
 (`!(s:A->bool) (m:A->num) (lam:A->num->complex) (x:A->num->complex)
    r b n (ft:A->complex).
     (!a j. a IN s /\ j < m a ==> norm(lam a j) <= r) /\
     (!t. FINITE t /\ t SUBSET s
          ==> sum t (\a. sum {j | j < m a} (\j. norm(x a j))) <= b) /\
     (!a. a IN s
          ==> ft a = vsum {j | j < m a} (\j. x a j * lam a j pow n))
     ==> family_summable s ft /\
         ((\a. vsum {j | j < m a} (\j. x a j * lam a j pow n))
          family_sums (family_sum s ft)) s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "loc") (CONJUNCTS_THEN2
   (LABEL_TAC "mass") (LABEL_TAC "eq"))) THEN
  MP_TAC(ISPECL
   [`s:A->bool`; `m:A->num`; `lam:A->num->complex`; `x:A->num->complex`;
    `r:real`; `b:real`; `n:num`] USUMS_SIGMA_POWERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP USUMS_SUMMABLE th) THEN
    ASSUME_TAC(MATCH_MP FAMILY_SUM_UNIQUE th) THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `family_sum s (ft:A->complex) =
    family_sum s (\a. vsum {j | j < (m:A->num) a}
                     (\j. (x:A->num->complex) a j * lam a j pow n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC USUM_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "eq" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`s:A->bool`;
      `\a:A. vsum {j | j < m a}
                  (\j. (x:A->num->complex) a j * lam a j pow n)`;
      `ft:A->complex`; `&1`] USUMMABLE_COMPARISON_CMUL) THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_MUL_LID; REAL_LE_REFL];
    ASM_REWRITE_TAC[]]);;

(* The same over the pairs (y,z), y in a finite set xs, z in cl y: a         *)
(* function ft y that agrees on each cl y with the sums of the blocks is     *)
(* summable over cl y, and the sum of the block sums over the pairs is the   *)
(* finite sum of the family_sum (cl y) (ft y).                               *)

let CMPN_BLOCKS_SIGMA = prove
 (`!(xs:A->bool) (cl:A->B->bool) (m:A#B->num) (lam:A#B->num->complex)
    (x:A#B->num->complex) r b n (ft:A->B->complex).
     FINITE xs /\
     (!p j. FST p IN xs /\ SND p IN cl(FST p) /\ j < m p
            ==> norm(lam p j) <= r) /\
     (!t. FINITE t /\ t SUBSET {p | FST p IN xs /\ SND p IN cl(FST p)}
          ==> sum t (\p. sum {j | j < m p} (\j. norm(x p j))) <= b) /\
     (!y z. y IN xs /\ z IN cl y
            ==> ft y z = vsum {j | j < m(y,z)}
                              (\j. x (y,z) j * lam (y,z) j pow n))
     ==> (!y. y IN xs ==> family_summable (cl y) (ft y)) /\
         family_sum {p | FST p IN xs /\ SND p IN cl(FST p)}
              (\p. vsum {j | j < m p} (\j. x p j * lam p j pow n)) =
         vsum xs (\y. family_sum (cl y) (ft y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "loc")
   (CONJUNCTS_THEN2 (LABEL_TAC "mass") (LABEL_TAC "eq")))) THEN
  SUBGOAL_THEN
   `!y. y IN xs
        ==> family_summable (cl y) ((ft:A->B->complex) y) /\
            ((\z. vsum {j | j < (m:A#B->num) (y,z)}
                       (\j. (x:A#B->num->complex) (y,z) j *
                            lam (y,z) j pow n))
             family_sums (family_sum (cl y) (ft y))) (cl y)`
  (LABEL_TAC "fib") THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`(cl:A->B->bool) y`; `\z:B. (m:A#B->num) (y,z)`;
      `\z:B. (lam:A#B->num->complex) (y,z)`;
      `\z:B. (x:A#B->num->complex) (y,z)`;
      `r:real`; `b:real`; `n:num`; `(ft:A->B->complex) y`]
     CMPN_BLOCKS_USUMS)) THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`z:B`; `j:num`] THEN STRIP_TAC THEN
      USE_THEN "loc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[FST; SND];
      X_GEN_TAC `t:B->bool` THEN STRIP_TAC THEN
      USE_THEN "mass" (MP_TAC o SPEC `IMAGE (\z:B. (y:A,z)) t`) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_IMAGE] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FST; SND] THEN
        ASM_SMT_TAC[SUBSET];
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= b ==> y <= b`) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL [SIMP_TAC[PAIR_EQ]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "fib" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MP_TAC(ISPECL
   [`cl:A->B->bool`;
    `\p:A#B. vsum {j | j < (m:A#B->num) p}
                  (\j. (x:A#B->num->complex) p j * lam p j pow n)`;
    `\y:A. family_sum (cl y) ((ft:A->B->complex) y)`; `xs:A->bool`]
   USUMS_SIGMA_FINITE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_TAC THEN USE_THEN "fib" (MP_TAC o SPEC `y:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

(* SEP_EXP_BLOCKS for points located on the scale of ce (the location of     *)
(* CMP_IWAHORI_TRACE_EXPANSION): the points are divided by sqrt(norm ce),    *)
(* which changes the n-th sum of each family by the same factor.             *)

let SEP_EXP_BLOCKS_SCALED = prove
 (`!(s1:A->bool) (m1:A->num) (l1:A->num->complex) (x1:A->num->complex)
    (s2:B->bool) (m2:B->num) (l2:B->num->complex) (x2:B->num->complex)
    ce q n0 b1 b2 c.
     ~(ce = Cx(&0)) /\ &0 <= q /\
     (!a j. a IN s1 /\ j < m1 a
            ==> &1 / &4 * norm ce < norm(l1 a j) pow 2 /\
                norm(l1 a j) pow 2 <= q pow 2 * norm ce /\
                (norm(l1 a j) pow 2 = q * norm ce \/
                 real(l1 a j pow 2 / ce) /\ &0 <= Re(l1 a j pow 2 / ce))) /\
     (!a j. a IN s2 /\ j < m2 a
            ==> &1 / &4 * norm ce < norm(l2 a j) pow 2 /\
                norm(l2 a j) pow 2 <= q pow 2 * norm ce /\
                (norm(l2 a j) pow 2 = q * norm ce \/
                 real(l2 a j pow 2 / ce) /\ &0 <= Re(l2 a j pow 2 / ce))) /\
     (!t. FINITE t /\ t SUBSET s1
          ==> sum t (\a. sum {j | j < m1 a} (\j. norm(x1 a j))) <= b1) /\
     (!t. FINITE t /\ t SUBSET s2
          ==> sum t (\a. sum {j | j < m2 a} (\j. norm(x2 a j))) <= b2) /\
     (!n. n0 < n
          ==> family_sum s1
              (\a. vsum {j | j < m1 a} (\j. x1 a j * l1 a j pow n)) =
              c * family_sum s2 (\a. vsum {j | j < m2 a}
                                    (\j. x2 a j * l2 a j pow n)))
     ==> family_sum s1 (\a. vsum {j | j < m1 a} (\j. x1 a j * l1 a j pow 0)) =
         c *
         family_sum s2 (\a. vsum {j | j < m2 a} (\j. x2 a j * l2 a j pow 0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "loc1") (CONJUNCTS_THEN2 (LABEL_TAC "loc2")
    (CONJUNCTS_THEN2 (LABEL_TAC "mass1") (CONJUNCTS_THEN2
      (LABEL_TAC "mass2") (LABEL_TAC "fam"))))))) THEN
  ABBREV_TAC `kp = Cx(sqrt(norm(ce:complex)))` THEN
  SUBGOAL_THEN
   `(!n a. vsum {j | j < (m1:A->num) a}
                (\j. (x1:A->num->complex) a j * (l1 a j / kp) pow n) =
           inv(kp pow n) * vsum {j | j < m1 a} (\j. x1 a j * l1 a j pow n)) /\
    (!n a. vsum {j | j < (m2:B->num) a}
                (\j. (x2:B->num->complex) a j * (l2 a j / kp) pow n) =
           inv(kp pow n) * vsum {j | j < m2 a} (\j. x2 a j * l2 a j pow n))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[COMPLEX_POW_DIV; complex_div] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a j. a IN s1 /\ j < m1 a
           ==> norm((l1:A->num->complex) a j) <=
               q * sqrt(norm(ce:complex))) /\
    (!a j. a IN s2 /\ j < m2 a
           ==> norm((l2:B->num->complex) a j) <=
               q * sqrt(norm(ce:complex)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC CMPN_LOCATION_BOUND THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "loc1" (MP_TAC o SPECL [`a:A`; `j:num`]);
      USE_THEN "loc2" (MP_TAC o SPECL [`a:B`; `j:num`])] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`s1:A->bool`; `m1:A->num`; `l1:A->num->complex`; `x1:A->num->complex`;
    `q * sqrt(norm(ce:complex))`; `b1:real`; `n:num`;
    `\a:A. vsum {j | j < (m1:A->num) a}
                (\j. (x1:A->num->complex) a j * l1 a j pow n)`]
   CMPN_BLOCKS_USUMS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "u1") THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`s2:B->bool`; `m2:B->num`; `l2:B->num->complex`; `x2:B->num->complex`;
    `q * sqrt(norm(ce:complex))`; `b2:real`; `n:num`;
    `\a:B. vsum {j | j < (m2:B->num) a}
                (\j. (x2:B->num->complex) a j * l2 a j pow n)`]
   CMPN_BLOCKS_USUMS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "u2") THEN
  MP_TAC(ISPECL
   [`s1:A->bool`; `m1:A->num`;
    `\(a:A) (j:num). (l1:A->num->complex) a j / kp`; `x1:A->num->complex`;
    `s2:B->bool`; `m2:B->num`;
    `\(a:B) (j:num). (l2:B->num->complex) a j / kp`; `x2:B->num->complex`;
    `q:real`; `ce / Cx(norm(ce:complex))`; `n0:num`; `b1:real`; `b2:real`;
    `c:complex`] SEP_EXP_BLOCKS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
      MATCH_MP_TAC REAL_DIV_REFL THEN ASM_REWRITE_TAC[COMPLEX_NORM_ZERO];
      REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "kp" THEN
      MATCH_MP_TAC CMPN_LOCATION_SCALE THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "loc1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "kp" THEN
      MATCH_MP_TAC CMPN_LOCATION_SCALE THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "loc2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "mass1" ACCEPT_TAC;
      USE_THEN "mass2" ACCEPT_TAC;
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "u1" (MP_TAC o MATCH_MP FAMILY_SUM_UNIQUE o
        SPEC `inv((kp:complex) pow n)` o MATCH_MP FAMILY_SUMS_COMPLEX_LMUL o
        CONJUNCT2 o SPEC `n:num`) THEN
      USE_THEN "u2" (MP_TAC o MATCH_MP FAMILY_SUM_UNIQUE o
        SPEC `inv((kp:complex) pow n)` o MATCH_MP FAMILY_SUMS_COMPLEX_LMUL o
        CONJUNCT2 o SPEC `n:num`) THEN
      REWRITE_TAC[] THEN
      DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 ->
        REWRITE_TAC[th1; th2])) THEN
      USE_THEN "fam" (MP_TAC o SPEC `n:num`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      REWRITE_TAC[COMPLEX_MUL_AC]];
    REWRITE_TAC[complex_pow; COMPLEX_MUL_RID]]);;

(* The separation in abstract form. Index sets: s1, and the pairs (y,z) with *)
(* y in a finite set xs and z in cl y. Each index carries a block of located *)
(* points with coefficients, the masses having bounded finite sums. If for   *)
(* every n > n0 there are functions f1 on s1 and f2 on the pairs that agree  *)
(* with the n-th block sums and satisfy family_sum s1 f1 = c * (the finite   *)
(* sum of the family_sum (cl y) (f2 y)), then functions g1, g2 that agree    *)
(* with the block sums at n = 0 are summable and satisfy the same identity.  *)

let CMPN_SEP_ABSTRACT = prove
 (`!(s1:A->bool) (m1:A->num) (l1:A->num->complex) (x1:A->num->complex)
    (xs:B->bool) (cl:B->C->bool) (m2:B#C->num) (l2:B#C->num->complex)
    (x2:B#C->num->complex) ce q n0 b1 b2 c (g1:A->complex)
    (g2:B->C->complex).
     ~(ce = Cx(&0)) /\ &0 <= q /\ FINITE xs /\
     (!a j. a IN s1 /\ j < m1 a
            ==> &1 / &4 * norm ce < norm(l1 a j) pow 2 /\
                norm(l1 a j) pow 2 <= q pow 2 * norm ce /\
                (norm(l1 a j) pow 2 = q * norm ce \/
                 real(l1 a j pow 2 / ce) /\ &0 <= Re(l1 a j pow 2 / ce))) /\
     (!p j. FST p IN xs /\ SND p IN cl(FST p) /\ j < m2 p
            ==> &1 / &4 * norm ce < norm(l2 p j) pow 2 /\
                norm(l2 p j) pow 2 <= q pow 2 * norm ce /\
                (norm(l2 p j) pow 2 = q * norm ce \/
                 real(l2 p j pow 2 / ce) /\ &0 <= Re(l2 p j pow 2 / ce))) /\
     (!t. FINITE t /\ t SUBSET s1
          ==> sum t (\a. sum {j | j < m1 a} (\j. norm(x1 a j))) <= b1) /\
     (!t. FINITE t /\ t SUBSET {p | FST p IN xs /\ SND p IN cl(FST p)}
          ==> sum t (\p. sum {j | j < m2 p} (\j. norm(x2 p j))) <= b2) /\
     (!a. a IN s1
          ==> g1 a = vsum {j | j < m1 a} (\j. x1 a j * l1 a j pow 0)) /\
     (!y z. y IN xs /\ z IN cl y
            ==> g2 y z = vsum {j | j < m2(y,z)}
                              (\j. x2 (y,z) j * l2 (y,z) j pow 0)) /\
     (!n. n0 < n
          ==> ?f1 f2.
                (!a. a IN s1
                     ==> f1 a = vsum {j | j < m1 a}
                                     (\j. x1 a j * l1 a j pow n)) /\
                (!y z. y IN xs /\ z IN cl y
                       ==> f2 y z = vsum {j | j < m2(y,z)}
                                         (\j. x2 (y,z) j *
                                              l2 (y,z) j pow n)) /\
                family_sum s1 f1 = c * vsum xs (\y. family_sum (cl y) (f2 y)))
     ==> family_summable s1 g1 /\
         (!y. y IN xs ==> family_summable (cl y) (g2 y)) /\
         family_sum s1 g1 = c * vsum xs (\y. family_sum (cl y) (g2 y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths] THEN
    LABEL_TAC "loc1" (el 3 ths) THEN LABEL_TAC "loc2" (el 4 ths) THEN
    LABEL_TAC "mass1" (el 5 ths) THEN LABEL_TAC "mass2" (el 6 ths) THEN
    LABEL_TAC "g1" (el 7 ths) THEN LABEL_TAC "g2" (el 8 ths) THEN
    LABEL_TAC "fam" (el 9 ths)) THEN
  SUBGOAL_THEN
   `(!a j. a IN s1 /\ j < m1 a
           ==> norm((l1:A->num->complex) a j) <=
               q * sqrt(norm(ce:complex))) /\
    (!p j. FST p IN xs /\ SND p IN cl(FST p) /\ j < m2 p
           ==> norm((l2:B#C->num->complex) p j) <=
               q * sqrt(norm(ce:complex)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC CMPN_LOCATION_BOUND THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "loc1" (MP_TAC o SPECL [`a:A`; `j:num`]);
      USE_THEN "loc2" (MP_TAC o SPECL [`p:B#C`; `j:num`])] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s1:A->bool`; `m1:A->num`; `l1:A->num->complex`; `x1:A->num->complex`;
    `q * sqrt(norm(ce:complex))`; `b1:real`] CMPN_BLOCKS_USUMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "up") THEN
  MP_TAC(ISPECL
   [`xs:B->bool`; `cl:B->C->bool`; `m2:B#C->num`; `l2:B#C->num->complex`;
    `x2:B#C->num->complex`; `q * sqrt(norm(ce:complex))`; `b2:real`]
   CMPN_BLOCKS_SIGMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lo") THEN
  USE_THEN "up" (MP_TAC o SPECL [`0`; `g1:A->complex`]) THEN
  ANTS_TAC THENL [USE_THEN "g1" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE)) THEN
  USE_THEN "lo" (MP_TAC o SPECL [`0`; `g2:B->C->complex`]) THEN
  ANTS_TAC THENL [USE_THEN "g2" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`s1:A->bool`; `m1:A->num`; `l1:A->num->complex`; `x1:A->num->complex`;
    `{p:B#C | FST p IN xs /\ SND p IN cl(FST p)}`; `m2:B#C->num`;
    `l2:B#C->num->complex`; `x2:B#C->num->complex`; `ce:complex`; `q:real`;
    `n0:num`; `b1:real`; `b2:real`; `c:complex`] SEP_EXP_BLOCKS_SCALED) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "fam" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:A->complex`
   (X_CHOOSE_THEN `f2:B->C->complex` (CONJUNCTS_THEN2 (LABEL_TAC "e1")
     (CONJUNCTS_THEN2 (LABEL_TAC "e2") ASSUME_TAC)))) THEN
  USE_THEN "up" (MP_TAC o SPECL [`n:num`; `f1:A->complex`]) THEN
  ANTS_TAC THENL [USE_THEN "e1" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP FAMILY_SUM_UNIQUE (CONJUNCT2 th)]) THEN
  USE_THEN "lo" (MP_TAC o SPECL [`n:num`; `f2:B->C->complex`]) THEN
  ANTS_TAC THENL [USE_THEN "e2" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* Masses. A bound c * sqrt a * sqrt b (as in CMP_IWAHORI_TRACE_EXPANSION)   *)
(* is at most abs c * (abs a + abs b), whatever the signs; masses bounded by *)
(* abs c * (norm(t1 a) + norm(t2 a)) with t1, t2 summable have bounded       *)
(* finite sums, also over the pairs (y,z), y in a finite set, z in cl y.     *)

let CMPN_SQRT_MUL_LE = prove
 (`!c a b. c * sqrt a * sqrt b <= abs c * (abs a + abs b)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a:real` REAL_SQRT_POW_2) THEN
  MP_TAC(SPEC `b:real` REAL_SQRT_POW_2) THEN
  SPEC_TAC(`sqrt b`,`y:real`) THEN SPEC_TAC(`sqrt a`,`x:real`) THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs c * abs(x * y)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_ABS_MUL] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPEC `x - y:real` REAL_LE_SQUARE) THEN
    MP_TAC(SPEC `x + y:real` REAL_LE_SQUARE) THEN
    REAL_ARITH_TAC]);;

let CMPN_MASS_BOUNDED = prove
 (`!(s:A->bool) (t1:A->complex) (t2:A->complex) (ms:A->real) c.
     family_summable s t1 /\ family_summable s t2 /\
     (!a. a IN s ==> ms a <= abs c * (norm(t1 a) + norm(t2 a)))
     ==> ?b. !t. FINITE t /\ t SUBSET s ==> sum t ms <= b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `b1:real` (LABEL_TAC "b1"))
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b2:real` (LABEL_TAC "b2"))
     (LABEL_TAC "le"))) THEN
  EXISTS_TAC `abs c * (b1 + b2)` THEN X_GEN_TAC `t:A->bool` THEN
  STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\a:A. abs c * (norm(t1 a:complex) + norm(t2 a:complex)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "le" MATCH_MP_TAC THEN
    ASM_MESON_TAC[SUBSET];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_SIMP_TAC[SUM_ADD] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [USE_THEN "b1" MATCH_MP_TAC; USE_THEN "b2" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[]]);;

let CMPN_MASS_BOUNDED_SIGMA = prove
 (`!(xs:A->bool) (cl:A->B->bool) (t1:A->B->complex) (t2:A->B->complex)
    (ms:A#B->real) c.
     FINITE xs /\
     (!y. y IN xs ==> family_summable (cl y) (t1 y) /\
      family_summable (cl y) (t2 y)) /\
     (!y z. y IN xs /\ z IN cl y
            ==> ms(y,z) <= abs c * (norm(t1 y z) + norm(t2 y z)))
     ==> ?b. !t. FINITE t /\
                 t SUBSET {p | FST p IN xs /\ SND p IN cl(FST p)}
                 ==> sum t ms <= b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sm")
   (LABEL_TAC "le"))) THEN
  MATCH_MP_TAC(ISPECL
   [`{p:A#B | FST p IN xs /\ SND p IN cl(FST p)}`;
    `\p:A#B. (t1:A->B->complex) (FST p) (SND p)`;
    `\p:A#B. (t2:A->B->complex) (FST p) (SND p)`;
    `ms:A#B->real`; `c:real`] CMPN_MASS_BOUNDED) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC USUMS_SUMMABLE THEN
    EXISTS_TAC `vsum xs (\y:A. family_sum (cl y) ((t1:A->B->complex) y))` THEN
    MP_TAC(ISPECL
     [`cl:A->B->bool`; `\p:A#B. (t1:A->B->complex) (FST p) (SND p)`;
      `\y:A. family_sum (cl y) ((t1:A->B->complex) y)`; `xs:A->bool`]
     USUMS_SIGMA_FINITE) THEN
    REWRITE_TAC[FST; SND; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC USUMS_USUM THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC USUMS_SUMMABLE THEN
    EXISTS_TAC `vsum xs (\y:A. family_sum (cl y) ((t2:A->B->complex) y))` THEN
    MP_TAC(ISPECL
     [`cl:A->B->bool`; `\p:A#B. (t2:A->B->complex) (FST p) (SND p)`;
      `\y:A. family_sum (cl y) ((t2:A->B->complex) y)`; `xs:A->bool`]
     USUMS_SIGMA_FINITE) THEN
    REWRITE_TAC[FST; SND; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC USUMS_USUM THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; FST; SND] THEN
    USE_THEN "le" ACCEPT_TAC]);;

(* ========================================================================= *)
(* Members of class spaces and conv_op.                                      *)
(* ========================================================================= *)

(* A member of a class space is continuous, vanishes off GL2 of the adeles   *)
(* and is a function of the central character for the ideles.                *)

let CMPN_CLASS_MEMBER = prove
 (`!(k:A ring) s0 xc lev s chis tb v.
     v IN cbd_class_space k s0 xc lev s chis tb
     ==> continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) v /\
         (!x. ~(x IN group_carrier(general_linear_group(adele_ring k)))
              ==> v x = Cx(&0)) /\
         is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_class_space; production_pins_of;
              isotypic_cusp_form_at; adelic_cusp_form; automorphic_function;
              is_ls_xi_function; IN_ELIM_THM; FST; SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* conv_op reads its second argument on GL2 of the adeles only.              *)

let CMPN_CONV_OP_EQ_ON = prove
 (`!(k:A ring) f u u'.
     number_field k /\
     (!x. x IN group_carrier(general_linear_group(adele_ring k))
          ==> u x = u' x)
     ==> conv_op k f u = conv_op k f u'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[conv_op; FUN_EQ_THM] THEN
  X_GEN_TAC (cmpn_var "y" cmpn_pt) THEN
  COND_CASES_TAC THEN REWRITE_TAC[right_convolution] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> (f1:Z->complex) x = f2 x)
    ==> measure_integral m f1 = measure_integral m f2`) THEN
  ASM_SIMP_TAC[STF_HAAR_ADELE_GL2] THEN
  X_GEN_TAC (cmpn_var "z" cmpn_pt) THEN
  DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]);;

(* conv_op is homogeneous in its second argument.                            *)

let CMPN_CONV_OP_CMUL = prove
 (`!(k:A ring) f u c.
     conv_op k f (\x. c * u x) = (\x. c * conv_op k f u x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; conv_op; right_convolution] THEN
  X_GEN_TAC (cmpn_var "y" cmpn_pt) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

(* A pure test function is continuous and the closure of its support is      *)
(* compact.                                                                  *)

let CMPN_PURE_TEST_FN_SUPPORT = prove
 (`!(k:A ring) chis lev s f.
     number_field k /\ cbd_pure_test_fn k chis lev s f
     ==> continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) f /\
         compact_in
           (general_linear_topology (adele_ring k) (adele_topology k))
           (general_linear_topology (adele_ring k) (adele_topology k)
            closure_of
            {x | x IN topspace
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k)) /\
                 ~(f x = Cx(&0))})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  DISCH_THEN(X_CHOOSE_THEN (cmpn_var "cpt" (mk_fun_ty cmpn_pt bool_ty))
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp"))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC (cmpn_var "cpt" (mk_fun_ty cmpn_pt bool_ty)) THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    USE_THEN "supp" (fun th -> MESON_TAC[th]);
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY THEN
    ASM_REWRITE_TAC[]]);;

(* conv_op of a test function is a stable linear map of every class space of *)
(* its level: stable by STF_STABLE; additive term by term (STF_CONV_OP_VSUM) *)
(* because the integrand of conv_op of a pure test function against a        *)
(* continuous function is integrable (CONV_OP_ADD_CMUL_OF_CONTINUOUS).       *)

let CMPN_CONV_OP_STABLE_LINEAR = prove
 (`!(k:A ring) alpha beta s0 xc md lev s s' tb f.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
     cbd_test_fn k (cbd_ktypes k) lev s' f
     ==> is_stable_linear_on
           (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb) (conv_op k f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[is_stable_linear_on; CMPN_CONV_OP_CMUL] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC STF_STABLE THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `md:real`; `s':(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_test_fn]) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
    (cmpn_var "fj" (mk_fun_ty `:num` cmpn_fn))
    (CONJUNCTS_THEN2 (LABEL_TAC "pure") SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN
   `!v. continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v
        ==> conv_op (k:A ring) (\y. vsum {j | j < (m:num)} (\j. fj j y)) v =
            (\y. vsum {j | j < m} (\j. conv_op k (fj j) v y))`
  (LABEL_TAC "E") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC STF_CONV_OP_VSUM THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pure" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [cmpn_var "u" cmpn_fn; cmpn_var "w" cmpn_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u") (LABEL_TAC "w")) THEN
  USE_THEN "u" (STRIP_ASSUME_TAC o MATCH_MP CMPN_CLASS_MEMBER) THEN
  USE_THEN "w" (STRIP_ASSUME_TAC o MATCH_MP CMPN_CLASS_MEMBER) THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (adele_ring k) (adele_topology k),
      euclidean) (\x. (u:((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
             ->complex)) x + w x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "E" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC (cmpn_var "y" cmpn_pt) THEN
  SIMP_TAC[GSYM VSUM_ADD; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(fj:num->
    ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
     ->complex)) j`;
    `u:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
        ->complex)`; `w:((((A->complex)->complex)#
                          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                         ->complex)`; `Cx(&0)`]
   CONV_OP_ADD_CMUL_OF_CONTINUOUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CMPN_PURE_TEST_FN_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`cbd_ktypes (k:A ring)`;
      `lev:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`;
      `s':(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "pure" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])]);;

(* ========================================================================= *)
(* The twist. For a function v on GL2 of the adeles of l the twist of v is   *)
(* the function that is v o (sigma_adelic_act l tau) on GL2 and 0 elsewhere, *)
(* tau the inverse of the generator sg. (The action of sg and of tau on GL2: *)
(* STF_SIGMA_ACTION; the twist of a class space: STF_SIGMA_CLASS; both are   *)
(* statements of the file of the twisted trace formula.)                     *)
(* ========================================================================= *)

let CMPN_SIGMA_ACT = prove
 (`!(k:A ring) (l:B ring) h sg x.
     cbd_cyclic_extension (k,l) h sg /\
     x IN group_carrier(general_linear_group(adele_ring l))
     ==> sigma_adelic_act l sg x IN
         group_carrier(general_linear_group(adele_ring l)) /\
         sigma_adelic_act l
          (group_inv (galois_group (k:A ring,l:B ring) h) sg) x IN
         group_carrier(general_linear_group(adele_ring l)) /\
         sigma_adelic_act l (group_inv (galois_group (k:A ring,l:B ring) h) sg)
           (sigma_adelic_act l sg x) = x /\
         sigma_adelic_act l sg
           (sigma_adelic_act l
            (group_inv (galois_group (k:A ring,l:B ring) h) sg) x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "l"; fv "h"; fv "sg"; fv "x"; fv "x";
      `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION)) THEN
  ASM_REWRITE_TAC[RING_UNIT_1] THEN SIMP_TAC[]);;

(* The twisted operator is conv_op after the twist.                          *)

let CMPN_TWISTED_CONV_OP = prove
 (`!(l:B ring) (a:B->B) f v.
     number_field l
     ==> twisted_conv_op l a f v =
         conv_op l f
          (\x. if x IN group_carrier(general_linear_group(adele_ring l))
               then v(sigma_adelic_act l a x)
               else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[twisted_conv_op; sigma_section_act_on] THEN
  MATCH_MP_TAC CMPN_CONV_OP_EQ_ON THEN ASM_SIMP_TAC[]);;

(* The twist maps a class space of a pair of comparison levels into ONE      *)
(* class space of the same character, level, bad set and K-type.             *)

let CMPN_SIGMA_CLASS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul alpha beta s0 xil ev chi cht.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     is_slab_fundamental_domain l alpha beta s0 /\ hecke_character l xil /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     chi IN cbd_ktypes l
     ==> ?ev' cht'.
           !v. v IN cbd_class_space l s0 xil Ul
                      (cbd_primes_above (k,l) h s) (cbd_ktypes l) (ev,chi,cht)
               ==>
             (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                  then v(sigma_adelic_act l
                         (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
                  else Cx(&0)) IN
                   cbd_class_space l s0 xil Ul
                      (cbd_primes_above (k,l) h s) (cbd_ktypes l)
                      (ev',chi,cht')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
  EXISTS_TAC
   `(FST(ev:(B->bool)#((B->bool)->complex)#((B->bool)->complex)),
     (\pr:B->bool. FST(SND ev) (IMAGE
      (group_inv (galois_group (k:A ring,l:B ring) h) sg) pr)),
     (\pr:B->bool. SND(SND ev) (IMAGE
      (group_inv (galois_group (k:A ring,l:B ring) h) sg) pr)))` THEN
  EXISTS_TAC
   `\fa:((B->complex)->complex)^2^2->complex.
       (cht:(((B->complex)->complex)^2^2->complex)->complex)
       (\x. if x IN group_carrier
                     (general_linear_group(infinite_adele_ring (l:B ring)))
            then fa(ring_matrix_map (infinite_adele_transport (l,l) sg) x)
            else Cx(&0))` THEN
  GEN_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC STF_SIGMA_CLASS THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC STF_PRIMES_ABOVE_STABLE THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `cbd_level (k:A ring) s Uk` THEN
  REWRITE_TAC[cbd_level] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* CMP_UPPER_UNSTABLE: the twisted trace of a test function on a class space *)
(* that the twist moves is 0. The twist maps the class space V into one      *)
(* class space V' (CMPN_SIGMA_CLASS), conv_op of the test function keeps V'  *)
(* (STF_STABLE); if the twisted operator maps V to V and is not 0 on V, then *)
(* V and V' have a nonzero common member, so V = V' (STF_CLASS_DISJOINT) and *)
(* the twist keeps V.                                                        *)
(* ========================================================================= *)

let CMP_UPPER_UNSTABLE = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul alphal betal s0l xil md V s1 ph.
     cbd_cyclic_extension (k,l) h sg /\
     is_slab_fundamental_domain l alphal betal s0l /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     V IN cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h s)
            (cbd_ktypes l) /\
     cbd_test_fn l (cbd_ktypes l) Ul s1 ph /\
     ~(!v. v IN V
           ==> (\g. if g IN group_carrier(general_linear_group(adele_ring l))
                    then v(sigma_adelic_act l
                             (group_inv (galois_group (k,l) h) sg) g)
                    else Cx(&0)) IN V)
     ==> twisted_conv_trace_on l (group_inv (galois_group (k,l) h) sg) V ph =
         Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "slab") (CONJUNCTS_THEN2 (LABEL_TAC "hc") (CONJUNCTS_THEN2
    (LABEL_TAC "hm") (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2
     (LABEL_TAC "real") (CONJUNCTS_THEN2 (LABEL_TAC "lev") (CONJUNCTS_THEN2
      (LABEL_TAC "vin") (CONJUNCTS_THEN2 (LABEL_TAC "tf")
        (LABEL_TAC "unst")))))))))) THEN
  SUBGOAL_THEN `number_field (l:B ring)` ASSUME_TAC THENL
   [USE_THEN "cyc" MP_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "lev" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
  USE_THEN "vin" (MP_TAC o REWRITE_RULE[cbd_classes; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ev:(B->bool)#((B->bool)->complex)#((B->bool)->complex)`
   (X_CHOOSE_THEN `chi:(B->real)->complex^2^2->complex`
    (X_CHOOSE_THEN `cht:(((B->complex)->complex)^2^2->complex)->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 SUBST_ALL_TAC (K ALL_TAC)))))) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "Uk"; fv "Ul";
      fv "alphal"; fv "betal"; fv "s0l"; fv "xil"; fv "ev"; fv "chi";
      fv "cht"] CMPN_SIGMA_CLASS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ev':(B->bool)#((B->bool)->complex)#((B->bool)->complex)`
   (X_CHOOSE_THEN `cht':(((B->complex)->complex)^2^2->complex)->complex`
     (LABEL_TAC "jv"))) THEN
  REWRITE_TAC[twisted_conv_trace_on] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN POP_ASSUM(LABEL_TAC "guard") THEN
  MP_TAC(ISPECL
   [`l:B ring`; `s0l:
    ((((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)->bool`;
    `xil:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))->complex`;
    `cbd_primes_above (k:A ring,l:B ring) h s`;
    `Ul:((((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)->bool`;
    `(ev:(B->bool)#((B->bool)->complex)#((B->bool)->complex)),
     (chi:(B->real)->complex^2^2->complex),
     (cht:(((B->complex)->complex)^2^2->complex)->complex)`]
   GPS_CLASS_SUBSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN cbd_class_space (l:B ring) s0l xil Ul
               (cbd_primes_above (k:A ring,l) h s) (cbd_ktypes l) (ev,chi,cht)
        ==> twisted_conv_op l
         (group_inv (galois_group (k:A ring,l:B ring) h) sg) ph v =
            (\x. Cx(&0))`
  ASSUME_TAC THENL
   [ALL_TAC;
    TRANS_TAC EQ_TRANS
     `trace_on
        (cbd_class_space (l:B ring) s0l xil Ul
           (cbd_primes_above (k:A ring,l) h s) (cbd_ktypes l) (ev,chi,cht))
        (\v x. Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TRACE_ON_EQ THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC TRACE_ON_ZERO THEN ASM_REWRITE_TAC[]]] THEN
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `twisted_conv_op (l:B ring)
    (group_inv (galois_group (k:A ring,l:B ring) h) sg) ph v IN
    cbd_class_space l s0l xil Ul
      (cbd_primes_above (k:A ring,l) h s) (cbd_ktypes l) (ev',chi,cht')`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CMPN_TWISTED_CONV_OP] THEN
    MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] STF_STABLE) THEN
    MAP_EVERY EXISTS_TAC
     [`alphal:real`; `betal:real`; `md:real`; `s1:(B->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "jv" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_class_space (l:B ring) s0l xil Ul
      (cbd_primes_above (k:A ring,l) h s) (cbd_ktypes l) (ev',chi,cht') =
    cbd_class_space l s0l xil Ul
      (cbd_primes_above (k,l) h s) (cbd_ktypes l) (ev,chi,cht)`
  ASSUME_TAC THENL
   [W(fun gl -> let fv = cmpn_fv gl in
      MATCH_MP_TAC(ISPECL
       [fv "l"; fv "alphal"; fv "betal"; fv "s0l"; fv "xil"; fv "md";
        `cbd_primes_above (k:A ring,l:B ring) h s`; fv "Ul"]
       STF_CLASS_DISJOINT)) THEN
    EXISTS_TAC `twisted_conv_op (l:B ring)
     (group_inv (galois_group (k:A ring,l:B ring) h) sg) ph v` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC
       [`ev':(B->bool)#((B->bool)->complex)#((B->bool)->complex)`;
        `chi:(B->real)->complex^2^2->complex`;
        `cht':(((B->complex)->complex)^2^2->complex)->complex`] THEN
      ASM_REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
      EXISTS_TAC `twisted_conv_op (l:B ring)
       (group_inv (galois_group (k:A ring,l:B ring) h) sg) ph v` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "guard" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "unst" MP_TAC THEN REWRITE_TAC[] THEN
  REMOVE_THEN "jv" MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The twist on a class space that it keeps.                                 *)
(* ========================================================================= *)

(* The twist is linear.                                                      *)

let CMPN_TWIST_STABLE_LINEAR = prove
 (`!(l:B ring) (a:B->B) W.
     (!v. v IN W
          ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                   then v(sigma_adelic_act l a x)
                   else Cx(&0)) IN W)
     ==> is_stable_linear_on W
          (\v. (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                    then v(sigma_adelic_act l a x)
                    else Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[is_stable_linear_on] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_RZERO]);;

(* The twists by the generator and by its inverse undo each other on the     *)
(* functions that vanish off GL2.                                            *)

let CMPN_TWIST_TWIST = prove
 (`!(k:A ring) (l:B ring) h sg f.
     cbd_cyclic_extension (k,l) h sg /\
     (!x. ~(x IN
      group_carrier(general_linear_group(adele_ring l))) ==> f x = Cx(&0))
     ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
              then if sigma_adelic_act l
               (group_inv (galois_group (k:A ring,l:B ring) h) sg) x IN
                      group_carrier(general_linear_group(adele_ring l))
                   then f(sigma_adelic_act l sg
                           (sigma_adelic_act l
                        (group_inv (galois_group (k:A ring,l:B ring) h) sg) x))
                   else Cx(&0)
              else Cx(&0)) = f /\
         (\x. if x IN group_carrier(general_linear_group(adele_ring l))
              then if sigma_adelic_act l sg x IN
                      group_carrier(general_linear_group(adele_ring l))
                   then f(sigma_adelic_act l
                    (group_inv (galois_group (k:A ring,l:B ring) h) sg)
                           (sigma_adelic_act l sg x))
                   else Cx(&0)
              else Cx(&0)) = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  CONJ_TAC THEN X_GEN_TAC (cmpn_var "x" cmpn_ptb) THEN
  ASM_CASES_TAC
   `(x:((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)) IN
    group_carrier(general_linear_group(adele_ring l))` THEN
  ASM_SIMP_TAC[] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"; fv "x"]
      CMPN_SIGMA_ACT)) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The twist carries the Iwahori operators at a prime q to those at the      *)
(* prime IMAGE sg q (LS_TRANSPORT_IWAHORI for the generator, applied to the  *)
(* twist of v).                                                              *)

let CMPN_TWIST_IWAHORI = prove
 (`!(k:A ring) (l:B ring) h sg q v.
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l}) /\
     (!x. ~(x IN
      group_carrier(general_linear_group(adele_ring l))) ==> v x = Cx(&0)) /\
    continuous_map
     (general_linear_topology (adele_ring l) (adele_topology l),
      euclidean) (\x. if x IN group_carrier(general_linear_group(adele_ring l))
         then v(sigma_adelic_act l
                (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
         else Cx(&0))
     ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
              then cbd_iwahori_s l q v(sigma_adelic_act l
                     (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
              else Cx(&0)) =
         cbd_iwahori_s l (IMAGE sg q)
          (\x. if x IN group_carrier(general_linear_group(adele_ring l))
               then v(sigma_adelic_act l
                      (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
               else Cx(&0)) /\
         (\x. if x IN group_carrier(general_linear_group(adele_ring l))
              then cbd_iwahori_om l q v(sigma_adelic_act l
                     (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
              else Cx(&0)) =
         cbd_iwahori_om l (IMAGE sg q)
          (\x. if x IN group_carrier(general_linear_group(adele_ring l))
               then v(sigma_adelic_act l
                      (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
               else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "l"; fv "h"; fv "sg"; fv "q";
      `(\x. if x IN group_carrier(general_linear_group(adele_ring l))
            then (v:((((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
           ->complex))(sigma_adelic_act l
                   (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
            else Cx(&0))`]
     LS_TRANSPORT_IWAHORI)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"; fv "v"]
      CMPN_TWIST_TWIST)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg";
        `cbd_iwahori_s (l:B ring) (IMAGE (sg:B->B) q)
          (\x. if x IN group_carrier(general_linear_group(adele_ring l))
               then (v:((((B->complex)->complex)#
               ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
              ->complex))(sigma_adelic_act l
                      (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
               else Cx(&0))`]
       CMPN_TWIST_TWIST));
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg";
        `cbd_iwahori_om (l:B ring) (IMAGE (sg:B->B) q)
          (\x. if x IN group_carrier(general_linear_group(adele_ring l))
               then (v:((((B->complex)->complex)#
               ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
              ->complex))(sigma_adelic_act l
                      (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
               else Cx(&0))`]
       CMPN_TWIST_TWIST))] THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[cbd_iwahori_s; cbd_iwahori_om] THEN SIMP_TAC[];
     DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])]));;

(* ========================================================================= *)
(* The primes above u: the generator has order the degree, and the primes    *)
(* above u are the images of one of them under the powers of the generator,  *)
(* each once (PRIME_FIBRE_GALOIS_CYCLE of the file of the split places).     *)
(* ========================================================================= *)

let CMPN_GENERATOR_ITER = prove
 (`!(k:A ring) (l:B ring) h sg.
     cbd_cyclic_extension (k,l) h sg
     ==> ITER (extension_degree (k,l) h) sg = I`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `finite_extension (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      EXTENSION_DEGREE_EQ_0) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    ASM_CASES_TAC `finite_extension (k:A ring,l:B ring) h` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `prime(extension_degree (k:A ring,l:B ring) h)` THEN
    ASM_REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group (k:A ring,l:B ring) h))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow (galois_group (k:A ring,l:B ring) h) sg n = ITER n sg`
  (fun th -> REWRITE_TAC[GSYM th]) THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ITER_POINTLESS; GALOIS_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `sg:B->B`]
    GROUP_POW_ELEMENT_ORDER) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `sg:B->B`]
    SUBGROUP_GENERATED_ELEMENT_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

let CMPN_FIBRE_CYCLE = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul w0.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     w0 IN prime_fibre (k,l) h u
     ==> (!i. IMAGE (ITER i sg) w0 IN prime_fibre (k,l) h u) /\
         (!i j. i < extension_degree (k,l) h /\
                j < extension_degree (k,l) h /\
                IMAGE (ITER i sg) w0 = IMAGE (ITER j sg) w0
                ==> i = j) /\
         (!i. i < extension_degree (k,l) h
              ==> IMAGE sg (IMAGE (ITER i sg) w0) =
                  IMAGE (ITER ((i + 1) MOD extension_degree (k,l) h) sg)
                        w0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc")
   (CONJUNCTS_THEN2 (LABEL_TAC "lev") ASSUME_TAC)) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  USE_THEN "lev" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers (k:A ring)) u /\ ~(u = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s Uk` THEN REWRITE_TAC[cbd_level] THEN
    DISCH_THEN(MP_TAC o SPEC `u:A->bool` o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(?w. prime_fibre (k:A ring,l:B ring) h u = {w})`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `w:B->bool`) THEN
    UNDISCH_TAC
     `prime_fibre (k:A ring,l:B ring) h u HAS_SIZE
      extension_degree (k,l) h` THEN
    ASM_REWRITE_TAC[HAS_SIZE; CARD_SING; FINITE_SING] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC `prime(extension_degree (k:A ring,l:B ring) h)` THEN
      REWRITE_TAC[SYM th; PRIME_1]);
    ALL_TAC] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "w0"]
      PRIME_FIBRE_GALOIS_CYCLE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "st") (LABEL_TAC "uq")) THEN
  SUBGOAL_THEN
   `!i. IMAGE (ITER i (sg:B->B)) w0 IN prime_fibre (k:A ring,l:B ring) h u`
  (LABEL_TAC "mem") THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER_POINTLESS; IMAGE_I; IMAGE_o] THEN
    USE_THEN "st" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "mem" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "uq" (MP_TAC o SPEC `IMAGE (ITER i (sg:B->B)) w0`) THEN
    ANTS_TAC THENL [USE_THEN "mem" MATCH_ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i + 1 < extension_degree (k:A ring,l:B ring) h` THENL
     [ASM_SIMP_TAC[MOD_LT] THEN
      REWRITE_TAC[GSYM ADD1; ITER_POINTLESS; IMAGE_o];
      SUBGOAL_THEN `SUC i = extension_degree (k:A ring,l:B ring) h`
      ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`~(i + 1 < extension_degree (k:A ring,l:B ring) h)`;
          `i < extension_degree (k:A ring,l:B ring) h`] THEN
        ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[GSYM IMAGE_o; GSYM(CONJUNCT2 ITER_POINTLESS)] THEN
      ASM_REWRITE_TAC[GSYM ADD1] THEN
      ASM_SIMP_TAC[CMPN_GENERATOR_ITER; MOD_REFL; ITER_POINTLESS;
                   IMAGE_I]]]);;

(* The twist keeps the pairing of two members of class spaces.               *)

let CMPN_TWIST_PAIRING = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 xil md lev s tb tb' v w.
     cbd_cyclic_extension (k,l) h sg /\
     is_slab_fundamental_domain l alpha beta s0 /\ hecke_character l xil /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     v IN cbd_class_space l s0 xil lev s (cbd_ktypes l) tb /\
     w IN cbd_class_space l s0 xil lev s (cbd_ktypes l) tb'
     ==> spectrum_pairing l s0 md
          (\x. if x IN group_carrier(general_linear_group(adele_ring l))
               then v(sigma_adelic_act l
                      (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
               else Cx(&0))
          (\x. if x IN group_carrier(general_linear_group(adele_ring l))
               then w(sigma_adelic_act l
                      (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
               else Cx(&0)) =
         spectrum_pairing l s0 md v w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[spectrum_pairing] THEN
  MATCH_MP_TAC STF_CLASS_TWIST_UNITARY THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MAP_EVERY EXISTS_TAC
     [fv "alpha"; fv "beta"; fv "xil"; fv "lev"; fv "s"; fv "tb";
      fv "tb'"]) THEN
  ASM_REWRITE_TAC[]);;

(* On a nonzero class space that the twist keeps, the central values of the  *)
(* Iwahori operators at a prime q above u and at IMAGE sg q agree: the twist *)
(* carries Om at q, whose square is the scalar xil(uniformizer_idele l q),   *)
(* to Om at IMAGE sg q (CMPN_TWIST_IWAHORI, REG_IWAHORI_OPERATORS).          *)

let CMPN_CENTRAL_TWIST = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul alpha beta s0 xil md tb q v.
     cbd_cyclic_extension (k,l) h sg /\
     is_slab_fundamental_domain l alpha beta s0 /\
     hecke_character l xil /\ has_modulus l xil md /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     (!v. v IN cbd_class_space l s0 xil Ul
                 (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
          ==>
           (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                then v(sigma_adelic_act l
                       (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
                else Cx(&0)) IN
              cbd_class_space l s0 xil Ul
                 (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb) /\
     v IN cbd_class_space l s0 xil Ul
            (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb /\
     ~(v = (\x. Cx(&0))) /\
     q IN prime_fibre (k,l) h u /\ IMAGE sg q IN prime_fibre (k,l) h u
     ==> xil(uniformizer_idele l (IMAGE sg q)) =
         xil(uniformizer_idele l q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "slab") (CONJUNCTS_THEN2 (LABEL_TAC "hc") (CONJUNCTS_THEN2
    (LABEL_TAC "hm") (CONJUNCTS_THEN2 (LABEL_TAC "lev") (CONJUNCTS_THEN2
     (LABEL_TAC "stab") (CONJUNCTS_THEN2 (LABEL_TAC "vin") (CONJUNCTS_THEN2
      (LABEL_TAC "vnz") (CONJUNCTS_THEN2 (LABEL_TAC "q")
        (LABEL_TAC "q'")))))))))) THEN
  SUBGOAL_THEN `number_field (l:B ring)` ASSUME_TAC THENL
   [USE_THEN "cyc" MP_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "lev" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
  SUBGOAL_THEN
   `!p. p IN prime_fibre (k:A ring,l:B ring) h u
        ==> p IN cbd_primes_above (k,l) h s /\ cbd_iwahori_at l p Ul /\
            prime_ideal (ring_of_integers l) p /\ ~(p = {ring_0 l})`
  (LABEL_TAC "fib") THENL
   [X_GEN_TAC `p:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:B->bool) IN cbd_primes_above (k:A ring,l:B ring) h s`
    ASSUME_TAC THENL
     [REWRITE_TAC[cbd_primes_above; IN_UNIONS; IN_ELIM_THM] THEN
      EXISTS_TAC `prime_fibre (k:A ring,l:B ring) h u` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `cbd_level (l:B ring) (cbd_primes_above (k:A ring,l) h s) Ul` THEN
    REWRITE_TAC[cbd_level] THEN
    DISCH_THEN(MP_TAC o SPEC `p:B->bool` o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "fib" (MP_TAC o SPEC `q:B->bool`) THEN
  ANTS_TAC THENL [USE_THEN "q" ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "fib" (MP_TAC o SPEC `IMAGE (sg:B->B) q`) THEN
  ANTS_TAC THENL [USE_THEN "q'" ACCEPT_TAC; STRIP_TAC] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "l"; fv "alpha"; fv "beta"; fv "s0"; fv "xil"; fv "md"; fv "Ul";
      `cbd_primes_above (k:A ring,l:B ring) h s`; fv "tb"]
     REG_IWAHORI_OPERATORS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "reg" o CONJUNCT1) THEN
  USE_THEN "reg" (MP_TAC o SPEC `q:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "a1q" (CONJUNCT1 th) THEN
                       LABEL_TAC "a3q" (el 2 (CONJUNCTS th))) THEN
  USE_THEN "reg" (MP_TAC o SPEC `IMAGE (sg:B->B) q`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "a3r" o el 2 o CONJUNCTS) THEN
  USE_THEN "a3q" (MP_TAC o SPEC (cmpn_var "v" cmpn_fnb)) THEN
  ANTS_TAC THENL
   [USE_THEN "vin" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "e1" o CONJUNCT2)] THEN
  USE_THEN "stab" (MP_TAC o SPEC (cmpn_var "v" cmpn_fnb)) THEN
  ANTS_TAC THENL
   [USE_THEN "vin" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "jv")] THEN
  USE_THEN "jv" (fun th -> USE_THEN "a3r" (fun a3 ->
    LABEL_TAC "e2" (CONJUNCT2(MATCH_MP a3 th)))) THEN
  USE_THEN "vin" (fun th -> USE_THEN "a1q" (fun a1 ->
    LABEL_TAC "ov" (CONJUNCT2(MATCH_MP a1 th)))) THEN
  USE_THEN "ov" (fun th -> USE_THEN "stab" (fun st ->
    LABEL_TAC "jov" (MATCH_MP st th))) THEN
  USE_THEN "vin" (fun th ->
    LABEL_TAC "vz" (CONJUNCT1(CONJUNCT2(MATCH_MP CMPN_CLASS_MEMBER th)))) THEN
  USE_THEN "jv" (fun th ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP CMPN_CLASS_MEMBER th))) THEN
  USE_THEN "ov" (fun th ->
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP CMPN_CLASS_MEMBER th)))) THEN
  USE_THEN "jov" (fun th ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP CMPN_CLASS_MEMBER th))) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "l"; fv "h"; fv "sg"; fv "q";
      `cbd_iwahori_om (l:B ring) q (v:
       ((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
        ->complex))`]
     CMPN_TWIST_IWAHORI)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "t2" o CONJUNCT2)] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"; fv "q"; fv "v"]
      CMPN_TWIST_IWAHORI)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "t1" o CONJUNCT2)] THEN
  USE_THEN "t2" MP_TAC THEN
  USE_THEN "e1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "t1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "e2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "vnz" (MP_TAC o REWRITE_RULE[FUN_EQ_THM; NOT_FORALL_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC (cmpn_var "y" cmpn_ptb)) THEN
  SUBGOAL_THEN
   `(y:((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)) IN
    group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "vz" (MP_TAC o SPEC (cmpn_var "y" cmpn_ptb)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"; fv "y"]
      CMPN_SIGMA_ACT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM
   `sigma_adelic_act (l:B ring) sg (y:
    ((((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2))`) THEN
  ASM_REWRITE_TAC[COMPLEX_EQ_MUL_RCANCEL] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ========================================================================= *)
(* Central values. First the facts on u and the primes above it that the     *)
(* hypotheses give, and the norms of the primes above u.                     *)
(* ========================================================================= *)

let CMPN_LEVELS_BASICS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul
     ==> number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
         prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
         ~(?w. prime_fibre (k,l) h u = {w}) /\
         (!w. w IN prime_fibre (k,l) h u
              ==> prime_ideal (ring_of_integers l) w /\
                  ~(w = {ring_0 l}) /\ IMAGE h u SUBSET w /\
                  w IN cbd_primes_above (k,l) h s /\
                  cbd_iwahori_at l w Ul)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (LABEL_TAC "lev")) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  USE_THEN "lev" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers (k:A ring)) u /\ ~(u = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s Uk` THEN REWRITE_TAC[cbd_level] THEN
    DISCH_THEN(MP_TAC o SPEC `u:A->bool` o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `w:B->bool`) THEN
    UNDISCH_TAC
     `prime_fibre (k:A ring,l:B ring) h u HAS_SIZE
      extension_degree (k,l) h` THEN
    ASM_REWRITE_TAC[HAS_SIZE; CARD_SING; FINITE_SING] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC `prime(extension_degree (k:A ring,l:B ring) h)` THEN
      REWRITE_TAC[SYM th; PRIME_1]);
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:B->bool) IN cbd_primes_above (k:A ring,l:B ring) h s`
  ASSUME_TAC THENL
   [REWRITE_TAC[cbd_primes_above; IN_UNIONS; IN_ELIM_THM] THEN
    EXISTS_TAC `prime_fibre (k:A ring,l:B ring) h u` THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) h u` THEN
  REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `cbd_level (l:B ring) (cbd_primes_above (k:A ring,l) h s) Ul` THEN
  REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(MP_TAC o SPEC `w:B->bool` o el 4 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* A prime above u has residue degree 1 and the norm of u.                   *)

let CMPN_FIBRE_NORM = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul w.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     w IN prime_fibre (k,l) h u
     ==> residue_degree (ring_of_integers k,ring_of_integers l) h w = 1 /\
         ideal_norm (ring_of_integers l) w =
         ideal_norm (ring_of_integers k) u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc")
   (CONJUNCTS_THEN2 (LABEL_TAC "lev") (LABEL_TAC "w"))) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "Uk"; fv "Ul"]
     CMPN_LEVELS_BASICS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "fib" (last ths)) THEN
  USE_THEN "fib" (MP_TAC o SPEC `w:B->bool`) THEN
  ANTS_TAC THENL [USE_THEN "w" ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `residue_degree (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                   h w = 1`
  ASSUME_TAC THENL
   [USE_THEN "cyc" (STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "w"]
        PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL [fv "k"; fv "l"; fv "h"; fv "u"; fv "w"]
      RING_OF_INTEGERS_IDEAL_NORM_PRIME)) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; EXP_1]);;

(* A character of the ideles that is unramified at p takes the value of      *)
(* the uniformizer idele on every idele with infinite part 1, components 1   *)
(* outside p and valuation 1 at p.                                           *)

let HECKE_UNRAMIFIED_PRIME_IDELE = prove
 (`!(k:A ring) xc p z.
     number_field k /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                        xc /\
     hecke_unramified_at k xc p /\
     z IN group_carrier(unit_group(adele_ring k)) /\
     FST z = ring_1(infinite_adele_ring k) /\
     (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
          ~(q = p)
          ==> SND z q =
              ring_1(fraction_ring
                      (adic_completion_ring (ring_of_integers k) q))) /\
     finite_adele_valuation (ring_of_integers k) p (SND z) = &1
     ==> xc z = xc(uniformizer_idele k p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast ths)) THEN
    LABEL_TAC "one" (el 7 ths) THEN LABEL_TAC "val" (el 8 ths)) THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers (k:A ring)))
              (SND(z:(((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))))`
  MP_TAC THENL
   [UNDISCH_TAC
     `(z:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) IN
      group_carrier(unit_group(adele_ring (k:A ring)))` THEN
    SPEC_TAC(`z:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`,
             `z:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; UNIT_GROUP; IN_ELIM_THM; adele_ring;
                RING_UNIT_PROD_RING] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM; RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unit")) (K ALL_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `xc:
    (((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex`; `p:A->bool`;
    `SND(z:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) (p:A->bool)`]
   HECKE_LOCAL_CHARACTER_EQ_UNIFORMIZER_IDELE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "unit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "val" MP_TAC THEN REWRITE_TAC[finite_adele_valuation]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[hecke_local_character] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(SMT[PAIR; PAIR_EQ]
   `FST (z:X#Y) = a /\ SND z = b ==> z = (a,b)`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[RESTRICTION_UNIQUE] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN USE_THEN "one" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The central value at a prime w above u is the central value at u, for a   *)
(* norm character xc with a nonzero member of a class space of level Uk: the *)
(* idelic norm of the uniformizer idele at w is an idele at u of valuation 1 *)
(* (IDELIC_NORM_PRIME_IDELE: the residue degree is 1), and xc is unramified  *)
(* at u (REG_IWAHORI_CHARACTER_UNRAMIFIED of the file of the Iwahori         *)
(* operators), so it has there the value of the uniformizer idele.           *)

let CMPN_CENTRAL_NORM = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul xil xc w s0 chis tb v.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     xc IN cbd_norm_characters (k,l) h xil /\
     w IN prime_fibre (k,l) h u /\
     v IN cbd_class_space k s0 xc Uk s chis tb /\ ~(v = (\x. Cx(&0)))
     ==> xil(uniformizer_idele l w) = xc(uniformizer_idele k u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "lev") (CONJUNCTS_THEN2 (LABEL_TAC "xin") (CONJUNCTS_THEN2
    (LABEL_TAC "w") (CONJUNCTS_THEN2 (LABEL_TAC "vin")
      (LABEL_TAC "vnz")))))) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "Uk"; fv "Ul"]
     CMPN_LEVELS_BASICS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "fib" (last ths)) THEN
  USE_THEN "fib" (MP_TAC o SPEC `w:B->bool`) THEN
  ANTS_TAC THENL [USE_THEN "w" ACCEPT_TAC; STRIP_TAC] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "Uk"; fv "Ul";
      fv "w"] CMPN_FIBRE_NORM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  USE_THEN "lev" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
  USE_THEN "xin" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[cbd_norm_characters; IN_ELIM_THM] th) in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "nm" (el 2 ths)) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`] UNIFORMIZER_IDELE_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vals"))) THEN
  USE_THEN "nm" (MP_TAC o SPEC `uniformizer_idele (l:B ring) w`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (unit_group(adele_ring (k:A ring)),unit_group complex_ring)
     (xc:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `hecke_character (k:A ring) xc` THEN
    REWRITE_TAC[hecke_character] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_unramified_at (k:A ring) xc u` ASSUME_TAC THENL
   [MATCH_MP_TAC REG_IWAHORI_CHARACTER_UNRAMIFIED THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MAP_EVERY EXISTS_TAC
       [fv "s0"; fv "Uk"; fv "s"; fv "chis"; fv "tb"; fv "v"]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "l"; fv "h"; fv "u"; fv "w";
      `uniformizer_idele (l:B ring) w`] IDELIC_NORM_PRIME_IDELE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[uniformizer_idele; SND; RESTRICTION; IN_ELIM_THM] THEN
      SIMP_TAC[];
      USE_THEN "vals" (MP_TAC o SPEC `w:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]];
    STRIP_TAC] THEN
  MATCH_MP_TAC HECKE_UNRAMIFIED_PRIME_IDELE THEN ASM_REWRITE_TAC[]);;

(* CMP_CENTRAL_VALUE.                                                        *)

let CMP_CENTRAL_VALUE = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul alphak betak s0k xil md xi w.
     cbd_cyclic_extension (k,l) h sg /\
     is_slab_fundamental_domain k alphak betak s0k /\
     hecke_character l xil /\ has_modulus l xil md /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     xi IN cbd_norm_characters (k,l) h xil /\
     ~(cbd_classes k s0k xi Uk s (cbd_ktypes k) = {}) /\
     w IN prime_fibre (k,l) h u
     ==> xil(uniformizer_idele l w) = xi(uniformizer_idele k u) /\
         norm(xi(uniformizer_idele k u)) =
         &(ideal_norm (ring_of_integers k) u) rpow (--md) /\
         ideal_norm (ring_of_integers l) w =
         ideal_norm (ring_of_integers k) u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "slab") (CONJUNCTS_THEN2 (LABEL_TAC "hc") (CONJUNCTS_THEN2
    (LABEL_TAC "hm") (CONJUNCTS_THEN2 (LABEL_TAC "lev") (CONJUNCTS_THEN2
     (LABEL_TAC "xin") (CONJUNCTS_THEN2 (LABEL_TAC "ne")
       (LABEL_TAC "w")))))))) THEN
  USE_THEN "ne" (MP_TAC o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_THEN (cmpn_var "W" (mk_fun_ty cmpn_fn bool_ty))
    MP_TAC) THEN
  REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
   (X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
    (X_CHOOSE_THEN `cht:(((A->complex)->complex)^2^2->complex)->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "weq") MP_TAC))))) THEN
  REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN (cmpn_var "v" cmpn_fn)
   (CONJUNCTS_THEN2 (LABEL_TAC "vin") (LABEL_TAC "vnz"))) THEN
  REMOVE_THEN "weq" SUBST_ALL_TAC THEN
  REPEAT CONJ_TAC THENL
   [W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "Uk"; fv "Ul";
        fv "xil"; fv "xi"; fv "w"; fv "s0k"; `cbd_ktypes (k:A ring)`;
        mk_pair(fv "ev",mk_pair(fv "chi",fv "cht")); fv "v"]
       CMPN_CENTRAL_NORM)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "Uk"; fv "Ul"]
       CMPN_LEVELS_BASICS)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "xil"; fv "md"; fv "xi"]
       ORB_XI_MODULUS)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[has_modulus] THEN
    DISCH_THEN(MP_TAC o SPEC `uniformizer_idele (k:A ring) u`) THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] UNIFORMIZER_IDELE_VALUATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[IDELE_NORM_UNIFORMIZER_IDELE] THEN
    REWRITE_TAC[RPOW_NEG; RPOW_INV];
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "Uk"; fv "Ul";
        fv "w"] CMPN_FIBRE_NORM)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ========================================================================= *)
(* The companions as test functions, and their commutation with the Iwahori  *)
(* operators at u and above u.                                               *)
(* ========================================================================= *)

(* A map t of a subspace W of functions into itself that is additive and     *)
(* commutes with conv_op of each term of a finite sum commutes with conv_op  *)
(* of the sum.                                                               *)

let CMPN_VSUM_COMMUTE = prove
 (`!(k:A ring) W t (m:num) fj.
     (\x. Cx(&0)) IN W /\
     (!u w. u IN W /\ w IN W ==> (\x. u x + w x) IN W) /\
     t (\x. Cx(&0)) = (\x. Cx(&0)) /\
     (!u w. u IN W /\ w IN W ==> t (\x. u x + w x) = (\x. t u x + t w x)) /\
     (!v. v IN W ==> t v IN W) /\
     (!v. v IN W
          ==> conv_op k (\x. vsum {j | j < m} (\j. fj j x)) v =
              (\x. vsum {j | j < m} (\j. conv_op k (fj j) v x))) /\
     (!j v. j < m /\ v IN W
            ==> conv_op k (fj j) v IN W /\
                conv_op k (fj j) (t v) = t (conv_op k (fj j) v))
     ==> !v. v IN W
             ==> conv_op k (\x. vsum {j | j < m} (\j. fj j x)) (t v) =
                 t (conv_op k (\x. vsum {j | j < m} (\j. fj j x)) v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "zero" (el 0 ths) THEN LABEL_TAC "add" (el 1 ths) THEN
    LABEL_TAC "t0" (el 2 ths) THEN LABEL_TAC "tadd" (el 3 ths) THEN
    LABEL_TAC "tst" (el 4 ths) THEN LABEL_TAC "E" (el 5 ths) THEN
    LABEL_TAC "tm" (el 6 ths)) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:((((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                    ->complex)->
                     ((((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                      ->complex)) v IN W`
  ASSUME_TAC THENL
   [USE_THEN "tst" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "E" (fun th -> ASM_SIMP_TAC[th]) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "W"; fv "t";
      `\j:num. conv_op (k:A ring) (fj j) (v:
       ((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
        ->complex))`]
     VSUM_NUMSEG_LT_SUBSPACE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "tm" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  USE_THEN "tm" (fun th -> ASM_SIMP_TAC[th]));;

(* The Iwahori operators at a prime p of Iwahori level on a class space: the *)
(* class space is a subspace, S and Om map it into itself, kill 0 and are    *)
(* additive (REG_IWAHORI_OPERATORS, GPS_CLASS_SUBSPACE).                     *)

let CMPN_IWAHORI_FACTS = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb p.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
     p IN s /\ cbd_iwahori_at k p lev
     ==> (\x. Cx(&0)) IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
         (!u w. u IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
                w IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                ==> (\x. u x + w x) IN
                    cbd_class_space k s0 xc lev s (cbd_ktypes k) tb) /\
         (!v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
              ==> cbd_iwahori_s k p v IN
                  cbd_class_space k s0 xc lev s (cbd_ktypes k) tb) /\
         (!v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
              ==> cbd_iwahori_om k p v IN
                  cbd_class_space k s0 xc lev s (cbd_ktypes k) tb) /\
         cbd_iwahori_s k p (\x. Cx(&0)) = (\x. Cx(&0)) /\
         cbd_iwahori_om k p (\x. Cx(&0)) = (\x. Cx(&0)) /\
         (!u w. u IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
                w IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                ==> cbd_iwahori_s k p (\x. u x + w x) =
                    (\x. cbd_iwahori_s k p u x + cbd_iwahori_s k p w x)) /\
         (!u w. u IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
                w IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                ==> cbd_iwahori_om k p (\x. u x + w x) =
                    (\x. cbd_iwahori_om k p u x + cbd_iwahori_om k p w x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL [fv "k"; fv "s0"; fv "xc"; fv "s"; fv "lev"; fv "tb"]
      GPS_CLASS_SUBSPACE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zero")
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (K ALL_TAC))) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md"; fv "lev";
      fv "s"; fv "tb"] REG_IWAHORI_OPERATORS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:A->bool` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "a1" (CONJUNCT1 th) THEN
                       LABEL_TAC "a2" (CONJUNCT1(CONJUNCT2 th))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "a1" (fun th -> ASM_SIMP_TAC[th]);
    GEN_TAC THEN DISCH_TAC THEN USE_THEN "a1" (fun th -> ASM_SIMP_TAC[th]);
    USE_THEN "a2" (MP_TAC o SPECL
     [`\x:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          Cx(&0)`;
      `\x:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          Cx(&0)`;
      `Cx(&0)`; `Cx(&0)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN SIMP_TAC[];
    USE_THEN "a2" (MP_TAC o SPECL
     [`\x:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          Cx(&0)`;
      `\x:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
          Cx(&0)`;
      `Cx(&0)`; `Cx(&0)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN SIMP_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    W(fun gl -> let fv = cmpn_fv gl in
      USE_THEN "a2" (MP_TAC o SPECL
       [fv "u"; fv "w"; `Cx(&1)`; `Cx(&1)`])) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN SIMP_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    W(fun gl -> let fv = cmpn_fv gl in
      USE_THEN "a2" (MP_TAC o SPECL
       [fv "u"; fv "w"; `Cx(&1)`; `Cx(&1)`])) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN SIMP_TAC[]]);;

(* conv_op of a finite sum of pure test functions whose components at the    *)
(* Iwahori prime p are multiples of the regular function of exponent 0       *)
(* commutes with S and Om at p on a class space (the fourth clause of        *)
(* REG_IWAHORI_OPERATORS term by term, STF_CONV_OP_VSUM, CMPN_VSUM_COMMUTE). *)

let CMPN_CONV_OP_IWAHORI_COMMUTE = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb p s' (m:num) fj.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
     p IN s /\ cbd_iwahori_at k p lev /\ FINITE s' /\ p IN s' /\
     (!j. j < m
          ==> cbd_pure_test_fn k (cbd_ktypes k) lev s' (fj j) /\
              ?fa ffn fs c.
                 is_unit_factorization k s' (fj j) fa ffn fs /\
                 fs p = (\x. c * cbd_regular_iwahori k p 0 x))
     ==> !v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
             ==> conv_op k (\x. vsum {j | j < m} (\j. fj j x))
                           (cbd_iwahori_s k p v) =
                 cbd_iwahori_s k p
                   (conv_op k (\x. vsum {j | j < m} (\j. fj j x)) v) /\
                 conv_op k (\x. vsum {j | j < m} (\j. fj j x))
                           (cbd_iwahori_om k p v) =
                 cbd_iwahori_om k p
                   (conv_op k (\x. vsum {j | j < m} (\j. fj j x)) v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "terms" (last ths)) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md"; fv "lev";
      fv "s"; fv "tb"; fv "p"] CMPN_IWAHORI_FACTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "zero" (el 0 ths) THEN LABEL_TAC "add" (el 1 ths) THEN
    LABEL_TAC "sst" (el 2 ths) THEN LABEL_TAC "ost" (el 3 ths) THEN
    LABEL_TAC "sz" (el 4 ths) THEN LABEL_TAC "oz" (el 5 ths) THEN
    LABEL_TAC "sadd" (el 6 ths) THEN LABEL_TAC "oadd" (el 7 ths)) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md"; fv "lev";
      fv "s"; fv "tb"] REG_IWAHORI_OPERATORS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:A->bool` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "a4" o el 3 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!v. v IN cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb
        ==> conv_op k (\x. vsum {j | j < (m:num)} (\j. fj j x)) v =
            (\x. vsum {j | j < m} (\j. conv_op k (fj j) v x))`
  (LABEL_TAC "E") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC STF_CONV_OP_VSUM THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "terms" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP CMPN_CLASS_MEMBER)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j v. j < (m:num) /\
          v IN cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb
          ==> conv_op k (fj j) v IN
              cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
              conv_op k (fj j) (cbd_iwahori_s k p v) =
              cbd_iwahori_s k p (conv_op k (fj j) v) /\
              conv_op k (fj j) (cbd_iwahori_om k p v) =
              cbd_iwahori_om k p (conv_op k (fj j) v)`
  (LABEL_TAC "tm") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "terms" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC STF_STABLE THEN
      W(fun gl -> let fv = cmpn_fv gl in
        MAP_EVERY EXISTS_TAC [fv "alpha"; fv "beta"; fv "md"; fv "s'"]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_PURE_IMP_TEST_FN THEN
      FIRST_ASSUM ACCEPT_TAC;
      W(fun gl -> let fv = cmpn_fv gl in
        USE_THEN "a4" (MP_TAC o SPECL
         [fv "s'"; fv "c"; `(fj:num->
          ((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
           ->complex)) j`;
          fv "fa"; fv "ffn"; fv "fs"])) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k";
        `cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb`;
        `cbd_iwahori_s (k:A ring) p`; fv "m"; fv "fj"]
       CMPN_VSUM_COMMUTE));
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k";
        `cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb`;
        `cbd_iwahori_om (k:A ring) p`; fv "m"; fv "fj"]
       CMPN_VSUM_COMMUTE))] THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
     USE_THEN "tm" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
     SIMP_TAC[];
     DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]));;

(* ========================================================================= *)
(* The companions. CMP_LOWER_TERMS in the form used here: the companions are *)
(* finite sums of pure test functions; the component at u of each term of    *)
(* the lower companion is the component of f (a is not in u), and the        *)
(* component at a prime w above u of each term of the upper companion is the *)
(* component of ph (h a is not in w).                                        *)
(* ========================================================================= *)

let CMPN_COMPANION_TERMS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
    pa pfl psl fa ffk fs ph f ph' fek.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     cbd_lower_companion (k,l) h sg a s1 pa pfl psl fa ffk fs ph f ph' fek
     ==> ?(m:num) pj ej.
           (!j. j < m
                ==> cbd_pure_test_fn l (cbd_ktypes l) Ul
                      (cbd_primes_above (k,l) h s1) (pj j) /\
                    (?fa' ffn fsl.
                        is_unit_factorization l
                          (cbd_primes_above (k,l) h s1) (pj j) fa' ffn fsl /\
                        !w. w IN prime_fibre (k,l) h u ==> fsl w = psl w) /\
                    cbd_pure_test_fn k (cbd_ktypes k) Uk s1 (ej j) /\
                    (?fa' ffn fsk.
                        is_unit_factorization k s1 (ej j) fa' ffn fsk /\
                        fsk u = fs u)) /\
           ph' = (\x. vsum {j | j < m} (\j. pj j x)) /\
           fek = (\x. vsum {j | j < m} (\j. ej j x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    let ths = CONJUNCTS th in
    LABEL_TAC "lev" (el 2 ths) THEN LABEL_TAC "ann" (el 4 ths)) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL (map fv ["k"; "l"; "h"; "sg"; "u"; "s"; "Uk"; "Ul"])
      CMPN_LEVELS_BASICS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 3 ths) THEN LABEL_TAC "fib" (el 6 ths)) THEN
  SUBGOAL_THEN `~((a:A) IN u)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       (map fv ["k"; "l"; "h"; "sg"; "u"; "s"; "Uk"; "Ul"; "M"; "a"; "u"])
       CMP_ANN_PRIMES_OUTSIDE)) THEN
    ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN
    USE_THEN "lev" (MP_TAC o GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN prime_fibre (k:A ring,l:B ring) h u ==> ~((h:A->B) a IN w)`
  (LABEL_TAC "nl") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "ann" (MATCH_MP_TAC o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [cbd_annihilator_pair]) THEN
    USE_THEN "fib" (fun th -> FIRST_ASSUM(fun w ->
      ACCEPT_TAC(el 3 (CONJUNCTS(MATCH_MP th w)))));
    ALL_TAC] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     (map fv ["k"; "l"; "h"; "sg"; "u"; "s"; "Uk"; "Ul"; "M"; "a"; "s1";
              "pa"; "pfl"; "psl"; "fa"; "ffk"; "fs"; "ph"; "f"; "ph'";
              "fek"]) CMP_LOWER_TERMS)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "terms")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  EXISTS_TAC `cbd_comp_card (l:B ring) ((h:A->B) a)` THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MAP_EVERY EXISTS_TAC [fv "pj"; fv "ej"]) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "terms" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(el 0 ths);
      CHOOSE_THEN (fun uf ->
        let args = snd(strip_comb(concl uf)) in
        MAP_EVERY EXISTS_TAC [el 3 args; el 4 args; el 5 args] THEN
        CONJ_TAC THENL [ACCEPT_TAC uf; ALL_TAC]) (el 1 ths) THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "nl" (fun nl -> FIRST_ASSUM(fun w ->
        REWRITE_TAC[MATCH_MP nl w]));
      ACCEPT_TAC(el 2 ths);
      CHOOSE_THEN (fun uf ->
        let args = snd(strip_comb(concl uf)) in
        MAP_EVERY EXISTS_TAC [el 3 args; el 4 args; el 5 args] THEN
        CONJ_TAC THENL [ACCEPT_TAC uf; ALL_TAC]) (el 6 ths) THEN
      ASM_REWRITE_TAC[]]));;

(* The companions are test functions.                                        *)

let CMPN_COMPANION_TEST_FN = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
    pa pfl psl fa ffk fs ph f ph' fek.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     cbd_lower_companion (k,l) h sg a s1 pa pfl psl fa ffk fs
       ph f ph' fek
     ==> cbd_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph' /\
         cbd_test_fn k (cbd_ktypes k) Uk s1 fek`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CMPN_COMPANION_TERMS) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (REPEAT_TCL CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "terms")
     (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)))) THEN
  REWRITE_TAC[cbd_test_fn] THEN CONJ_TAC THEN EXISTS_TAC `m:num` THENL
   [W(fun gl -> EXISTS_TAC (cmpn_fv gl "pj"));
    W(fun gl -> EXISTS_TAC (cmpn_fv gl "ej"))] THEN
  REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "terms" (MP_TAC o SPEC `j:num`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]));;

(* The lower companion commutes with S and Om at u on the class spaces over  *)
(* k, when the component of f at u is a multiple of the regular function of  *)
(* exponent 0.                                                               *)

let CMPN_COMPANION_COMMUTE_LOWER = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
    pa pfl psl fa ffk fs ph f ph' fek c alpha beta s0 xc md tb.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     cbd_lower_companion (k,l) h sg a s1 pa pfl psl fa ffk fs
       ph f ph' fek /\
     fs u = (\x. c * cbd_regular_iwahori k u 0 x) /\
     is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md
     ==> !v. v IN cbd_class_space k s0 xc Uk s (cbd_ktypes k) tb
             ==> conv_op k fek (cbd_iwahori_s k u v) =
                 cbd_iwahori_s k u (conv_op k fek v) /\
                 conv_op k fek (cbd_iwahori_om k u v) =
                 cbd_iwahori_om k u (conv_op k fek v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MP_TAC(MATCH_MP CMPN_COMPANION_TERMS
            (end_itlist CONJ (fst(chop_list 9 ths)))) THEN
    MAP_EVERY ASSUME_TAC (snd(chop_list 9 ths)) THEN
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [cbd_cyclic_extension]
                (el 0 ths))) THEN
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [cbd_pure_test_fn]
                (el 7 ths))) THEN
    ASSUME_TAC(el 5 ths) THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [cbd_comparison_levels]
      (el 2 ths))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (REPEAT_TCL CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "terms")
     (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)))) THEN
  SUBGOAL_THEN `(u:A->bool) IN s1` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MATCH_MP_TAC(ISPECL
     (map fv ["k"; "alpha"; "beta"; "s0"; "xc"; "md"; "Uk"; "s"; "tb"; "u";
              "s1"; "m"; "ej"]) CMPN_CONV_OP_IWAHORI_COMMUTE)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "terms" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    CONJ_TAC THENL [ACCEPT_TAC(el 2 ths); MP_TAC(el 3 ths)]) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  EXISTS_TAC `c:complex` THEN ASM_REWRITE_TAC[]);;

(* The upper companion commutes with S and Om at a prime w above u on the    *)
(* class spaces over l, when the component of ph at w is a multiple of the   *)
(* regular function of exponent 0.                                           *)

let CMPN_COMPANION_COMMUTE_UPPER = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
    pa pfl psl fa ffk fs ph f ph' fek c alpha beta s0 xil md tb w.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     cbd_lower_companion (k,l) h sg a s1 pa pfl psl fa ffk fs
       ph f ph' fek /\
     w IN prime_fibre (k,l) h u /\
     psl w = (\x. c * cbd_regular_iwahori l w 0 x) /\
     is_slab_fundamental_domain l alpha beta s0 /\
     hecke_character l xil /\ has_modulus l xil md
     ==> !v. v IN cbd_class_space l s0 xil Ul
                    (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
             ==> conv_op l ph' (cbd_iwahori_s l w v) =
                 cbd_iwahori_s l w (conv_op l ph' v) /\
                 conv_op l ph' (cbd_iwahori_om l w v) =
                 cbd_iwahori_om l w (conv_op l ph' v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MP_TAC(MATCH_MP CMPN_COMPANION_TERMS
            (end_itlist CONJ (fst(chop_list 9 ths)))) THEN
    MP_TAC(MATCH_MP CMPN_LEVELS_BASICS (CONJ (el 0 ths) (el 2 ths))) THEN
    MAP_EVERY ASSUME_TAC (snd(chop_list 9 ths)) THEN
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [cbd_pure_test_fn]
                (el 6 ths))) THEN
    ASSUME_TAC(el 5 ths) THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [cbd_comparison_levels]
      (el 2 ths))) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 1 ths) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (el 6 ths))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (REPEAT_TCL CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "terms")
     (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))))) THEN
  SUBGOAL_THEN `(w:B->bool) IN cbd_primes_above (k:A ring,l:B ring) h s1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(w:B->bool) IN cbd_primes_above (k:A ring,l:B ring) h s` THEN
    UNDISCH_TAC `(s:(A->bool)->bool) SUBSET s1` THEN
    REWRITE_TAC[cbd_primes_above] THEN SET_TAC[];
    ALL_TAC] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MATCH_MP_TAC(ISPECL
     [fv "l"; fv "alpha"; fv "beta"; fv "s0"; fv "xil"; fv "md"; fv "Ul";
      `cbd_primes_above (k:A ring,l:B ring) h s`; fv "tb"; fv "w";
      `cbd_primes_above (k:A ring,l:B ring) h s1`; fv "m"; fv "pj"]
     CMPN_CONV_OP_IWAHORI_COMMUTE)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "terms" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    CONJ_TAC THENL [ACCEPT_TAC(el 0 ths); MP_TAC(el 1 ths)]) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `w:B->bool`)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  EXISTS_TAC `c:complex` THEN ASM_REWRITE_TAC[]);;

(* The archimedean factors of a companion: the factor over l is accepted,    *)
(* hence in the algebra, and its designated partner over k is in the algebra *)
(* (LS_K3 where the infinite places split, CR_ARCH_PARTNER for C over R).    *)

let CMPN_ARCH_PARTNER_ALGEBRA = prove
 (`!(k:A ring) (l:B ring) h sg pa fa.
     cbd_cyclic_extension (k,l) h sg /\ cbd_arch_kind (k,l) h /\
     pa IN cbd_arch_accepted l /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa
     ==> pa IN cbd_arch_algebra l (cbd_ktypes l) /\
         fa IN cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 2 (CONJUNCTS th)) THEN MP_TAC th) THEN
  REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 2 ths) THEN
    ASSUME_TAC(el 3 ths) THEN
    MP_TAC(GEN_REWRITE_RULE I [cbd_arch_partner] (el 5 ths)) THEN
    MP_TAC(GEN_REWRITE_RULE I [cbd_arch_kind] (el 1 ths))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL (map fv ["k"; "l"; "h"; "sg"; "pa"]) LS_K3)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; SIMP_TAC[]];
    ASM_MESON_TAC[NOT_IN_EMPTY];
    ASM_MESON_TAC[NOT_IN_EMPTY];
    ASM_REWRITE_TAC[] THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL (map fv ["k"; "l"; "h"; "sg"; "pa"]) CR_ARCH_PARTNER)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; SIMP_TAC[]]]);;

(* The level units of a companion pair are pure test functions over the      *)
(* larger sets of primes (STF_LEVEL_UNIT_PURE_EXTEND); the sets are those of *)
(* a pair of pure test functions ph, f.                                      *)

let CMPN_LEVEL_UNITS_PURE = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul a s1 ph f
    pa pfl psl fa ffk fs phu fu ph' fek.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\ s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     cbd_lower_companion (k,l) h sg a s1 pa pfl psl fa ffk fs phu fu ph' fek
     ==> cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1)
           (cbd_level_unit l Ul pa) /\
         cbd_pure_test_fn k (cbd_ktypes k) Uk s1 (cbd_level_unit k Uk fa)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let pl = CONJUNCTS(GEN_REWRITE_RULE I [cbd_pure_test_fn] (el 4 ths))
    and pk = CONJUNCTS(GEN_REWRITE_RULE I [cbd_pure_test_fn] (el 5 ths)) in
    MAP_EVERY ASSUME_TAC (fst(chop_list 4 ths)) THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [cbd_cyclic_extension] (el 0 ths)) THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [cbd_comparison_levels]
      (el 1 ths)) THEN
    MAP_EVERY ASSUME_TAC [el 0 pl; el 1 pl; el 0 pk; el 1 pk] THEN
    MP_TAC(GEN_REWRITE_RULE I [cbd_lower_companion] (el 6 ths))) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (fun th -> let ths = CONJUNCTS th in
    MP_TAC(el 2 ths) THEN
    MP_TAC(el 1 (CONJUNCTS(GEN_REWRITE_RULE I [cbd_companion_terms]
                  (el 0 ths)))))) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL (map fv ["k"; "l"; "h"; "sg"; "pa"; "fa"])
      CMPN_ARCH_PARTNER_ALGEBRA)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "l"; `cbd_primes_above (k:A ring,l:B ring) h s`; fv "Ul";
        `cbd_primes_above (k:A ring,l:B ring) h s1`; fv "pa"]
       STF_LEVEL_UNIT_PURE_EXTEND)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(s:(A->bool)->bool) SUBSET s1` THEN
      REWRITE_TAC[cbd_primes_above] THEN SET_TAC[];
      SIMP_TAC[]];
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL (map fv ["k"; "s"; "Uk"; "s1"; "fa"])
        STF_LEVEL_UNIT_PURE_EXTEND)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ========================================================================= *)
(* The convolution traces on a class space as traces of compositions. For    *)
(* an operator tt that agrees with conv_op k f1 on the class space, the      *)
(* trace of cbd_convolution k f1 f2 is the trace of tt o conv_op k f2        *)
(* (STF_CONVOLUTION, STF_STABLE); the twisted trace has the twist first.     *)
(* ========================================================================= *)

let CMPN_CONV_TRACE = prove
 (`!(k:A ring) alpha beta s0 xc md lev s s' tb f1 f2 tt.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\
     cbd_level k s lev /\ cbd_level k s' lev /\
     cbd_test_fn k (cbd_ktypes k) lev s' f1 /\
     cbd_test_fn k (cbd_ktypes k) lev s' f2 /\
     (!v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
          ==> conv_op k f1 v = tt v)
     ==> conv_trace_on k (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                       (cbd_convolution k f1 f2) =
         trace_on (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                  (\v. tt (conv_op k f2 v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "tt" (last ths)) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL (map fv ["k"; "xc"; "lev"; "s'"; "f1"; "f2"])
      STF_CONVOLUTION)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cv")) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL (map fv ["k"; "s0"; "xc"; "s"; "lev"; "tb"])
      GPS_CLASS_SUBSPACE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!(f:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
         ->complex)) v.
        cbd_test_fn k (cbd_ktypes k) lev s' f /\
        v IN cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb
        ==> conv_op k f v IN
            cbd_class_space k s0 xc lev s (cbd_ktypes k) tb`
  (LABEL_TAC "st") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC STF_STABLE THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MAP_EVERY EXISTS_TAC [fv "alpha"; fv "beta"; fv "md"; fv "s'"]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[conv_trace_on] THEN
  SUBGOAL_THEN
   `!u. u IN cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb
        ==> conv_op k (cbd_convolution k f1 f2) u IN
            cbd_class_space k s0 xc lev s (cbd_ktypes k) tb`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "st" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TRACE_ON_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:((((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                ->complex)` THEN
  DISCH_THEN(fun vin -> ASSUME_TAC vin THEN
    USE_THEN "cv" (fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP th
      (let ms = CONJUNCTS(MATCH_MP CMPN_CLASS_MEMBER vin) in
       CONJ (el 2 ms) (el 0 ms))])) THEN
  USE_THEN "tt" MATCH_MP_TAC THEN USE_THEN "st" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let CMPN_TWISTED_CONV_TRACE = prove
 (`!(l:B ring) (a:B->B) alpha beta s0 xil md lev s s' tb f1 f2 tt.
     number_field l /\ is_slab_fundamental_domain l alpha beta s0 /\
     hecke_character l xil /\ has_modulus l xil md /\
     cbd_level l s lev /\ cbd_level l s' lev /\
     cbd_test_fn l (cbd_ktypes l) lev s' f1 /\
     cbd_test_fn l (cbd_ktypes l) lev s' f2 /\
     (!v. v IN cbd_class_space l s0 xil lev s (cbd_ktypes l) tb
          ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                   then v(sigma_adelic_act l a x)
                   else Cx(&0)) IN
              cbd_class_space l s0 xil lev s (cbd_ktypes l) tb) /\
     (!v. v IN cbd_class_space l s0 xil lev s (cbd_ktypes l) tb
          ==> conv_op l f1 v = tt v)
     ==> twisted_conv_trace_on l a
           (cbd_class_space l s0 xil lev s (cbd_ktypes l) tb)
           (cbd_convolution l f1 f2) =
         trace_on (cbd_class_space l s0 xil lev s (cbd_ktypes l) tb)
          (\v. tt (conv_op l f2
            (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l a x)
                 else Cx(&0))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 8 ths)) THEN
    LABEL_TAC "tw" (MATCH_MP CMPN_TWISTED_CONV_OP (el 0 ths)) THEN
    LABEL_TAC "jst" (el 8 ths) THEN LABEL_TAC "tt" (el 9 ths)) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL (map fv ["l"; "xil"; "lev"; "s'"; "f1"; "f2"])
      STF_CONVOLUTION)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cv")) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL (map fv ["l"; "s0"; "xil"; "s"; "lev"; "tb"])
      GPS_CLASS_SUBSPACE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!(f:((((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
         ->complex)) v.
        cbd_test_fn l (cbd_ktypes l) lev s' f /\
        v IN cbd_class_space (l:B ring) s0 xil lev s (cbd_ktypes l) tb
        ==> conv_op l f v IN
            cbd_class_space l s0 xil lev s (cbd_ktypes l) tb`
  (LABEL_TAC "st") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] STF_STABLE) THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MAP_EVERY EXISTS_TAC [fv "alpha"; fv "beta"; fv "md"; fv "s'"]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "tw" (fun th -> REWRITE_TAC[twisted_conv_trace_on; th]) THEN
  SUBGOAL_THEN
   `!u. u IN cbd_class_space (l:B ring) s0 xil lev s (cbd_ktypes l) tb
        ==> conv_op l (cbd_convolution l f1 f2)
              (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                   then u(sigma_adelic_act l a x)
                   else Cx(&0)) IN
            cbd_class_space l s0 xil lev s (cbd_ktypes l) tb`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "st" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "jst" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC TRACE_ON_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:((((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                ->complex)` THEN
  DISCH_THEN(fun vin ->
    USE_THEN "jst" (fun jst -> let jv = MATCH_MP jst vin in
      ASSUME_TAC jv THEN
      USE_THEN "tw" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cv" (fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP th
        (let ms = CONJUNCTS(MATCH_MP CMPN_CLASS_MEMBER jv) in
         CONJ (el 2 ms) (el 0 ms))]))) THEN
  USE_THEN "tt" MATCH_MP_TAC THEN USE_THEN "st" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* CMP_IWAHORI_TRACE_EXPANSION for convolution operators: B1 = conv_op k f1, *)
(* B2 = conv_op k f2 with the adjoints conv_op k (spectrum_flat k md f)      *)
(* (STF_CLASS_ADJOINT), and the masses bounded by the norms of the           *)
(* convolution traces of (spectrum_flat k md f, f).                          *)
(* ========================================================================= *)

let CMPN_SQRT_RE_LE = prove
 (`!c (z1:complex) (z2:complex).
     c * sqrt(Re z1) * sqrt(Re z2) <= abs c * (norm z1 + norm z2)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs c * (abs(Re z1) + abs(Re z2))` THEN
  REWRITE_TAC[CMPN_SQRT_MUL_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
  REWRITE_TAC[COMPLEX_NORM_GE_RE_IM]);;

let CMPN_CONV_OP_ADJOINT = prove
 (`!(k:A ring) alpha beta s0 xc md lev s s' tb f v v'.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
     cbd_test_fn k (cbd_ktypes k) lev s' f /\
     v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
     v' IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
     ==> spectrum_pairing k s0 md (conv_op k f v) v' =
         spectrum_pairing k s0 md v (conv_op k (spectrum_flat k md f) v')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[spectrum_pairing] THEN
  MATCH_MP_TAC STF_CLASS_ADJOINT THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MAP_EVERY EXISTS_TAC
     [fv "alpha"; fv "beta"; fv "xc"; fv "lev"; fv "s"; fv "s'"; fv "tb";
      fv "tb"]) THEN
  ASM_REWRITE_TAC[]);;

(* The flat of a test function is a test function, both act as stable linear *)
(* operators on a class space, and the traces of their two compositions are  *)
(* the convolution trace of (spectrum_flat k md f, f).                       *)

let CMPN_MASS_TRACES = prove
 (`!(k:A ring) alpha beta s0 xc md lev s s' tb f.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\
     cbd_level k s lev /\ cbd_level k s' lev /\
     cbd_test_fn k (cbd_ktypes k) lev s' f
     ==> cbd_test_fn k (cbd_ktypes k) lev s' (spectrum_flat k md f) /\
         is_stable_linear_on
           (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb) (conv_op k f) /\
         is_stable_linear_on
           (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
           (conv_op k (spectrum_flat k md f)) /\
         trace_on (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
           (\v. conv_op k f (conv_op k (spectrum_flat k md f) v)) =
         conv_trace_on k (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
           (cbd_convolution k (spectrum_flat k md f) f) /\
         trace_on (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
           (\v. conv_op k (spectrum_flat k md f) (conv_op k f v)) =
         conv_trace_on k (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
           (cbd_convolution k (spectrum_flat k md f) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cbd_test_fn (k:A ring) (cbd_ktypes k) lev s' (spectrum_flat k md f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STF_FLAT_TEST_FN THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_stable_linear_on
      (cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb)
      (conv_op k f) /\
    is_stable_linear_on
      (cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb)
      (conv_op k (spectrum_flat k md f))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CMPN_CONV_OP_STABLE_LINEAR THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MAP_EVERY EXISTS_TAC [fv "alpha"; fv "beta"; fv "md"; fv "s'"]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md"; fv "lev";
      fv "s"; fv "s'"; fv "tb"; `spectrum_flat (k:A ring) md f`; fv "f";
      `conv_op (k:A ring) (spectrum_flat k md f)`] CMPN_CONV_TRACE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL (map fv ["k"; "s0"; "xc"; "s"; "lev"; "tb"])
      GPS_CLASS_SUBSPACE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  W(fun (asl,w) ->
    MATCH_MP_TAC(ISPECL
     [rand(rator(lhand w)); `conv_op (k:A ring) f`;
      `conv_op (k:A ring) (spectrum_flat k md f)`] TRACE_ON_COMPOSE_SYM)) THEN
  ASM_REWRITE_TAC[]);;

(* The expansion on a class space for the operators conv_op k f1, conv_op k  *)
(* f2 of two test functions that commute with S and Om at the primes w i,    *)
(* and a stable linear map jt that keeps the pairing and carries S, Om at w  *)
(* i to S, Om at w (i + 1). The constant is the one of                       *)
(* CMP_IWAHORI_TRACE_EXPANSION.                                              *)

let CMPN_CLASS_EXPANSION = prove
 (`?kb. !(k:A ring) alpha beta s0 xc md lev s s' tb (w:num->A->bool) d ce q
         jt f1 f2.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\
     cbd_level k s lev /\ cbd_level k s' lev /\
     ~(d = 0) /\
     (!i. i < d
          ==> w i IN s /\ cbd_iwahori_at k (w i) lev /\
              xc(uniformizer_idele k (w i)) = ce /\
              ideal_norm (ring_of_integers k) (w i) = q) /\
     (!i j. i < d /\ j < d /\ w i = w j ==> i = j) /\
     cbd_test_fn k (cbd_ktypes k) lev s' f1 /\
     cbd_test_fn k (cbd_ktypes k) lev s' f2 /\
     is_stable_linear_on
       (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb) jt /\
     (!v v'. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
             v' IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
             ==> spectrum_pairing k s0 md (jt v) (jt v') =
                 spectrum_pairing k s0 md v v') /\
     (!i v. i < d /\ v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
            ==> jt(cbd_iwahori_s k (w i) v) =
                cbd_iwahori_s k (w ((i + 1) MOD d)) (jt v) /\
                jt(cbd_iwahori_om k (w i) v) =
                cbd_iwahori_om k (w ((i + 1) MOD d)) (jt v) /\
                conv_op k f1 (cbd_iwahori_s k (w i) v) =
                cbd_iwahori_s k (w i) (conv_op k f1 v) /\
                conv_op k f1 (cbd_iwahori_om k (w i) v) =
                cbd_iwahori_om k (w i) (conv_op k f1 v) /\
                conv_op k f2 (cbd_iwahori_s k (w i) v) =
                cbd_iwahori_s k (w i) (conv_op k f2 v) /\
                conv_op k f2 (cbd_iwahori_om k (w i) v) =
                cbd_iwahori_om k (w i) (conv_op k f2 v))
     ==> ?(m:num) lam x.
           (!n. trace_on (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                  (\v. ITER n (cbd_iwahori_u k (w 0))
                              (conv_op k f1 (conv_op k f2 (jt v)))) =
                vsum {j | j < m} (\j. x j * lam j pow n)) /\
           (!j. j < m
                ==> &1 / &4 * norm ce < norm(lam j) pow 2 /\
                    norm(lam j) pow 2 <= &q pow 2 * norm ce /\
                    (norm(lam j) pow 2 = &q * norm ce \/
                     real(lam j pow 2 / ce) /\
                     &0 <= Re(lam j pow 2 / ce))) /\
           sum {j | j < m} (\j. norm(x j)) <=
           abs kb *
           (norm(conv_trace_on k
                   (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                   (cbd_convolution k (spectrum_flat k md f1) f1)) +
            norm(conv_trace_on k
                   (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                   (cbd_convolution k (spectrum_flat k md f2) f2)))`,
  X_CHOOSE_THEN `kb:real` (LABEL_TAC "exp") CMP_IWAHORI_TRACE_EXPANSION THEN
  EXISTS_TAC `kb:real` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 7 ths)) THEN
    LABEL_TAC "wc" (el 7 ths) THEN LABEL_TAC "inj" (el 8 ths) THEN
    ASSUME_TAC (el 9 ths) THEN ASSUME_TAC (el 10 ths) THEN
    LABEL_TAC "jl" (el 11 ths) THEN LABEL_TAC "jp" (el 12 ths) THEN
    LABEL_TAC "com" (el 13 ths)) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     (map fv ["k"; "alpha"; "beta"; "s0"; "xc"; "md"; "lev"; "s"; "s'";
              "tb"; "f1"]) CMPN_MASS_TRACES) THEN
    MP_TAC(ISPECL
     (map fv ["k"; "alpha"; "beta"; "s0"; "xc"; "md"; "lev"; "s"; "s'";
              "tb"; "f2"]) CMPN_MASS_TRACES)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 3 ths)) THEN
    LABEL_TAC "m2" (el 4 ths)) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 3 ths)) THEN
    LABEL_TAC "m1" (el 3 ths)) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    USE_THEN "exp" (MP_TAC o SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md"; fv "lev";
      fv "s"; fv "tb"; fv "w"; fv "d"; fv "ce"; fv "q"; fv "jt";
      `conv_op (k:A ring) f1`; `conv_op (k:A ring) f2`;
      `conv_op (k:A ring) (spectrum_flat k md f1)`;
      `conv_op (k:A ring) (spectrum_flat k md f2)`])) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
     [`v:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
          ->complex)`;
      `v':((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
           ->complex)`] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "jp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CMPN_CONV_OP_ADJOINT;
      MATCH_MP_TAC CMPN_CONV_OP_ADJOINT] THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MAP_EVERY EXISTS_TAC
       [fv "alpha"; fv "beta"; fv "xc"; fv "lev"; fv "s"; fv "s'";
        fv "tb"]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "m1" (fun th1 -> USE_THEN "m2" (fun th2 ->
    REWRITE_TAC[th1; th2])) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_ACCEPT_TAC CMPN_SQRT_RE_LE);;

(* ========================================================================= *)
(* A class space over k (the lower side): one prime p of Iwahori level, the  *)
(* identity in the place of the twist. For every n and every test function   *)
(* fn that acts on the class space as the n-th power of the operator U at p  *)
(* after conv_op k f1, the trace of cbd_convolution k fn f2 is the n-th sum  *)
(* of one block of located points.                                           *)
(* ========================================================================= *)

let CMPN_LOWER_CLASS = prove
 (`?kb. !(k:A ring) alpha beta s0 xc md lev s s' tb p f1 f2.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\
     cbd_level k s lev /\ cbd_level k s' lev /\
     p IN s /\ cbd_iwahori_at k p lev /\
     cbd_test_fn k (cbd_ktypes k) lev s' f1 /\
     cbd_test_fn k (cbd_ktypes k) lev s' f2 /\
     (!v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
          ==> conv_op k f1 (cbd_iwahori_s k p v) =
              cbd_iwahori_s k p (conv_op k f1 v) /\
              conv_op k f1 (cbd_iwahori_om k p v) =
              cbd_iwahori_om k p (conv_op k f1 v)) /\
     (!v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
          ==> conv_op k f2 (cbd_iwahori_s k p v) =
              cbd_iwahori_s k p (conv_op k f2 v) /\
              conv_op k f2 (cbd_iwahori_om k p v) =
              cbd_iwahori_om k p (conv_op k f2 v))
     ==> ?(m:num) lam x.
           (!n fn.
               cbd_test_fn k (cbd_ktypes k) lev s' fn /\
               (!v. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                    ==> conv_op k fn v =
                        ITER n (cbd_iwahori_u k p) (conv_op k f1 v))
               ==> conv_trace_on k
                     (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                     (cbd_convolution k fn f2) =
                   vsum {j | j < m} (\j. x j * lam j pow n)) /\
           (!j. j < m
                ==> &1 / &4 * norm(xc(uniformizer_idele k p)) <
                    norm(lam j) pow 2 /\
                    norm(lam j) pow 2 <=
                    &(ideal_norm (ring_of_integers k) p) pow 2 *
                    norm(xc(uniformizer_idele k p)) /\
                    (norm(lam j) pow 2 =
                     &(ideal_norm (ring_of_integers k) p) *
                     norm(xc(uniformizer_idele k p)) \/
                     real(lam j pow 2 / xc(uniformizer_idele k p)) /\
                     &0 <= Re(lam j pow 2 / xc(uniformizer_idele k p)))) /\
           sum {j | j < m} (\j. norm(x j)) <=
           abs kb *
           (norm(conv_trace_on k
                   (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                   (cbd_convolution k (spectrum_flat k md f1) f1)) +
            norm(conv_trace_on k
                   (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                   (cbd_convolution k (spectrum_flat k md f2) f2)))`,
  X_CHOOSE_THEN `kb:real` (LABEL_TAC "exp") CMPN_CLASS_EXPANSION THEN
  EXISTS_TAC `kb:real` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 10 ths)) THEN
    LABEL_TAC "c1" (el 10 ths) THEN LABEL_TAC "c2" (el 11 ths)) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    USE_THEN "exp" (MP_TAC o SPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md"; fv "lev";
      fv "s"; fv "s'"; fv "tb"; `\i:num. (p:A->bool)`; `1`;
      `(xc:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)
       (uniformizer_idele k p)`;
      `ideal_norm (ring_of_integers (k:A ring)) p`;
      `\v:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
           ->complex). v`;
      fv "f1"; fv "f2"])) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[is_stable_linear_on; ARITH] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      USE_THEN "c1" (fun c1 -> USE_THEN "c2" (fun c2 ->
        REWRITE_TAC[MATCH_MP c1 (CONJUNCT2 th);
                    MATCH_MP c2 (CONJUNCT2 th)])));
    REWRITE_TAC[]] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tr") (fun th -> REWRITE_TAC[th])) THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`;
    `fn:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
         ->complex)`] THEN
  STRIP_TAC THEN USE_THEN "tr" (fun th -> REWRITE_TAC[GSYM th]) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "k"; fv "alpha"; fv "beta"; fv "s0"; fv "xc"; fv "md"; fv "lev";
      fv "s"; fv "s'"; fv "tb"; fv "fn"; fv "f2";
      `\v:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
           ->complex).
          ITER n (cbd_iwahori_u (k:A ring) p) (conv_op k f1 v)`]
     CMPN_CONV_TRACE)) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* A class space over l that the twist keeps (the upper side). The primes    *)
(* above u are the images w i of one of them, w0, under the powers of the    *)
(* generator: they are in the bad set, of Iwahori level, with one central    *)
(* value (CMPN_CENTRAL_TWIST, by induction) and the norm of u.               *)
(* ========================================================================= *)

let CMPN_UPPER_FIBRE_DATA = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul alpha beta s0 xil md tb w0.
     cbd_cyclic_extension (k,l) h sg /\
     is_slab_fundamental_domain l alpha beta s0 /\
     hecke_character l xil /\ has_modulus l xil md /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     w0 IN prime_fibre (k,l) h u /\
     (!v. v IN cbd_class_space l s0 xil Ul
                 (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
        ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l
                        (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
                 else Cx(&0)) IN
              cbd_class_space l s0 xil Ul
                 (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb) /\
     ~(cbd_class_space l s0 xil Ul
         (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb SUBSET
       {(\x. Cx(&0))})
     ==> ~(extension_degree (k,l) h = 0) /\
         (!i. i < extension_degree (k,l) h
              ==> IMAGE (ITER i sg) w0 IN cbd_primes_above (k,l) h s /\
                  cbd_iwahori_at l (IMAGE (ITER i sg) w0) Ul /\
                  xil(uniformizer_idele l (IMAGE (ITER i sg) w0)) =
                  xil(uniformizer_idele l w0) /\
                  ideal_norm (ring_of_integers l) (IMAGE (ITER i sg) w0) =
                  ideal_norm (ring_of_integers k) u) /\
         (!i j. i < extension_degree (k,l) h /\
                j < extension_degree (k,l) h /\
                IMAGE (ITER i sg) w0 = IMAGE (ITER j sg) w0
                ==> i = j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 6 ths)) THEN
    LABEL_TAC "stab" (el 6 ths) THEN
    MP_TAC(REWRITE_RULE[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP]
            (el 7 ths)) THEN
    MP_TAC(MATCH_MP CMPN_FIBRE_CYCLE
            (end_itlist CONJ [el 0 ths; el 4 ths; el 5 ths])) THEN
    MP_TAC(MATCH_MP CMPN_LEVELS_BASICS (CONJ (el 0 ths) (el 4 ths)))) THEN
  DISCH_THEN(LABEL_TAC "fibf" o last o CONJUNCTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (K ALL_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `v:((((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
       ->complex)`
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. xil(uniformizer_idele (l:B ring) (IMAGE (ITER i (sg:B->B)) w0)) =
        xil(uniformizer_idele l w0):complex`
  (LABEL_TAC "cv") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ITER_POINTLESS; IMAGE_I]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ITER_POINTLESS; IMAGE_o] THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "Uk"; fv "Ul";
        fv "alpha"; fv "beta"; fv "s0"; fv "xil"; fv "md"; fv "tb";
        `IMAGE (ITER i (sg:B->B)) (w0:B->bool)`; fv "v"]
       CMPN_CENTRAL_TWIST)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "mem" (MP_TAC o SPEC `SUC i`) THEN
      REWRITE_TAC[ITER_POINTLESS; IMAGE_o];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o el 4 o CONJUNCTS o
      GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
    MESON_TAC[PRIME_0];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "mem" (ASSUME_TAC o SPEC `i:num`) THEN
    USE_THEN "fibf" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[] THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "Uk"; fv "Ul";
        `IMAGE (ITER i (sg:B->B)) (w0:B->bool)`] CMPN_FIBRE_NORM)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    USE_THEN "inj" ACCEPT_TAC]);;

(* The twist on such a class space is stable linear, keeps the pairing and   *)
(* carries S, Om at w i to S, Om at w (i + 1) (indices modulo the degree).   *)

let CMPN_UPPER_TWIST_DATA = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul alpha beta s0 xil md tb w0.
     cbd_cyclic_extension (k,l) h sg /\
     is_slab_fundamental_domain l alpha beta s0 /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     w0 IN prime_fibre (k,l) h u /\
     (!v. v IN cbd_class_space l s0 xil Ul
                 (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
        ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l
                        (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
                 else Cx(&0)) IN
            cbd_class_space l s0 xil Ul
               (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb)
     ==> is_stable_linear_on
           (cbd_class_space l s0 xil Ul
              (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb)
           (\v.
            (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l
                        (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
                 else Cx(&0))) /\
         (!v v'. v IN cbd_class_space l s0 xil Ul
                        (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb /\
                 v' IN cbd_class_space l s0 xil Ul
                         (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
                 ==> spectrum_pairing l s0 md
            (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l
                        (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
                 else Cx(&0))
            (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then v'(sigma_adelic_act l
                        (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
                 else Cx(&0)) =
                     spectrum_pairing l s0 md v v') /\
         (!i v. i < extension_degree (k,l) h /\
                v IN cbd_class_space l s0 xil Ul
                       (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
                ==>
        (\x. if x IN group_carrier(general_linear_group(adele_ring l))
             then cbd_iwahori_s l (IMAGE (ITER i sg) w0) v(sigma_adelic_act l
                    (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
             else Cx(&0)) =
        cbd_iwahori_s l
         (IMAGE (ITER ((i + 1) MOD extension_degree (k,l) h) sg) w0)
        (\x. if x IN group_carrier(general_linear_group(adele_ring l))
             then v(sigma_adelic_act l
                    (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
             else Cx(&0)) /\
        (\x. if x IN group_carrier(general_linear_group(adele_ring l))
             then cbd_iwahori_om l (IMAGE (ITER i sg) w0) v(sigma_adelic_act l
                    (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
             else Cx(&0)) =
        cbd_iwahori_om l
         (IMAGE (ITER ((i + 1) MOD extension_degree (k,l) h) sg) w0)
        (\x. if x IN group_carrier(general_linear_group(adele_ring l))
             then v(sigma_adelic_act l
                    (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
             else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 7 ths)) THEN
    LABEL_TAC "stab" (el 7 ths) THEN
    MP_TAC(MATCH_MP CMPN_FIBRE_CYCLE
            (end_itlist CONJ [el 0 ths; el 5 ths; el 6 ths])) THEN
    MP_TAC(MATCH_MP CMPN_LEVELS_BASICS (CONJ (el 0 ths) (el 5 ths)))) THEN
  DISCH_THEN(LABEL_TAC "fibf" o last o CONJUNCTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "shift"))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CMPN_TWIST_STABLE_LINEAR THEN USE_THEN "stab" ACCEPT_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CMPN_TWIST_PAIRING THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MAP_EVERY EXISTS_TAC
       [fv "alpha"; fv "beta"; fv "xil"; fv "Ul";
        `cbd_primes_above (k:A ring,l:B ring) h s`; fv "tb"; fv "tb"]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`i:num`;
      `v:((((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
          ->complex)`] THEN
    STRIP_TAC THEN
    USE_THEN "shift" (fun th -> FIRST_ASSUM(fun ilt ->
      SUBST1_TAC(SYM(MATCH_MP th ilt)))) THEN
    USE_THEN "mem" (ASSUME_TAC o SPEC `i:num`) THEN
    USE_THEN "fibf" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    MATCH_MP_TAC CMPN_TWIST_IWAHORI THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun vin ->
        ACCEPT_TAC(el 1 (CONJUNCTS(MATCH_MP CMPN_CLASS_MEMBER vin))));
      USE_THEN "stab" (fun th -> FIRST_ASSUM(fun vin ->
        ACCEPT_TAC(el 0 (CONJUNCTS(MATCH_MP CMPN_CLASS_MEMBER
                     (MATCH_MP th vin))))))]]);;

(* The expansion on a class space over l that the twist keeps: for every n   *)
(* and every test function fn that acts on the class space as the n-th power *)
(* of the operator U at w0 after conv_op l f1, the twisted trace of          *)
(* cbd_convolution l fn f2 is the n-th sum of one block of points located on *)
(* the scale of xil(uniformizer_idele l w0), with the norm of u.             *)

let CMPN_UPPER_CLASS = prove
 (`?kb. !(k:A ring) (l:B ring) h sg u s Uk Ul alpha beta s0 xil md s' tb w0
         f1 f2.
     cbd_cyclic_extension (k,l) h sg /\
     is_slab_fundamental_domain l alpha beta s0 /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_level l s' Ul /\
     w0 IN prime_fibre (k,l) h u /\
     cbd_test_fn l (cbd_ktypes l) Ul s' f1 /\
     cbd_test_fn l (cbd_ktypes l) Ul s' f2 /\
     (!w v. w IN prime_fibre (k,l) h u /\
            v IN cbd_class_space l s0 xil Ul
                   (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
            ==> conv_op l f1 (cbd_iwahori_s l w v) =
                cbd_iwahori_s l w (conv_op l f1 v) /\
                conv_op l f1 (cbd_iwahori_om l w v) =
                cbd_iwahori_om l w (conv_op l f1 v)) /\
     (!w v. w IN prime_fibre (k,l) h u /\
            v IN cbd_class_space l s0 xil Ul
                   (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
            ==> conv_op l f2 (cbd_iwahori_s l w v) =
                cbd_iwahori_s l w (conv_op l f2 v) /\
                conv_op l f2 (cbd_iwahori_om l w v) =
                cbd_iwahori_om l w (conv_op l f2 v)) /\
     (!v. v IN cbd_class_space l s0 xil Ul
                 (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
        ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l
                        (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
                 else Cx(&0)) IN
            cbd_class_space l s0 xil Ul
              (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb) /\
     ~(cbd_class_space l s0 xil Ul
         (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb SUBSET {(\x. Cx(&0))})
     ==> ?(m:num) lam x.
           (!n fn.
               cbd_test_fn l (cbd_ktypes l) Ul s' fn /\
               (!v. v IN cbd_class_space l s0 xil Ul
                           (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
                    ==> conv_op l fn v =
                        ITER n (cbd_iwahori_u l w0) (conv_op l f1 v))
               ==> twisted_conv_trace_on l
                     (group_inv (galois_group (k:A ring,l:B ring) h) sg)
                     (cbd_class_space l s0 xil Ul
                        (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb)
                     (cbd_convolution l fn f2) =
                   vsum {j | j < m} (\j. x j * lam j pow n)) /\
           (!j. j < m
                ==> &1 / &4 * norm(xil(uniformizer_idele l w0)) <
                    norm(lam j) pow 2 /\
                    norm(lam j) pow 2 <=
                    &(ideal_norm (ring_of_integers k) u) pow 2 *
                    norm(xil(uniformizer_idele l w0)) /\
                    (norm(lam j) pow 2 =
                     &(ideal_norm (ring_of_integers k) u) *
                     norm(xil(uniformizer_idele l w0)) \/
                     real(lam j pow 2 / xil(uniformizer_idele l w0)) /\
                     &0 <= Re(lam j pow 2 / xil(uniformizer_idele l w0)))) /\
           sum {j | j < m} (\j. norm(x j)) <=
           abs kb *
           (norm(conv_trace_on l
                   (cbd_class_space l s0 xil Ul
                      (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb)
                   (cbd_convolution l (spectrum_flat l md f1) f1)) +
            norm(conv_trace_on l
                   (cbd_class_space l s0 xil Ul
                      (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb)
                   (cbd_convolution l (spectrum_flat l md f2) f2)))`,
  X_CHOOSE_THEN `kb:real` (LABEL_TAC "exp")
   (INST_TYPE [`:B`,`:A`] CMPN_CLASS_EXPANSION) THEN
  EXISTS_TAC `kb:real` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 10 ths)) THEN
    LABEL_TAC "c1" (el 10 ths) THEN LABEL_TAC "c2" (el 11 ths) THEN
    LABEL_TAC "stab" (el 12 ths) THEN
    ASSUME_TAC(el 1 (CONJUNCTS(GEN_REWRITE_RULE I [cbd_comparison_levels]
                 (el 5 ths)))) THEN
    MP_TAC(MATCH_MP CMPN_UPPER_TWIST_DATA (end_itlist CONJ
      [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths; el 5 ths;
       el 7 ths; el 12 ths])) THEN
    MP_TAC(MATCH_MP CMPN_UPPER_FIBRE_DATA (end_itlist CONJ
      [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 5 ths; el 7 ths;
       el 12 ths; el 13 ths])) THEN
    MP_TAC(MATCH_MP CMPN_FIBRE_CYCLE
            (end_itlist CONJ [el 0 ths; el 5 ths; el 7 ths])) THEN
    MP_TAC(MATCH_MP CMPN_LEVELS_BASICS (CONJ (el 0 ths) (el 5 ths)))) THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  DISCH_THEN(LABEL_TAC "mem" o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wc") (LABEL_TAC "inj"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jl")
   (CONJUNCTS_THEN2 (LABEL_TAC "jp") (LABEL_TAC "jc"))) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    USE_THEN "exp" (MP_TAC o SPECL
     [fv "l"; fv "alpha"; fv "beta"; fv "s0"; fv "xil"; fv "md"; fv "Ul";
      `cbd_primes_above (k:A ring,l:B ring) h s`; fv "s'"; fv "tb";
      `\i:num. IMAGE (ITER i (sg:B->B)) (w0:B->bool)`;
      `extension_degree (k:A ring,l:B ring) h`;
      `(xil:(((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))->complex)
       (uniformizer_idele l w0)`;
      `ideal_norm (ring_of_integers (k:A ring)) u`;
      `\v:((((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
           ->complex).
        (\x. if x IN group_carrier(general_linear_group(adele_ring l))
             then v(sigma_adelic_act l
                    (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
             else Cx(&0))`;
      fv "f1"; fv "f2"])) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
     [`i:num`;
      `v:((((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
          ->complex)`] THEN
    DISCH_THEN(fun th ->
      USE_THEN "mem" (fun mem -> USE_THEN "jc" (fun jc ->
      USE_THEN "c1" (fun c1 -> USE_THEN "c2" (fun c2 ->
        let wv = CONJ (SPEC `i:num` mem) (CONJUNCT2 th) in
        REWRITE_TAC[MATCH_MP jc th; MATCH_MP c1 wv; MATCH_MP c2 wv])))));
    REWRITE_TAC[ITER_POINTLESS; IMAGE_I]] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tr") (fun th -> REWRITE_TAC[th])) THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`;
    `fn:((((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
         ->complex)`] THEN
  STRIP_TAC THEN USE_THEN "tr" (fun th -> REWRITE_TAC[GSYM th]) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [fv "l";
      `(group_inv (galois_group (k:A ring,l:B ring) h) sg)`;
      fv "alpha"; fv "beta"; fv "s0"; fv "xil"; fv "md"; fv "Ul";
      `cbd_primes_above (k:A ring,l:B ring) h s`; fv "s'"; fv "tb";
      fv "fn"; fv "f2";
      `\v:((((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
           ->complex).
          ITER n (cbd_iwahori_u (l:B ring) w0) (conv_op l f1 v)`]
     CMPN_TWISTED_CONV_TRACE)) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The two pairs of CMP_SEP_N. The second pair, of the level units, has the  *)
(* hypotheses of CMP_LOWER_TERMS as well (its level units are pure test      *)
(* functions); levels over the larger sets (CMP_LEVEL_SUPERSET), the four    *)
(* companions as test functions, and their annihilation.                     *)
(* ========================================================================= *)

let CMPN_UNITS_COMP = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
    pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
    pa2 pf2 psl2 fa2 ff2 fs2 ph2' fe2.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph1 /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
       ph1 f1 ph1' fe1 /\
     cbd_lower_companion (k,l) h sg a s1 pa2 pf2 psl2 fa2 ff2 fs2
       (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2) ph2' fe2
     ==> cbd_cyclic_extension (k,l) h sg /\
         real_infinite_places l = {} /\
         cbd_comparison_levels (k,l) h sg u s Uk Ul /\
         cbd_arch_kind (k,l) h /\
         cbd_annihilator_pair (k,l) h s Uk Ul M a /\
         s SUBSET s1 /\
         cbd_pure_test_fn l (cbd_ktypes l) Ul
           (cbd_primes_above (k,l) h s1) (cbd_level_unit l Ul pa2) /\
         cbd_pure_test_fn k (cbd_ktypes k) Uk s1 (cbd_level_unit k Uk fa2) /\
         cbd_lower_companion (k,l) h sg a s1 pa2 pf2 psl2 fa2 ff2 fs2
           (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2) ph2' fe2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let pu = MATCH_MP CMPN_LEVEL_UNITS_PURE (end_itlist CONJ
      [el 0 ths; el 2 ths; el 3 ths; el 5 ths; el 6 ths; el 7 ths;
       el 9 ths]) in
    ACCEPT_TAC(end_itlist CONJ
      [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths; el 5 ths;
       CONJUNCT1 pu; CONJUNCT2 pu; el 9 ths])));;

let CMPN_PAIR_FACTS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
    pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
    pa2 pf2 psl2 fa2 ff2 fs2 ph2' fe2.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph1 /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
       ph1 f1 ph1' fe1 /\
     cbd_lower_companion (k,l) h sg a s1 pa2 pf2 psl2 fa2 ff2 fs2
       (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2) ph2' fe2
     ==> number_field k /\ number_field l /\
         cbd_level k s Uk /\
         cbd_level l (cbd_primes_above (k,l) h s) Ul /\
         cbd_level k s1 Uk /\
         cbd_level l (cbd_primes_above (k,l) h s1) Ul /\
         cbd_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph1' /\
         cbd_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph2' /\
         cbd_test_fn k (cbd_ktypes k) Uk s1 fe1 /\
         cbd_test_fn k (cbd_ktypes k) Uk s1 fe2 /\
         (!md. cbd_annihilated l (h a) md ph1' /\
               cbd_annihilated l (h a) md ph2' /\
               cbd_annihilated k (ring_pow k a (extension_degree (k,l) h))
                 md fe1 /\
               cbd_annihilated k (ring_pow k a (extension_degree (k,l) h))
                 md fe2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let c1 = end_itlist CONJ (fst(chop_list 9 ths))
    and c2 = MATCH_MP CMPN_UNITS_COMP th in
    let ann cth =
      let cs = CONJUNCTS cth in
      MATCH_MP ANN_LOWER_ANNIHILATED (end_itlist CONJ
        [el 0 cs; el 1 cs; el 3 cs; el 2 cs; el 4 cs; el 5 cs; el 6 cs;
         el 7 cs; el 8 cs]) in
    let cy = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] (el 0 ths))
    and lv = CONJUNCTS(GEN_REWRITE_RULE I [cbd_comparison_levels]
               (el 2 ths))
    and pl = CONJUNCTS(GEN_REWRITE_RULE I [cbd_pure_test_fn] (el 6 ths))
    and pk = CONJUNCTS(GEN_REWRITE_RULE I [cbd_pure_test_fn] (el 7 ths)) in
    MAP_EVERY ASSUME_TAC
     [el 0 cy; el 1 cy; el 0 lv; el 1 lv; el 0 pl; el 1 pl; el 0 pk;
      el 1 pk; el 5 ths] THEN
    REWRITE_TAC[MATCH_MP CMPN_COMPANION_TEST_FN c1;
                MATCH_MP CMPN_COMPANION_TEST_FN c2; ann c1; ann c2]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CMP_LEVEL_SUPERSET THEN EXISTS_TAC `s:(A->bool)->bool`;
    MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] CMP_LEVEL_SUPERSET) THEN
    EXISTS_TAC `cbd_primes_above (k:A ring,l:B ring) h s`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(s:(A->bool)->bool) SUBSET s1` THEN
  REWRITE_TAC[cbd_primes_above] THEN SET_TAC[]);;

(* From the theorems ths of the hypotheses of CMP_SEP_N (the nine on the     *)
(* fields and the nine on the pairs, in that order): cmpn_comp ths, the      *)
(* hypotheses of CMP_LOWER_TERMS for the first pair as one theorem;          *)
(* cmpn_comp12 ths, the same with the companion statement of the pair of the *)
(* level units (the hypothesis of CMPN_UNITS_COMP and CMPN_PAIR_FACTS);      *)
(* cmpn_comp2 ths, the hypotheses of CMP_LOWER_TERMS for the pair of the     *)
(* level units.                                                              *)

let cmpn_comp_list (ths:thm list) =
  map (fun i -> el i ths) [0; 6; 7; 8; 9; 10; 11; 12; 13];;

let cmpn_comp12 (ths:thm list) =
  end_itlist CONJ (cmpn_comp_list ths @ [el 17 ths]);;

let cmpn_comp2 (ths:thm list) =
  MATCH_MP CMPN_UNITS_COMP (cmpn_comp12 ths);;

(* A norm character is a Hecke character of k with the modulus of xil        *)
(* (ORB_XI_MODULUS).                                                         *)

let CMPN_NORM_CHARACTER = prove
 (`!(k:A ring) (l:B ring) h sg xil md xc.
     cbd_cyclic_extension (k,l) h sg /\
     hecke_character l xil /\ has_modulus l xil md /\
     xc IN cbd_norm_characters (k,l) h xil
     ==> hecke_character k xc /\ has_modulus k xc md`,
  REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE RAND_CONV [cbd_norm_characters]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC ORB_XI_MODULUS THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MAP_EVERY EXISTS_TAC [fv "l"; fv "h"; fv "sg"; fv "xil"]) THEN
    ASM_REWRITE_TAC[]]);;

(* The mass functions: the traces of the convolutions of the flats of the    *)
(* four companions with the companions are summable over the classes         *)
(* (STF_HS_SUMMABLE; the companions are annihilated).                        *)

let CMPN_MASS_SUMMABLE = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul
    alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md
    M a s1 pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
    pa2 pf2 fa2 ff2 ph2' fe2.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_measure_data k alphak betak s0k nuzk omegak /\
     cbd_measure_data l alphal betal s0l nuzl omegal /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph1 /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
       ph1 f1 ph1' fe1 /\
     (!p. p IN s1
          ==> are_matching_local (k,l) h p sg
                (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
     (!Q. Q IN prime_fibre (k,l) h u
          ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
     fs1 u =
     (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
             (extension_degree (k,l) h - 1)) *
          cbd_regular_iwahori k u 0 x) /\
     cbd_lower_companion (k,l) h sg a s1 pa2 pf2
       (\Q x. if x IN IMAGE (local_at l Q) Ul
              then Cx(&1) else Cx(&0))
       fa2 ff2
       (\p x. if x IN IMAGE (local_at k p) Uk
              then Cx(&1) else Cx(&0))
       (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2)
       ph2' fe2
     ==> family_summable
           (cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h s)
              (cbd_ktypes l))
           (\W. conv_trace_on l W
                  (cbd_convolution l (spectrum_flat l md ph1') ph1')) /\
         family_summable
           (cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h s)
              (cbd_ktypes l))
           (\W. conv_trace_on l W
                  (cbd_convolution l (spectrum_flat l md ph2') ph2')) /\
         (!xc. xc IN cbd_norm_characters (k,l) h xil
               ==> family_summable (cbd_classes k s0k xc Uk s (cbd_ktypes k))
                     (\W. conv_trace_on k W
                            (cbd_convolution k (spectrum_flat k md fe1)
                                             fe1)) /\
                   family_summable (cbd_classes k s0k xc Uk s (cbd_ktypes k))
                     (\W. conv_trace_on k W
                            (cbd_convolution k (spectrum_flat k md fe2)
                                             fe2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let pf = CONJUNCTS(MATCH_MP CMPN_PAIR_FACTS (cmpn_comp12 ths)) in
    MAP_EVERY ASSUME_TAC (fst(chop_list 5 ths)) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list 10 pf)) THEN
    LABEL_TAC "ann" (el 10 pf)) THEN
  REPEAT CONJ_TAC THENL
   [W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "l"; fv "alphal"; fv "betal"; fv "s0l"; fv "nuzl"; fv "omegal";
        fv "xil"; fv "md"; fv "Ul";
        `cbd_primes_above (k:A ring,l:B ring) h s`;
        `cbd_primes_above (k:A ring,l:B ring) h s1`; `(h:A->B) a`;
        fv "ph1'"] STF_HS_SUMMABLE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "l"; fv "alphal"; fv "betal"; fv "s0l"; fv "nuzl"; fv "omegal";
        fv "xil"; fv "md"; fv "Ul";
        `cbd_primes_above (k:A ring,l:B ring) h s`;
        `cbd_primes_above (k:A ring,l:B ring) h s1`; `(h:A->B) a`;
        fv "ph2'"] STF_HS_SUMMABLE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC
   `xc:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex` THEN
  DISCH_TAC THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL (map fv ["k"; "l"; "h"; "sg"; "xil"; "md"; "xc"])
      CMPN_NORM_CHARACTER)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "alphak"; fv "betak"; fv "s0k"; fv "nuzk"; fv "omegak";
        fv "xc"; fv "md"; fv "Uk"; fv "s"; fv "s1";
        `ring_pow (k:A ring) a (extension_degree (k,l:B ring) h)`;
        fv "fe1"] STF_HS_SUMMABLE));
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "alphak"; fv "betak"; fv "s0k"; fv "nuzk"; fv "omegak";
        fv "xc"; fv "md"; fv "Uk"; fv "s"; fv "s1";
        `ring_pow (k:A ring) a (extension_degree (k,l:B ring) h)`;
        fv "fe2"] STF_HS_SUMMABLE))] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]));;

(* A member of the family at w0 with exponent n: its companions are test     *)
(* functions (CMP_LOWER_TERMS) and act on the class spaces as the n-th power *)
(* of U at u, at w0, after the companions of the first pair                  *)
(* (CMP_FAMILY_ITER).                                                        *)

let CMPN_MEMBER = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul
    alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md
    M a s1 pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
    pa2 pf2 fa2 ff2 ph2' fe2 w0 (n:num) phn pfn fn ffn phn' fen.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_measure_data k alphak betak s0k nuzk omegak /\
     cbd_measure_data l alphal betal s0l nuzl omegal /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph1 /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
       ph1 f1 ph1' fe1 /\
     (!p. p IN s1
          ==> are_matching_local (k,l) h p sg
                (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
     (!Q. Q IN prime_fibre (k,l) h u
          ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
     fs1 u =
     (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
             (extension_degree (k,l) h - 1)) *
          cbd_regular_iwahori k u 0 x) /\
     cbd_lower_companion (k,l) h sg a s1 pa2 pf2
       (\Q x. if x IN IMAGE (local_at l Q) Ul
              then Cx(&1) else Cx(&0))
       fa2 ff2
       (\p x. if x IN IMAGE (local_at k p) Uk
              then Cx(&1) else Cx(&0))
       (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2)
       ph2' fe2 /\
     w0 IN prime_fibre (k,l) h u /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) phn /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 fn /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pfn
       (\Q. if Q = w0 then cbd_regular_iwahori l w0 n else psl1 Q)
       fa1 ffn
       (\p. if p = u
            then (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
                         (extension_degree (k,l) h - 1)) *
                      cbd_regular_iwahori k u n x)
            else fs1 p)
       phn fn phn' fen
     ==> cbd_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) phn' /\
         cbd_test_fn k (cbd_ktypes k) Uk s1 fen /\
         (!xc tb v.
             xc IN cbd_norm_characters (k,l) h xil /\
             v IN cbd_class_space k s0k xc Uk s (cbd_ktypes k) tb
             ==> conv_op k fen v =
                 ITER n (cbd_iwahori_u k u) (conv_op k fe1 v)) /\
         (!tb v.
             v IN cbd_class_space l s0l xil Ul
                    (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
             ==> conv_op l phn' v =
                 ITER n (cbd_iwahori_u l w0) (conv_op l ph1' v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let compn = end_itlist CONJ
      (map (fun i -> el i ths) [0; 6; 7; 8; 9; 10; 19; 20; 21]) in
    let iter = MATCH_MP CMP_FAMILY_ITER (end_itlist CONJ
      (map (fun i -> el i ths)
           [0; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 18; 19; 20; 21])) in
    REWRITE_TAC[MATCH_MP CMPN_COMPANION_TEST_FN compn] THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list 5 ths)) THEN
    LABEL_TAC "ik" (CONJUNCT1 iter) THEN LABEL_TAC "il" (CONJUNCT2 iter)) THEN
  SUBGOAL_THEN
   `is_slab_fundamental_domain (k:A ring) alphak betak s0k /\
    is_slab_fundamental_domain (l:B ring) alphal betal s0l`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_measure_data])) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL (map fv ["k"; "l"; "h"; "sg"; "xil"; "md"; "xc"])
        CMPN_NORM_CHARACTER)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "ik" MATCH_MP_TAC THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MAP_EVERY EXISTS_TAC
       [fv "alphak"; fv "betak"; fv "s0k"; fv "xc"; fv "md"; fv "tb"]) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "il" MATCH_MP_TAC THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MAP_EVERY EXISTS_TAC
       [fv "alphal"; fv "betal"; fv "s0l"; fv "xil"; fv "md"; fv "tb"]) THEN
    ASM_REWRITE_TAC[]]);;

(* cmpn_spec1 th: the theorem th with its first universal variable free.     *)

let cmpn_spec1 (th:thm) = SPEC (fst(dest_forall(concl th))) th;;

(* The companions of the two pairs commute with S and Om at every prime w    *)
(* above u on the class spaces over l, and at u on the class spaces over k   *)
(* of a norm character.                                                      *)

let CMPN_COMMUTE_UPPER_PAIRS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul
    alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md
    M a s1 pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
    pa2 pf2 fa2 ff2 ph2' fe2.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_measure_data k alphak betak s0k nuzk omegak /\
     cbd_measure_data l alphal betal s0l nuzl omegal /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph1 /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
       ph1 f1 ph1' fe1 /\
     (!p. p IN s1
          ==> are_matching_local (k,l) h p sg
                (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
     (!Q. Q IN prime_fibre (k,l) h u
          ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
     fs1 u =
     (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
             (extension_degree (k,l) h - 1)) *
          cbd_regular_iwahori k u 0 x) /\
     cbd_lower_companion (k,l) h sg a s1 pa2 pf2
       (\Q x. if x IN IMAGE (local_at l Q) Ul
              then Cx(&1) else Cx(&0))
       fa2 ff2
       (\p x. if x IN IMAGE (local_at k p) Uk
              then Cx(&1) else Cx(&0))
       (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2)
       ph2' fe2
     ==> !tb w v.
             w IN prime_fibre (k,l) h u /\
             v IN cbd_class_space l s0l xil Ul
                    (cbd_primes_above (k,l) h s) (cbd_ktypes l) tb
             ==> conv_op l ph1' (cbd_iwahori_s l w v) =
                 cbd_iwahori_s l w (conv_op l ph1' v) /\
                 conv_op l ph1' (cbd_iwahori_om l w v) =
                 cbd_iwahori_om l w (conv_op l ph1' v) /\
                 conv_op l ph2' (cbd_iwahori_s l w v) =
                 cbd_iwahori_s l w (conv_op l ph2' v) /\
                 conv_op l ph2' (cbd_iwahori_om l w v) =
                 cbd_iwahori_om l w (conv_op l ph2' v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun wf -> POP_ASSUM(fun th -> ASSUME_TAC(CONJ th wf))) MP_TAC) THEN
  W(fun (asl,w) -> let v = lhand(lhand w) in SPEC_TAC(v,v)) THEN
  SUBGOAL_THEN
   `psl1 (w:B->bool) = (\x. Cx(&1) * cbd_regular_iwahori (l:B ring) w 0 x) /\
    (\Q x. if x IN IMAGE (local_at (l:B ring) Q) Ul
           then Cx(&1) else Cx(&0)) w =
    (\x. Cx(&1) * cbd_regular_iwahori l w 0 x)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> let ths = CONJUNCTS th in
        SUBST1_TAC(MATCH_MP (el 15 ths) (el 18 ths))) THEN
      REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX];
      CONV_TAC(LAND_CONV BETA_CONV) THEN
      MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] CM2B_IWAHORI_UNIT_COMPONENT) THEN
      FIRST_ASSUM(fun th -> let ths = CONJUNCTS th in
        let lb = CONJUNCTS(MATCH_MP CMPN_LEVELS_BASICS
                   (CONJ (el 0 ths) (el 7 ths))) in
        REWRITE_TAC[el 1 lb; MATCH_MP (last lb) (el 18 ths)])];
    ALL_TAC] THEN
  POP_ASSUM(fun th -> DISCH_THEN(fun eqs ->
    let ths = CONJUNCTS th in
    let tl e = [el 18 ths; e;
                CONJUNCT1(GEN_REWRITE_RULE I [cbd_measure_data] (el 2 ths));
                el 3 ths; el 4 ths] in
    MP_TAC(cmpn_spec1(MATCH_MP CMPN_COMPANION_COMMUTE_UPPER (end_itlist CONJ
      (cmpn_comp_list ths @ tl (CONJUNCT1 eqs))))) THEN
    MP_TAC(cmpn_spec1(MATCH_MP CMPN_COMPANION_COMMUTE_UPPER (end_itlist CONJ
      (CONJUNCTS(cmpn_comp2 ths) @ tl (CONJUNCT2 eqs))))))) THEN
  SIMP_TAC[]);;

let CMPN_COMMUTE_LOWER_PAIRS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul
    alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md
    M a s1 pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
    pa2 pf2 fa2 ff2 ph2' fe2.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_measure_data k alphak betak s0k nuzk omegak /\
     cbd_measure_data l alphal betal s0l nuzl omegal /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph1 /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
       ph1 f1 ph1' fe1 /\
     (!p. p IN s1
          ==> are_matching_local (k,l) h p sg
                (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
     (!Q. Q IN prime_fibre (k,l) h u
          ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
     fs1 u =
     (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
             (extension_degree (k,l) h - 1)) *
          cbd_regular_iwahori k u 0 x) /\
     cbd_lower_companion (k,l) h sg a s1 pa2 pf2
       (\Q x. if x IN IMAGE (local_at l Q) Ul
              then Cx(&1) else Cx(&0))
       fa2 ff2
       (\p x. if x IN IMAGE (local_at k p) Uk
              then Cx(&1) else Cx(&0))
       (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2)
       ph2' fe2
     ==> !xc tb v.
             xc IN cbd_norm_characters (k,l) h xil /\
             v IN cbd_class_space k s0k xc Uk s (cbd_ktypes k) tb
             ==> conv_op k fe1 (cbd_iwahori_s k u v) =
                 cbd_iwahori_s k u (conv_op k fe1 v) /\
                 conv_op k fe1 (cbd_iwahori_om k u v) =
                 cbd_iwahori_om k u (conv_op k fe1 v) /\
                 conv_op k fe2 (cbd_iwahori_s k u v) =
                 cbd_iwahori_s k u (conv_op k fe2 v) /\
                 conv_op k fe2 (cbd_iwahori_om k u v) =
                 cbd_iwahori_om k u (conv_op k fe2 v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun wf -> POP_ASSUM(fun th -> ASSUME_TAC(CONJ th wf))) MP_TAC) THEN
  W(fun (asl,w) -> let v = lhand(lhand w) in SPEC_TAC(v,v)) THEN
  SUBGOAL_THEN
   `(\p x. if x IN IMAGE (local_at (k:A ring) p) Uk
           then Cx(&1) else Cx(&0)) u =
    (\x. Cx(&1) * cbd_regular_iwahori k u 0 x)`
  MP_TAC THENL
   [CONV_TAC(LAND_CONV BETA_CONV) THEN
    MATCH_MP_TAC CM2B_IWAHORI_UNIT_COMPONENT THEN
    FIRST_ASSUM(fun th -> let ths = CONJUNCTS th in
      let lb = CONJUNCTS(MATCH_MP CMPN_LEVELS_BASICS
                 (CONJ (el 0 ths) (el 7 ths)))
      and lv = CONJUNCTS(GEN_REWRITE_RULE I [cbd_comparison_levels]
                 (el 7 ths)) in
      REWRITE_TAC[el 0 lb; el 3 lb; el 4 lb; el 5 lv]);
    ALL_TAC] THEN
  POP_ASSUM(fun th -> DISCH_THEN(fun eq2 ->
    let ths = CONJUNCTS th in
    let nc = MATCH_MP CMPN_NORM_CHARACTER (end_itlist CONJ
      [el 0 ths; el 3 ths; el 4 ths; el 18 ths]) in
    let tl e = [e;
                CONJUNCT1(GEN_REWRITE_RULE I [cbd_measure_data] (el 1 ths));
                CONJUNCT1 nc; CONJUNCT2 nc] in
    MP_TAC(cmpn_spec1(MATCH_MP CMPN_COMPANION_COMMUTE_LOWER (end_itlist CONJ
      (cmpn_comp_list ths @ tl (el 16 ths))))) THEN
    MP_TAC(cmpn_spec1(MATCH_MP CMPN_COMPANION_COMMUTE_LOWER (end_itlist CONJ
      (CONJUNCTS(cmpn_comp2 ths) @ tl eq2)))))) THEN
  SIMP_TAC[]);;

(* ========================================================================= *)
(* The classes over l. Every class carries one block (number m, points lam,  *)
(* coefficients x) that gives the twisted traces of the family at w0: a      *)
(* class that the twist keeps by CMPN_UPPER_CLASS, any other class with      *)
(* m = 0 (CMP_UPPER_UNSTABLE: all its twisted traces are 0).                 *)
(* ========================================================================= *)

let CMPN_UPPER_FAMILY = prove
 (`?kb. !(k:A ring) (l:B ring) h sg u s Uk Ul
         alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md
         M a s1 pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
         pa2 pf2 fa2 ff2 ph2' fe2 w0.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_measure_data k alphak betak s0k nuzk omegak /\
     cbd_measure_data l alphal betal s0l nuzl omegal /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph1 /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
       ph1 f1 ph1' fe1 /\
     (!p. p IN s1
          ==> are_matching_local (k,l) h p sg
                (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
     (!Q. Q IN prime_fibre (k,l) h u
          ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
     fs1 u =
     (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
             (extension_degree (k,l) h - 1)) *
          cbd_regular_iwahori k u 0 x) /\
     cbd_lower_companion (k,l) h sg a s1 pa2 pf2
       (\Q x. if x IN IMAGE (local_at l Q) Ul
              then Cx(&1) else Cx(&0))
       fa2 ff2
       (\p x. if x IN IMAGE (local_at k p) Uk
              then Cx(&1) else Cx(&0))
       (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2)
       ph2' fe2 /\
     w0 IN prime_fibre (k,l) h u
     ==> !W. W IN cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h s)
                    (cbd_ktypes l)
             ==> ?(m:num) lam x.
                   (!n fn.
                       cbd_test_fn l (cbd_ktypes l) Ul
                         (cbd_primes_above (k,l) h s1) fn /\
                       (!tb v.
                           v IN cbd_class_space l s0l xil Ul
                                  (cbd_primes_above (k,l) h s)
                                  (cbd_ktypes l) tb
                           ==> conv_op l fn v =
                               ITER n (cbd_iwahori_u l w0)
                                      (conv_op l ph1' v))
                       ==> twisted_conv_trace_on l
                           (group_inv (galois_group (k:A ring,l:B ring) h) sg)
                             W (cbd_convolution l fn ph2') =
                           vsum {j | j < m} (\j. x j * lam j pow n)) /\
                   (!j. j < m
                        ==> &1 / &4 * norm(xil(uniformizer_idele l w0)) <
                            norm(lam j) pow 2 /\
                            norm(lam j) pow 2 <=
                            &(ideal_norm (ring_of_integers k) u) pow 2 *
                            norm(xil(uniformizer_idele l w0)) /\
                            (norm(lam j) pow 2 =
                             &(ideal_norm (ring_of_integers k) u) *
                             norm(xil(uniformizer_idele l w0)) \/
                             real(lam j pow 2 /
                                  xil(uniformizer_idele l w0)) /\
                             &0 <= Re(lam j pow 2 /
                                      xil(uniformizer_idele l w0)))) /\
                   sum {j | j < m} (\j. norm(x j)) <=
                   abs kb *
                   (norm(conv_trace_on l W
                          (cbd_convolution l (spectrum_flat l md ph1')
                                           ph1')) +
                    norm(conv_trace_on l W
                          (cbd_convolution l (spectrum_flat l md ph2')
                                           ph2')))`,
  X_CHOOSE_THEN `kb:real` (LABEL_TAC "uc") CMPN_UPPER_CLASS THEN
  EXISTS_TAC `kb:real` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let pf = CONJUNCTS(MATCH_MP CMPN_PAIR_FACTS (cmpn_comp12 ths)) in
    MAP_EVERY ASSUME_TAC (fst(chop_list 9 ths)) THEN
    ASSUME_TAC(el 18 ths) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list 10 pf)) THEN
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [cbd_measure_data]
                (el 2 ths))) THEN
    LABEL_TAC "cm" (MATCH_MP CMPN_COMMUTE_UPPER_PAIRS
      (end_itlist CONJ (fst(chop_list 18 ths))))) THEN
  X_GEN_TAC
   `W:((((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
       ->complex)->bool` THEN
  DISCH_THEN(fun win -> ASSUME_TAC win THEN MP_TAC win) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [cbd_classes] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "weq" (el 1 ths) THEN
    LABEL_TAC "nz" (el 2 ths))) THEN
  ASM_CASES_TAC
   `!v. v IN (W:((((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                 ->complex)->bool)
        ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l
                        (group_inv (galois_group (k:A ring,l:B ring) h) sg) x)
                 else Cx(&0)) IN W` THENL
   [USE_THEN "weq" (fun weq -> let tb = rand(rand(concl weq)) in
      SUBST_ALL_TAC weq THEN
      W(fun gl -> let fv = cmpn_fv gl in
        USE_THEN "uc" (MP_TAC o SPECL
         [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "Uk"; fv "Ul";
          fv "alphal"; fv "betal"; fv "s0l"; fv "xil"; fv "md";
          `cbd_primes_above (k:A ring,l:B ring) h s1`; tb; fv "w0";
          fv "ph1'"; fv "ph2'"]))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
      DISCH_THEN(fun th ->
        USE_THEN "cm" (fun cm -> REWRITE_TAC[MATCH_MP cm th]));
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tr")
     (fun th -> REWRITE_TAC[th])) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "tr" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`0`; `(\j. Cx(&0)):num->complex`; `(\j. Cx(&0)):num->complex`] THEN
  REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; SUM_CLAUSES; COMPLEX_VEC_0] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "l"; fv "xil"; fv "Ul";
        `cbd_primes_above (k:A ring,l:B ring) h s1`; fv "fn"; fv "ph2'"]
       STF_CONVOLUTION)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    W(fun gl -> let fv = cmpn_fv gl in
      MP_TAC(ISPECL
       [fv "k"; fv "l"; fv "h"; fv "sg"; fv "u"; fv "s"; fv "Uk"; fv "Ul";
        fv "alphal"; fv "betal"; fv "s0l"; fv "xil"; fv "md"; fv "W";
        `cbd_primes_above (k:A ring,l:B ring) h s1`;
        `cbd_convolution (l:B ring) fn ph2'`] CMP_UPPER_UNSTABLE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[NORM_POS_LE]]);;

(* ========================================================================= *)
(* The classes over k of the norm characters. Every class carries one block  *)
(* that gives the traces of the family at u (CMPN_LOWER_CLASS); the central  *)
(* value of the norm character at u is the one of xil at w0                  *)
(* (CMP_CENTRAL_VALUE), so the points are located as over l.                 *)
(* ========================================================================= *)

let CMPN_LOWER_FAMILY = prove
 (`?kb. !(k:A ring) (l:B ring) h sg u s Uk Ul
         alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md
         M a s1 pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
         pa2 pf2 fa2 ff2 ph2' fe2 w0.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_measure_data k alphak betak s0k nuzk omegak /\
     cbd_measure_data l alphal betal s0l nuzl omegal /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph1 /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
       ph1 f1 ph1' fe1 /\
     (!p. p IN s1
          ==> are_matching_local (k,l) h p sg
                (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
     (!Q. Q IN prime_fibre (k,l) h u
          ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
     fs1 u =
     (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
             (extension_degree (k,l) h - 1)) *
          cbd_regular_iwahori k u 0 x) /\
     cbd_lower_companion (k,l) h sg a s1 pa2 pf2
       (\Q x. if x IN IMAGE (local_at l Q) Ul
              then Cx(&1) else Cx(&0))
       fa2 ff2
       (\p x. if x IN IMAGE (local_at k p) Uk
              then Cx(&1) else Cx(&0))
       (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2)
       ph2' fe2 /\
     w0 IN prime_fibre (k,l) h u
     ==> !xc W.
             xc IN cbd_norm_characters (k,l) h xil /\
             W IN cbd_classes k s0k xc Uk s (cbd_ktypes k)
             ==> ?(m:num) lam x.
                   (!n fn.
                       cbd_test_fn k (cbd_ktypes k) Uk s1 fn /\
                       (!tb v.
                           v IN cbd_class_space k s0k xc Uk s
                                  (cbd_ktypes k) tb
                           ==> conv_op k fn v =
                               ITER n (cbd_iwahori_u k u)
                                      (conv_op k fe1 v))
                       ==> conv_trace_on k W (cbd_convolution k fn fe2) =
                           vsum {j | j < m} (\j. x j * lam j pow n)) /\
                   (!j. j < m
                        ==> &1 / &4 * norm(xil(uniformizer_idele l w0)) <
                            norm(lam j) pow 2 /\
                            norm(lam j) pow 2 <=
                            &(ideal_norm (ring_of_integers k) u) pow 2 *
                            norm(xil(uniformizer_idele l w0)) /\
                            (norm(lam j) pow 2 =
                             &(ideal_norm (ring_of_integers k) u) *
                             norm(xil(uniformizer_idele l w0)) \/
                             real(lam j pow 2 /
                                  xil(uniformizer_idele l w0)) /\
                             &0 <= Re(lam j pow 2 /
                                      xil(uniformizer_idele l w0)))) /\
                   sum {j | j < m} (\j. norm(x j)) <=
                   abs kb *
                   (norm(conv_trace_on k W
                          (cbd_convolution k (spectrum_flat k md fe1)
                                           fe1)) +
                    norm(conv_trace_on k W
                          (cbd_convolution k (spectrum_flat k md fe2)
                                           fe2)))`,
  X_CHOOSE_THEN `kb:real` (LABEL_TAC "lc") CMPN_LOWER_CLASS THEN
  EXISTS_TAC `kb:real` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let pf = CONJUNCTS(MATCH_MP CMPN_PAIR_FACTS (cmpn_comp12 ths))
    and lv = CONJUNCTS(GEN_REWRITE_RULE I [cbd_comparison_levels]
               (el 7 ths)) in
    MAP_EVERY ASSUME_TAC (fst(chop_list 9 ths)) THEN
    ASSUME_TAC(el 18 ths) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list 10 pf)) THEN
    ASSUME_TAC(el 3 lv) THEN ASSUME_TAC(el 5 lv) THEN
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [cbd_measure_data]
                (el 1 ths))) THEN
    LABEL_TAC "cm" (MATCH_MP CMPN_COMMUTE_LOWER_PAIRS
      (end_itlist CONJ (fst(chop_list 18 ths))))) THEN
  MAP_EVERY X_GEN_TAC
   [`xc:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex`;
    `W:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
        ->complex)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun win -> ASSUME_TAC win THEN MP_TAC win)) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [cbd_classes] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "weq" (el 1 ths) THEN
    LABEL_TAC "nz" (el 2 ths))) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL (map fv ["k"; "l"; "h"; "sg"; "xil"; "md"; "xc"])
      CMPN_NORM_CHARACTER)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     (map fv ["k"; "l"; "h"; "sg"; "u"; "s"; "Uk"; "Ul"; "alphak"; "betak";
              "s0k"; "xil"; "md"; "xc"; "w0"]) CMP_CENTRAL_VALUE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    W(fun gl -> EXISTS_TAC (cmpn_fv gl "W")) THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT1)] THEN
  USE_THEN "weq" (fun weq -> let tb = rand(rand(concl weq)) in
    SUBST_ALL_TAC weq THEN
    W(fun gl -> let fv = cmpn_fv gl in
      USE_THEN "lc" (MP_TAC o SPECL
       [fv "k"; fv "alphak"; fv "betak"; fv "s0k"; fv "xc"; fv "md";
        fv "Uk"; fv "s"; fv "s1"; tb; fv "u"; fv "fe1"; fv "fe2"]))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN
    DISCH_THEN(fun vin -> USE_THEN "cm" (fun cm -> FIRST_ASSUM(fun xin ->
      REWRITE_TAC[MATCH_MP cm (CONJ xin vin)])));
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tr")
   (fun th -> REWRITE_TAC[th])) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "tr" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* There is a prime above u (the fibre has as many elements as the degree,   *)
(* a prime number), and the central value of xil at a prime above u is not   *)
(* 0 (a Hecke character has unit values on the ideles).                      *)

let CMPN_FIBRE_NONEMPTY = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul
     ==> ?w0. w0 IN prime_fibre (k,l) h u`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_cyclic_extension; cbd_comparison_levels] THEN
  STRIP_TAC THEN REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `prime_fibre (k:A ring,l:B ring) h u HAS_SIZE
    extension_degree (k,l) h` THEN
  ASM_REWRITE_TAC[HAS_SIZE; CARD_CLAUSES; FINITE_EMPTY] THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC `prime(extension_degree (k:A ring,l:B ring) h)` THEN
    REWRITE_TAC[SYM th; PRIME_0]));;

let CMPN_CENTRAL_NONZERO = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul xil w.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     hecke_character l xil /\ w IN prime_fibre (k,l) h u
     ==> ~(xil(uniformizer_idele l w) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let lb = CONJUNCTS(MATCH_MP CMPN_LEVELS_BASICS
               (CONJ (el 0 ths) (el 1 ths))) in
    let fw = CONJUNCTS(MATCH_MP (last lb) (el 3 ths)) in
    MP_TAC(CONJUNCT1(MATCH_MP UNIFORMIZER_IDELE_VALUATION
      (end_itlist CONJ [el 1 lb; el 0 fw; el 1 fw]))) THEN
    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [hecke_character] (el 2 ths)))) THEN
  REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `uniformizer_idele (l:B ring) w` o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> (p ==> q) ==> p ==> r`) THEN
  SPEC_TAC(`(xil:(((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)#(num->B->bool)->bool))->complex)
            (uniformizer_idele l w)`,`z:complex`) THEN
  GEN_TAC THEN REWRITE_TAC[ring_unit; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; CX_INJ] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* CMP_SEP_N: the separation in n.                                           *)
(* ========================================================================= *)

let CMP_SEP_N = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul
    alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md.
      cbd_cyclic_extension (k,l) h sg /\
      cbd_measure_data k alphak betak s0k nuzk omegak /\
      cbd_measure_data l alphal betal s0l nuzl omegal /\
      hecke_character l xil /\ has_modulus l xil md /\
      (!z. ring_unit (adele_ring l) z
           ==> xil(adele_transport (l,l) sg z) = xil z) /\
      real_infinite_places l = {} /\
      cbd_comparison_levels (k,l) h sg u s Uk Ul /\
      cbd_arch_kind (k,l) h
      ==> !c0. ~(c0 = Cx(&0)) /\
               (!s1 a a' ph1 ph2 f1 f2.
                 s SUBSET s1 /\
                 cbd_test_fn_above (k,l) h (cbd_ktypes l) Ul s1 ph1 /\
                 cbd_test_fn_above (k,l) h (cbd_ktypes l) Ul s1 ph2 /\
                 cbd_test_fn k (cbd_ktypes k) Uk s1 f1 /\
                 cbd_test_fn k (cbd_ktypes k) Uk s1 f2 /\
                 cbd_annihilated l a md ph1 /\ cbd_annihilated l a md ph2 /\
                 cbd_annihilated k a' md f1 /\ cbd_annihilated k a' md f2 /\
                 cbd_matching (k,l) h sg (cbd_ktypes k) (cbd_ktypes l) Uk Ul
                   s1 (cbd_convolution l ph1 ph2) (cbd_convolution k f1 f2) /\
                 cbd_twisted_elliptic_only (k,l) h sg
                   (cbd_convolution l ph1 ph2) /\
                 cbd_elliptic_only k (cbd_convolution k f1 f2)
                 ==> family_sum
                       (cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h s)
                                    (cbd_ktypes l))
                       (\W. twisted_conv_trace_on l
                              (group_inv (galois_group (k,l) h) sg) W
                              (cbd_convolution l ph1 ph2)) =
                     c0 * vsum (cbd_norm_characters (k,l) h xil)
                           (\xi. family_sum
                                   (cbd_classes k s0k xi Uk s (cbd_ktypes k))
                                   (\W. conv_trace_on k W
                                          (cbd_convolution k f1 f2))))
               ==> ?c1. ~(c1 = Cx(&0)) /\
                        (!M a s1 pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
                 pa2 pf2 fa2 ff2 ph2' fe2.
                 cbd_annihilator_pair (k,l) h s Uk Ul M a /\
                 s SUBSET s1 /\
                 cbd_pure_test_fn l (cbd_ktypes l) Ul
                   (cbd_primes_above (k,l) h s1) ph1 /\
                 cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
                 cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
                   ph1 f1 ph1' fe1 /\
                 (!p. p IN s1
                      ==> are_matching_local (k,l) h p sg
                            (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
                 (!Q. Q IN prime_fibre (k,l) h u
                      ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
                 fs1 u =
                 (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
                         (extension_degree (k,l) h - 1)) *
                      cbd_regular_iwahori k u 0 x) /\
                 cbd_lower_companion (k,l) h sg a s1 pa2 pf2
                   (\Q x. if x IN IMAGE (local_at l Q) Ul
                          then Cx(&1) else Cx(&0))
                   fa2 ff2
                   (\p x. if x IN IMAGE (local_at k p) Uk
                          then Cx(&1) else Cx(&0))
                   (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2)
                   ph2' fe2
                 ==> family_summable
                       (cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h s)
                                    (cbd_ktypes l))
                       (\W. twisted_conv_trace_on l
                              (group_inv (galois_group (k,l) h) sg) W
                              (cbd_convolution l ph1' ph2')) /\
                     (!xi. xi IN cbd_norm_characters (k,l) h xil
                           ==> family_summable
                                 (cbd_classes k s0k xi Uk s (cbd_ktypes k))
                                 (\W. conv_trace_on k W
                                        (cbd_convolution k fe1 fe2))) /\
                     family_sum
                       (cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h s)
                                    (cbd_ktypes l))
                       (\W. twisted_conv_trace_on l
                              (group_inv (galois_group (k,l) h) sg) W
                              (cbd_convolution l ph1' ph2')) =
                     c1 * vsum (cbd_norm_characters (k,l) h xil)
                           (\xi. family_sum
                                   (cbd_classes k s0k xi Uk s (cbd_ktypes k))
                                   (\W. conv_trace_on k W
                                          (cbd_convolution k fe1 fe2))))`,
  X_CHOOSE_THEN `kbu:real` (LABEL_TAC "uf") CMPN_UPPER_FAMILY THEN
  X_CHOOSE_THEN `kbl:real` (LABEL_TAC "lf") CMPN_LOWER_FAMILY THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "top") THEN
  USE_THEN "top" (fun top ->
    X_CHOOSE_THEN `rho:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "star"))
     (MATCH_MP CMP_FAMILY_STAR top)) THEN
  X_GEN_TAC `c0:complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hyp")) THEN
  EXISTS_TAC `c0 * rho:complex` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[COMPLEX_ENTIRE]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "pair") THEN
  USE_THEN "top" (fun top -> let ts = CONJUNCTS top in
    X_CHOOSE_THEN `w0:B->bool` (LABEL_TAC "w0")
     (MATCH_MP CMPN_FIBRE_NONEMPTY (CONJ (el 0 ts) (el 7 ts)))) THEN
  USE_THEN "top" (fun top -> USE_THEN "pair" (fun pair ->
   USE_THEN "w0" (fun w0 ->
    let ths = CONJUNCTS top @ CONJUNCTS pair in
    let all19 = end_itlist CONJ (ths @ [w0]) in
    let pf = CONJUNCTS(MATCH_MP CMPN_PAIR_FACTS (cmpn_comp12 ths)) in
    let ms = CONJUNCTS(MATCH_MP CMPN_MASS_SUMMABLE (end_itlist CONJ ths)) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 3 ths; el 4 ths; el 7 ths] THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list 10 pf)) THEN
    MAP_EVERY ASSUME_TAC ms THEN
    ASSUME_TAC(MATCH_MP ORB_FINITE_XI (CONJ (el 0 ths) (el 3 ths))) THEN
    USE_THEN "uf" (fun uf -> LABEL_TAC "ud0" (MATCH_MP uf all19)) THEN
    USE_THEN "lf" (fun lf -> LABEL_TAC "ld0" (MATCH_MP lf all19)) THEN
    USE_THEN "hyp" (fun hyp -> USE_THEN "star" (fun star ->
      X_CHOOSE_THEN `n0:num` (LABEL_TAC "fam")
       (MATCH_MP (MATCH_MP star hyp)
         (end_itlist CONJ (CONJUNCTS pair @ [w0]))))) THEN
    LABEL_TAC "ex" (MATCH_MP CMP_FAMILY_EXISTS (end_itlist CONJ
      (map (fun i -> el i ths) [0; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16] @
       [w0]))) THEN
    LABEL_TAC "all" all19))) THEN
  USE_THEN "ud0" (fun th ->
    X_CHOOSE_THEN
     `m1:(((((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
           ->complex)->bool)->num`
    (X_CHOOSE_THEN
     `l1:(((((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
           ->complex)->bool)->num->complex`
    (X_CHOOSE_THEN
     `x1:(((((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
           ->complex)->bool)->num->complex`
    (LABEL_TAC "ud")))
    (REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] th)) THEN
  USE_THEN "ld0" (fun th ->
    X_CHOOSE_THEN
     `m2:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)->
         (((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
           ->complex)->bool)->num`
    (X_CHOOSE_THEN
     `l2:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)->
         (((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
           ->complex)->bool)->num->complex`
    (X_CHOOSE_THEN
     `x2:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)->
         (((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
           ->complex)->bool)->num->complex`
    (LABEL_TAC "ld")))
    (REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] th)) THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [`cbd_classes (l:B ring) s0l xil Ul
         (cbd_primes_above (k:A ring,l) h s) (cbd_ktypes l)`;
      `\W. conv_trace_on (l:B ring) W
             (cbd_convolution l (spectrum_flat l md ph1') ph1')`;
      `\W. conv_trace_on (l:B ring) W
             (cbd_convolution l (spectrum_flat l md ph2') ph2')`;
      `\W:((((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
           ->complex)->bool.
          sum {j:num | j < m1 W} (\j. norm(x1 W j:complex))`;
      fv "kbu"] CMPN_MASS_BOUNDED)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_THEN(fun ain -> USE_THEN "ud" (fun ud ->
      ACCEPT_TAC(el 2 (CONJUNCTS(MATCH_MP ud ain)))));
    DISCH_THEN(X_CHOOSE_THEN `b1:real` (LABEL_TAC "mass1"))] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [`cbd_norm_characters (k:A ring,l:B ring) h xil`;
      `\xc. cbd_classes (k:A ring) s0k xc Uk s (cbd_ktypes k)`;
      `\(xc:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex) W.
          conv_trace_on (k:A ring) W
            (cbd_convolution k (spectrum_flat k md fe1) fe1)`;
      `\(xc:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex) W.
          conv_trace_on (k:A ring) W
            (cbd_convolution k (spectrum_flat k md fe2) fe2)`;
      `\p:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)#
          (((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
            ->complex)->bool).
          sum {j:num | j < m2 (FST p) (SND p)}
              (\j. norm(x2 (FST p) (SND p) j:complex))`;
      fv "kbl"] CMPN_MASS_BOUNDED_SIGMA)) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "ld" (fun ld ->
      ACCEPT_TAC(el 2 (CONJUNCTS(MATCH_MP ld th)))));
    DISCH_THEN(X_CHOOSE_THEN `b2:real` (LABEL_TAC "mass2"))] THEN
  W(fun gl -> let fv = cmpn_fv gl in
    MP_TAC(ISPECL
     [`cbd_classes (l:B ring) s0l xil Ul
         (cbd_primes_above (k:A ring,l) h s) (cbd_ktypes l)`;
      fv "m1"; fv "l1"; fv "x1";
      `cbd_norm_characters (k:A ring,l:B ring) h xil`;
      `\xc. cbd_classes (k:A ring) s0k xc Uk s (cbd_ktypes k)`;
      `\p:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)#
          (((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
            ->complex)->bool).
          (m2 (FST p) (SND p):num)`;
      `\p:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)#
          (((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
            ->complex)->bool).
          (l2 (FST p) (SND p):num->complex)`;
      `\p:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)#
          (((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
            ->complex)->bool).
          (x2 (FST p) (SND p):num->complex)`;
      `(xil:(((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))->complex)
       (uniformizer_idele l w0)`;
      `&(ideal_norm (ring_of_integers (k:A ring)) u)`;
      fv "n0"; fv "b1"; fv "b2"; `c0 * rho:complex`;
      `\W. twisted_conv_trace_on (l:B ring)
            (group_inv (galois_group (k:A ring,l:B ring) h) sg)
             W (cbd_convolution l ph1' ph2')`;
      `\(xc:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex) W.
          conv_trace_on (k:A ring) W (cbd_convolution k fe1 fe2)`]
     CMPN_SEP_ABSTRACT)) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "all" (fun all -> let ths = CONJUNCTS all in
        ACCEPT_TAC(MATCH_MP CMPN_CENTRAL_NONZERO
          (end_itlist CONJ [el 0 ths; el 7 ths; el 3 ths; el 18 ths])));
      REWRITE_TAC[REAL_POS];
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "ud" (fun ud ->
        ACCEPT_TAC(MATCH_MP (el 1 (CONJUNCTS(MATCH_MP ud (CONJUNCT1 th))))
                            (CONJUNCT2 th))));
      REPEAT GEN_TAC THEN
      DISCH_THEN(fun th -> let cs = CONJUNCTS th in
        USE_THEN "ld" (fun ld ->
          ACCEPT_TAC(MATCH_MP
            (el 1 (CONJUNCTS(MATCH_MP ld (CONJ (el 0 cs) (el 1 cs)))))
            (el 2 cs))));
      USE_THEN "mass1" ACCEPT_TAC;
      USE_THEN "mass2" ACCEPT_TAC;
      GEN_TAC THEN
      DISCH_THEN(fun ain -> USE_THEN "ud" (fun ud ->
        MATCH_MP_TAC(el 0 (CONJUNCTS(MATCH_MP ud ain))))) THEN
      ASM_REWRITE_TAC[ITER];
      REPEAT GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "ld" (fun ld ->
        MATCH_MP_TAC(el 0 (CONJUNCTS(MATCH_MP ld th))))) THEN
      ASM_REWRITE_TAC[ITER];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      USE_THEN "ex" (fun ex ->
        REPEAT_TCL CHOOSE_THEN (LABEL_TAC "mem") (SPEC `n:num` ex)) THEN
      USE_THEN "all" (fun all -> USE_THEN "mem" (fun mem ->
        let ms = CONJUNCTS mem in
        let mf = CONJUNCTS(MATCH_MP CMPN_MEMBER (end_itlist CONJ
                   (CONJUNCTS all @ [el 0 ms; el 1 ms; el 2 ms]))) in
        MAP_EVERY ASSUME_TAC [el 0 mf; el 1 mf] THEN
        LABEL_TAC "mk" (el 2 mf) THEN LABEL_TAC "ml" (el 3 mf))) THEN
      EXISTS_TAC
       `\W. twisted_conv_trace_on (l:B ring)
              (group_inv (galois_group (k:A ring,l:B ring) h) sg)
               W (cbd_convolution l phn' ph2')` THEN
      EXISTS_TAC
       `\(xc:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex) W.
            conv_trace_on (k:A ring) W (cbd_convolution k fen fe2)` THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN
        DISCH_THEN(fun ain -> USE_THEN "ud" (fun ud ->
          MATCH_MP_TAC(el 0 (CONJUNCTS(MATCH_MP ud ain))))) THEN
        ASM_REWRITE_TAC[];
        REPEAT GEN_TAC THEN
        DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
          USE_THEN "ld" (fun ld ->
            MATCH_MP_TAC(el 0 (CONJUNCTS(MATCH_MP ld th))))) THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        USE_THEN "mk" MATCH_MP_TAC THEN
        W(fun gl -> let fv = cmpn_fv gl in
          MAP_EVERY EXISTS_TAC [fv "y"; fv "tb"]) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
        USE_THEN "fam" (fun fam -> USE_THEN "mem" (fun mem ->
          FIRST_ASSUM(fun nlt -> let ms = CONJUNCTS mem in
            ACCEPT_TAC(MATCH_MP fam (end_itlist CONJ
              [nlt; el 0 ms; el 1 ms; el 2 ms])))))]];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_cmp_sep_n_saved_interface;;
type_invention_error := cbd_cmp_sep_n_saved_tie;;
