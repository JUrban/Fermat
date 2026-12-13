(* ========================================================================= *)
(* Langlands-Tunnell, cyclic base change for GL2 by a cuspidal simple trace  *)
(* formula, the comparison of the two trace formulas: the regular family at  *)
(* the Iwahori prime and the operators of the Iwahori Hecke algebra on a     *)
(* class space.                                                              *)
(*                                                                           *)
(* PART 1, GENERAL STATEMENTS.                                               *)
(*   SUM_CAUCHY_SCHWARZ_SQRT, EXPONENTIAL_SUMS_VSUM; IPS_LINEAR_ITER,        *)
(*   IPS_SUBSPACE_MODULE, IPS_MODULE_TRACE_EQ, _CMUL, _SYM, _TRIVIAL,        *)
(*   _ADJOINT_SQUARES, IPS_EIGENVECTORS_ORTHOGONAL,                          *)
(*   IPS_JOINT_EIGENSPACE_BASIS, _LINEAR, _TRACE, _FIBRE;                    *)
(*   MEASURE_INTEGRABLE_POLARIZATION, IPS_SPACE_WEIGHTED_PAIRING; the        *)
(*   operators                                                               *)
(*   of an Iwahori Hecke algebra on a finite dimensional inner product       *)
(*   space, IPS_IWAHORI_HECKE_CENTRAL_*, _OM_ADJOINT, _QUADRATIC,            *)
(*   _EIGENVECTOR, _BLOCK_TRACES, _BLOCK_EIGENVALUE, _BLOCK, _FAMILY,        *)
(*   _TERM_BOUNDS, and the main abstract theorem                             *)
(*   IPS_IWAHORI_HECKE_TRACE_EXPANSION: for commuting copies (sf i, omf i),  *)
(*   i < d, of the algebra (sf i symmetric, omf i an isometry up to norm     *)
(*   ce), rotated by an isometry jr, and operators b1, b2 with adjoints that *)
(*   commute with them, the trace of U^n b1 b2 jr, U = sf 0 o omf 0, is a    *)
(*   finite sum of exponentials x j * lam j pow n; the points are            *)
(*   eigenvalues of U or square roots of ce, q^2 ce, and the sum of the      *)
(*   norms of the coefficients is at most 2 times the product of the         *)
(*   Hilbert-Schmidt norms of b1 and b2.                                     *)
(* PART 2. CMPR_CLASS_IPS_SPACE: a class space with the pairing of the cusp  *)
(*   spectrum is an inner product space (from STF_CLASS_POSITIVE and         *)
(*   GPS_CLASS_SUBSPACE alone); CMPR_IWAHORI_CLASS_OPERATORS; the statement  *)
(*   CMP_IWAHORI_TRACE_EXPANSION of the interface (constant K = 2).          *)
(* PART 3. The regular family: CMP_REGULAR_IWAHORI_UNIT, CMP_FAMILY_EXISTS,  *)
(*   CMP_FAMILY_ITER of the interface (CMP_FAMILY_STAR is in                 *)
(*   FLT/cbd_cmp_family_star.ml).                                            *)
(* COPIES of lemmas of other files, in a form of their own: CMPR_LINEAR_VSUM *)
(* (a case of IPS_LINEAR_VSUM of FLT/cbd_hs_compact.ml),                     *)
(* CMPR_PRIME_FIBRE_DISJOINT (a local lemma of FLT/twistedcutshift.ml),      *)
(* CMPR_CLASS_MEMBER_CONTINUOUS (a clause of STF_CLASS_SPACE_MEMBER of       *)
(* FLT/cbd_stf_testfn.ml).                                                   *)
(* The file uses CR_ARCH_PARTNER (FLT/cbd_real_partner.ml);                  *)
(* STF_PURE_REPLACE_LEVEL, STF_CONV_OP_VSUM (FLT/cbd_stf_testfn.ml);         *)
(* CMP_LOWER_EXISTS, CMP_ANN_PRIMES_OUTSIDE, CMP_LOWER_TERMS and 3 of its    *)
(* lemmas (FLT/cbd_cmp_lower.ml); LP_PARTNER_UNIQUE                          *)
(* (FLT/cbd_lp_unique.ml); REG_IWAHORI_OPERATORS, REG_IWAHORI_EIGENVALUES    *)
(* (FLT/cbd_reg_eigen.ml); LS_REGULAR_PAIR (FLT/cbd_split_corollaries.ml);   *)
(* LS_K3 (FLT/cbd_split_k3_join.ml); STF_STABLE (FLT/cbd_stf_action.ml);     *)
(* STF_CLASS_POSITIVE (FLT/cbd_stf_operator.ml); GPS_CLASS_SUBSPACE          *)
(* (FLT/cbd_gps_class.ml).                                                   *)
(* ========================================================================= *)

let cbd_cmp_regular_saved_tie = !type_invention_error;;
(* The definitions of FLT/cbd_defs.ml. Then the algebra of                   *)
(* endomorphisms of a module and the inner product spaces of the files on    *)
(* Hilbert spaces.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Library/endomorphism_algebras.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_inner.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_findim.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_compact.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_kernel.ml";;
type_invention_error := false;;
needs "FLT/localgl2iwahori.ml";;
(* The lower companion.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_cmp_lower.ml";;
(* Test functions, unit factorizations, levels and their local groups.       *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* The designated partner at the place C over R.                             *)
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
(* STF_STABLE.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_stf_action.ml";;
(* LS_REGULAR_PAIR.                                                          *)
type_invention_error := false;;
needs "FLT/cbd_split_corollaries.ml";;
(* LS_K3.                                                                    *)
type_invention_error := false;;
needs "FLT/cbd_split_k3_join.ml";;
(* LP_PARTNER_UNIQUE.                                                        *)
type_invention_error := false;;
needs "FLT/cbd_lp_unique.ml";;
(* GPS_CLASS_SUBSPACE.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* REG_IWAHORI_OPERATORS, REG_IWAHORI_EIGENVALUES.                           *)
type_invention_error := false;;
needs "FLT/cbd_reg_eigen.ml";;
(* STF_CLASS_POSITIVE.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_stf_operator.ml";;
type_invention_error := true;;

let cbd_cmp_regular_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The free variable of a goal with a given name; terms for SPECL and        *)
(* EXISTS_TAC given by such names (the variables of the statements have      *)
(* long types), or as they stand.                                            *)

let cmpr_fv ((asl,w):goal) (name:string) : term =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("cmpr_fv: no free variable "^name);;

let cmpr_v (name:string) : goal -> term = fun gl -> cmpr_fv gl name;;

let cmpr_t (tm:term) : goal -> term = fun gl -> tm;;

(* SPECL (ISPECL) of a theorem at such terms, passed to a theorem tactic     *)

let CMPR_SPEC_TAC (args:(goal->term) list) (th:thm) (ttac:thm_tactic)
    : tactic =
  fun gl -> ttac (SPECL (map (fun f -> f gl) args) th) gl;;

let CMPR_ISPEC_TAC (args:(goal->term) list) (th:thm) (ttac:thm_tactic)
    : tactic =
  fun gl -> ttac (ISPECL (map (fun f -> f gl) args) th) gl;;

(* EXISTS_TAC with the free variable of that name *)

let CMPR_EXISTS_TAC (name:string) : tactic =
  fun gl -> EXISTS_TAC (cmpr_fv gl name) gl;;

(* X_GEN_TAC with a new name for the bound variable *)

let CMPR_X_GEN_TAC (name:string) : tactic =
  fun (asl,w) ->
    let x,_ = dest_forall w in
    X_GEN_TAC (mk_var(name,type_of x)) (asl,w);;


(* ASM_SIMP_TAC with conditions of conditional rewrites solved to depth 12   *)
(* (SIMP_TAC stops at depth 3: not enough for the membership conditions of   *)
(* nested operators); membership in a subspace by the closure assumptions.   *)

let CMPR_DEEP_SIMP_TAC (thl:thm list) : tactic =
  ASSUM_LIST(fun asl ->
    CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 12
               (asl @ thl)));;
(* ========================================================================= *)
(* PART 1. General lemmas (no notion of FLT/cbd_defs.ml).                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Cauchy-Schwarz inequality for finite sums of reals, with square       *)
(* roots. The squared                                                        *)
(* form is SUM_CAUCHY_SCHWARZ of Autoformalization/carleson.ml, which is not *)
(* under this file; the proof is that of the double sum of squares.          *)
(* ------------------------------------------------------------------------- *)

let SUM_CAUCHY_SCHWARZ_SQRT = prove
 (`!(k:K->bool) (f:K->real) (h:K->real).
        FINITE k
        ==> sum k (\i. f i * h i) <=
            sqrt(sum k (\i. f i pow 2)) * sqrt(sum k (\i. h i pow 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SQRT_MUL] THEN
  MATCH_MP_TAC REAL_LE_RSQRT THEN
  SUBGOAL_THEN
   `&0 <= sum k (\i:K. sum k (\j. ((f:K->real) i * h j - f j * h i) pow 2))`
  MP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUM_POS_LE THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_RING
   `(a * b - c * d:real) pow 2 =
    a pow 2 * b pow 2 - &2 * (a * d) * (c * b) + c pow 2 * d pow 2`] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_SUB; SUM_LMUL; SUM_RMUL] THEN
  ABBREV_TAC `sa = sum k (\i. (f:K->real) i pow 2)` THEN
  ABBREV_TAC `sb = sum k (\i. (h:K->real) i pow 2)` THEN
  ABBREV_TAC `sc = sum k (\i. (f:K->real) i * h i)` THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finite sums of sequences of the form c1 * l1 pow n + c2 * l2 pow n are    *)
(* exponential sums indexed by an initial segment of the numbers; the        *)
(* points keep a property P and the coefficients their bound.                *)
(* ------------------------------------------------------------------------- *)

let EXPONENTIAL_SUMS_VSUM = prove
 (`!(P:complex->bool) (t:K->num->complex) (bd:K->real) (s:K->bool).
        FINITE s /\
        (!i. i IN s
             ==> ?l1 l2 c1 c2.
                    (!n. t i n = c1 * l1 pow n + c2 * l2 pow n) /\
                    P l1 /\ P l2 /\ norm c1 + norm c2 <= bd i)
        ==> ?(m:num) lam x.
                (!n. vsum s (\i. t i n) =
                     vsum {j | j < m} (\j. x j * lam j pow n)) /\
                (!j. j < m ==> P(lam j)) /\
                sum {j | j < m} (\j. norm(x j)) <= sum s bd`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY EXISTS_TAC
     [`0`; `(\j. Cx(&0)):num->complex`; `(\j. Cx(&0)):num->complex`] THEN
    REWRITE_TAC[CONJUNCT1 NUMSEG_CLAUSES_LT; VSUM_CLAUSES; SUM_CLAUSES;
                REAL_LE_REFL; CONJUNCT1 LT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (fun th -> REMOVE_THEN "ih" (fun ih -> MP_TAC(MP ih th)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `lam:num->complex`
   (X_CHOOSE_THEN `x:num->complex` (CONJUNCTS_THEN2 (LABEL_TAC "sm")
     (CONJUNCTS_THEN2 (LABEL_TAC "loc") (LABEL_TAC "bnd")))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `l1:complex` (X_CHOOSE_THEN `l2:complex`
   (X_CHOOSE_THEN `c1:complex` (X_CHOOSE_THEN `c2:complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "ta") STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`SUC(SUC m)`;
    `\j:num. if j = m then (l1:complex)
             else if j = SUC m then l2 else lam j`;
    `\j:num. if j = m then (c1:complex)
             else if j = SUC m then c2 else x j`] THEN
  REWRITE_TAC[] THEN REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
  SUBGOAL_THEN
   `FINITE {j:num | j < m} /\ ~(m IN {j | j < m}) /\
    ~(SUC m IN m INSERT {j | j < m}) /\
    FINITE(m INSERT {j:num | j < m})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_NUMSEG_LT; IN_INSERT; IN_ELIM_THM] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; SUM_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `~(SUC m = m)`] THEN
  SUBGOAL_THEN
   `(!n. vsum {j | j < m}
          (\j. (if j = m then c1 else if j = SUC m then c2
                else (x:num->complex) j) *
               (if j = m then l1 else if j = SUC m then l2
                else (lam:num->complex) j) pow n) =
         vsum {j | j < m} (\j. x j * lam j pow n)) /\
    sum {j | j < m}
        (\j. norm(if j = m then c1 else if j = SUC m then c2
                  else (x:num->complex) j)) =
    sum {j | j < m} (\j. norm(x j))`
  (CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC VSUM_EQ; MATCH_MP_TAC SUM_EQ] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `j < m ==> ~(j = m) /\ ~(j = SUC m)`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[COMPLEX_ADD_AC];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `j:num = m` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `j = SUC m` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "loc" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH
     `x1 + x2 <= b1 /\ s1 <= t1 ==> x2 + x1 + s1 <= b1 + t1`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Linear operators on a space of complex functions (ips_linear of           *)
(* FLT/cfunspectral.ml): iterates.                                           *)
(* ------------------------------------------------------------------------- *)

let IPS_LINEAR_ITER = prove
 (`!(s:(A->complex)->bool) (t:(A->complex)->(A->complex)).
        ips_linear s t ==> !n. ips_linear s (ITER n t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `ITER 0 (t:(A->complex)->(A->complex)) = \x. x`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITER]; REWRITE_TAC[ips_linear]];
    SUBGOAL_THEN
     `ITER (SUC n) (t:(A->complex)->(A->complex)) = \x. t (ITER n t x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ITER]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `t:(A->complex)->(A->complex)`;
      `ITER n (t:(A->complex)->(A->complex))`]
     IPS_LINEAR_COMPOSITION) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A subspace v of the space of all complex functions on A as a module over  *)
(* the complex numbers: the module that it generates in the module of all    *)
(* functions (the module of trace_on of FLT/cuttrace.ml and of               *)
(* IPS_MODULE_TRACE_ORTHONORMAL) is a pair (vs,e) with carrier v, the        *)
(* pointwise operations, and the linear operators on v as its endomorphisms. *)
(* ------------------------------------------------------------------------- *)

let IPS_SUBSPACE_MODULE = prove
 (`!(v:(A->complex)->bool).
        (\a. Cx(&0)) IN v /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!c x. x IN v ==> (\a. c * x a) IN v)
        ==> ?vs. submodule_generated complex_ring
                   (product_module (:A) (\i:A. ring_module complex_ring)) v =
                 (vs,(\(c:complex) (x:A->complex) (a:A). c * x a)) /\
                 module complex_ring
                   (vs,(\(c:complex) (x:A->complex) (a:A). c * x a)) /\
                 group_carrier vs = v /\
                 group_mul vs = (\x y a. x a + y a) /\
                 (!f. module_homomorphism complex_ring
                        ((vs,(\(c:complex) (x:A->complex) (a:A). c * x a)),
                         (vs,(\(c:complex) (x:A->complex) (a:A). c * x a)))
                        f <=>
                      ips_linear v f)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `submodule complex_ring
      (product_module (:A) (\i:A. ring_module complex_ring))
      (v:(A->complex)->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IPS_PRODUCT_MODULE_SUBMODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:(A->complex)->bool) subgroup_of
    FST(product_module (:A) (\i:A. ring_module complex_ring))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [SUBMODULE_GEN]);
    ALL_TAC] THEN
  EXISTS_TAC
   `subgroup_generated
      (FST(product_module (:A) (\i:A. ring_module complex_ring)))
      (v:(A->complex)->bool)` THEN
  SUBGOAL_THEN
   `(\(c:complex) (x:A->complex) (a:A). c * x a) =
    SND(product_module (:A) (\i:A. ring_module complex_ring))`
  SUBST1_TAC THENL [REWRITE_TAC[IPS_PRODUCT_MODULE_CLAUSES]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IPS_SUBMODULE_GENERATED_SUBSPACE THEN
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`complex_ring`;
      `FST(product_module (:A) (\i:A. ring_module complex_ring))`;
      `SND(product_module (:A) (\i:A. ring_module complex_ring))`;
      `v:(A->complex)->bool`] MODULE_SUBMODULE)) THEN
    ASM_REWRITE_TAC[IPS_PRODUCT_MODULE];
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; IPS_PRODUCT_MODULE_CLAUSES];
    GEN_TAC THEN REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED; IPS_PRODUCT_MODULE_CLAUSES;
                 COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ips_linear]]);;

(* The trace on the module of a subspace: it depends on the values on the    *)
(* subspace only, trace(c f) = c trace f and trace(f o h) = trace(h o f).    *)

let IPS_MODULE_TRACE_EQ = prove
 (`!(v:(A->complex)->bool) f h.
        (\a. Cx(&0)) IN v /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!c x. x IN v ==> (\a. c * x a) IN v) /\
        (!x. x IN v ==> f x = h x)
        ==> module_trace complex_ring
              (submodule_generated complex_ring
                 (product_module (:A) (\i:A. ring_module complex_ring)) v) f =
            module_trace complex_ring
              (submodule_generated complex_ring
                 (product_module (:A) (\i:A. ring_module complex_ring)) v) h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPEC `v:(A->complex)->bool` IPS_SUBSPACE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:(A->complex)group`
   (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC MODULE_TRACE_EQ THEN ASM_REWRITE_TAC[FST]);;

let IPS_MODULE_TRACE_CMUL = prove
 (`!(v:(A->complex)->bool) b f c.
        (\a. Cx(&0)) IN v /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!c x. x IN v ==> (\a. c * x a) IN v) /\
        FINITE b /\
        module_basis complex_ring
          (submodule_generated complex_ring
             (product_module (:A) (\i:A. ring_module complex_ring)) v) b /\
        ips_linear v f
        ==> module_trace complex_ring
              (submodule_generated complex_ring
                 (product_module (:A) (\i:A. ring_module complex_ring)) v)
              (\x a. c * f x a) =
            c * module_trace complex_ring
                  (submodule_generated complex_ring
                     (product_module (:A) (\i:A. ring_module complex_ring))
                     v) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPEC `v:(A->complex)->bool` IPS_SUBSPACE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:(A->complex)group`
   (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `vs:(A->complex)group`;
    `\(c:complex) (x:A->complex) (a:A). c * x a`; `b:(A->complex)->bool`]
   MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:complex`; `f:(A->complex)->A->complex`] o
    CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);;

let IPS_MODULE_TRACE_SYM = prove
 (`!(v:(A->complex)->bool) b f h.
        (\a. Cx(&0)) IN v /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!c x. x IN v ==> (\a. c * x a) IN v) /\
        FINITE b /\
        module_basis complex_ring
          (submodule_generated complex_ring
             (product_module (:A) (\i:A. ring_module complex_ring)) v) b /\
        ips_linear v f /\ ips_linear v h
        ==> module_trace complex_ring
              (submodule_generated complex_ring
                 (product_module (:A) (\i:A. ring_module complex_ring)) v)
              (\x. f (h x)) =
            module_trace complex_ring
              (submodule_generated complex_ring
                 (product_module (:A) (\i:A. ring_module complex_ring)) v)
              (\x. h (f x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPEC `v:(A->complex)->bool` IPS_SUBSPACE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:(A->complex)group`
   (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `vs:(A->complex)group`;
    `\(c:complex) (x:A->complex) (a:A). c * x a`; `b:(A->complex)->bool`]
   MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`f:(A->complex)->A->complex`; `h:(A->complex)->A->complex`] o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Eigenvectors of a normal operator (one with ip (t x) y = kap * ip x (t y) *)
(* for a constant kap that is not 0) for different eigenvalues are           *)
(* orthogonal; a scalar is determined by its action on a vector that is not  *)
(* of norm 0; the rotation i |-> (i + 1) MOD d is onto the numbers below d.  *)
(* ------------------------------------------------------------------------- *)

let IPS_EIGENVECTORS_ORTHOGONAL = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) kap e x c z.
        ips_space v ip /\ ips_linear v t /\
        (!x y. x IN v /\ y IN v ==> ip (t x) y = kap * ip x (t y)) /\
        ~(kap = Cx(&0)) /\ e IN v /\ x IN v /\ ~(ip e e = Cx(&0)) /\
        t e = (\a. c * e a) /\ t x = (\a. z * x a) /\ ~(c = z)
        ==> ip e x = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "adj") STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SPACE_IMP_SEMI_SPACE) THEN
  REMOVE_THEN "adj" (fun th ->
    MP_TAC(SPECL [`e:A->complex`; `e:A->complex`] th) THEN
    MP_TAC(SPECL [`e:A->complex`; `x:A->complex`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `c:complex`; `e:A->complex`; `x:A->complex`] IPS_SEMI_INNER_LMUL) THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `c:complex`; `e:A->complex`; `e:A->complex`] IPS_SEMI_INNER_LMUL) THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `z:complex`; `e:A->complex`; `x:A->complex`] IPS_SEMI_INNER_RMUL) THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `c:complex`; `e:A->complex`; `e:A->complex`] IPS_SEMI_INNER_RMUL) THEN
  ASM_REWRITE_TAC[] THEN
  REPLICATE_TAC 4 (DISCH_THEN SUBST1_TAC) THEN
  UNDISCH_TAC
   `~((ip:(A->complex)->(A->complex)->complex) e e = Cx(&0))` THEN
  UNDISCH_TAC `~(kap = Cx(&0))` THEN UNDISCH_TAC `~(c:complex = z)` THEN
  CONV_TAC COMPLEX_FIELD);;

let IPS_SCALAR_ACTION_EQ = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) e c c'.
        ips_semi_space v ip /\ e IN v /\ ~(ip e e = Cx(&0)) /\
        (\a. c * e a) = (\a. c' * e a)
        ==> c = c'`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e:A->complex) = (\a. Cx(&0))` SUBST_ALL_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:A` THEN
    FIRST_X_ASSUM(MP_TAC o BETA_RULE o SPEC `a:A` o
      GEN_REWRITE_RULE I [FUN_EQ_THM]) THEN
    UNDISCH_TAC `~(c:complex = c')` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `(\a. Cx(&0)):A->complex`] IPS_SEMI_INNER_ZERO) THEN
  ASM_REWRITE_TAC[]);;

let MOD_ADD1_ONTO = prove
 (`!d j. j < d ==> ?i. i < d /\ (i + 1) MOD d = j`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j = 0` THENL
   [EXISTS_TAC `d - 1` THEN
    SUBGOAL_THEN `d - 1 + 1 = d` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[MOD_REFL] THEN ASM_ARITH_TAC;
    EXISTS_TAC `j - 1` THEN
    SUBGOAL_THEN `j - 1 + 1 = j` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Joint eigenspaces of a family zf i, i < d, of normal operators with an    *)
(* orthonormal basis b of common eigenvectors (IPS_COMMUTING_NORMAL_         *)
(* EIGENBASIS). The space {x | x IN v /\ !i. i < d ==> zf i x = z x} of the  *)
(* eigenvalue z is spanned by the members of b in it; an operator that       *)
(* carries the family into itself along a map of the indices onto the        *)
(* indices is linear on each of these spaces; the trace of an operator that  *)
(* carries zf i to zf ((i + 1) MOD d) is the sum of its traces on them.      *)
(* ------------------------------------------------------------------------- *)

let IPS_JOINT_EIGENSPACE_BASIS = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (zf:num->(A->complex)->A->complex) d kap b z.
        ips_space v ip /\ ~(kap = Cx(&0)) /\
        (!i. i < d
             ==> ips_linear v (zf i) /\
                 (!x y. x IN v /\ y IN v
                        ==> ip (zf i x) y = kap * ip x (zf i y))) /\
        FINITE b /\ b SUBSET v /\ ips_orthonormal ip b /\ ips_span b = v /\
        (!e i. e IN b /\ i < d ==> ?c. zf i e = (\a. c * e a))
        ==> ips_space {x | x IN v /\ !i. i < d ==> zf i x = (\a. z * x a)}
                      ip /\
            FINITE {e | e IN b /\ !i. i < d ==> zf i e = (\a. z * e a)} /\
            {e | e IN b /\ !i. i < d ==> zf i e = (\a. z * e a)} SUBSET
            {x | x IN v /\ !i. i < d ==> zf i x = (\a. z * x a)} /\
            ips_orthonormal ip
              {e | e IN b /\ !i. i < d ==> zf i e = (\a. z * e a)} /\
            ips_span {e | e IN b /\ !i. i < d ==> zf i e = (\a. z * e a)} =
            {x | x IN v /\ !i. i < d ==> zf i x = (\a. z * x a)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "zlin") MP_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "eig"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SPACE_IMP_SEMI_SPACE) THEN
  ABBREV_TAC
   `blk = {x:A->complex |
             x IN v /\
             !i. i < d
                 ==> (zf:num->(A->complex)->A->complex) i x =
                     (\a. z * x a)}` THEN
  ABBREV_TAC
   `ez = {e:A->complex |
            e IN b /\
            !i. i < d
                ==> (zf:num->(A->complex)->A->complex) i e =
                    (\a. z * e a)}` THEN
  SUBGOAL_THEN
   `(\a:A. Cx(&0)) IN v /\
    (!x y:A->complex. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
    (!c (x:A->complex). x IN v ==> (\a. c * x a) IN v)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ips_semi_space (v:(A->complex)->bool) ip` THEN
    REWRITE_TAC[ips_semi_space] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(blk:(A->complex)->bool) SUBSET v` ASSUME_TAC THENL
   [EXPAND_TAC "blk" THEN SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(ez:(A->complex)->bool) SUBSET b` ASSUME_TAC THENL
   [EXPAND_TAC "ez" THEN SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(ez:(A->complex)->bool) SUBSET blk` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ez"; "blk"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `e:A->complex` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(b:(A->complex)->bool) SUBSET v` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ez:(A->complex)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `b:(A->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the joint eigenspace is a subspace *)
  SUBGOAL_THEN
   `(\a:A. Cx(&0)) IN blk /\
    (!x y:A->complex. x IN blk /\ y IN blk ==> (\a. x a + y a) IN blk) /\
    (!c (x:A->complex). x IN blk ==> (\a. c * x a) IN blk)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "blk" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "zlin" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ips_linear] THEN
      DISCH_THEN(MP_TAC o SPECL [`Cx(&0)`; `(\a. Cx(&0)):A->complex`] o
        CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
      MAP_EVERY X_GEN_TAC [`x:A->complex`; `y:A->complex`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN
      USE_THEN "zlin" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ips_linear] THEN
      DISCH_THEN(MP_TAC o SPECL [`x:A->complex`; `y:A->complex`] o
        CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      MAP_EVERY X_GEN_TAC [`c:complex`; `x:A->complex`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN
      USE_THEN "zlin" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ips_linear] THEN
      DISCH_THEN(MP_TAC o SPECL [`c:complex`; `x:A->complex`] o
        CONJUNCT2 o CONJUNCT2) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IPS_SPACE_SUBSPACE THEN
    EXISTS_TAC `v:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC IPS_ORTHONORMAL_SUBSET THEN
    EXISTS_TAC `b:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SPAN_SUBSET THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IPS_SEMI_SPACE_SUBSPACE THEN
    EXISTS_TAC `v:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:A->complex) IN v /\
    (!i. i < d
         ==> (zf:num->(A->complex)->A->complex) i x = (\a. z * x a))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:A->complex) IN blk` THEN EXPAND_TAC "blk" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `b:(A->complex)->bool`; `x:A->complex`]
   IPS_ORTHONORMAL_SPAN_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(\a:A. vsum b (\e:A->complex.
        (ip:(A->complex)->(A->complex)->complex) e x * e a)) =
    (\a. vsum ez (\e. ip e x * e a))`
  SUBST1_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`ez:(A->complex)->bool`;
      `\e:A->complex.
         (ip:(A->complex)->(A->complex)->complex) e (x:A->complex)`]
     IPS_SPAN_VSUM) THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:A` THEN
  MATCH_MP_TAC VSUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:A->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ip:(A->complex)->(A->complex)->complex) e (x:A->complex) = Cx(&0)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]) THEN
  SUBGOAL_THEN `(e:A->complex) IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `(b:(A->complex)->bool) SUBSET v` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ip:(A->complex)->(A->complex)->complex) e e = Cx(&1)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ips_orthonormal (ip:(A->complex)->(A->complex)->complex) b` THEN
    REWRITE_TAC[ips_orthonormal] THEN
    DISCH_THEN(MP_TAC o SPECL [`e:A->complex`; `e:A->complex`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `~((e:A->complex) IN ez)` THEN EXPAND_TAC "ez" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  USE_THEN "eig" (MP_TAC o SPECL [`e:A->complex`; `i:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  USE_THEN "zlin" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(c:complex = z)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~((zf:num->(A->complex)->A->complex) i e = (\a. z * e a))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IPS_EIGENVECTORS_ORTHOGONAL THEN
  MAP_EVERY EXISTS_TAC
   [`v:(A->complex)->bool`; `(zf:num->(A->complex)->A->complex) i`;
    `kap:complex`; `c:complex`; `z:complex`] THEN
  ASM_SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

let IPS_JOINT_EIGENSPACE_LINEAR = prove
 (`!(v:(A->complex)->bool) (zf:num->(A->complex)->A->complex) d
    (r:num->num) (t:(A->complex)->(A->complex)) z.
        ips_linear v t /\
        (!i x. i < d /\ x IN v ==> t (zf i x) = zf (r i) (t x)) /\
        (!j. j < d ==> ?i. i < d /\ r i = j)
        ==> ips_linear
              {x | x IN v /\ !i. i < d ==> zf i x = (\a. z * x a)} t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lin")
   (CONJUNCTS_THEN2 (LABEL_TAC "tw") (LABEL_TAC "sur"))) THEN
  MATCH_MP_TAC IPS_LINEAR_SUBSPACE THEN
  EXISTS_TAC `v:(A->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ex")) THEN
  USE_THEN "lin" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "sur" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  USE_THEN "tw" (MP_TAC o SPECL [`i:num`; `x:A->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "ex" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let IPS_JOINT_EIGENSPACE_TRACE = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (zf:num->(A->complex)->A->complex) d kap b
    (t:(A->complex)->(A->complex)).
        ips_space v ip /\ ~(d = 0) /\ ~(kap = Cx(&0)) /\
        (!i. i < d
             ==> ips_linear v (zf i) /\
                 (!x y. x IN v /\ y IN v
                        ==> ip (zf i x) y = kap * ip x (zf i y))) /\
        FINITE b /\ b SUBSET v /\ ips_orthonormal ip b /\ ips_span b = v /\
        (!e i. e IN b /\ i < d ==> ?c. zf i e = (\a. c * e a)) /\
        ips_linear v t /\
        (!i x. i < d /\ x IN v ==> t (zf i x) = zf ((i + 1) MOD d) (t x))
        ==> module_trace complex_ring
              (submodule_generated complex_ring
                 (product_module (:A) (\i:A. ring_module complex_ring)) v) t =
            vsum (IMAGE (\e. @c. zf 0 e = (\a. c * e a)) b)
                 (\z. module_trace complex_ring
                        (submodule_generated complex_ring
                           (product_module (:A)
                              (\i:A. ring_module complex_ring))
                           {x | x IN v /\
                                !i. i < d ==> zf i x = (\a. z * x a)})
                        t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "zlin") MP_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "eig")
       (CONJUNCTS_THEN2 (LABEL_TAC "lin") (LABEL_TAC "tw"))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SPACE_IMP_SEMI_SPACE) THEN
  SUBGOAL_THEN
   `!e:A->complex.
        e IN b
        ==> e IN v /\
            (ip:(A->complex)->(A->complex)->complex) e e = Cx(&1)`
  (LABEL_TAC "bb") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(b:(A->complex)->bool) SUBSET v` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `ips_orthonormal (ip:(A->complex)->(A->complex)->complex) b` THEN
      REWRITE_TAC[ips_orthonormal] THEN
      DISCH_THEN(MP_TAC o SPECL [`e:A->complex`; `e:A->complex`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the trace on v in the basis b *)
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `b:(A->complex)->bool`; `t:(A->complex)->(A->complex)`]
   IPS_MODULE_TRACE_ORTHONORMAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  (* the traces on the joint eigenspaces in the members of b in them *)
  SUBGOAL_THEN
   `!z. module_trace complex_ring
          (submodule_generated complex_ring
             (product_module (:A) (\i:A. ring_module complex_ring))
             {x:A->complex |
              x IN v /\
              !i. i < d
                  ==> (zf:num->(A->complex)->A->complex) i x =
                      (\a. z * x a)})
          (t:(A->complex)->(A->complex)) =
        vsum {e | e IN b /\ !i. i < d ==> zf i e = (\a. z * e a)}
             (\e. (ip:(A->complex)->(A->complex)->complex) e (t e))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `z:complex` THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `zf:num->(A->complex)->A->complex`; `d:num`; `kap:complex`;
      `b:(A->complex)->bool`; `z:complex`] IPS_JOINT_EIGENSPACE_BASIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`{x:A->complex |
        x IN v /\
        !i. i < d
            ==> (zf:num->(A->complex)->A->complex) i x = (\a. z * x a)}`;
      `ip:(A->complex)->(A->complex)->complex`;
      `{e:A->complex |
        e IN b /\
        !i. i < d
            ==> (zf:num->(A->complex)->A->complex) i e = (\a. z * e a)}`;
      `t:(A->complex)->(A->complex)`] IPS_MODULE_TRACE_ORTHONORMAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IPS_SPACE_IMP_SEMI_SPACE] THEN
      MATCH_MP_TAC IPS_JOINT_EIGENSPACE_LINEAR THEN
      EXISTS_TAC `\i:num. (i + 1) MOD d` THEN
      ASM_REWRITE_TAC[MOD_ADD1_ONTO];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  (* the sum over b grouped by the eigenvalue of zf 0 *)
  MP_TAC(ISPECL
   [`\e:A->complex. @c. (zf:num->(A->complex)->A->complex) 0 e =
                        (\a. c * e a)`;
    `\e:A->complex. (ip:(A->complex)->(A->complex)->complex) e
                      ((t:(A->complex)->(A->complex)) e)`;
    `b:(A->complex)->bool`;
    `IMAGE (\e:A->complex. @c. (zf:num->(A->complex)->A->complex) 0 e =
                               (\a. c * e a)) b`] VSUM_GROUP) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
   [(* a member of b in the joint eigenspace of z has zf 0 e = z e *)
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `e:A->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ee")) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "bb" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(zf:num->(A->complex)->A->complex) 0 e = (\a. z * e a)`
    (LABEL_TAC "z0") THENL
     [USE_THEN "ee" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IPS_SCALAR_ACTION_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `e:A->complex`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    REMOVE_THEN "z0" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    USE_THEN "eig" (MP_TAC o SPECL [`e:A->complex`; `0`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
    ALL_TAC] THEN
  (* a member of b with zf 0 e = z e outside that space contributes 0 *)
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `e:A->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; COMPLEX_VEC_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
  USE_THEN "bb" (MP_TAC o SPEC `e:A->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(zf:num->(A->complex)->A->complex) 0 e = (\a. z * e a)`
  ASSUME_TAC THENL
   [USE_THEN "eig" (MP_TAC o SPECL [`e:A->complex`; `0`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j c c'. j < d /\
             (zf:num->(A->complex)->A->complex) j e = (\a. c * e a) /\
             zf ((j + 1) MOD d) e = (\a. c' * e a) /\ ~(c = c')`
  MP_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "no") THEN
    SUBGOAL_THEN
     `!i. i < d
          ==> (zf:num->(A->complex)->A->complex) i e = (\a. z * e a)`
     (fun th -> MP_TAC(SPEC `i0:num` th) THEN ASM_REWRITE_TAC[]) THEN
    INDUCT_TAC THENL [DISCH_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(i:num) < d` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `i < d
      ==> (zf:num->(A->complex)->A->complex) i e = (\a. z * e a)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "eig" (MP_TAC o SPECL [`e:A->complex`; `SUC i`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `c':complex`) THEN
    REMOVE_THEN "no" (MP_TAC o SPECL [`i:num`; `z:complex`; `c':complex`] o
      REWRITE_RULE[NOT_EXISTS_THM]) THEN
    SUBGOAL_THEN `(i + 1) MOD d = SUC i` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM ADD1] THEN MATCH_MP_TAC MOD_LT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `c:complex`
   (X_CHOOSE_THEN `c':complex` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(j + 1) MOD d < d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  USE_THEN "zlin" (MP_TAC o SPEC `(j + 1) MOD d`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "lin" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
  SUBGOAL_THEN
   `(zf:num->(A->complex)->A->complex) ((j + 1) MOD d)
      ((t:(A->complex)->(A->complex)) e) = (\a. c * t e a)`
  ASSUME_TAC THENL
   [USE_THEN "tw" (MP_TAC o SPECL [`j:num`; `e:A->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IPS_EIGENVECTORS_ORTHOGONAL THEN
  MAP_EVERY EXISTS_TAC
   [`v:(A->complex)->bool`;
    `(zf:num->(A->complex)->A->complex) ((j + 1) MOD d)`;
    `kap:complex`; `c':complex`; `c:complex`] THEN
  ASM_SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Two operators su, om on a space of functions with the relations of the    *)
(* Iwahori Hecke algebra of GL2 with a central character,                    *)
(*   su (su x) = (q - 1) su x + q x,   om (om x) = ce x,                     *)
(* and the element zop = su om + om su + (1 - q) om. It is linear, commutes  *)
(* with su and om, is carried along by an operator that carries (su,om) to   *)
(* another pair, is normal when su is symmetric and om is an isometry up to  *)
(* norm ce (its adjoint is (norm ce / ce) zop), and on an eigenvector y of   *)
(* zop for z that stays one under om, u = su om satisfies                    *)
(*   u (u y) = z u y - q ce y.                                               *)
(* The first lemma is a clause of ips_semi_space as a rewrite rule (the      *)
(* other clause is CBDHSC_SUBSPACE of FLT/cbd_hs_compact.ml).                *)
(* ------------------------------------------------------------------------- *)

let CMPR_INNER_LINEAR = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex).
        ips_semi_space s ip
        ==> (!x y z. x IN s /\ y IN s /\ z IN s
                     ==> ip x (\a. y a + z a) = ip x y + ip x z) /\
            (!c x y. x IN s /\ y IN s ==> ip x (\a. c * y a) = c * ip x y) /\
            (!x y z. x IN s /\ y IN s /\ z IN s
                     ==> ip (\a. x a + y a) z = ip x z + ip y z) /\
            (!c x y. x IN s /\ y IN s
                     ==> ip (\a. c * x a) y = cnj c * ip x y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_INNER_RADD; MATCH_MP_TAC IPS_SEMI_INNER_RMUL;
    MATCH_MP_TAC IPS_SEMI_INNER_LADD; MATCH_MP_TAC IPS_SEMI_INNER_LMUL] THEN
  EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[]);;

let IPS_IWAHORI_HECKE_CENTRAL_LINEAR = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (su:(A->complex)->A->complex) (om:(A->complex)->A->complex) c.
        ips_semi_space v ip /\ ips_linear v su /\ ips_linear v om
        ==> ips_linear v
              (\x a. su (om x) a + om (su x) a + c * om x a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_linear] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  CMPR_DEEP_SIMP_TAC[ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let IPS_IWAHORI_HECKE_CENTRAL_COMMUTES = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (su:(A->complex)->A->complex) (om:(A->complex)->A->complex) q ce x.
        ips_semi_space v ip /\ ips_linear v su /\ ips_linear v om /\
        (!x. x IN v
             ==> su (su x) = (\a. (q - Cx(&1)) * su x a + q * x a)) /\
        (!x. x IN v ==> om (om x) = (\a. ce * x a)) /\
        x IN v
        ==> (\a. su (om (su x)) a + om (su (su x)) a +
                 (Cx(&1) - q) * om (su x) a) =
            su (\a. su (om x) a + om (su x) a + (Cx(&1) - q) * om x a) /\
            (\a. su (om (om x)) a + om (su (om x)) a +
                 (Cx(&1) - q) * om (om x) a) =
            om (\a. su (om x) a + om (su x) a + (Cx(&1) - q) * om x a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_linear] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  CMPR_DEEP_SIMP_TAC[ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let IPS_IWAHORI_HECKE_CENTRAL_INTERTWINED = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (su:(A->complex)->A->complex) (om:(A->complex)->A->complex)
    (su':(A->complex)->A->complex) (om':(A->complex)->A->complex)
    (t:(A->complex)->A->complex) c x.
        ips_semi_space v ip /\ ips_linear v su /\ ips_linear v om /\
        ips_linear v su' /\ ips_linear v om' /\ ips_linear v t /\
        (!x. x IN v ==> t (su x) = su' (t x) /\ t (om x) = om' (t x)) /\
        x IN v
        ==> t (\a. su (om x) a + om (su x) a + c * om x a) =
            (\a. su' (om' (t x)) a + om' (su' (t x)) a + c * om' (t x) a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_linear] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  CMPR_DEEP_SIMP_TAC[ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let IPS_IWAHORI_HECKE_OM_ADJOINT = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (om:(A->complex)->A->complex) ce x y.
        ips_space v ip /\ ips_linear v om /\ ~(ce = Cx(&0)) /\
        (!x. x IN v ==> om (om x) = (\a. ce * x a)) /\
        (!x y. x IN v /\ y IN v
               ==> ip (om x) (om y) = Cx(norm ce) * ip x y) /\
        x IN v /\ y IN v
        ==> ip (om x) y = (Cx(norm ce) / ce) * ip x (om y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_linear] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SPACE_IMP_SEMI_SPACE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPR_INNER_LINEAR) THEN
  SUBGOAL_THEN
   `(y:A->complex) =
    (om:(A->complex)->A->complex) (\a. inv ce * om y a)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [CMPR_DEEP_SIMP_TAC[ETA_AX] THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    UNDISCH_TAC `~(ce = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  CMPR_DEEP_SIMP_TAC[ETA_AX] THEN REWRITE_TAC[complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let IPS_IWAHORI_HECKE_CENTRAL_NORMAL = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (su:(A->complex)->A->complex) (om:(A->complex)->A->complex) q ce x y.
        ips_space v ip /\ ips_linear v su /\ ips_linear v om /\
        real q /\ ~(ce = Cx(&0)) /\
        (!x. x IN v ==> om (om x) = (\a. ce * x a)) /\
        (!x y. x IN v /\ y IN v ==> ip (su x) y = ip x (su y)) /\
        (!x y. x IN v /\ y IN v
               ==> ip (om x) (om y) = Cx(norm ce) * ip x y) /\
        x IN v /\ y IN v
        ==> ip (\a. su (om x) a + om (su x) a + (Cx(&1) - q) * om x a) y =
            (Cx(norm ce) / ce) *
            ip x (\a. su (om y) a + om (su y) a + (Cx(&1) - q) * om y a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ls")
   (CONJUNCTS_THEN2 (LABEL_TAC "lo") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "r2")
       (CONJUNCTS_THEN2 (LABEL_TAC "as") (CONJUNCTS_THEN2 (LABEL_TAC "io")
         STRIP_ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN
   `!x y:A->complex.
        x IN v /\ y IN v
        ==> (ip:(A->complex)->(A->complex)->complex)
              ((om:(A->complex)->A->complex) x) y =
            (Cx(norm ce) / ce) * ip x (om y)`
  (LABEL_TAC "ao") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IPS_IWAHORI_HECKE_OM_ADJOINT THEN
    EXISTS_TAC `v:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "io" (K ALL_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SPACE_IMP_SEMI_SPACE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPR_INNER_LINEAR) THEN
  USE_THEN "ls" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
  USE_THEN "lo" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
  SUBGOAL_THEN `cnj q = q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_CNJ]; ALL_TAC] THEN
  CMPR_DEEP_SIMP_TAC[ETA_AX; CNJ_SUB; CNJ_CX] THEN CONV_TAC COMPLEX_RING);;

let IPS_IWAHORI_HECKE_QUADRATIC = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (su:(A->complex)->A->complex) (om:(A->complex)->A->complex) q ce z y.
        ips_semi_space v ip /\ ips_linear v su /\ ips_linear v om /\
        (!x. x IN v
             ==> su (su x) = (\a. (q - Cx(&1)) * su x a + q * x a)) /\
        (!x. x IN v ==> om (om x) = (\a. ce * x a)) /\
        y IN v
        ==> (\a. su (om (om y)) a + om (su (om y)) a +
                 (Cx(&1) - q) * om (om y) a) = (\a. z * om y a)
            ==> su (om (su (om y))) =
                (\a. z * su (om y) a + --(q * ce) * y a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_linear] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(om:(A->complex)->A->complex) ((su:(A->complex)->A->complex) (om y)) =
    (\a. z * om y a + --ce * su y a + ((q - Cx(&1)) * ce) * y a)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check
     (fun th -> is_eq(concl th) && is_abs(lhs(concl th)))) THEN
    CMPR_DEEP_SIMP_TAC[ETA_AX] THEN REWRITE_TAC[FUN_EQ_THM] THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CMPR_DEEP_SIMP_TAC[ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let IPS_IWAHORI_HECKE_EIGENVECTOR = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (su:(A->complex)->A->complex) (om:(A->complex)->A->complex)
    q ce z l1 l2 y.
        ips_semi_space v ip /\ ips_linear v su /\ ips_linear v om /\
        (!x. x IN v
             ==> su (su x) = (\a. (q - Cx(&1)) * su x a + q * x a)) /\
        (!x. x IN v ==> om (om x) = (\a. ce * x a)) /\
        y IN v /\ l1 + l2 = z /\ l1 * l2 = q * ce
        ==> (\a. su (om (om y)) a + om (su (om y)) a +
                 (Cx(&1) - q) * om (om y) a) = (\a. z * om y a)
            ==> (\a. su (om y) a + --l2 * y a) IN v /\
                su (om (\a. su (om y) a + --l2 * y a)) =
                (\a. l1 * (su (om y) a + --l2 * y a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `su:(A->complex)->A->complex`; `om:(A->complex)->A->complex`;
    `q:complex`; `ce:complex`; `z:complex`; `y:A->complex`]
   IPS_IWAHORI_HECKE_QUADRATIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  UNDISCH_TAC `ips_linear (v:(A->complex)->bool) su` THEN
  UNDISCH_TAC `ips_linear (v:(A->complex)->bool) om` THEN
  REWRITE_TAC[ips_linear] THEN REPEAT STRIP_TAC THENL
   [CMPR_DEEP_SIMP_TAC[ETA_AX];
    CMPR_DEEP_SIMP_TAC[ETA_AX] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    UNDISCH_TAC `(l1:complex) * l2 = q * ce` THEN
    UNDISCH_TAC `l1 + l2:complex = z` THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The trace identities of the Iwahori Hecke relations (Library/             *)
(* endomorphism_algebras.ml: MODULE_TRACE_IWAHORI_HECKE_ROTATION,            *)
(* MODULE_TRACE_TWISTED_IWAHORI_HECKE_RELATIONS, _POWERS, _POWERS_GENERIC)   *)
(* on a space v of complex functions with a finite basis: d commuting pairs  *)
(* (sf i, omf i), an operator tw that carries the pair i to the pair         *)
(* (i + 1) MOD d, the relations for the pair 0, and zop = z for it. With     *)
(* T = trace tw, T' = trace(tw o omf 0), u = sf 0 o omf 0:                   *)
(*   (z^2 - ce (q + 1)^2) T' = 0,                                            *)
(*   2 (l1 - l2) trace(tw o u^n) = (T (l1 - l2) + (q - 1) T') l1^n           *)
(*                                 + (T (l1 - l2) - (q - 1) T') l2^n,        *)
(*   2 trace(tw o u^n) = T (l1^n + l2^n)   if (q - 1) T' = 0,                *)
(* for l1 + l2 = z, l1 l2 = q ce.                                            *)
(* ------------------------------------------------------------------------- *)

let IPS_IWAHORI_HECKE_BLOCK_TRACES = prove
 (`!(v:(A->complex)->bool) b (sf:num->(A->complex)->A->complex)
    (omf:num->(A->complex)->A->complex) (tw:(A->complex)->A->complex)
    d q ce z.
        (\a. Cx(&0)) IN v /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!c x. x IN v ==> (\a. c * x a) IN v) /\
        FINITE b /\
        module_basis complex_ring
          (submodule_generated complex_ring
             (product_module (:A) (\i:A. ring_module complex_ring)) v) b /\
        ~(d = 0) /\
        (!i. i < d ==> ips_linear v (sf i) /\ ips_linear v (omf i)) /\
        ips_linear v tw /\
        (!i x. i < d /\ x IN v
               ==> tw (sf i x) = sf ((i + 1) MOD d) (tw x) /\
                   tw (omf i x) = omf ((i + 1) MOD d) (tw x)) /\
        (!i x. 0 < i /\ i < d /\ x IN v
               ==> sf i (sf 0 x) = sf 0 (sf i x) /\
                   sf i (omf 0 x) = omf 0 (sf i x) /\
                   omf i (sf 0 x) = sf 0 (omf i x) /\
                   omf i (omf 0 x) = omf 0 (omf i x)) /\
        (!x. x IN v
             ==> sf 0 (sf 0 x) = (\a. (q - Cx(&1)) * sf 0 x a + q * x a)) /\
        (!x. x IN v ==> omf 0 (omf 0 x) = (\a. ce * x a)) /\
        (!x. x IN v
             ==> (\a. sf 0 (omf 0 x) a + omf 0 (sf 0 x) a) =
                 (\a. z * x a + (q - Cx(&1)) * omf 0 x a))
        ==> (z pow 2 - ce * (q + Cx(&1)) pow 2) *
            module_trace complex_ring
              (submodule_generated complex_ring
                 (product_module (:A) (\i:A. ring_module complex_ring)) v)
              (\x. tw (omf 0 x)) = Cx(&0) /\
            (!l1 l2.
                l1 + l2 = z /\ l1 * l2 = q * ce
                ==> (!n. (Cx(&2) * (l1 - l2)) *
                         module_trace complex_ring
                           (submodule_generated complex_ring
                              (product_module (:A)
                                 (\i:A. ring_module complex_ring)) v)
                           (\x. tw (ITER n (\y. sf 0 (omf 0 y)) x)) =
                         (module_trace complex_ring
                            (submodule_generated complex_ring
                               (product_module (:A)
                                  (\i:A. ring_module complex_ring)) v)
                            tw * (l1 - l2) +
                          (q - Cx(&1)) *
                          module_trace complex_ring
                            (submodule_generated complex_ring
                               (product_module (:A)
                                  (\i:A. ring_module complex_ring)) v)
                            (\x. tw (omf 0 x))) * l1 pow n +
                         (module_trace complex_ring
                            (submodule_generated complex_ring
                               (product_module (:A)
                                  (\i:A. ring_module complex_ring)) v)
                            tw * (l1 - l2) -
                          (q - Cx(&1)) *
                          module_trace complex_ring
                            (submodule_generated complex_ring
                               (product_module (:A)
                                  (\i:A. ring_module complex_ring)) v)
                            (\x. tw (omf 0 x))) * l2 pow n) /\
                    ((q - Cx(&1)) *
                     module_trace complex_ring
                       (submodule_generated complex_ring
                          (product_module (:A)
                             (\i:A. ring_module complex_ring)) v)
                       (\x. tw (omf 0 x)) = Cx(&0)
                     ==> !n. Cx(&2) *
                             module_trace complex_ring
                               (submodule_generated complex_ring
                                  (product_module (:A)
                                     (\i:A. ring_module complex_ring)) v)
                               (\x. tw (ITER n (\y. sf 0 (omf 0 y)) x)) =
                             module_trace complex_ring
                               (submodule_generated complex_ring
                                  (product_module (:A)
                                     (\i:A. ring_module complex_ring)) v)
                               tw * (l1 pow n + l2 pow n)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPEC `v:(A->complex)->bool` IPS_SUBSPACE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:(A->complex)group`
   (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fam")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rot")
       (CONJUNCTS_THEN2 (LABEL_TAC "com") (CONJUNCTS_THEN2 (LABEL_TAC "r1")
         (CONJUNCTS_THEN2 (LABEL_TAC "r2") (LABEL_TAC "r3")))))))))) THEN
  SUBGOAL_THEN
   `ips_linear (v:(A->complex)->bool)
      ((sf:num->(A->complex)->A->complex) 0) /\
    ips_linear v ((omf:num->(A->complex)->A->complex) 0)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fam" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  (* the rotation gives the three symmetries of x |-> trace(tw o x) *)
  MP_TAC(ISPECL
   [`complex_ring`; `vs:(A->complex)group`;
    `\(c:complex) (x:A->complex) (a:A). c * x a`; `b:(A->complex)->bool`;
    `\i:num. (sf:num->(A->complex)->A->complex) (i MOD d)`;
    `\i:num. (omf:num->(A->complex)->A->complex) (i MOD d)`;
    `tw:(A->complex)->A->complex`; `d:num`]
   MODULE_TRACE_IWAHORI_HECKE_ROTATION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MOD_LT_EQ; MOD_REFL; MOD_0; MOD_LT; ADD1]; ALL_TAC] THEN
  REWRITE_TAC[MOD_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1")
   (CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "s3"))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `vs:(A->complex)group`;
      `\(c:complex) (x:A->complex) (a:A). c * x a`; `b:(A->complex)->bool`;
      `(sf:num->(A->complex)->A->complex) 0`;
      `(omf:num->(A->complex)->A->complex) 0`;
      `tw:(A->complex)->A->complex`; `q:complex`; `ce:complex`; `z:complex`]
     MODULE_TRACE_TWISTED_IWAHORI_HECKE_RELATIONS) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB;
                    COMPLEX_RING_POW; COMPLEX_RING_OF_NUM; IN_UNIV] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l1:complex`; `l2:complex`] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `vs:(A->complex)group`;
      `\(c:complex) (x:A->complex) (a:A). c * x a`; `b:(A->complex)->bool`;
      `(sf:num->(A->complex)->A->complex) 0`;
      `(omf:num->(A->complex)->A->complex) 0`;
      `tw:(A->complex)->A->complex`; `q:complex`; `ce:complex`; `z:complex`;
      `l1:complex`; `l2:complex`]
     MODULE_TRACE_TWISTED_IWAHORI_HECKE_POWERS) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB;
                    COMPLEX_RING_POW; COMPLEX_RING_OF_NUM; IN_UNIV];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `vs:(A->complex)group`;
      `\(c:complex) (x:A->complex) (a:A). c * x a`; `b:(A->complex)->bool`;
      `(sf:num->(A->complex)->A->complex) 0`;
      `(omf:num->(A->complex)->A->complex) 0`;
      `tw:(A->complex)->A->complex`; `q:complex`; `ce:complex`; `z:complex`;
      `l1:complex`; `l2:complex`]
     MODULE_TRACE_TWISTED_IWAHORI_HECKE_POWERS_GENERIC) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB;
                    COMPLEX_RING_POW; COMPLEX_RING_OF_NUM; IN_UNIV]]);;

(* Two complex numbers with given sum and product (the roots of a            *)
(* quadratic).                                                               *)

let COMPLEX_SUM_PRODUCT_EXISTS = prove
 (`!z w:complex. ?l1 l2. l1 + l2 = z /\ l1 * l2 = w`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `(z + csqrt(z pow 2 - Cx(&4) * w)) / Cx(&2)` THEN
  EXISTS_TAC `(z - csqrt(z pow 2 - Cx(&4) * w)) / Cx(&2)` THEN
  MP_TAC(SPEC `z pow 2 - Cx(&4) * w` CSQRT) THEN
  CONV_TAC COMPLEX_FIELD);;

(* A block on which 2 trace(tw o u) = z T with T = trace tw not 0: both      *)
(* roots l1, l2 of X^2 - z X + q ce are eigenvalues of u = su o om on it     *)
(* (otherwise u = l2, so 2 l2 T = T (l1 + l2), l1 = l2, and u = l1).         *)

let IPS_IWAHORI_HECKE_BLOCK_EIGENVALUE = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) b
    (su:(A->complex)->A->complex) (om:(A->complex)->A->complex)
    (tw:(A->complex)->A->complex) q ce z l1 l2.
        ips_space v ip /\ FINITE b /\ b SUBSET v /\ ips_orthonormal ip b /\
        ips_span b = v /\
        ips_linear v su /\ ips_linear v om /\ ips_linear v tw /\
        (!x. x IN v
             ==> su (su x) = (\a. (q - Cx(&1)) * su x a + q * x a)) /\
        (!x. x IN v ==> om (om x) = (\a. ce * x a)) /\
        (!x. x IN v
             ==> (\a. su (om x) a + om (su x) a) =
                 (\a. z * x a + (q - Cx(&1)) * om x a)) /\
        l1 + l2 = z /\ l1 * l2 = q * ce /\
        Cx(&2) *
        module_trace complex_ring
          (submodule_generated complex_ring
             (product_module (:A) (\i:A. ring_module complex_ring)) v)
          (\x. tw (su (om x))) =
        module_trace complex_ring
          (submodule_generated complex_ring
             (product_module (:A) (\i:A. ring_module complex_ring)) v)
          tw * z /\
        ~(module_trace complex_ring
            (submodule_generated complex_ring
               (product_module (:A) (\i:A. ring_module complex_ring)) v)
            tw = Cx(&0))
        ==> ?x. x IN v /\ ~(x = (\a. Cx(&0))) /\
                su (om x) = (\a. l1 * x a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ls")
       (CONJUNCTS_THEN2 (LABEL_TAC "lo") (CONJUNCTS_THEN2 (LABEL_TAC "lt")
         (CONJUNCTS_THEN2 (LABEL_TAC "r1") (CONJUNCTS_THEN2 (LABEL_TAC "r2")
           (CONJUNCTS_THEN2 (LABEL_TAC "r3") (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pw")
               ASSUME_TAC)))))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SPACE_IMP_SEMI_SPACE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "no" o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
  (* u = l2 on v *)
  SUBGOAL_THEN
   `!y:A->complex.
        y IN v
        ==> (su:(A->complex)->A->complex)
              ((om:(A->complex)->A->complex) y) = (\a. l2 * y a)`
  (LABEL_TAC "ul") THENL
   [X_GEN_TAC `y:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `su:(A->complex)->A->complex`; `om:(A->complex)->A->complex`;
      `q:complex`; `ce:complex`; `z:complex`; `l1:complex`; `l2:complex`;
      `y:A->complex`] IPS_IWAHORI_HECKE_EIGENVECTOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL
     [USE_THEN "r3" (MP_TAC o SPEC
       `(om:(A->complex)->A->complex) y`) THEN
      ANTS_TAC THENL
       [USE_THEN "lo" (MP_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [ips_linear]) THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC MONO_FORALL THEN
      GEN_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REMOVE_THEN "no" (MP_TAC o SPEC
     `\a:A. (su:(A->complex)->A->complex)
              ((om:(A->complex)->A->complex) y) a + --l2 * y a`) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC MONO_FORALL THEN
    GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  (* b is a basis of the module of v; the trace of tw o u is l2 trace tw *)
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `b:(A->complex)->bool`; `tw:(A->complex)->A->complex`]
   IPS_MODULE_TRACE_ORTHONORMAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tb" o SYM)) THEN
  USE_THEN "lt" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
  SUBGOAL_THEN
   `module_trace complex_ring
      (submodule_generated complex_ring
         (product_module (:A) (\i:A. ring_module complex_ring)) v)
      (\x:A->complex. (tw:(A->complex)->A->complex)
           ((su:(A->complex)->A->complex)
              ((om:(A->complex)->A->complex) x))) =
    l2 * module_trace complex_ring
           (submodule_generated complex_ring
              (product_module (:A) (\i:A. ring_module complex_ring)) v) tw`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `b:(A->complex)->bool`;
      `tw:(A->complex)->A->complex`; `l2:complex`]
     IPS_MODULE_TRACE_CMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IPS_MODULE_TRACE_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* l1 = l2 from the identity at n = 1 *)
  SUBGOAL_THEN `l1:complex = l2` ASSUME_TAC THENL
   [REMOVE_THEN "pw" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `l1 + l2:complex = z` THEN
    UNDISCH_TAC
     `~(module_trace complex_ring
         (submodule_generated complex_ring
            (product_module (:A) (\i:A. ring_module complex_ring)) v)
         (tw:(A->complex)->A->complex) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  (* a member of b is an eigenvector *)
  SUBGOAL_THEN `?e:A->complex. e IN b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(module_trace complex_ring
         (submodule_generated complex_ring
            (product_module (:A) (\i:A. ring_module complex_ring)) v)
         (tw:(A->complex)->A->complex) = Cx(&0))` THEN
    USE_THEN "tb" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->complex) IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `(b:(A->complex)->bool) SUBSET v` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "no" (MP_TAC o SPEC `e:A->complex`) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC
   `ips_orthonormal (ip:(A->complex)->(A->complex)->complex) b` THEN
  REWRITE_TAC[ips_orthonormal] THEN
  DISCH_THEN(MP_TAC o SPECL [`(\a. Cx(&0)):A->complex`;
                             `(\a. Cx(&0)):A->complex`]) THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `(\a. Cx(&0)):A->complex`] IPS_SEMI_INNER_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* One block: the traces of tw o u^n, u = sf 0 o omf 0, are                  *)
(* c1 l1^n + c2 l2^n with located points and norm c1 + norm c2 <= 2 bet,     *)
(* when norm(trace tw) <= bet and norm(trace(tw o omf 0)) <= sqrt(norm ce) * *)
(* bet. P is the location: it holds at the eigenvalues of u and at the       *)
(* square roots of ce and of q^2 ce. Generic block (z^2 not ce (q + 1)^2):   *)
(* c1 = c2 = T / 2, and if T is not 0 both roots are eigenvalues of u.       *)
(* Exceptional block: the roots are r q and r with r^2 = ce, and             *)
(* norm(l1 - l2) = sqrt(norm ce) (q - 1).                                    *)
(* ------------------------------------------------------------------------- *)

let IPS_IWAHORI_HECKE_BLOCK = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) b
    (sf:num->(A->complex)->A->complex)
    (omf:num->(A->complex)->A->complex) (tw:(A->complex)->A->complex)
    d (q:num) ce z (P:complex->bool) bet.
        ips_space v ip /\ FINITE b /\ b SUBSET v /\ ips_orthonormal ip b /\
        ips_span b = v /\ ~(d = 0) /\ 2 <= q /\ ~(ce = Cx(&0)) /\
        (!i. i < d ==> ips_linear v (sf i) /\ ips_linear v (omf i)) /\
        ips_linear v tw /\
        (!i x. i < d /\ x IN v
               ==> tw (sf i x) = sf ((i + 1) MOD d) (tw x) /\
                   tw (omf i x) = omf ((i + 1) MOD d) (tw x)) /\
        (!i x. 0 < i /\ i < d /\ x IN v
               ==> sf i (sf 0 x) = sf 0 (sf i x) /\
                   sf i (omf 0 x) = omf 0 (sf i x) /\
                   omf i (sf 0 x) = sf 0 (omf i x) /\
                   omf i (omf 0 x) = omf 0 (omf i x)) /\
        (!x. x IN v
             ==> sf 0 (sf 0 x) =
                 (\a. (Cx(&q) - Cx(&1)) * sf 0 x a + Cx(&q) * x a)) /\
        (!x. x IN v ==> omf 0 (omf 0 x) = (\a. ce * x a)) /\
        (!x. x IN v
             ==> (\a. sf 0 (omf 0 x) a + omf 0 (sf 0 x) a) =
                 (\a. z * x a + (Cx(&q) - Cx(&1)) * omf 0 x a)) /\
        norm(module_trace complex_ring
               (submodule_generated complex_ring
                  (product_module (:A) (\i:A. ring_module complex_ring)) v)
               tw) <= bet /\
        norm(module_trace complex_ring
               (submodule_generated complex_ring
                  (product_module (:A) (\i:A. ring_module complex_ring)) v)
               (\x. tw (omf 0 x))) <= sqrt(norm ce) * bet /\
        (!lam x. x IN v /\ ~(x = (\a. Cx(&0))) /\
                 sf 0 (omf 0 x) = (\a. lam * x a)
                 ==> P lam) /\
        (!lam. lam pow 2 = ce \/ lam pow 2 = Cx(&q) pow 2 * ce ==> P lam)
        ==> ?l1 l2 c1 c2.
                (!n. module_trace complex_ring
                       (submodule_generated complex_ring
                          (product_module (:A)
                             (\i:A. ring_module complex_ring)) v)
                       (\x. tw (ITER n (\y. sf 0 (omf 0 y)) x)) =
                     c1 * l1 pow n + c2 * l2 pow n) /\
                P l1 /\ P l2 /\ norm c1 + norm c2 <= &2 * bet`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "fam") (CONJUNCTS_THEN2 (LABEL_TAC "lt")
           (CONJUNCTS_THEN2 (LABEL_TAC "rot") (CONJUNCTS_THEN2
             (LABEL_TAC "com") (CONJUNCTS_THEN2 (LABEL_TAC "r1")
               (CONJUNCTS_THEN2 (LABEL_TAC "r2") (CONJUNCTS_THEN2
                 (LABEL_TAC "r3") (CONJUNCTS_THEN2 (LABEL_TAC "bt")
                   (CONJUNCTS_THEN2 (LABEL_TAC "bo") (CONJUNCTS_THEN2
                     (LABEL_TAC "eigP")
                     (LABEL_TAC "insP"))))))))))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SPACE_IMP_SEMI_SPACE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  SUBGOAL_THEN
   `ips_linear (v:(A->complex)->bool)
      ((sf:num->(A->complex)->A->complex) 0) /\
    ips_linear v ((omf:num->(A->complex)->A->complex) 0)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fam" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `b:(A->complex)->bool`; `tw:(A->complex)->A->complex`]
   IPS_MODULE_TRACE_ORTHONORMAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `b:(A->complex)->bool`;
    `sf:num->(A->complex)->A->complex`;
    `omf:num->(A->complex)->A->complex`; `tw:(A->complex)->A->complex`;
    `d:num`; `Cx(&q)`; `ce:complex`; `z:complex`]
   IPS_IWAHORI_HECKE_BLOCK_TRACES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `tt = module_trace complex_ring
           (submodule_generated complex_ring
              (product_module (:A) (\i:A. ring_module complex_ring)) v)
           (tw:(A->complex)->A->complex)` THEN
  ABBREV_TAC
   `tom = module_trace complex_ring
            (submodule_generated complex_ring
               (product_module (:A) (\i:A. ring_module complex_ring)) v)
            (\x:A->complex. (tw:(A->complex)->A->complex)
                 ((omf:num->(A->complex)->A->complex) 0 x))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "f2")) THEN
  SUBGOAL_THEN `&0 <= bet` ASSUME_TAC THENL
   [USE_THEN "bt" MP_TAC THEN CONV_TAC NORM_ARITH; ALL_TAC] THEN
  MP_TAC(SPECL [`z:complex`; `Cx(&q) * ce`] COMPLEX_SUM_PRODUCT_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `l1:complex` (X_CHOOSE_THEN `l2:complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "ls") (LABEL_TAC "lp")))) THEN
  USE_THEN "f2" (MP_TAC o SPECL [`l1:complex`; `l2:complex`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pw") (LABEL_TAC "gn")) THEN
  ASM_CASES_TAC `z pow 2 = ce * (Cx(&q) + Cx(&1)) pow 2` THENL
   [(* the exceptional block *)
    SUBGOAL_THEN `(l1 - l2) pow 2 = ce * (Cx(&q) - Cx(&1)) pow 2`
    (LABEL_TAC "dd") THENL
     [UNDISCH_TAC `z pow 2 = ce * (Cx(&q) + Cx(&1)) pow 2` THEN
      USE_THEN "lp" MP_TAC THEN USE_THEN "ls" MP_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= &q - &1 /\ &0 < sqrt(norm(ce:complex))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `2 <= q` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(l1 - l2:complex) = sqrt(norm(ce:complex)) * (&q - &1)`
    ASSUME_TAC THENL
     [USE_THEN "dd" (MP_TAC o AP_TERM `norm:complex->real`) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; GSYM CX_SUB;
                  COMPLEX_NORM_CX] THEN
      ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> abs x = x`] THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `sqrt(norm(l1 - l2:complex) pow 2)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC POW_2_SQRT THEN
        REWRITE_TAC[NORM_POS_LE];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[SQRT_MUL] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC POW_2_SQRT THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(l1 - l2 = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`l1:complex`; `l2:complex`;
      `(tt * (l1 - l2) + (Cx(&q) - Cx(&1)) * tom) / (Cx(&2) * (l1 - l2))`;
      `(tt * (l1 - l2) - (Cx(&q) - Cx(&1)) * tom) /
       (Cx(&2) * (l1 - l2))`] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN USE_THEN "pw" (MP_TAC o SPEC `n:num`) THEN
      UNDISCH_TAC `~(l1 - l2 = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      USE_THEN "insP" MATCH_MP_TAC THEN
      UNDISCH_TAC `z pow 2 = ce * (Cx(&q) + Cx(&1)) pow 2` THEN
      USE_THEN "lp" MP_TAC THEN USE_THEN "ls" MP_TAC THEN
      CONV_TAC COMPLEX_RING;
      USE_THEN "insP" MATCH_MP_TAC THEN
      UNDISCH_TAC `z pow 2 = ce * (Cx(&q) + Cx(&1)) pow 2` THEN
      USE_THEN "lp" MP_TAC THEN USE_THEN "ls" MP_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM] THEN
    SUBGOAL_THEN
     `norm(tt * (l1 - l2:complex)) <=
      bet * (sqrt(norm(ce:complex)) * (&q - &1)) /\
      norm((Cx(&q) - Cx(&1)) * tom) <=
      bet * (sqrt(norm(ce:complex)) * (&q - &1))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_MUL; GSYM CX_SUB; COMPLEX_NORM_CX] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> abs x = x`] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(&q - &1) * (sqrt(norm(ce:complex)) * bet)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
          ASM_REAL_ARITH_TAC;
          REAL_ARITH_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &2 * (sqrt(norm(ce:complex)) * (&q - &1))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `x <= b /\ y <= b ==> x + y <= &2 * b`) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `norm(tt * (l1 - l2:complex)) + norm((Cx(&q) - Cx(&1)) * tom)` THEN
    (CONJ_TAC THENL [CONV_TAC NORM_ARITH; ASM_REAL_ARITH_TAC]);
    ALL_TAC] THEN
  (* the generic block *)
  SUBGOAL_THEN `tom = Cx(&0)` ASSUME_TAC THENL
   [USE_THEN "f1" MP_TAC THEN
    UNDISCH_TAC `~(z pow 2 = ce * (Cx(&q) + Cx(&1)) pow 2)` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  USE_THEN "gn" MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "g2") THEN
  ASM_CASES_TAC `tt = Cx(&0)` THENL
   [MAP_EVERY EXISTS_TAC
     [`csqrt ce`; `csqrt ce`; `Cx(&0)`; `Cx(&0)`] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN REMOVE_THEN "g2" (MP_TAC o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
      CONV_TAC COMPLEX_RING;
      USE_THEN "insP" MATCH_MP_TAC THEN DISJ1_TAC THEN REWRITE_TAC[CSQRT];
      USE_THEN "insP" MATCH_MP_TAC THEN DISJ1_TAC THEN REWRITE_TAC[CSQRT];
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2) *
    module_trace complex_ring
      (submodule_generated complex_ring
         (product_module (:A) (\i:A. ring_module complex_ring)) v)
      (\x:A->complex. (tw:(A->complex)->A->complex)
           ((sf:num->(A->complex)->A->complex) 0
              ((omf:num->(A->complex)->A->complex) 0 x))) =
    tt * z`
  ASSUME_TAC THENL
   [USE_THEN "g2" (MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[ITER_1; COMPLEX_POW_1] THEN
    USE_THEN "ls" (SUBST1_TAC o SYM) THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `l2 + l1:complex = z /\ l2 * l1 = Cx(&q) * ce`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [COMPLEX_ADD_SYM];
      GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM]] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`l1:complex`; `l2:complex`; `tt / Cx(&2)`; `tt / Cx(&2)`] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "g2" (MP_TAC o SPEC `n:num`) THEN
    CONV_TAC COMPLEX_FIELD;
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `b:(A->complex)->bool`; `(sf:num->(A->complex)->A->complex) 0`;
      `(omf:num->(A->complex)->A->complex) 0`;
      `tw:(A->complex)->A->complex`; `Cx(&q)`; `ce:complex`; `z:complex`;
      `l1:complex`; `l2:complex`] IPS_IWAHORI_HECKE_BLOCK_EIGENVALUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A->complex` STRIP_ASSUME_TAC) THEN
    USE_THEN "eigP" MATCH_MP_TAC THEN EXISTS_TAC `x:A->complex` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `b:(A->complex)->bool`; `(sf:num->(A->complex)->A->complex) 0`;
      `(omf:num->(A->complex)->A->complex) 0`;
      `tw:(A->complex)->A->complex`; `Cx(&q)`; `ce:complex`; `z:complex`;
      `l2:complex`; `l1:complex`] IPS_IWAHORI_HECKE_BLOCK_EIGENVALUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A->complex` STRIP_ASSUME_TAC) THEN
    USE_THEN "eigP" MATCH_MP_TAC THEN EXISTS_TAC `x:A->complex` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    USE_THEN "bt" MP_TAC THEN UNDISCH_TAC `&0 <= bet` THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* d commuting pairs (sf i, omf i), i < d, with the relations: the elements  *)
(* zf i = sf i omf i + omf i sf i + (1 - q) omf i form a commuting family    *)
(* of normal operators (the adjoint of zf i is (norm ce / ce) zf i) that     *)
(* commute with all sf j and omf j.                                          *)
(* ------------------------------------------------------------------------- *)

let IPS_IWAHORI_HECKE_FAMILY = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (sf:num->(A->complex)->A->complex)
    (omf:num->(A->complex)->A->complex) d (q:num) ce.
        ips_space v ip /\ ~(ce = Cx(&0)) /\
        (!i. i < d ==> ips_linear v (sf i) /\ ips_linear v (omf i)) /\
        (!i x. i < d /\ x IN v
               ==> sf i (sf i x) =
                   (\a. (Cx(&q) - Cx(&1)) * sf i x a + Cx(&q) * x a) /\
                   omf i (omf i x) = (\a. ce * x a)) /\
        (!i j x. i < d /\ j < d /\ ~(i = j) /\ x IN v
                 ==> sf i (sf j x) = sf j (sf i x) /\
                     sf i (omf j x) = omf j (sf i x) /\
                     omf i (omf j x) = omf j (omf i x)) /\
        (!i x y. i < d /\ x IN v /\ y IN v
                 ==> ip (sf i x) y = ip x (sf i y) /\
                     ip (omf i x) (omf i y) = Cx(norm ce) * ip x y)
        ==> ?zf. (!i x. zf i x =
                        (\a. sf i (omf i x) a + omf i (sf i x) a +
                             (Cx(&1) - Cx(&q)) * omf i x a)) /\
                 (!i. i < d
                      ==> ips_linear v (zf i) /\
                          (!x y. x IN v /\ y IN v
                                 ==> ip (zf i x) y =
                                     (Cx(norm ce) / ce) * ip x (zf i y))) /\
                 (!i j x. i < d /\ j < d /\ x IN v
                          ==> zf i (sf j x) = sf j (zf i x) /\
                              zf i (omf j x) = omf j (zf i x)) /\
                 (!i j x. i < d /\ j < d /\ x IN v
                          ==> zf i (zf j x) = zf j (zf i x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fam") (CONJUNCTS_THEN2 (LABEL_TAC "rel")
     (CONJUNCTS_THEN2 (LABEL_TAC "com") (LABEL_TAC "adj")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SPACE_IMP_SEMI_SPACE) THEN
  SUBGOAL_THEN
   `?zf:num->(A->complex)->A->complex.
        !i x. zf i x =
              (\a. (sf:num->(A->complex)->A->complex) i
                     ((omf:num->(A->complex)->A->complex) i x) a +
                   omf i (sf i x) a + (Cx(&1) - Cx(&q)) * omf i x a)`
  (X_CHOOSE_THEN `zf:num->(A->complex)->A->complex` (LABEL_TAC "zd")) THENL
   [EXISTS_TAC
     `\(i:num) (x:A->complex) (a:A).
          (sf:num->(A->complex)->A->complex) i
            ((omf:num->(A->complex)->A->complex) i x) a +
          omf i (sf i x) a + (Cx(&1) - Cx(&q)) * omf i x a` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `zf:num->(A->complex)->A->complex` THEN
  (* linearity *)
  SUBGOAL_THEN
   `!i. i < d
        ==> ips_linear (v:(A->complex)->bool)
              ((zf:num->(A->complex)->A->complex) i)`
  (LABEL_TAC "zl") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(zf:num->(A->complex)->A->complex) i =
      (\x a. (sf:num->(A->complex)->A->complex) i
               ((omf:num->(A->complex)->A->complex) i x) a +
             omf i (sf i x) a + (Cx(&1) - Cx(&q)) * omf i x a)`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:A->complex` THEN
      USE_THEN "zd" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `(sf:num->(A->complex)->A->complex) i`;
      `(omf:num->(A->complex)->A->complex) i`; `Cx(&1) - Cx(&q)`]
     IPS_IWAHORI_HECKE_CENTRAL_LINEAR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* commutation with the pairs *)
  SUBGOAL_THEN
   `!i j x. i < d /\ j < d /\ x IN v
            ==> (zf:num->(A->complex)->A->complex) i
                  ((sf:num->(A->complex)->A->complex) j x) =
                sf j (zf i x) /\
                zf i ((omf:num->(A->complex)->A->complex) j x) =
                omf j (zf i x)`
  (LABEL_TAC "zc") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `x:A->complex`] THEN
    STRIP_TAC THEN USE_THEN "zd" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `i:num = j` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL
       [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `(sf:num->(A->complex)->A->complex) j`;
        `(omf:num->(A->complex)->A->complex) j`; `Cx(&q)`; `ce:complex`;
        `x:A->complex`] IPS_IWAHORI_HECKE_CENTRAL_COMMUTES) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `(sf:num->(A->complex)->A->complex) i`;
        `(omf:num->(A->complex)->A->complex) i`;
        `(sf:num->(A->complex)->A->complex) i`;
        `(omf:num->(A->complex)->A->complex) i`;
        `(sf:num->(A->complex)->A->complex) j`;
        `Cx(&1) - Cx(&q)`; `x:A->complex`]
       IPS_IWAHORI_HECKE_CENTRAL_INTERTWINED) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o SYM)];
      MP_TAC(ISPECL
       [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `(sf:num->(A->complex)->A->complex) i`;
        `(omf:num->(A->complex)->A->complex) i`;
        `(sf:num->(A->complex)->A->complex) i`;
        `(omf:num->(A->complex)->A->complex) i`;
        `(omf:num->(A->complex)->A->complex) j`;
        `Cx(&1) - Cx(&q)`; `x:A->complex`]
       IPS_IWAHORI_HECKE_CENTRAL_INTERTWINED) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o SYM)]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "zd" ACCEPT_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:A->complex`; `y:A->complex`] THEN STRIP_TAC THEN
    USE_THEN "zd" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `(sf:num->(A->complex)->A->complex) i`;
      `(omf:num->(A->complex)->A->complex) i`; `Cx(&q)`; `ce:complex`;
      `x:A->complex`; `y:A->complex`] IPS_IWAHORI_HECKE_CENTRAL_NORMAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_CX]; DISCH_THEN ACCEPT_TAC];
    USE_THEN "zc" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `x:A->complex`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "zd" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] THEN
      GEN_REWRITE_TAC RAND_CONV [th]) THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `(sf:num->(A->complex)->A->complex) j`;
      `(omf:num->(A->complex)->A->complex) j`;
      `(sf:num->(A->complex)->A->complex) j`;
      `(omf:num->(A->complex)->A->complex) j`;
      `(zf:num->(A->complex)->A->complex) i`;
      `Cx(&1) - Cx(&q)`; `x:A->complex`]
     IPS_IWAHORI_HECKE_CENTRAL_INTERTWINED) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Three lemmas for the sum over the blocks. The members of the eigenbasis   *)
(* in the joint eigenspace of z have the eigenvalue z for zf 0; the terms of *)
(* the traces of b2 o jr o b1 and of b2 o jr o om o b1 in an orthonormal     *)
(* basis are bounded by norms (Cauchy-Schwarz; jr is an isometry, om one up  *)
(* to sqrt(norm ce)); the traces of t o ts and ts o t for an operator t with *)
(* adjoint ts are the sums of the squares of the norms of the ts e and of    *)
(* the t e over an orthonormal basis.                                        *)
(* ------------------------------------------------------------------------- *)

let IPS_JOINT_EIGENSPACE_FIBRE = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (zf:num->(A->complex)->A->complex) d b z.
        ips_semi_space v ip /\ ~(d = 0) /\ b SUBSET v /\
        ips_orthonormal ip b /\
        (!e i. e IN b /\ i < d ==> ?c. zf i e = (\a. c * e a))
        ==> {e | e IN b /\ !i. i < d ==> zf i e = (\a. z * e a)} SUBSET
            {e | e IN b /\ (@c. zf 0 e = (\a. c * e a)) = z}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "eig"))))) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `e:A->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ee")) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e:A->complex) IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `(b:(A->complex)->bool) SUBSET v` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ip:(A->complex)->(A->complex)->complex) e e = Cx(&1)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ips_orthonormal (ip:(A->complex)->(A->complex)->complex) b` THEN
    REWRITE_TAC[ips_orthonormal] THEN
    DISCH_THEN(MP_TAC o SPECL [`e:A->complex`; `e:A->complex`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(zf:num->(A->complex)->A->complex) 0 e = (\a. z * e a)`
  (LABEL_TAC "z0") THENL
   [USE_THEN "ee" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC IPS_SCALAR_ACTION_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `e:A->complex`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  REMOVE_THEN "z0" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  USE_THEN "eig" (MP_TAC o SPECL [`e:A->complex`; `0`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o SELECT_RULE));;

let IPS_IWAHORI_HECKE_TERM_BOUNDS = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (om:(A->complex)->A->complex) (ce:complex) (jr:(A->complex)->A->complex)
    (b1:(A->complex)->A->complex) (b2:(A->complex)->A->complex)
    (b2s:(A->complex)->A->complex) e.
        ips_semi_space v ip /\ ips_linear v om /\ ips_linear v jr /\
        ips_linear v b1 /\ ips_linear v b2 /\ ips_linear v b2s /\
        (!x y. x IN v /\ y IN v
               ==> ip (om x) (om y) = Cx(norm ce) * ip x y) /\
        (!x y. x IN v /\ y IN v ==> ip (jr x) (jr y) = ip x y) /\
        (!x y. x IN v /\ y IN v ==> ip y (b2 x) = ip (b2s y) x) /\
        e IN v
        ==> norm(ip e (b2 (jr (b1 e)))) <=
            ips_norm ip (b2s e) * ips_norm ip (b1 e) /\
            norm(ip e (b2 (jr (om (b1 e))))) <=
            sqrt(norm ce) * (ips_norm ip (b2s e) * ips_norm ip (b1 e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_linear] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `(b2s:(A->complex)->A->complex) e`;
      `(jr:(A->complex)->A->complex) ((b1:(A->complex)->A->complex) e)`]
     IPS_SEMI_CAUCHY_SCHWARZ) THEN
    REWRITE_TAC[ips_norm] THEN CMPR_DEEP_SIMP_TAC[];
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `(b2s:(A->complex)->A->complex) e`;
      `(jr:(A->complex)->A->complex)
         ((om:(A->complex)->A->complex)
            ((b1:(A->complex)->A->complex) e))`]
     IPS_SEMI_CAUCHY_SCHWARZ) THEN
    REWRITE_TAC[ips_norm] THEN
    CMPR_DEEP_SIMP_TAC[RE_MUL_CX; SQRT_MUL] THEN
    REAL_ARITH_TAC]);;

let IPS_MODULE_TRACE_ADJOINT_SQUARES = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) b
    (t:(A->complex)->A->complex) (ts:(A->complex)->A->complex).
        ips_semi_space v ip /\ FINITE b /\ b SUBSET v /\
        ips_orthonormal ip b /\ ips_span b = v /\
        ips_linear v t /\ ips_linear v ts /\
        (!x y. x IN v /\ y IN v ==> ip y (t x) = ip (ts y) x)
        ==> module_trace complex_ring
              (submodule_generated complex_ring
                 (product_module (:A) (\i:A. ring_module complex_ring)) v)
              (\y. t (ts y)) =
            Cx(sum b (\e. ips_norm ip (ts e) pow 2)) /\
            module_trace complex_ring
              (submodule_generated complex_ring
                 (product_module (:A) (\i:A. ring_module complex_ring)) v)
              (\y. ts (t y)) =
            Cx(sum b (\e. ips_norm ip (t e) pow 2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lt")
       (CONJUNCTS_THEN2 (LABEL_TAC "ls") (LABEL_TAC "adj")))))))) THEN
  SUBGOAL_THEN `!e:A->complex. e IN b ==> e IN v` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  USE_THEN "lt" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
  USE_THEN "ls" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ips_linear]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `b:(A->complex)->bool`;
      `\y:A->complex. (t:(A->complex)->A->complex)
                        ((ts:(A->complex)->A->complex) y)`]
     IPS_MODULE_TRACE_ORTHONORMAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IPS_LINEAR_COMPOSITION THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[GSYM VSUM_CX] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "adj" (MP_TAC o SPECL
     [`(ts:(A->complex)->A->complex) e`; `e:A->complex`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IPS_SEMI_INNER_SELF THEN
    EXISTS_TAC `v:(A->complex)->bool` THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `b:(A->complex)->bool`;
      `\y:A->complex. (ts:(A->complex)->A->complex)
                        ((t:(A->complex)->A->complex) y)`]
     IPS_MODULE_TRACE_ORTHONORMAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IPS_LINEAR_COMPOSITION THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[GSYM VSUM_CX] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `(ts:(A->complex)->A->complex) ((t:(A->complex)->A->complex) e)`;
      `e:A->complex`] IPS_SEMI_INNER_SYM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "adj" (MP_TAC o SPECL
     [`e:A->complex`; `(t:(A->complex)->A->complex) e`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `(t:(A->complex)->A->complex) e`] IPS_SEMI_INNER_SELF) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[CNJ_CX]]);;

(* ------------------------------------------------------------------------- *)
(* THE TRACE EXPANSION. Let v be a finite dimensional inner product space of *)
(* complex functions with d commuting pairs (sf i, omf i), i < d, of         *)
(* operators with the relations of the Iwahori Hecke algebra (q >= 2, ce not *)
(* 0), sf i symmetric and omf i an isometry up to norm ce; let jr be an      *)
(* isometry that carries the pair i to the pair (i + 1) MOD d, and b1, b2    *)
(* operators with adjoints b1s, b2s that commute with the pairs. Let P be a  *)
(* property of complex numbers that holds at the eigenvalues of u = sf 0 o   *)
(* omf 0 on v and at the square roots of ce and of q^2 ce. Then              *)
(*   trace(u^n o b1 o b2 o jr) = sum over j < m of x j * lam j pow n         *)
(* for all n, with P (lam j) and                                             *)
(*   sum of the norm (x j) <= 2 sqrt(trace(b1 o b1s)) sqrt(trace(b2s o b2)). *)
(* Proof: the elements zf i of the pairs are commuting normal operators; v   *)
(* has an orthonormal basis of common eigenvectors; the trace is the sum of  *)
(* the traces on the joint eigenspaces with all eigenvalues equal            *)
(* (IPS_JOINT_EIGENSPACE_TRACE); on each of them IPS_IWAHORI_HECKE_BLOCK     *)
(* applies; the bounds of the blocks add up by Cauchy-Schwarz.               *)
(* ------------------------------------------------------------------------- *)

(* ips_linear s t for a composite of operators that are linear by the        *)
(* assumptions                                                               *)

let rec CMPR_LINEAR_TAC g =
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
   (CONV_TAC(RAND_CONV ETA_CONV) THEN CMPR_LINEAR_TAC) ORELSE
   (MATCH_MP_TAC IPS_LINEAR_COMPOSITION THEN CONJ_TAC THEN
    CMPR_LINEAR_TAC)) g;;

(* EXPAND_TAC for an abbreviation of a set comprehension (other equations   *)
(* with the same variable on the right may be among the assumptions)        *)

let CMPR_EXPAND_SET_TAC (name:string) : tactic =
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    let c = concl th in
    is_eq c && is_var(rhs c) && fst(dest_var(rhs c)) = name &&
    (let hd = fst(strip_comb(lhs c)) in
     is_const hd && fst(dest_const hd) = "GSPEC"))) THEN
  BETA_TAC;;

let IPS_IWAHORI_HECKE_TRACE_EXPANSION = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (sf:num->(A->complex)->A->complex)
    (omf:num->(A->complex)->A->complex) d (q:num) ce
    (jr:(A->complex)->A->complex)
    (b1:(A->complex)->A->complex) (b2:(A->complex)->A->complex)
    (b1s:(A->complex)->A->complex) (b2s:(A->complex)->A->complex)
    (P:complex->bool).
        ips_space v ip /\ ips_finite_dimensional v /\
        ~(d = 0) /\ 2 <= q /\ ~(ce = Cx(&0)) /\
        (!i. i < d ==> ips_linear v (sf i) /\ ips_linear v (omf i)) /\
        (!i x. i < d /\ x IN v
               ==> sf i (sf i x) =
                   (\a. (Cx(&q) - Cx(&1)) * sf i x a + Cx(&q) * x a) /\
                   omf i (omf i x) = (\a. ce * x a)) /\
        (!i j x. i < d /\ j < d /\ ~(i = j) /\ x IN v
                 ==> sf i (sf j x) = sf j (sf i x) /\
                     sf i (omf j x) = omf j (sf i x) /\
                     omf i (omf j x) = omf j (omf i x)) /\
        (!i x y. i < d /\ x IN v /\ y IN v
                 ==> ip (sf i x) y = ip x (sf i y) /\
                     ip (omf i x) (omf i y) = Cx(norm ce) * ip x y) /\
        ips_linear v jr /\ ips_linear v b1 /\ ips_linear v b2 /\
        ips_linear v b1s /\ ips_linear v b2s /\
        (!x y. x IN v /\ y IN v
               ==> ip (jr x) (jr y) = ip x y /\
                   ip y (b1 x) = ip (b1s y) x /\
                   ip y (b2 x) = ip (b2s y) x) /\
        (!i x. i < d /\ x IN v
               ==> jr (sf i x) = sf ((i + 1) MOD d) (jr x) /\
                   jr (omf i x) = omf ((i + 1) MOD d) (jr x) /\
                   b1 (sf i x) = sf i (b1 x) /\
                   b1 (omf i x) = omf i (b1 x) /\
                   b2 (sf i x) = sf i (b2 x) /\
                   b2 (omf i x) = omf i (b2 x)) /\
        (!lam x. x IN v /\ ~(x = (\a. Cx(&0))) /\
                 sf 0 (omf 0 x) = (\a. lam * x a)
                 ==> P lam) /\
        (!lam. lam pow 2 = ce \/ lam pow 2 = Cx(&q) pow 2 * ce ==> P lam)
        ==> ?(m:num) lam x.
                (!n. module_trace complex_ring
                       (submodule_generated complex_ring
                          (product_module (:A)
                             (\i:A. ring_module complex_ring)) v)
                       (\y. ITER n (\y. sf 0 (omf 0 y)) (b1 (b2 (jr y)))) =
                     vsum {j | j < m} (\j. x j * lam j pow n)) /\
                (!j. j < m ==> P(lam j)) /\
                sum {j | j < m} (\j. norm(x j)) <=
                &2 * sqrt(Re(module_trace complex_ring
                               (submodule_generated complex_ring
                                  (product_module (:A)
                                     (\i:A. ring_module complex_ring)) v)
                               (\y. b1 (b1s y)))) *
                     sqrt(Re(module_trace complex_ring
                               (submodule_generated complex_ring
                                  (product_module (:A)
                                     (\i:A. ring_module complex_ring)) v)
                               (\y. b2s (b2 y))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fam")
       (CONJUNCTS_THEN2 (LABEL_TAC "rel") (CONJUNCTS_THEN2 (LABEL_TAC "com")
         (CONJUNCTS_THEN2 (LABEL_TAC "adj") (CONJUNCTS_THEN2 (LABEL_TAC "lj")
           (CONJUNCTS_THEN2 (LABEL_TAC "l1") (CONJUNCTS_THEN2
             (LABEL_TAC "l2") (CONJUNCTS_THEN2 (LABEL_TAC "l1s")
               (CONJUNCTS_THEN2 (LABEL_TAC "l2s") (CONJUNCTS_THEN2
                 (LABEL_TAC "iso") (CONJUNCTS_THEN2 (LABEL_TAC "tw")
                   (CONJUNCTS_THEN2 (LABEL_TAC "eigP")
                     (LABEL_TAC "insP")))))))))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SPACE_IMP_SEMI_SPACE) THEN
  SUBGOAL_THEN `0 < d` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ips_linear (v:(A->complex)->bool)
      ((sf:num->(A->complex)->A->complex) 0) /\
    ips_linear v ((omf:num->(A->complex)->A->complex) 0)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fam" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  (* the family zf *)
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `sf:num->(A->complex)->A->complex`;
    `omf:num->(A->complex)->A->complex`; `d:num`; `q:num`; `ce:complex`]
   IPS_IWAHORI_HECKE_FAMILY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zf:num->(A->complex)->A->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "zd") (CONJUNCTS_THEN2 (LABEL_TAC "zn")
     (CONJUNCTS_THEN2 (LABEL_TAC "zc") (LABEL_TAC "zz"))))) THEN
  SUBGOAL_THEN `~(Cx(norm(ce:complex)) / ce = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_DIV_EQ_0; CX_INJ; COMPLEX_NORM_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A->complex.
        y IN v
        ==> (sf:num->(A->complex)->A->complex) 0 y IN v /\
            (omf:num->(A->complex)->A->complex) 0 y IN v /\
            (jr:(A->complex)->A->complex) y IN v /\
            (b1:(A->complex)->A->complex) y IN v /\
            (b2:(A->complex)->A->complex) y IN v /\
            (b1s:(A->complex)->A->complex) y IN v /\
            (b2s:(A->complex)->A->complex) y IN v`
  (LABEL_TAC "m0") THENL
   [GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC CBDHSC_LINEAR_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* jr, b1, b2 carry the family *)
  SUBGOAL_THEN
   `!i x. i < d /\ x IN v
          ==> (jr:(A->complex)->A->complex)
                ((zf:num->(A->complex)->A->complex) i x) =
              zf ((i + 1) MOD d) (jr x) /\
              (b1:(A->complex)->A->complex) (zf i x) = zf i (b1 x) /\
              (b2:(A->complex)->A->complex) (zf i x) = zf i (b2 x)`
  (LABEL_TAC "zt") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `x:A->complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i + 1) MOD d < d` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
    USE_THEN "zd" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `(sf:num->(A->complex)->A->complex) i`;
        `(omf:num->(A->complex)->A->complex) i`;
        `(sf:num->(A->complex)->A->complex) ((i + 1) MOD d)`;
        `(omf:num->(A->complex)->A->complex) ((i + 1) MOD d)`;
        `jr:(A->complex)->A->complex`; `Cx(&1) - Cx(&q)`; `x:A->complex`]
       IPS_IWAHORI_HECKE_CENTRAL_INTERTWINED) THEN
      ANTS_TAC THENL [CMPR_DEEP_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
      MP_TAC(ISPECL
       [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `(sf:num->(A->complex)->A->complex) i`;
        `(omf:num->(A->complex)->A->complex) i`;
        `(sf:num->(A->complex)->A->complex) i`;
        `(omf:num->(A->complex)->A->complex) i`;
        `b1:(A->complex)->A->complex`; `Cx(&1) - Cx(&q)`; `x:A->complex`]
       IPS_IWAHORI_HECKE_CENTRAL_INTERTWINED) THEN
      ANTS_TAC THENL [CMPR_DEEP_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
      MP_TAC(ISPECL
       [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `(sf:num->(A->complex)->A->complex) i`;
        `(omf:num->(A->complex)->A->complex) i`;
        `(sf:num->(A->complex)->A->complex) i`;
        `(omf:num->(A->complex)->A->complex) i`;
        `b2:(A->complex)->A->complex`; `Cx(&1) - Cx(&q)`; `x:A->complex`]
       IPS_IWAHORI_HECKE_CENTRAL_INTERTWINED) THEN
      ANTS_TAC THENL [CMPR_DEEP_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  (* zf 0 x = z x is the third relation of the pair 0 *)
  SUBGOAL_THEN
   `!z x. (zf:num->(A->complex)->A->complex) 0 x = (\a. z * x a)
          ==> (\a. (sf:num->(A->complex)->A->complex) 0
                     ((omf:num->(A->complex)->A->complex) 0 x) a +
                   omf 0 (sf 0 x) a) =
              (\a. z * x a + (Cx(&q) - Cx(&1)) * omf 0 x a)`
  (LABEL_TAC "z3") THENL
   [REPEAT GEN_TAC THEN USE_THEN "zd" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC MONO_FORALL THEN
    GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REMOVE_THEN "zd" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!i j x. i < d /\ j < d /\ x IN v
            ==> (sf:num->(A->complex)->A->complex) j
                  ((zf:num->(A->complex)->A->complex) i x) =
                zf i (sf j x) /\
                (omf:num->(A->complex)->A->complex) j (zf i x) =
                zf i (omf j x)`
  (LABEL_TAC "zcs") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "zc" (MP_TAC o SPECL [`i:num`; `j:num`; `x:A->complex`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  REMOVE_THEN "zc" (K ALL_TAC) THEN
  (* u = sf 0 o omf 0, its iterates, and the operators of the traces *)
  SUBGOAL_THEN
   `ips_linear (v:(A->complex)->bool)
      (\y. (sf:num->(A->complex)->A->complex) 0
             ((omf:num->(A->complex)->A->complex) 0 y))`
  (LABEL_TAC "lu") THENL [CMPR_LINEAR_TAC; ALL_TAC] THEN
  USE_THEN "lu" (LABEL_TAC "lun" o MATCH_MP IPS_LINEAR_ITER) THEN
  SUBGOAL_THEN
   `!n y:A->complex.
        y IN v
        ==> ITER n (\y. (sf:num->(A->complex)->A->complex) 0
                          ((omf:num->(A->complex)->A->complex) 0 y)) y IN v`
  (LABEL_TAC "mun") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDHSC_LINEAR_IN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n j y. j < d /\ y IN v
            ==> ITER n (\y. (sf:num->(A->complex)->A->complex) 0
                              ((omf:num->(A->complex)->A->complex) 0 y))
                     ((zf:num->(A->complex)->A->complex) j y) =
                zf j (ITER n (\y. sf 0 (omf 0 y)) y)`
  (LABEL_TAC "iu") THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ITER]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `y:A->complex`] THEN STRIP_TAC THEN
    REWRITE_TAC[ITER] THEN CMPR_DEEP_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n i x. i < d /\ x IN v
            ==> ITER n (\y. (sf:num->(A->complex)->A->complex) 0
                              ((omf:num->(A->complex)->A->complex) 0 y))
                  ((b1:(A->complex)->A->complex)
                     ((b2:(A->complex)->A->complex)
                        ((jr:(A->complex)->A->complex)
                           ((zf:num->(A->complex)->A->complex) i x)))) =
                zf ((i + 1) MOD d)
                   (ITER n (\y. sf 0 (omf 0 y)) (b1 (b2 (jr x))))`
  (LABEL_TAC "ian") THENL
   [REPEAT STRIP_TAC THEN CMPR_DEEP_SIMP_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ips_linear (v:(A->complex)->bool)
      (\y. (b1:(A->complex)->A->complex)
             ((b2:(A->complex)->A->complex)
                ((jr:(A->complex)->A->complex) y)))`
  (LABEL_TAC "ltw") THENL [CMPR_LINEAR_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ips_linear (v:(A->complex)->bool)
          (\y. ITER n (\y. (sf:num->(A->complex)->A->complex) 0
                             ((omf:num->(A->complex)->A->complex) 0 y))
                 ((b1:(A->complex)->A->complex)
                    ((b2:(A->complex)->A->complex)
                       ((jr:(A->complex)->A->complex) y))))`
  (LABEL_TAC "lan") THENL [GEN_TAC THEN CMPR_LINEAR_TAC; ALL_TAC] THEN
  (* facts on v in the form in which the blocks use them *)
  SUBGOAL_THEN
   `!e:A->complex.
        e IN v
        ==> norm((ip:(A->complex)->(A->complex)->complex) e
                   ((b2:(A->complex)->A->complex)
                      ((jr:(A->complex)->A->complex)
                         ((b1:(A->complex)->A->complex) e)))) <=
            ips_norm ip ((b2s:(A->complex)->A->complex) e) *
            ips_norm ip (b1 e) /\
            norm(ip e (b2 (jr ((omf:num->(A->complex)->A->complex) 0
                                 (b1 e))))) <=
            sqrt(norm(ce:complex)) *
            (ips_norm ip (b2s e) * ips_norm ip (b1 e))`
  (LABEL_TAC "tb") THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `(omf:num->(A->complex)->A->complex) 0`; `ce:complex`;
      `jr:(A->complex)->A->complex`; `b1:(A->complex)->A->complex`;
      `b2:(A->complex)->A->complex`; `b2s:(A->complex)->A->complex`;
      `e:A->complex`] IPS_IWAHORI_HECKE_TERM_BOUNDS) THEN
    ANTS_TAC THENL [CMPR_DEEP_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i < d /\ x IN v
          ==> (b1:(A->complex)->A->complex)
                ((b2:(A->complex)->A->complex)
                   ((jr:(A->complex)->A->complex)
                      ((sf:num->(A->complex)->A->complex) i x))) =
              sf ((i + 1) MOD d) (b1 (b2 (jr x))) /\
              b1 (b2 (jr ((omf:num->(A->complex)->A->complex) i x))) =
              omf ((i + 1) MOD d) (b1 (b2 (jr x)))`
  (LABEL_TAC "rotv") THENL
   [REPEAT STRIP_TAC THEN CMPR_DEEP_SIMP_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. 0 < i /\ i < d /\ x IN v
          ==> (sf:num->(A->complex)->A->complex) i (sf 0 x) =
              sf 0 (sf i x) /\
              sf i ((omf:num->(A->complex)->A->complex) 0 x) =
              omf 0 (sf i x) /\
              omf i (sf 0 x) = sf 0 (omf i x) /\
              omf i (omf 0 x) = omf 0 (omf i x)`
  (LABEL_TAC "comv") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `x:A->complex`] THEN STRIP_TAC THEN
    USE_THEN "com" (fun th ->
      MP_TAC(SPECL [`i:num`; `0`; `x:A->complex`] th) THEN
      MP_TAC(SPECL [`0`; `i:num`; `x:A->complex`] th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th0 ->
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        DISCH_THEN(fun th1 ->
          REWRITE_TAC[th1; CONJUNCT1(CONJUNCT2 th0)])]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN v
         ==> (sf:num->(A->complex)->A->complex) 0 (sf 0 x) =
             (\a:A. (Cx(&q) - Cx(&1)) * sf 0 x a + Cx(&q) * x a)) /\
    (!x. x IN v
         ==> (omf:num->(A->complex)->A->complex) 0 (omf 0 x) =
             (\a:A. ce * x a))`
  (CONJUNCTS_THEN2 (LABEL_TAC "r1v") (LABEL_TAC "r2v")) THENL
   [CONJ_TAC THEN X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN
    USE_THEN "rel" (MP_TAC o SPECL [`0`; `x:A->complex`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  (* the orthonormal basis of common eigenvectors of the family *)
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `{t | ?i. i < d /\ t = (zf:num->(A->complex)->A->complex) i}`]
   IPS_COMMUTING_NORMAL_EIGENBASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:(A->complex)->A->complex` THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      USE_THEN "zn" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`(zf:num->(A->complex)->A->complex) i`;
        `Cx(norm(ce:complex)) / ce`] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC
       [`t:(A->complex)->A->complex`; `t':(A->complex)->A->complex`;
        `x:A->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
         ASSUME_TAC)) THEN
      USE_THEN "zz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `eb:(A->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "eg0")))))) THEN
  SUBGOAL_THEN
   `!e i. e IN eb /\ i < d
          ==> ?c. (zf:num->(A->complex)->A->complex) i e = (\a. c * e a)`
  (LABEL_TAC "eig") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "eg0" (MP_TAC o SPECL
     [`e:A->complex`; `(zf:num->(A->complex)->A->complex) i`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "eg0" (K ALL_TAC) THEN
  SUBGOAL_THEN `!e:A->complex. e IN eb ==> e IN v` (LABEL_TAC "ebv") THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  (* the traces on v as sums over the eigenvalues of zf 0 *)
  ABBREV_TAC
   `zs = IMAGE (\e:A->complex.
                  @c. (zf:num->(A->complex)->A->complex) 0 e = (\a. c * e a))
               eb` THEN
  SUBGOAL_THEN `FINITE(zs:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "zs" THEN MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. module_trace complex_ring
          (submodule_generated complex_ring
             (product_module (:A) (\i:A. ring_module complex_ring)) v)
          (\y. ITER n (\y. (sf:num->(A->complex)->A->complex) 0
                             ((omf:num->(A->complex)->A->complex) 0 y))
                 ((b1:(A->complex)->A->complex)
                    ((b2:(A->complex)->A->complex)
                       ((jr:(A->complex)->A->complex) y)))) =
        vsum zs
         (\z. module_trace complex_ring
                (submodule_generated complex_ring
                   (product_module (:A) (\i:A. ring_module complex_ring))
                   {x | x IN v /\
                        !i. i < d
                            ==> (zf:num->(A->complex)->A->complex) i x =
                                (\a. z * x a)})
                (\y. ITER n (\y. sf 0 (omf 0 y)) (b1 (b2 (jr y)))))`
  (LABEL_TAC "tsum") THENL
   [X_GEN_TAC `n:num` THEN EXPAND_TAC "zs" THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `zf:num->(A->complex)->A->complex`; `d:num`;
      `Cx(norm(ce:complex)) / ce`; `eb:(A->complex)->bool`;
      `\y. ITER n (\y. (sf:num->(A->complex)->A->complex) 0
                         ((omf:num->(A->complex)->A->complex) 0 y))
             ((b1:(A->complex)->A->complex)
                ((b2:(A->complex)->A->complex)
                   ((jr:(A->complex)->A->complex) y)))`]
     IPS_JOINT_EIGENSPACE_TRACE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the blocks *)
  SUBGOAL_THEN
   `!z. z IN zs
        ==> ?l1 l2 c1 c2.
              (!n. module_trace complex_ring
                     (submodule_generated complex_ring
                        (product_module (:A) (\i:A. ring_module complex_ring))
                        {x | x IN v /\
                             !i. i < d
                                 ==> (zf:num->(A->complex)->A->complex) i x =
                                     (\a. z * x a)})
                     (\y. ITER n
                            (\y. (sf:num->(A->complex)->A->complex) 0
                                   ((omf:num->(A->complex)->A->complex) 0 y))
                            ((b1:(A->complex)->A->complex)
                               ((b2:(A->complex)->A->complex)
                                  ((jr:(A->complex)->A->complex) y)))) =
                   c1 * l1 pow n + c2 * l2 pow n) /\
              (P:complex->bool) l1 /\ P l2 /\
              norm c1 + norm c2 <=
              &2 * sum {e | e IN eb /\ !i. i < d ==> zf i e = (\a. z * e a)}
                       (\e. ips_norm
                              (ip:(A->complex)->(A->complex)->complex)
                              ((b2s:(A->complex)->A->complex) e) *
                            ips_norm ip (b1 e))`
  (LABEL_TAC "blocks") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `zf:num->(A->complex)->A->complex`; `d:num`;
      `Cx(norm(ce:complex)) / ce`; `eb:(A->complex)->bool`; `z:complex`]
     IPS_JOINT_EIGENSPACE_BASIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `blk = {x:A->complex |
               x IN v /\
               !i. i < d
                   ==> (zf:num->(A->complex)->A->complex) i x =
                       (\a. z * x a)}` THEN
    ABBREV_TAC
     `ez = {e:A->complex |
              e IN eb /\
              !i. i < d
                  ==> (zf:num->(A->complex)->A->complex) i e =
                      (\a. z * e a)}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ips_semi_space (blk:(A->complex)->bool)
        (ip:(A->complex)->(A->complex)->complex)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IPS_SPACE_IMP_SEMI_SPACE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\a:A. Cx(&0)) IN blk /\
      (!x y:A->complex. x IN blk /\ y IN blk ==> (\a. x a + y a) IN blk) /\
      (!c (x:A->complex). x IN blk ==> (\a. c * x a) IN blk)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC CBDHSC_SUBSPACE THEN
      EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A->complex.
          x IN blk
          ==> x IN v /\
              (zf:num->(A->complex)->A->complex) 0 x = (\a. z * x a)`
    (LABEL_TAC "bv") THENL
     [CMPR_EXPAND_SET_TAC "blk" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!e:A->complex. e IN ez ==> e IN v` (LABEL_TAC "ezv") THENL
     [EXPAND_TAC "ez" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN CMPR_DEEP_SIMP_TAC[];
      ALL_TAC] THEN
    (* linear operators on the block *)
    SUBGOAL_THEN
     `!t:(A->complex)->A->complex.
          ips_linear v t /\
          (!i x. i < d /\ x IN v
                 ==> t ((zf:num->(A->complex)->A->complex) i x) =
                     zf i (t x))
          ==> ips_linear blk t`
    (LABEL_TAC "bl") THENL
     [X_GEN_TAC `t:(A->complex)->A->complex` THEN STRIP_TAC THEN
      CMPR_EXPAND_SET_TAC "blk" THEN
      MATCH_MP_TAC IPS_JOINT_EIGENSPACE_LINEAR THEN
      EXISTS_TAC `\i:num. i` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:(A->complex)->A->complex.
          ips_linear v t /\
          (!i x. i < d /\ x IN v
                 ==> t ((zf:num->(A->complex)->A->complex) i x) =
                     zf ((i + 1) MOD d) (t x))
          ==> ips_linear blk t`
    (LABEL_TAC "br") THENL
     [X_GEN_TAC `t:(A->complex)->A->complex` THEN STRIP_TAC THEN
      CMPR_EXPAND_SET_TAC "blk" THEN
      MATCH_MP_TAC IPS_JOINT_EIGENSPACE_LINEAR THEN
      EXISTS_TAC `\i:num. (i + 1) MOD d` THEN
      ASM_REWRITE_TAC[MOD_ADD1_ONTO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < d
          ==> ips_linear (blk:(A->complex)->bool)
                ((sf:num->(A->complex)->A->complex) i) /\
              ips_linear blk ((omf:num->(A->complex)->A->complex) i)`
    (LABEL_TAC "famb") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
      USE_THEN "bl" MATCH_MP_TAC THEN CMPR_DEEP_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ips_linear (blk:(A->complex)->bool)
        ((sf:num->(A->complex)->A->complex) 0) /\
      ips_linear blk ((omf:num->(A->complex)->A->complex) 0)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "famb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ips_linear (blk:(A->complex)->bool) (jr:(A->complex)->A->complex) /\
      ips_linear blk (b1:(A->complex)->A->complex) /\
      ips_linear blk (b2:(A->complex)->A->complex)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "br" MATCH_MP_TAC; USE_THEN "bl" MATCH_MP_TAC;
        USE_THEN "bl" MATCH_MP_TAC] THEN
      CMPR_DEEP_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ips_linear (blk:(A->complex)->bool)
        (\y. (b1:(A->complex)->A->complex)
               ((b2:(A->complex)->A->complex)
                  ((jr:(A->complex)->A->complex) y))) /\
      ips_linear blk
        (\y. (sf:num->(A->complex)->A->complex) 0
               ((omf:num->(A->complex)->A->complex) 0 y)) /\
      ips_linear blk (\y. b2 (jr y)) /\
      ips_linear blk (\x. b2 (jr (b1 x))) /\
      ips_linear blk (\y. b2 (jr (omf 0 y))) /\
      ips_linear blk (\x. b2 (jr (omf 0 (b1 x))))`
    (CONJUNCTS_THEN2 (LABEL_TAC "ltwb") (CONJUNCTS_THEN2 (LABEL_TAC "lub")
      STRIP_ASSUME_TAC)) THENL
     [REPEAT CONJ_TAC THEN CMPR_LINEAR_TAC; ALL_TAC] THEN
    USE_THEN "lub" (LABEL_TAC "lunb" o MATCH_MP IPS_LINEAR_ITER) THEN
    MP_TAC(ISPECL
     [`blk:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `ez:(A->complex)->bool`;
      `\y. (b1:(A->complex)->A->complex)
             ((b2:(A->complex)->A->complex)
                ((jr:(A->complex)->A->complex) y))`]
     IPS_MODULE_TRACE_ORTHONORMAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    (* the two trace bounds *)
    SUBGOAL_THEN
     `norm(module_trace complex_ring
             (submodule_generated complex_ring
                (product_module (:A) (\i:A. ring_module complex_ring)) blk)
             (\y. (b1:(A->complex)->A->complex)
                    ((b2:(A->complex)->A->complex)
                       ((jr:(A->complex)->A->complex) y)))) <=
      sum ez (\e. ips_norm (ip:(A->complex)->(A->complex)->complex)
                    ((b2s:(A->complex)->A->complex) e) *
                  ips_norm ip (b1 e))`
    (LABEL_TAC "bt") THENL
     [MP_TAC(ISPECL
       [`blk:(A->complex)->bool`; `ez:(A->complex)->bool`;
        `b1:(A->complex)->A->complex`;
        `\y. (b2:(A->complex)->A->complex)
               ((jr:(A->complex)->A->complex) y)`]
       IPS_MODULE_TRACE_SYM) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`blk:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `ez:(A->complex)->bool`;
        `\x. (b2:(A->complex)->A->complex)
               ((jr:(A->complex)->A->complex)
                  ((b1:(A->complex)->A->complex) x))`]
       IPS_MODULE_TRACE_ORTHONORMAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      USE_THEN "tb" (MP_TAC o SPEC `e:A->complex`) THEN
      (ANTS_TAC THENL [CMPR_DEEP_SIMP_TAC[]; SIMP_TAC[]]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(module_trace complex_ring
             (submodule_generated complex_ring
                (product_module (:A) (\i:A. ring_module complex_ring)) blk)
             (\x. (b1:(A->complex)->A->complex)
                    ((b2:(A->complex)->A->complex)
                       ((jr:(A->complex)->A->complex)
                          ((omf:num->(A->complex)->A->complex) 0 x))))) <=
      sqrt(norm(ce:complex)) *
      sum ez (\e. ips_norm (ip:(A->complex)->(A->complex)->complex)
                    ((b2s:(A->complex)->A->complex) e) *
                  ips_norm ip (b1 e))`
    (LABEL_TAC "bo") THENL
     [MP_TAC(ISPECL
       [`blk:(A->complex)->bool`; `ez:(A->complex)->bool`;
        `b1:(A->complex)->A->complex`;
        `\y. (b2:(A->complex)->A->complex)
               ((jr:(A->complex)->A->complex)
                  ((omf:num->(A->complex)->A->complex) 0 y))`]
       IPS_MODULE_TRACE_SYM) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`blk:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `ez:(A->complex)->bool`;
        `\x. (b2:(A->complex)->A->complex)
               ((jr:(A->complex)->A->complex)
                  ((omf:num->(A->complex)->A->complex) 0
                     ((b1:(A->complex)->A->complex) x)))`]
       IPS_MODULE_TRACE_ORTHONORMAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[GSYM SUM_LMUL] THEN
      MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      USE_THEN "tb" (MP_TAC o SPEC `e:A->complex`) THEN
      (ANTS_TAC THENL [CMPR_DEEP_SIMP_TAC[]; SIMP_TAC[]]);
      ALL_TAC] THEN
    (* the hypotheses of the block lemma on the block *)
    SUBGOAL_THEN
     `(!i x. i < d /\ x IN blk
             ==> (b1:(A->complex)->A->complex)
                   ((b2:(A->complex)->A->complex)
                      ((jr:(A->complex)->A->complex)
                         ((sf:num->(A->complex)->A->complex) i x))) =
                 sf ((i + 1) MOD d) (b1 (b2 (jr x))) /\
                 b1 (b2 (jr ((omf:num->(A->complex)->A->complex) i x))) =
                 omf ((i + 1) MOD d) (b1 (b2 (jr x)))) /\
      (!i x. 0 < i /\ i < d /\ x IN blk
             ==> sf i (sf 0 x) = sf 0 (sf i x) /\
                 sf i (omf 0 x) = omf 0 (sf i x) /\
                 omf i (sf 0 x) = sf 0 (omf i x) /\
                 omf i (omf 0 x) = omf 0 (omf i x)) /\
      (!x. x IN blk
           ==> sf 0 (sf 0 x) =
               (\a:A. (Cx(&q) - Cx(&1)) * sf 0 x a + Cx(&q) * x a)) /\
      (!x. x IN blk ==> omf 0 (omf 0 x) = (\a:A. ce * x a)) /\
      (!x. x IN blk
           ==> (\a:A. sf 0 (omf 0 x) a + omf 0 (sf 0 x) a) =
               (\a. z * x a + (Cx(&q) - Cx(&1)) * omf 0 x a)) /\
      (!lam x. x IN blk /\ ~(x = (\a:A. Cx(&0))) /\
               sf 0 (omf 0 x) = (\a. lam * x a)
               ==> (P:complex->bool) lam)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "rotv" MATCH_MP_TAC THEN CMPR_DEEP_SIMP_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "comv" MATCH_MP_TAC THEN CMPR_DEEP_SIMP_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "r1v" MATCH_MP_TAC THEN CMPR_DEEP_SIMP_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "r2v" MATCH_MP_TAC THEN CMPR_DEEP_SIMP_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "z3" MATCH_MP_TAC THEN CMPR_DEEP_SIMP_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "eigP" MATCH_MP_TAC THEN
        EXISTS_TAC `x:A->complex` THEN CMPR_DEEP_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`blk:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `ez:(A->complex)->bool`; `sf:num->(A->complex)->A->complex`;
      `omf:num->(A->complex)->A->complex`;
      `\y. (b1:(A->complex)->A->complex)
             ((b2:(A->complex)->A->complex)
                ((jr:(A->complex)->A->complex) y))`;
      `d:num`; `q:num`; `ce:complex`; `z:complex`; `P:complex->bool`;
      `sum ez (\e. ips_norm (ip:(A->complex)->(A->complex)->complex)
                     ((b2s:(A->complex)->A->complex) e) *
                   ips_norm ip ((b1:(A->complex)->A->complex) e))`]
     IPS_IWAHORI_HECKE_BLOCK) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l1:complex` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l2:complex` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c1:complex` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c2:complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "id") STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`blk:(A->complex)->bool`; `ez:(A->complex)->bool`;
      `ITER n (\y. (sf:num->(A->complex)->A->complex) 0
                     ((omf:num->(A->complex)->A->complex) 0 y))`;
      `\y. (b1:(A->complex)->A->complex)
             ((b2:(A->complex)->A->complex)
                ((jr:(A->complex)->A->complex) y))`]
     IPS_MODULE_TRACE_SYM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "id" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  (* the sum over the blocks *)
  MP_TAC(ISPECL
   [`P:complex->bool`;
    `\z n. module_trace complex_ring
             (submodule_generated complex_ring
                (product_module (:A) (\i:A. ring_module complex_ring))
                {x | x IN v /\
                     !i. i < d
                         ==> (zf:num->(A->complex)->A->complex) i x =
                             (\a. z * x a)})
             (\y. ITER n (\y. (sf:num->(A->complex)->A->complex) 0
                                ((omf:num->(A->complex)->A->complex) 0 y))
                    ((b1:(A->complex)->A->complex)
                       ((b2:(A->complex)->A->complex)
                          ((jr:(A->complex)->A->complex) y))))`;
    `\z. &2 * sum {e | e IN eb /\
                       !i. i < d
                           ==> (zf:num->(A->complex)->A->complex) i e =
                               (\a. z * e a)}
                  (\e. ips_norm (ip:(A->complex)->(A->complex)->complex)
                         ((b2s:(A->complex)->A->complex) e) *
                       ips_norm ip ((b1:(A->complex)->A->complex) e))`;
    `zs:complex->bool`] EXPONENTIAL_SUMS_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `lam:num->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:num->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e3"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "tsum" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "e1" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum zs
     (\z. &2 * sum {e | e IN eb /\
                        !i. i < d
                            ==> (zf:num->(A->complex)->A->complex) i e =
                                (\a. z * e a)}
                   (\e. ips_norm (ip:(A->complex)->(A->complex)->complex)
                          ((b2s:(A->complex)->A->complex) e) *
                        ips_norm ip ((b1:(A->complex)->A->complex) e)))` THEN
  CONJ_TAC THENL [USE_THEN "e3" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  (* the two traces of the bound as sums of squares over the basis *)
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `eb:(A->complex)->bool`; `b1:(A->complex)->A->complex`]
   IPS_MODULE_TRACE_ORTHONORMAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  SUBGOAL_THEN
   `module_trace complex_ring
      (submodule_generated complex_ring
         (product_module (:A) (\i:A. ring_module complex_ring)) v)
      (\y. (b1:(A->complex)->A->complex)
             ((b1s:(A->complex)->A->complex) y)) =
    Cx(sum eb (\e. ips_norm (ip:(A->complex)->(A->complex)->complex)
                     (b1 e) pow 2)) /\
    module_trace complex_ring
      (submodule_generated complex_ring
         (product_module (:A) (\i:A. ring_module complex_ring)) v)
      (\y. (b2s:(A->complex)->A->complex)
             ((b2:(A->complex)->A->complex) y)) =
    Cx(sum eb (\e. ips_norm ip (b2s e) pow 2))`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`v:(A->complex)->bool`; `eb:(A->complex)->bool`;
        `b1:(A->complex)->A->complex`; `b1s:(A->complex)->A->complex`]
       IPS_MODULE_TRACE_SYM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `eb:(A->complex)->bool`; `b1:(A->complex)->A->complex`;
        `b1s:(A->complex)->A->complex`]
       IPS_MODULE_TRACE_ADJOINT_SQUARES) THEN
      ANTS_TAC THENL
       [CMPR_DEEP_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      MP_TAC(ISPECL
       [`v:(A->complex)->bool`; `eb:(A->complex)->bool`;
        `b2s:(A->complex)->A->complex`; `b2:(A->complex)->A->complex`]
       IPS_MODULE_TRACE_SYM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `eb:(A->complex)->bool`; `b2:(A->complex)->A->complex`;
        `b2s:(A->complex)->A->complex`]
       IPS_MODULE_TRACE_ADJOINT_SQUARES) THEN
      ANTS_TAC THENL
       [CMPR_DEEP_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
    ALL_TAC] THEN
  REWRITE_TAC[RE_CX] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!a c s1 s2. a <= c /\ c <= s2 * s1 ==> &2 * a <= &2 * s1 * s2`) THEN
  EXISTS_TAC
   `sum eb (\e:A->complex.
              ips_norm (ip:(A->complex)->(A->complex)->complex)
                ((b2s:(A->complex)->A->complex) e) *
              ips_norm ip ((b1:(A->complex)->A->complex) e))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum zs
       (\z. sum {e:A->complex |
                   e IN eb /\
                   (@c. (zf:num->(A->complex)->A->complex) 0 e =
                        (\a. c * e a)) = z}
                (\e. ips_norm (ip:(A->complex)->(A->complex)->complex)
                       ((b2s:(A->complex)->A->complex) e) *
                     ips_norm ip ((b1:(A->complex)->A->complex) e)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `eb:(A->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[SUBSET; IN_ELIM_THM];
        MATCH_MP_TAC IPS_JOINT_EIGENSPACE_FIBRE THEN
        MAP_EVERY EXISTS_TAC
         [`v:(A->complex)->bool`;
          `ip:(A->complex)->(A->complex)->complex`] THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `e:A->complex` THEN
        REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
        MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
        EXISTS_TAC `v:(A->complex)->bool` THEN CMPR_DEEP_SIMP_TAC[]];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      MP_TAC(ISPECL
       [`\e:A->complex.
           @c. (zf:num->(A->complex)->A->complex) 0 e = (\a. c * e a)`;
        `\e:A->complex.
           ips_norm (ip:(A->complex)->(A->complex)->complex)
             ((b2s:(A->complex)->A->complex) e) *
           ips_norm ip ((b1:(A->complex)->A->complex) e)`;
        `eb:(A->complex)->bool`; `zs:complex->bool`] SUM_GROUP) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[SUBSET_REFL]];
    MP_TAC(ISPECL
     [`eb:(A->complex)->bool`;
      `\e:A->complex.
         ips_norm (ip:(A->complex)->(A->complex)->complex)
           ((b2s:(A->complex)->A->complex) e)`;
      `\e:A->complex.
         ips_norm (ip:(A->complex)->(A->complex)->complex)
           ((b1:(A->complex)->A->complex) e)`]
     SUM_CAUCHY_SCHWARZ_SQRT) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Weighted pairings on a space of functions (for the pairing of the cusp    *)
(* spectrum on a class space). The integral of a function that is not        *)
(* integrable is 0 (measure_integral of FLT/measurespace.ml), so a           *)
(* DEFINITE weighted square "integral of v * cnj v * wt" on a subspace makes *)
(* all the squares integrable, hence (polarization) all the products         *)
(* u * cnj w * wt, and the pairing is an inner product on the subspace.      *)
(* MEASURE_REAL_INTEGRABLE_NEG_EQ, MEASURE_INTEGRABLE_CNJ and                *)
(* MEASURE_INTEGRAL_CNJ of FLT/cbd_hs_kernel.ml are used.                    *)
(* ------------------------------------------------------------------------- *)

let CMPR_INTEGRABLE_LMUL = prove
 (`!(m:B measure_space) (f:B->complex) a.
        measure_integrable m f ==> measure_integrable m (\x. a * f x)`,
  SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]);;

let CMPR_INTEGRABLE_ADD = prove
 (`!(m:B measure_space) (f:B->complex) f2.
        measure_integrable m f /\ measure_integrable m f2
        ==> measure_integrable m (\x. f x + f2 x)`,
  SIMP_TAC[MEASURE_INTEGRAL_ADD]);;

let MEASURE_INTEGRABLE_POLARIZATION = prove
 (`!(m:B measure_space) (wt:B->complex) (s:(B->complex)->bool).
        (!x y. x IN s /\ y IN s ==> (\a. x a + y a) IN s) /\
        (!c x. x IN s ==> (\a. c * x a) IN s) /\
        (!v. v IN s ==> measure_integrable m (\x. v x * cnj(v x) * wt x))
        ==> !u w. u IN s /\ w IN s
                  ==> measure_integrable m (\x. u x * cnj(w x) * wt x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "sq"))) THEN
  MAP_EVERY X_GEN_TAC [`u:B->complex`; `w:B->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. measure_integrable (m:B measure_space)
          (\x. c * ((u x + c * w x) * cnj(u x + c * w x) * wt x))`
  (LABEL_TAC "tm") THENL
   [X_GEN_TAC `c:complex` THEN
    USE_THEN "sq" (MP_TAC o SPEC `\a:B. (u:B->complex) a + c * w a`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `c:complex` o
      MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:B. (u:B->complex) x * cnj(w x) * wt x) =
    (\x. inv(Cx(&4)) *
         ((\x. (\x. Cx(&1) *
                    ((u x + Cx(&1) * w x) * cnj(u x + Cx(&1) * w x) * wt x))
               x +
               (\x. --Cx(&1) *
                    ((u x + --Cx(&1) * w x) * cnj(u x + --Cx(&1) * w x) *
                     wt x)) x) x +
          (\x. (\x. ii * ((u x + ii * w x) * cnj(u x + ii * w x) * wt x)) x +
               (\x. --ii *
                    ((u x + --ii * w x) * cnj(u x + --ii * w x) * wt x)) x)
          x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_II; CNJ_CX] THEN
    GEN_TAC THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC CMPR_INTEGRABLE_LMUL THEN
  MATCH_MP_TAC CMPR_INTEGRABLE_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC CMPR_INTEGRABLE_ADD THEN ASM_REWRITE_TAC[]);;

let IPS_SPACE_WEIGHTED_PAIRING = prove
 (`!(m:B measure_space) (wt:B->real) (s:(B->complex)->bool).
        (\a. Cx(&0)) IN s /\
        (!x y. x IN s /\ y IN s ==> (\a. x a + y a) IN s) /\
        (!c x. x IN s ==> (\a. c * x a) IN s) /\
        (!v. v IN s
             ==> real(measure_integral m
                        (\x. v x * cnj(v x) * Cx(wt x))) /\
                 &0 <= Re(measure_integral m
                            (\x. v x * cnj(v x) * Cx(wt x))) /\
                 (measure_integral m (\x. v x * cnj(v x) * Cx(wt x)) =
                  Cx(&0)
                  ==> v = (\a. Cx(&0))))
        ==> ips_space s
              (\u v. measure_integral m (\x. v x * cnj(u x) * Cx(wt x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pos")))) THEN
  (* the squares are integrable: otherwise the integral is 0 *)
  SUBGOAL_THEN
   `!v:B->complex.
        v IN s
        ==> measure_integrable m (\x. v x * cnj(v x) * Cx((wt:B->real) x))`
  (LABEL_TAC "sq") THENL
   [X_GEN_TAC `v:B->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> p) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "pos" (MP_TAC o SPEC `v:B->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  (* so are all the products *)
  MP_TAC(ISPECL
   [`m:B measure_space`; `\x:B. Cx((wt:B->real) x)`;
    `s:(B->complex)->bool`] MEASURE_INTEGRABLE_POLARIZATION) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pr")] THEN
  REWRITE_TAC[ips_space] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B->complex`; `y:B->complex`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_CNJ] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; CNJ_MUL; CNJ_CNJ; CNJ_CX] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`x:B->complex`; `y:B->complex`; `z:B->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`m:B measure_space`;
      `\a:B. (y:B->complex) a * cnj(x a) * Cx((wt:B->real) a)`;
      `\a:B. (z:B->complex) a * cnj(x a) * Cx((wt:B->real) a)`]
     MEASURE_INTEGRAL_ADD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`c:complex`; `x:B->complex`; `y:B->complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    X_GEN_TAC `x:B->complex` THEN DISCH_TAC THEN
    USE_THEN "pos" (MP_TAC o SPEC `x:B->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    X_GEN_TAC `x:B->complex` THEN STRIP_TAC THEN
    USE_THEN "pos" (MP_TAC o SPEC `x:B->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* The trace of a linear operator on a space with no vector other than 0.    *)

let IPS_MODULE_TRACE_TRIVIAL = prove
 (`!(v:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->A->complex).
        ips_space v ip /\ ips_finite_dimensional v /\
        (!x. x IN v ==> x = (\a. Cx(&0))) /\ ips_linear v t
        ==> module_trace complex_ring
              (submodule_generated complex_ring
                 (product_module (:A) (\i:A. ring_module complex_ring)) v)
              t = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "triv") ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`]
   IPS_FINITE_DIMENSIONAL_ORTHONORMAL_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(A->complex)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SPACE_IMP_SEMI_SPACE) THEN
  SUBGOAL_THEN `b:(A->complex)->bool = {}` SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN X_GEN_TAC `e:A->complex` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(e:A->complex) IN v` ASSUME_TAC THENL
     [UNDISCH_TAC `(b:(A->complex)->bool) SUBSET v` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "triv" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST_ALL_TAC] THEN
    UNDISCH_TAC
     `ips_orthonormal (ip:(A->complex)->(A->complex)->complex) b` THEN
    REWRITE_TAC[ips_orthonormal] THEN
    DISCH_THEN(MP_TAC o SPECL [`(\a. Cx(&0)):A->complex`;
                               `(\a. Cx(&0)):A->complex`]) THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `(\a. Cx(&0)):A->complex`] IPS_SEMI_INNER_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `{}:(A->complex)->bool`; `t:(A->complex)->A->complex`]
   IPS_MODULE_TRACE_ORTHONORMAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]);;

(* ========================================================================= *)
(* PART 2. The class spaces and the Iwahori operators.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A class space with the pairing of the cusp spectrum is an inner product   *)
(* space in the sense of the files on Hilbert spaces (whose forms are linear *)
(* in the SECOND argument: ip u v = spectrum_pairing k s0 md v u). From      *)
(* GPS_CLASS_SUBSPACE and STF_CLASS_POSITIVE alone, by                       *)
(* IPS_SPACE_WEIGHTED_PAIRING.                                               *)
(* ------------------------------------------------------------------------- *)

let CMPR_CLASS_IPS_SPACE = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s lev
        ==> ips_space (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                      (\u v. spectrum_pairing k s0 md v u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[spectrum_pairing] THEN
  MP_TAC(ISPECL
   [`restrict_measure
       (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       (s0:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
    `\x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x) rpow --md`;
    `cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb`]
   IPS_SPACE_WEIGHTED_PAIRING) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "s0"; cmpr_v "xc"; cmpr_v "s"; cmpr_v "lev";
    cmpr_v "tb"] GPS_CLASS_SUBSPACE MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC STF_CLASS_POSITIVE THEN
  MAP_EVERY CMPR_EXISTS_TAC ["alpha"; "beta"; "xc"; "lev"; "s"; "tb"] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The operators of the Iwahori Hecke algebra at a prime u of the level on a *)
(* class space, in the vocabulary of the files on Hilbert spaces (from       *)
(* REG_IWAHORI_OPERATORS): linear, with the two relations, S symmetric and   *)
(* Om an isometry up to the norm of the central value.                       *)
(* ------------------------------------------------------------------------- *)

let CMPR_IWAHORI_CLASS_OPERATORS = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb u.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        u IN s /\ cbd_iwahori_at k u lev
        ==> ips_linear (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                       (cbd_iwahori_s k u) /\
            ips_linear (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                       (cbd_iwahori_om k u) /\
            (!x. x IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                 ==> cbd_iwahori_s k u (cbd_iwahori_s k u x) =
                     (\a. (Cx(&(ideal_norm (ring_of_integers k) u)) -
                           Cx(&1)) * cbd_iwahori_s k u x a +
                          Cx(&(ideal_norm (ring_of_integers k) u)) * x a) /\
                     cbd_iwahori_om k u (cbd_iwahori_om k u x) =
                     (\a. xc(uniformizer_idele k u) * x a)) /\
            (!x y. x IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
                   y IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                   ==> spectrum_pairing k s0 md y (cbd_iwahori_s k u x) =
                       spectrum_pairing k s0 md (cbd_iwahori_s k u y) x /\
                       spectrum_pairing k s0 md (cbd_iwahori_om k u y)
                                                (cbd_iwahori_om k u x) =
                       Cx(norm(xc(uniformizer_idele k u))) *
                       spectrum_pairing k s0 md y x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "alpha"; cmpr_v "beta"; cmpr_v "s0"; cmpr_v "xc";
    cmpr_v "md"; cmpr_v "lev"; cmpr_v "s"; cmpr_v "tb"]
   REG_IWAHORI_OPERATORS MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `u:A->bool` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `wsp = cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (CONJUNCTS_THEN2
   (LABEL_TAC "a2") (CONJUNCTS_THEN2 (LABEL_TAC "a3") (CONJUNCTS_THEN2
     (K ALL_TAC) (LABEL_TAC "a5"))))) THEN
  REWRITE_TAC[ips_linear; spectrum_pairing] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "a1" (fun th -> SIMP_TAC[th]);
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "a2" (fun th -> CMPR_SPEC_TAC
     [cmpr_v "x"; cmpr_v "y"; cmpr_t `Cx(&1)`; cmpr_t `Cx(&1)`] th
     MP_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN SIMP_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "a2" (fun th -> CMPR_SPEC_TAC
     [cmpr_v "x"; cmpr_v "x"; cmpr_v "c"; cmpr_t `Cx(&0)`] th MP_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN SIMP_TAC[];
    USE_THEN "a1" (fun th -> SIMP_TAC[th]);
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "a2" (fun th -> CMPR_SPEC_TAC
     [cmpr_v "x"; cmpr_v "y"; cmpr_t `Cx(&1)`; cmpr_t `Cx(&1)`] th
     MP_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN SIMP_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "a2" (fun th -> CMPR_SPEC_TAC
     [cmpr_v "x"; cmpr_v "x"; cmpr_v "c"; cmpr_t `Cx(&0)`] th MP_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN SIMP_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "a3" (fun th -> CMPR_SPEC_TAC [cmpr_v "x"] th MP_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CX_SUB] THEN SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "a5" (fun th -> CMPR_SPEC_TAC [cmpr_v "y"; cmpr_v "x"] th
     MP_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* CMP_IWAHORI_TRACE_EXPANSION: on a class space with d Iwahori primes w i   *)
(* rotated by an isometry J, the trace of U^n B1 B2 J is a finite sum of     *)
(* exponentials with located points and coefficients bounded by 2 times the  *)
(* Hilbert-Schmidt norms. The instance of IPS_IWAHORI_HECKE_TRACE_EXPANSION  *)
(* for the class space (an inner product space by CMPR_CLASS_IPS_SPACE) and  *)
(* the operators of REG_IWAHORI_OPERATORS; the points are located by         *)
(* REG_IWAHORI_EIGENVALUES (third clause). Without a finite basis, and on a  *)
(* class space without a nonzero member, all traces are 0 and m = 0. The     *)
(* central value ce is not 0 as soon as the space has a nonzero member (an   *)
(* eigenvalue of U exists and is located).                                   *)
(* ------------------------------------------------------------------------- *)

let CMPR_STABLE_LINEAR_EQ = prove
 (`!(s:(B->complex)->bool) t. is_stable_linear_on s t <=> ips_linear s t`,
  REWRITE_TAC[is_stable_linear_on; ips_linear]);;

let CMPR_ZERO_OR_NONZERO = prove
 (`!(v:(B->complex)->bool).
        (!x. x IN v ==> x = (\a. Cx(&0))) \/
        (?x. x IN v /\ ~(x = (\a. Cx(&0))))`,
  MESON_TAC[]);;

(* the facts of the prime w i, then the operators at it (the goal gets the   *)
(* conclusion of CMPR_IWAHORI_CLASS_OPERATORS as an antecedent)              *)

let CMPR_CLASS_OPS_TAC : tactic =
  USE_THEN "wi" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "alpha"; cmpr_v "beta"; cmpr_v "s0"; cmpr_v "xc";
    cmpr_v "md"; cmpr_v "lev"; cmpr_v "s"; cmpr_v "tb";
    cmpr_t `(w:num->A->bool) i`]
   CMPR_IWAHORI_CLASS_OPERATORS MP_TAC THEN
  ASM_REWRITE_TAC[];;

(* the end of the cases in which all traces are 0 *)

let CMPR_EMPTY_EXPANSION_TAC : tactic =
  MAP_EVERY EXISTS_TAC
   [`0`; `(\j. Cx(&0)):num->complex`; `(\j. Cx(&0)):num->complex`] THEN
  REWRITE_TAC[CONJUNCT1 NUMSEG_CLAUSES_LT; VSUM_CLAUSES; SUM_CLAUSES;
              CONJUNCT1 LT; RE_CX; SQRT_0; COMPLEX_VEC_0] THEN
  REAL_ARITH_TAC;;

(* X_CHOOSE_THEN with a new name for the bound variable *)

let CMPR_X_CHOOSE_THEN (name:string) (ttac:thm_tactic) : thm_tactic =
  fun th ->
    let x,_ = dest_exists(concl th) in
    X_CHOOSE_THEN (mk_var(name,type_of x)) ttac th;;

(* the square roots of ce and of q^2 ce are located *)

let CMPR_EXCEPTIONAL_LOCATED = prove
 (`!(ce:complex) q lam.
        ~(ce = Cx(&0)) /\ 2 <= q /\
        (lam pow 2 = ce \/ lam pow 2 = Cx(&q) pow 2 * ce)
        ==> &1 / &4 * norm ce < norm lam pow 2 /\
            norm lam pow 2 <= &q pow 2 * norm ce /\
            (norm lam pow 2 = &q * norm ce \/
             real(lam pow 2 / ce) /\ &0 <= Re(lam pow 2 / ce))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   MP_TAC)) THEN
  SUBGOAL_THEN `&0 < norm(ce:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `&4 <= &q pow 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `&2`; `&q`] REAL_POW_LE2) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE; ARITH] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_POW] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[COMPLEX_DIV_REFL; REAL_CX; RE_CX; REAL_POS] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `&0 < norm(ce:complex)` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= (x - &1) * y ==> y <= x * y`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      MAP_EVERY UNDISCH_TAC
       [`&4 <= &q pow 2`; `&0 < norm(ce:complex)`] THEN
      REAL_ARITH_TAC];
    SUBGOAL_THEN `(Cx(&q) pow 2 * ce) / ce = Cx(&q pow 2)` SUBST1_TAC THENL
     [REWRITE_TAC[CX_POW] THEN UNDISCH_TAC `~(ce = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
                REAL_ABS_NUM; REAL_CX; RE_CX; REAL_LE_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `&0 < (x - &1 / &4) * y ==> &1 / &4 * y < x * y`) THEN
      MATCH_MP_TAC REAL_LT_MUL THEN
      MAP_EVERY UNDISCH_TAC
       [`&4 <= &q pow 2`; `&0 < norm(ce:complex)`] THEN
      REAL_ARITH_TAC;
      DISJ2_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS]]]);;

let CMP_IWAHORI_TRACE_EXPANSION = prove
 (`?K. !(k:A ring) alpha beta s0 xi md U s tb (w:num->A->bool) d ce q
        J B1 B2 B1s B2s.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xi /\ has_modulus k xi md /\ cbd_level k s U /\
     ~(d = 0) /\
     (!i. i < d
          ==> w i IN s /\ cbd_iwahori_at k (w i) U /\
              xi(uniformizer_idele k (w i)) = ce /\
              ideal_norm (ring_of_integers k) (w i) = q) /\
     (!i j. i < d /\ j < d /\ w i = w j ==> i = j) /\
     is_stable_linear_on (cbd_class_space k s0 xi U s (cbd_ktypes k) tb) J
         /\
     is_stable_linear_on (cbd_class_space k s0 xi U s (cbd_ktypes k) tb) B1
         /\ is_stable_linear_on (cbd_class_space k s0 xi U s (cbd_ktypes k)
             tb) B2 /\
     is_stable_linear_on (cbd_class_space k s0 xi U s (cbd_ktypes k) tb)
         B1s /\ is_stable_linear_on (cbd_class_space k s0 xi U s
             (cbd_ktypes k) tb) B2s /\
     (!v v'. v IN (cbd_class_space k s0 xi U s (cbd_ktypes k) tb) /\ v' IN
         (cbd_class_space k s0 xi U s (cbd_ktypes k) tb)
             ==> spectrum_pairing k s0 md (J v) (J v') =
                 spectrum_pairing k s0 md v v' /\
                 spectrum_pairing k s0 md (B1 v) v' =
                 spectrum_pairing k s0 md v (B1s v') /\
                 spectrum_pairing k s0 md (B2 v) v' =
                 spectrum_pairing k s0 md v (B2s v')) /\
     (!i v. i < d /\ v IN (cbd_class_space k s0 xi U s (cbd_ktypes k) tb)
            ==> J(cbd_iwahori_s k (w i) v) =
                cbd_iwahori_s k (w ((i + 1) MOD d)) (J v) /\
                J(cbd_iwahori_om k (w i) v) =
                cbd_iwahori_om k (w ((i + 1) MOD d)) (J v) /\
                B1(cbd_iwahori_s k (w i) v) = cbd_iwahori_s k (w i) (B1 v)
                    /\
                B1(cbd_iwahori_om k (w i) v) =
                cbd_iwahori_om k (w i) (B1 v) /\
                B2(cbd_iwahori_s k (w i) v) = cbd_iwahori_s k (w i) (B2 v)
                    /\
                B2(cbd_iwahori_om k (w i) v) =
                cbd_iwahori_om k (w i) (B2 v))
     ==> ?(m:num) lam x.
           (!n. trace_on (cbd_class_space k s0 xi U s (cbd_ktypes k) tb)
                  (\v. ITER n (cbd_iwahori_u k (w 0)) (B1(B2(J v)))) =
                vsum {j | j < m} (\j. x j * lam j pow n)) /\
           (!j. j < m
                ==> &1 / &4 * norm ce < norm(lam j) pow 2 /\
                    norm(lam j) pow 2 <= &q pow 2 * norm ce /\
                    (norm(lam j) pow 2 = &q * norm ce \/
                     real(lam j pow 2 / ce) /\
                     &0 <= Re(lam j pow 2 / ce))) /\
           sum {j | j < m} (\j. norm(x j)) <=
           K * sqrt(Re(trace_on (cbd_class_space k s0 xi U s (cbd_ktypes k)
               tb) (\v. B1(B1s v)))) *
               sqrt(Re(trace_on (cbd_class_space k s0 xi U s (cbd_ktypes k)
                   tb) (\v. B2s(B2 v))))`,
  EXISTS_TAC `&2` THEN
  MAP_EVERY CMPR_X_GEN_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "md"; "lev"; "s"; "tb"; "w"; "d";
    "ce"; "q"; "jr"; "b1"; "b2"; "b1s"; "b2s"] THEN
  REWRITE_TAC[CMPR_STABLE_LINEAR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "wi") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
      (CONJUNCTS_THEN2 (LABEL_TAC "lj") (CONJUNCTS_THEN2 (LABEL_TAC "l1")
       (CONJUNCTS_THEN2 (LABEL_TAC "l2") (CONJUNCTS_THEN2 (LABEL_TAC "l1s")
        (CONJUNCTS_THEN2 (LABEL_TAC "l2s") (CONJUNCTS_THEN2
          (LABEL_TAC "iso") (LABEL_TAC "tw"))))))))))))))) THEN
  (* the class space is an inner product space; its name wsp *)
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "alpha"; cmpr_v "beta"; cmpr_v "s0"; cmpr_v "xc";
    cmpr_v "md"; cmpr_v "lev"; cmpr_v "s"; cmpr_v "tb"]
   CMPR_CLASS_IPS_SPACE MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ABBREV_TAC
   `wsp = cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IPS_SPACE_IMP_SEMI_SPACE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDHSC_SUBSPACE) THEN
  (* without a finite basis all the traces are 0 *)
  REWRITE_TAC[trace_on; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [ALL_TAC; CMPR_EMPTY_EXPANSION_TAC] THEN
  CMPR_ISPEC_TAC [cmpr_v "wsp"] IPS_FINITE_DIMENSIONAL_MODULE_BASIS
   MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the prime w 0 *)
  USE_THEN "wi" (MP_TAC o SPEC `0`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `~(d = 0)` THEN ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(w:num->A->bool) 0` o el 4 o CONJUNCTS o
                GEN_REWRITE_RULE I [cbd_level]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(w:num->A->bool) 0`]
      NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_iwahori_u (k:A ring) ((w:num->A->bool) 0) =
    (\y. cbd_iwahori_s k (w 0) (cbd_iwahori_om k (w 0) y))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; cbd_iwahori_u]; ALL_TAC] THEN
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "alpha"; cmpr_v "beta"; cmpr_v "s0"; cmpr_v "xc";
    cmpr_v "md"; cmpr_v "lev"; cmpr_v "s"; cmpr_v "tb";
    cmpr_t `(w:num->A->bool) 0`]
   CMPR_IWAHORI_CLASS_OPERATORS MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ls0") (CONJUNCTS_THEN2
   (LABEL_TAC "lo0") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `ips_linear wsp
     (\y. cbd_iwahori_s (k:A ring) ((w:num->A->bool) 0)
            (cbd_iwahori_om k (w 0) y))`
  (LABEL_TAC "lu0") THENL
   [MATCH_MP_TAC IPS_LINEAR_COMPOSITION THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  USE_THEN "lu0" (LABEL_TAC "lun" o MATCH_MP IPS_LINEAR_ITER) THEN
  CMPR_ISPEC_TAC [cmpr_v "wsp"] CMPR_ZERO_OR_NONZERO
   (DISJ_CASES_THEN2 MP_TAC (LABEL_TAC "nz")) THENL
   [(* a class space without a nonzero member: all the traces are 0 *)
    DISCH_THEN(fun triv ->
      CMPR_ISPEC_TAC
       [cmpr_v "wsp"; cmpr_t `\u v. spectrum_pairing (k:A ring) s0 md v u`]
       IPS_MODULE_TRACE_TRIVIAL
       (fun th -> MP_TAC(REWRITE_RULE[triv] th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tz") THEN
    USE_THEN "lj" (fun lj -> USE_THEN "l1" (fun l1 ->
     USE_THEN "l2" (fun l2 -> USE_THEN "l1s" (fun l1s ->
      USE_THEN "l2s" (fun l2s -> USE_THEN "lun" (fun lun ->
       USE_THEN "tz" (fun tz ->
        let comp a b =
          BETA_RULE(MATCH_MP IPS_LINEAR_COMPOSITION (CONJ a b)) in
        let nv = `n:num` in
        let t1 = GEN nv (MATCH_MP tz
                   (comp (SPEC nv lun) (comp l1 (comp l2 lj)))) in
        let t2 = MATCH_MP tz (comp l1 l1s) in
        let t3 = MATCH_MP tz (comp l2s l2) in
        REWRITE_TAC[t1; t2; t3]))))))) THEN
    CMPR_EMPTY_EXPANSION_TAC;
    ALL_TAC] THEN
  (* an eigenvector of U at w 0; its eigenvalue is located, so ce is not 0 *)
  CMPR_ISPEC_TAC
   [cmpr_v "wsp"; cmpr_t `\u v. spectrum_pairing (k:A ring) s0 md v u`;
    cmpr_t `{(\y. cbd_iwahori_s (k:A ring) ((w:num->A->bool) 0)
                    (cbd_iwahori_om k (w 0) y))}`;
    cmpr_v "wsp"]
   IPS_COMMUTING_FAMILY_EIGENVECTOR MP_TAC THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_SING; SUBSET_REFL] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "lu0" (MP_TAC o CONJUNCT1 o REWRITE_RULE[ips_linear]) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(CMPR_X_CHOOSE_THEN "ev0" (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c0:complex`)))) THEN
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "alpha"; cmpr_v "beta"; cmpr_v "s0"; cmpr_v "xc";
    cmpr_v "md"; cmpr_v "lev"; cmpr_v "s"; cmpr_t `(w:num->A->bool) 0`;
    cmpr_v "tb"]
   REG_IWAHORI_EIGENVALUES MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[cbd_iwahori_u] THEN DISCH_THEN(LABEL_TAC "loc") THEN
  SUBGOAL_THEN `~(ce = Cx(&0))` ASSUME_TAC THENL
   [USE_THEN "loc" (fun th ->
      CMPR_SPEC_TAC [cmpr_v "c0"; cmpr_v "ev0"] th MP_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o CONJUNCT1)) THEN
    ASM_CASES_TAC `ce = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_RZERO] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the abstract theorem for the operators at the primes w i *)
  CMPR_ISPEC_TAC
   [cmpr_v "wsp"; cmpr_t `\u v. spectrum_pairing (k:A ring) s0 md v u`;
    cmpr_t `\i. cbd_iwahori_s (k:A ring) ((w:num->A->bool) i)`;
    cmpr_t `\i. cbd_iwahori_om (k:A ring) ((w:num->A->bool) i)`;
    cmpr_v "d"; cmpr_v "q"; cmpr_v "ce"; cmpr_v "jr"; cmpr_v "b1";
    cmpr_v "b2"; cmpr_v "b1s"; cmpr_v "b2s";
    cmpr_t `\lam. &1 / &4 * norm(ce:complex) < norm lam pow 2 /\
                  norm lam pow 2 <= &q pow 2 * norm ce /\
                  (norm lam pow 2 = &q * norm ce \/
                   real(lam pow 2 / ce) /\ &0 <= Re(lam pow 2 / ce))`]
   IPS_IWAHORI_HECKE_TRACE_EXPANSION MP_TAC THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    (* 6: the operators are linear *)
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CMPR_CLASS_OPS_TAC THEN
    SIMP_TAC[];
    (* 7: the two relations *)
    X_GEN_TAC `i:num` THEN CMPR_X_GEN_TAC "x" THEN STRIP_TAC THEN
    CMPR_CLASS_OPS_TAC THEN
    DISCH_THEN(fun th -> CMPR_SPEC_TAC [cmpr_v "x"]
      (el 2 (CONJUNCTS th)) MP_TAC) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    (* 8: the operators at different primes commute *)
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN CMPR_X_GEN_TAC "x" THEN
    STRIP_TAC THEN
    USE_THEN "wi" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "wi" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `~((w:num->A->bool) i = w j)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      REMOVE_THEN "inj" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CMPR_SPEC_TAC
     [cmpr_v "k"; cmpr_v "alpha"; cmpr_v "beta"; cmpr_v "s0"; cmpr_v "xc";
      cmpr_v "md"; cmpr_v "lev"; cmpr_v "s"; cmpr_v "tb"]
     REG_IWAHORI_OPERATORS MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> CMPR_SPEC_TAC
     [cmpr_t `(w:num->A->bool) i`; cmpr_t `(w:num->A->bool) j`;
      cmpr_v "x"] (CONJUNCT2 th) MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    (* 9: S symmetric, Om an isometry up to norm ce *)
    X_GEN_TAC `i:num` THEN MAP_EVERY CMPR_X_GEN_TAC ["x"; "y"] THEN
    STRIP_TAC THEN CMPR_CLASS_OPS_TAC THEN
    DISCH_THEN(fun th -> CMPR_SPEC_TAC [cmpr_v "x"; cmpr_v "y"]
      (el 3 (CONJUNCTS th)) MP_TAC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    (* 15: the isometry and the adjoints *)
    MAP_EVERY CMPR_X_GEN_TAC ["x"; "y"] THEN STRIP_TAC THEN
    USE_THEN "iso" (fun th ->
      CMPR_SPEC_TAC [cmpr_v "y"; cmpr_v "x"] th MP_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    USE_THEN "iso" (fun th ->
      CMPR_SPEC_TAC [cmpr_v "x"; cmpr_v "y"] th MP_TAC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    (* 16: the intertwining relations *)
    USE_THEN "tw" MATCH_ACCEPT_TAC;
    (* 17: the eigenvalues of U are located *)
    USE_THEN "loc" MATCH_ACCEPT_TAC;
    (* 18: so are the exceptional points *)
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CMPR_EXCEPTIONAL_LOCATED THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART 3. The regular family at the Iwahori prime.                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Iwahori group is a subgroup of GL2 of the local field                 *)
(* (CMPR_IWAHORI_SUBGROUP of FLT/cbd_defs.ml), and the regular Iwahori       *)
(* function of exponent 0 is its indicator (for every k and u: the element   *)
(* is the identity matrix).                                                  *)
(* ------------------------------------------------------------------------- *)

let CMPR_REGULAR_IWAHORI_ZERO = prove
 (`!(k:A ring) u.
        cbd_regular_iwahori k u 0 =
        (\x. if x IN cbd_iwahori k u then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_regular_iwahori; hecke_indicator; ring_pow;
              GSYM RING_MATRIX_1_MAT2; COMPLEX_RING_CLAUSES] THEN
  MP_TAC(SPECL [`k:A ring`; `u:A->bool`] CMPR_IWAHORI_SUBGROUP) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RIGHT_COSET_ID) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP GROUP_SETMUL_SUBGROUP) THEN
  REFL_TAC);;

let CMP_REGULAR_IWAHORI_UNIT = prove
 (`!(k:A ring) u.
     number_field k /\ prime_ideal (ring_of_integers k) u /\
     ~(u = {ring_0 k})
     ==> cbd_regular_iwahori k u 0 =
         (\x. if x IN cbd_iwahori k u then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_ACCEPT_TAC CMPR_REGULAR_IWAHORI_ZERO);;

(* the function of exponent 0 is 1 at a point of GL2 (the identity matrix,   *)
(* which lies in the Iwahori group)                                          *)

let CMPR_REGULAR_IWAHORI_ZERO_POINT = prove
 (`!(k:A ring) u.
        ?x. x IN group_carrier(general_linear_group
                  (fraction_ring
                     (adic_completion_ring (ring_of_integers k) u))) /\
            cbd_regular_iwahori k u 0 x = Cx(&1)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u:A->bool`] CMPR_IWAHORI_SUBGROUP) THEN
  DISCH_THEN(fun th ->
    let th1 = MATCH_MP IN_SUBGROUP_ID th in
    EXISTS_TAC (lhand(concl th1)) THEN
    REWRITE_TAC[GROUP_ID; CMPR_REGULAR_IWAHORI_ZERO; th1]));;

(* ------------------------------------------------------------------------- *)
(* At a nonzero prime of a number field the chosen irreducible element of    *)
(* the completion is one (an element of u outside u^2 gives one), so the     *)
(* matrices diag(pi^n,1) lie in GL2 of the local field and the regular       *)
(* Iwahori functions are invariant under the Iwahori group on both sides.    *)
(* ------------------------------------------------------------------------- *)

let CMPR_UNIFORMIZER_IRREDUCIBLE = prove
 (`!(k:A ring) u.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> ring_irreducible (adic_completion_ring (ring_of_integers k) u)
              (@wq. ring_irreducible
                      (adic_completion_ring (ring_of_integers k) u) wq)`,
  REPEAT STRIP_TAC THEN CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] HECKE_GENERATOR_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `adic_completion_ring_map (ring_of_integers (k:A ring)) u a0` THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `u:A->bool`; `a0:A`]
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER_IRREDUCIBLE) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let CMPR_REGULAR_IWAHORI_INVARIANT = prove
 (`!(k:A ring) u n x y.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\
        x IN group_carrier(general_linear_group
               (fraction_ring
                  (adic_completion_ring (ring_of_integers k) u))) /\
        y IN cbd_iwahori k u
        ==> cbd_regular_iwahori k u n
              (group_mul (general_linear_group
                 (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u))) y x) =
            cbd_regular_iwahori k u n x /\
            cbd_regular_iwahori k u n
              (group_mul (general_linear_group
                 (fraction_ring
                    (adic_completion_ring (ring_of_integers k) u))) x y) =
            cbd_regular_iwahori k u n x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_regular_iwahori] THEN
  MATCH_MP_TAC HECKE_INDICATOR_INVARIANT THEN
  ASM_REWRITE_TAC[CMPR_IWAHORI_SUBGROUP] THEN
  MP_TAC(SPECL [`k:A ring`; `u:A->bool`] CMPR_UNIFORMIZER_IRREDUCIBLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `u:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  ABBREV_TAC `ov = adic_completion_ring (ring_of_integers (k:A ring)) u` THEN
  ABBREV_TAC `wq0 = @wq. ring_irreducible (ov:(num->A->bool)ring) wq` THEN
  REWRITE_TAC[field_of_fractions; ring_irreducible] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring ov)
      (ring_fractionate (ov:(num->A->bool)ring) {a | ring_regular ov a}
         wq0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    MP_TAC(ISPECL
     [`ov:(num->A->bool)ring`; `fraction_ring (ov:(num->A->bool)ring)`;
      `ring_fractionate (ov:(num->A->bool)ring) {a | ring_regular ov a}`;
      `wq0:num->A->bool`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ov:(num->A->bool)ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o MATCH_MP RING_UNIT_POW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Small lemmas on the notions of the companions: scalar multiples of local  *)
(* test functions, a unit factorization reads its components on the set      *)
(* only, the fibres of two nonzero primes are disjoint, the designated       *)
(* partner at infinity lies in the archimedean algebra, the regular Iwahori  *)
(* functions are bi-invariant. (CMPR_PRIME_FIBRE_DISJOINT is a copy of the   *)
(* local lemma PRIME_FIBRE_DISJOINT of FLT/twistedcutshift.ml.)              *)
(* ------------------------------------------------------------------------- *)

let CMPR_LOCAL_TEST_FN_CMUL = prove
 (`!(k:A ring) p f c.
        is_local_test_fn k p f ==> is_local_test_fn k p (\x. c * f x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_SMT_TAC[COMPLEX_MUL_RZERO]]);;

let CMPR_UNIT_FACTORIZATION_AGREE = prove
 (`!(k:A ring) s f fa ff0 fs fs'.
        (!p. p IN s ==> fs' p = fs p) /\
        is_unit_factorization k s f fa ff0 fs
        ==> is_unit_factorization k s f fa ff0 fs'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ag") STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    GEN_TAC THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(SUBST1_TAC o C MATCH_MP th)) THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]]);;

let CMPR_PRIME_FIBRE_DISJOINT = prove
 (`!(k:A ring) (l:B ring) h q v P.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) q /\
     ~(q = {ring_0(ring_of_integers k)}) /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\
     P IN prime_fibre (k,l) h q /\ P IN prime_fibre (k,l) h v
     ==> q = v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `ring_of_integers(l:B ring)`;
    `h:A->B`; `P:B->bool`] PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m. prime_ideal (ring_of_integers k) m /\
        ~(m = {ring_0(ring_of_integers k)}) /\ IMAGE (h:A->B) m SUBSET P
        ==> m = {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P}`
   (fun th -> ASM_SMT_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `m:A->bool`]
    DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
  REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P}`) THEN
  ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL] THEN
  SUBGOAL_THEN
   `m SUBSET {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P}`
  MP_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `m:A->bool`]
      PRIME_IMP_RING_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM SET_TAC[];
    REWRITE_TAC[PSUBSET] THEN MESON_TAC[]]);;

(* the designated partner of an accepted factor lies in the archimedean      *)
(* algebra of k (LS_K3 where the infinite places split, CR_ARCH_PARTNER at   *)
(* the place C over R)                                                       *)

let CMPR_ARCH_PARTNER_ALGEBRA = prove
 (`!(k:A ring) (l:B ring) h sg pa fa.
     cbd_cyclic_extension (k,l) h sg /\ cbd_arch_kind (k,l) h /\
     pa IN cbd_arch_accepted l /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa
     ==> fa IN cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 2 (CONJUNCTS th)) THEN MP_TAC th) THEN
  REWRITE_TAC[cbd_arch_kind; cbd_arch_accepted; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kind")
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (K ALL_TAC))) (LABEL_TAC "pt")))) THEN
  USE_THEN "kind" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [CMPR_SPEC_TAC
     [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "sg"; cmpr_v "pa"]
     LS_K3 MP_TAC;
    CMPR_SPEC_TAC
     [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "sg"; cmpr_v "pa"]
     CR_ARCH_PARTNER MP_TAC] THEN
  (ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC]) THEN
  FIRST_X_ASSUM(fun th -> USE_THEN "pt" (fun pt ->
    SUBST1_TAC(MATCH_MP CBD_ARCH_PARTNER_UNIQUE (CONJ pt th)))) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* the regular Iwahori functions and their scalar multiples in the form of   *)
(* the invariance clause of STF_PURE_REPLACE_LEVEL                           *)

let CMPR_REGULAR_IWAHORI_BI_INVARIANT = prove
 (`!(k:A ring) u n.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> !x y z.
               x IN group_carrier(general_linear_group
                      (fraction_ring
                         (adic_completion_ring (ring_of_integers k) u))) /\
               y IN cbd_iwahori k u /\ z IN cbd_iwahori k u
               ==> cbd_regular_iwahori k u n
                     (group_mul (general_linear_group
                        (fraction_ring
                           (adic_completion_ring (ring_of_integers k) u))) y
                        (group_mul (general_linear_group
                           (fraction_ring
                              (adic_completion_ring (ring_of_integers k) u)))
                           x z)) =
                   cbd_regular_iwahori k u n x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u:A->bool`] CMPR_IWAHORI_SUBGROUP) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[SUBSET] o
             MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "u"; cmpr_v "n";
    (fun (asl,w) -> rand(rand(lhand w))); cmpr_v "y"]
   CMPR_REGULAR_IWAHORI_INVARIANT MP_TAC THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "u"; cmpr_v "n"; cmpr_v "x"; cmpr_v "z"]
   CMPR_REGULAR_IWAHORI_INVARIANT MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

let CMPR_REGULAR_IWAHORI_BI_INVARIANT_CMUL = prove
 (`!(k:A ring) u n c.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k})
        ==> !x y z.
               x IN group_carrier(general_linear_group
                      (fraction_ring
                         (adic_completion_ring (ring_of_integers k) u))) /\
               y IN cbd_iwahori k u /\ z IN cbd_iwahori k u
               ==> c * cbd_regular_iwahori k u n
                     (group_mul (general_linear_group
                        (fraction_ring
                           (adic_completion_ring (ring_of_integers k) u))) y
                        (group_mul (general_linear_group
                           (fraction_ring
                              (adic_completion_ring (ring_of_integers k) u)))
                           x z)) =
                   c * cbd_regular_iwahori k u n x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP CMPR_REGULAR_IWAHORI_BI_INVARIANT) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tools for the three statements on the family. The i-th argument of the    *)
(* application of a constant to n arguments in the conclusion of the goal    *)
(* (the components of the member of exponent n are read off the statement);  *)
(* the facts of the bundles of hypotheses, from the labels "cyc", "lev",     *)
(* "tk", "w0"; the clauses of a lower companion.                             *)
(* ------------------------------------------------------------------------- *)

let cmpr_goal_arg (cname:string) (nargs:int) (i:int) : goal -> term =
  fun (asl,w) ->
    let ok t =
      let f,args = strip_comb t in
      is_const f && fst(dest_const f) = cname && length args = nargs in
    el i (snd(strip_comb(find_term ok w)));;

let CMPR_FAMILY_SETUP_TAC : tactic =
  USE_THEN "cyc" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    LABEL_TAC "nfk" (el 0 cs) THEN LABEL_TAC "nfl" (el 1 cs) THEN
    LABEL_TAC "hom" (el 2 cs)) THEN
  USE_THEN "lev" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_comparison_levels] th) in
    LABEL_TAC "lk" (el 0 cs) THEN LABEL_TAC "ll" (el 1 cs) THEN
    LABEL_TAC "us" (el 3 cs) THEN LABEL_TAC "fsz" (el 4 cs) THEN
    LABEL_TAC "iwk" (el 5 cs) THEN LABEL_TAC "iwl" (el 6 cs)) THEN
  USE_THEN "lk" (fun th -> USE_THEN "us" (fun us ->
    LABEL_TAC "up" (MATCH_MP
      (el 4 (CONJUNCTS(GEN_REWRITE_RULE I [cbd_level] th))) us))) THEN
  USE_THEN "tk" (fun th ->
    LABEL_TAC "s1p"
      (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [cbd_pure_test_fn] th)))) THEN
  SUBGOAL_THEN `(w0:B->bool) IN cbd_primes_above (k:A ring,l:B ring) h s`
  (LABEL_TAC "w0a") THENL
   [REWRITE_TAC[CBD_PRIMES_ABOVE_MEMBER] THEN CMPR_EXISTS_TAC "u" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ll" (fun th -> USE_THEN "w0a" (fun wa ->
    LABEL_TAC "w0p" (MATCH_MP
      (el 4 (CONJUNCTS(GEN_REWRITE_RULE I [cbd_level] th))) wa))) THEN
  USE_THEN "iwk" (fun th ->
    LABEL_TAC "imk" (CONJUNCT1(GEN_REWRITE_RULE I [cbd_iwahori_at] th))) THEN
  USE_THEN "iwl" (fun th -> USE_THEN "w0" (fun w0 ->
    LABEL_TAC "iml"
     (CONJUNCT1(GEN_REWRITE_RULE I [cbd_iwahori_at] (MATCH_MP th w0)))));;

(* the clauses of a lower companion: the factorizations, the accepted        *)
(* factor (with its membership in the algebra), its partner, the components  *)
(* at the primes of a                                                        *)

let CMPR_COMPANION_TAC (lab:string) (pre:string) : tactic =
  USE_THEN lab (fun th -> REPEAT_TCL CHOOSE_THEN (fun th1 ->
      let cs = CONJUNCTS th1 in
      LABEL_TAC (pre^"t1") (el 0 cs) THEN LABEL_TAC (pre^"t2") (el 1 cs) THEN
      LABEL_TAC (pre^"t3") (el 2 cs) THEN LABEL_TAC (pre^"uf") (el 5 cs) THEN
      LABEL_TAC (pre^"ap") (el 6 cs) THEN LABEL_TAC (pre^"k3") (el 7 cs) THEN
      LABEL_TAC (pre^"pal")
       (CONJUNCT1(REWRITE_RULE[cbd_arch_accepted; IN_ELIM_THM] (el 1 cs))))
    (REWRITE_RULE[cbd_lower_companion; cbd_companion_terms] th));;

(* ------------------------------------------------------------------------- *)
(* CMP_FAMILY_EXISTS: the member of exponent n of the family at u exists on  *)
(* both sides, with a lower companion and matching components.               *)
(* The components at w0 and at u are replaced by STF_PURE_REPLACE_LEVEL (the *)
(* new ones are local test functions by LS_REGULAR_PAIR, invariant under the *)
(* Iwahori groups, and the old ones are not 0 unless the constant is 0); the *)
(* companion by CMP_LOWER_EXISTS (nothing changes at the primes of a, which  *)
(* lie outside s); the matching at u by LS_REGULAR_PAIR, elsewhere by the    *)
(* hypothesis (the fibres of different primes are disjoint).                 *)
(* ------------------------------------------------------------------------- *)

let CMP_FAMILY_EXISTS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
   pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1 w0 (n:num).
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
     (!p. p IN s1
          ==> are_matching_local (k,l) h p sg
                (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
     (!Q. Q IN prime_fibre (k,l) h u
          ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
     fs1 u = (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
                        (extension_degree (k,l) h - 1)) *
                            cbd_regular_iwahori k u 0 x) /\
     w0 IN prime_fibre (k,l) h u
     ==> ?phn pfn fn ffn phn' fen.
           cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) phn /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 fn /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pfn (\Q. if Q = w0 then
         cbd_regular_iwahori l w0 n else psl1 Q)
       fa1 ffn (\p. if p = u
            then (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u)
                pow
                        (extension_degree (k,l) h - 1)) *
                            cbd_regular_iwahori k u n x)
            else fs1 p) phn fn phn' fen /\
           (!p. p IN s1
                ==> are_matching_local (k,l) h p sg
                      (cbd_fibre_tensor (k,l) h p (\Q. if Q = w0 then
                          cbd_regular_iwahori l w0 n else psl1 Q))
                      ((\p. if p = u
            then (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u)
                pow
                        (extension_degree (k,l) h - 1)) *
                            cbd_regular_iwahori k u n x)
            else fs1 p) p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "rl") (CONJUNCTS_THEN2 (LABEL_TAC "lev") (CONJUNCTS_THEN2
    (LABEL_TAC "kind") (CONJUNCTS_THEN2 (LABEL_TAC "ann") (CONJUNCTS_THEN2
     (LABEL_TAC "sub") (CONJUNCTS_THEN2 (LABEL_TAC "tl") (CONJUNCTS_THEN2
      (LABEL_TAC "tk") (CONJUNCTS_THEN2 (LABEL_TAC "lc") (CONJUNCTS_THEN2
       (LABEL_TAC "mt") (CONJUNCTS_THEN2 (LABEL_TAC "p0") (CONJUNCTS_THEN2
        (LABEL_TAC "f0") (LABEL_TAC "w0"))))))))))))) THEN
  CMPR_FAMILY_SETUP_TAC THEN CMPR_COMPANION_TAC "lc" "" THEN
  REWRITE_TAC[] THEN
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "sg"; cmpr_v "u"; cmpr_v "w0";
    cmpr_v "n"] LS_REGULAR_PAIR MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lsk") (CONJUNCTS_THEN2
   (LABEL_TAC "lsl") (LABEL_TAC "lsm"))) THEN
  (* A. over l: the component at w0 is replaced *)
  CMPR_ISPEC_TAC
   [cmpr_v "l"; cmpr_t `cbd_primes_above (k:A ring,l:B ring) h s`;
    cmpr_v "Ul"; cmpr_t `cbd_primes_above (k:A ring,l:B ring) h s1`;
    cmpr_v "ph1"; cmpr_v "pa1"; cmpr_v "pf1"; cmpr_v "psl1"; cmpr_v "pa1";
    cmpr_goal_arg "cbd_lower_companion" 15 7]
   STF_PURE_REPLACE_LEVEL MP_TAC THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(Q:B->bool) = w0` THENL
     [POP_ASSUM SUBST_ALL_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "lsl" MATCH_MP_TAC THEN USE_THEN "w0" ACCEPT_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CMPR_REGULAR_IWAHORI_BI_INVARIANT THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "p0" (fun th -> USE_THEN "w0" (fun w0 ->
        REWRITE_TAC[MATCH_MP th w0])) THEN
      CMPR_ISPEC_TAC [cmpr_v "l"; cmpr_v "w0"]
        CMPR_REGULAR_IWAHORI_ZERO_POINT
        (CMPR_X_CHOOSE_THEN "x0" STRIP_ASSUME_TAC) THEN
      DISCH_THEN(fun th -> CMPR_SPEC_TAC [cmpr_v "x0"] th MP_TAC) THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
      DISJ1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CMPR_X_CHOOSE_THEN "phn" (CMPR_X_CHOOSE_THEN "pfn"
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ufln")
     (LABEL_TAC "tln"))))) THEN
  (* B. over k: the component at u is replaced *)
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "sg"; cmpr_v "pa1";
    cmpr_v "fa1"] CMPR_ARCH_PARTNER_ALGEBRA MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fak")] THEN
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "s"; cmpr_v "Uk"; cmpr_v "s1"; cmpr_v "f1";
    cmpr_v "fa1"; cmpr_v "ff1"; cmpr_v "fs1"; cmpr_v "fa1";
    cmpr_goal_arg "cbd_lower_companion" 15 10]
   STF_PURE_REPLACE_LEVEL MP_TAC THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(p:A->bool) = u` THENL
     [POP_ASSUM SUBST_ALL_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CMPR_LOCAL_TEST_FN_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CMPR_REGULAR_IWAHORI_BI_INVARIANT_CMUL THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CMPR_ISPEC_TAC [cmpr_v "k"; cmpr_v "u"]
        CMPR_REGULAR_IWAHORI_ZERO_POINT
        (CMPR_X_CHOOSE_THEN "x0" STRIP_ASSUME_TAC) THEN
      DISCH_THEN(fun th -> CMPR_SPEC_TAC [cmpr_v "x0"] th MP_TAC) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO];
      DISJ1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CMPR_X_CHOOSE_THEN "fn" (CMPR_X_CHOOSE_THEN "ffn"
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ufkn")
     (LABEL_TAC "tkn"))))) THEN
  (* C. the lower companion of the new pair *)
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "sg"; cmpr_v "u"; cmpr_v "s";
    cmpr_v "Uk"; cmpr_v "Ul"; cmpr_v "M"; cmpr_v "a"; cmpr_v "s1";
    cmpr_v "pa1"; cmpr_v "pfn"; cmpr_goal_arg "cbd_lower_companion" 15 7;
    cmpr_v "fa1"; cmpr_v "ffn"; cmpr_goal_arg "cbd_lower_companion" 15 10;
    cmpr_v "phn"; cmpr_v "fn"]
   CMP_LOWER_EXISTS MP_TAC THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    CMPR_SPEC_TAC
     [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "sg"; cmpr_v "u";
      cmpr_v "s"; cmpr_v "Uk"; cmpr_v "Ul"; cmpr_v "M"; cmpr_v "a";
      cmpr_v "p"] CMP_ANN_PRIMES_OUTSIDE MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "out"))) THEN
    USE_THEN "k3" (fun th -> CMPR_SPEC_TAC [cmpr_v "p"] th MP_TAC) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lp")) THEN
    SUBGOAL_THEN `~((p:A->bool) = u)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((p:A->bool) IN s)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!Q. Q IN prime_fibre (k:A ring,l:B ring) h p ==> ~(Q = w0)`
    (LABEL_TAC "qn") THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
      REMOVE_THEN "out" (fun th -> CMPR_SPEC_TAC [cmpr_v "Q"] th MP_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      USE_THEN "qn" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "t3" (fun th -> CMPR_SPEC_TAC [cmpr_v "Q"] th MP_TAC) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN
      USE_THEN "out" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      UNDISCH_TAC `(Q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p` THEN
      REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      CMPR_ISPEC_TAC
       [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "p";
        cmpr_goal_arg "cbd_fibre_tensor" 4 3; cmpr_v "psl1"]
       CBD_FIBRE_TENSOR_EQ MP_TAC THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
        USE_THEN "qn" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN USE_THEN "lp" ACCEPT_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(CMPR_X_CHOOSE_THEN "phn'" (CMPR_X_CHOOSE_THEN "fen"
   (LABEL_TAC "lcn" o CONJUNCT1))) THEN
  (* D. the six witnesses; the matching *)
  MAP_EVERY CMPR_EXISTS_TAC ["phn"; "pfn"; "fn"; "ffn"; "phn'"; "fen"] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(p:A->bool) = u` THENL
   [POP_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "lsm" (fun lsm ->
      CMPR_ISPEC_TAC
       [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "u";
        cmpr_goal_arg "cbd_fibre_tensor" 4 3;
        cmpr_t (rand(rand(rator(concl lsm))))]
       CBD_FIBRE_TENSOR_EQ MP_TAC) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      USE_THEN "p0" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
      REFL_TAC;
      DISCH_THEN SUBST1_TAC THEN USE_THEN "lsm" ACCEPT_TAC];
    ASM_REWRITE_TAC[] THEN
    USE_THEN "s1p" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    CMPR_ISPEC_TAC
     [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "p";
      cmpr_goal_arg "cbd_fibre_tensor" 4 3; cmpr_v "psl1"]
     CBD_FIBRE_TENSOR_EQ MP_TAC THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      CMPR_ISPEC_TAC
       [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "p"; cmpr_v "u";
        cmpr_v "Q"] CMPR_PRIME_FIBRE_DISJOINT MP_TAC THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      DISCH_THEN SUBST1_TAC THEN USE_THEN "mt" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* For CMP_FAMILY_ITER: the members of a class space are continuous (a       *)
(* clause of the definition; copy of the first clause of                     *)
(* STF_CLASS_SPACE_MEMBER of FLT/cbd_stf_testfn.ml), a pure test             *)
(* function is continuous with compact support, and a linear operator on a   *)
(* subspace commutes with finite sums over an initial segment (a case of     *)
(* IPS_LINEAR_VSUM of FLT/cbd_hs_compact.ml).                                *)
(* ------------------------------------------------------------------------- *)

let CMPR_CLASS_MEMBER_CONTINUOUS = prove
 (`!(k:A ring) s0 xc lev s chis tb v.
     v IN cbd_class_space k s0 xc lev s chis tb
     ==> continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) v`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `?ev1 ev2 ev3 chi cht.
      (tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
          ((A->real)->complex^2^2->complex)#
          ((((A->complex)->complex)^2^2->complex)->complex)) =
      ((ev1,ev2,ev3),chi,cht)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_class_space; production_pins_of;
                  isotypic_cusp_form_at; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CMPR_PURE_CONTINUOUS_COMPACT = prove
 (`!(k:A ring) chis lev s f.
     cbd_pure_test_fn k chis lev s f
     ==> continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) f /\
         (?cpt. compact_in
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  cpt /\
                !g. ~(g IN cpt) ==> f g = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[]);;

let CMPR_LINEAR_VSUM = prove
 (`!(s:(A->complex)->bool) t.
        (\a. Cx(&0)) IN s /\
        (!x y. x IN s /\ y IN s ==> (\a. x a + y a) IN s) /\
        (!c x. x IN s ==> (\a. c * x a) IN s) /\
        ips_linear s t
        ==> !m (x:num->A->complex).
               (!j. j < m ==> x j IN s)
               ==> (\a. vsum {j | j < m} (\j. x j a)) IN s /\
                   t (\a. vsum {j | j < m} (\j. x j a)) =
                   (\a. vsum {j | j < m} (\j. t (x j) a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_linear] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "add")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "tadd") (LABEL_TAC "thom")))))) THEN
  INDUCT_TAC THEN X_GEN_TAC `x:num->A->complex` THENL
   [DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[CONJUNCT1 NUMSEG_CLAUSES_LT; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "thom"
     (MP_TAC o SPECL [`Cx(&0)`; `(\a. Cx(&0)):A->complex`]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num->A->complex`) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LT_SUC_LE; LT_IMP_LE];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(x:num->A->complex) m IN s` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 NUMSEG_CLAUSES_LT] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  REMOVE_THEN "add" (MP_TAC o SPECL
   [`(x:num->A->complex) m`;
    `\a:A. vsum {j | j < m} (\j. (x:num->A->complex) j a)`]) THEN
  REMOVE_THEN "tadd" (MP_TAC o SPECL
   [`(x:num->A->complex) m`;
    `\a:A. vsum {j | j < m} (\j. (x:num->A->complex) j a)`]) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If conv_op of the terms ej' j is the n-th power of the Iwahori operator   *)
(* after conv_op of the terms ej j on a class space, so is conv_op of the    *)
(* sums (STF_CONV_OP_VSUM, STF_STABLE, the linearity of the operator).       *)
(* ------------------------------------------------------------------------- *)

let CMPR_ITER_SUM = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb u s' (m:num) ej ej' n v.
      number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
      hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
      u IN s /\ cbd_iwahori_at k u lev /\
      (!j. j < m
           ==> cbd_pure_test_fn k (cbd_ktypes k) lev s' (ej j) /\
               cbd_pure_test_fn k (cbd_ktypes k) lev s' (ej' j) /\
               (!w. w IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                    ==> conv_op k (ej' j) w =
                        ITER n (cbd_iwahori_u k u) (conv_op k (ej j) w))) /\
      v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
      ==> conv_op k (\g. vsum {j | j < m} (\j. ej' j g)) v =
          ITER n (cbd_iwahori_u k u)
            (conv_op k (\g. vsum {j | j < m} (\j. ej j g)) v)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `cbd_iwahori_u (k:A ring) u =
    (\y. cbd_iwahori_s k u (cbd_iwahori_om k u y))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; cbd_iwahori_u]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tm")
       ASSUME_TAC)))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CMPR_CLASS_MEMBER_CONTINUOUS) THEN
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "alpha"; cmpr_v "beta"; cmpr_v "s0"; cmpr_v "xc";
    cmpr_v "md"; cmpr_v "lev"; cmpr_v "s"; cmpr_v "tb"; cmpr_v "u"]
   CMPR_IWAHORI_CLASS_OPERATORS MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (K ALL_TAC))) THEN
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "s0"; cmpr_v "xc"; cmpr_v "s"; cmpr_v "lev";
    cmpr_v "tb"] GPS_CLASS_SUBSPACE MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC
   `wsp = cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb` THEN
  SUBGOAL_THEN
   `!i. ips_linear wsp
          (ITER i (\y. cbd_iwahori_s (k:A ring) u (cbd_iwahori_om k u y)))`
  (LABEL_TAC "lun") THENL
   [MATCH_MP_TAC IPS_LINEAR_ITER THEN
    MATCH_MP_TAC IPS_LINEAR_COMPOSITION THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  (* conv_op of the two sums *)
  CMPR_SPEC_TAC [cmpr_v "k"; cmpr_v "m"; cmpr_v "ej'"; cmpr_v "v"]
    STF_CONV_OP_VSUM MP_TAC THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "tm" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP CMPR_PURE_CONTINUOUS_COMPACT o
               CONJUNCT1 o CONJUNCT2);
    DISCH_THEN SUBST1_TAC] THEN
  CMPR_SPEC_TAC [cmpr_v "k"; cmpr_v "m"; cmpr_v "ej"; cmpr_v "v"]
    STF_CONV_OP_VSUM MP_TAC THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "tm" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP CMPR_PURE_CONTINUOUS_COMPACT o
               CONJUNCT1);
    DISCH_THEN SUBST1_TAC] THEN
  (* the power of the operator commutes with the sum *)
  W(fun (asl,w) ->
     MP_TAC(ISPECL [cmpr_fv (asl,w) "wsp"; rator(rand w)]
              CMPR_LINEAR_VSUM)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m:num`; `\j:num. conv_op (k:A ring) (ej j) v`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "tm" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    EXPAND_TAC "wsp" THEN MATCH_MP_TAC STF_STABLE THEN
    MAP_EVERY CMPR_EXISTS_TAC ["alpha"; "beta"; "md"; "s'"] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_PURE_IMP_TEST_FN THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])] THEN
  (* term by term *)
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "tm" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(fun th ->
    CMPR_SPEC_TAC [cmpr_v "v"] (CONJUNCT2(CONJUNCT2 th)) MP_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* CMP_FAMILY_ITER: on every class space the companions of the member of     *)
(* exponent n act as the n-th power of the Iwahori operator after the        *)
(* companions of the pair. The terms of the two companions (CMP_LOWER_TERMS) *)
(* have the same archimedean factors (CBD_ARCH_PARTNER_UNIQUE) and the same  *)
(* components except at u (LP_PARTNER_UNIQUE at the primes of a, where the   *)
(* fibre tensors agree); REG_IWAHORI_EIGENVALUES (second clause) term by     *)
(* term, CMPR_ITER_SUM for the sums. Over l the same at w0 with the constant *)
(* 1.                                                                        *)
(* ------------------------------------------------------------------------- *)

(* the designated partners of two fibre tensors with the same components on  *)
(* the fibre are equal                                                       *)

let CMPR_LOCAL_PARTNER_UNIQUE_AGREE = prove
 (`!(k:A ring) (l:B ring) h sg p ps1 ps2 y y'.
        cbd_cyclic_extension (k,l) h sg /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        (!Q. Q IN prime_fibre (k,l) h p
             ==> ramification_index
                   (ring_of_integers k,ring_of_integers l) h Q = 1) /\
        (!Q. Q IN prime_fibre (k,l) h p ==> ps1 Q = ps2 Q) /\
        cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p ps1) y /\
        cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p ps2) y'
        ==> y = y'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP CBD_FIBRE_TENSOR_EQ)
      STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  MATCH_MP_TAC LP_PARTNER_UNIQUE THEN
  MAP_EVERY CMPR_EXISTS_TAC ["k"; "l"; "h"; "sg"; "p"] THEN
  FIRST_ASSUM(fun th ->
    let f,args = strip_comb(concl th) in
    if is_const f && fst(dest_const f) = "cbd_local_partner" &&
       length args = 6
    then EXISTS_TAC (el 4 args) else failwith "no partner") THEN
  ASM_REWRITE_TAC[]);;

let CMP_FAMILY_ITER = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
   pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1 w0 (n:num)
   phn pfn fn ffn phn' fen.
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
     (!p. p IN s1
          ==> are_matching_local (k,l) h p sg
                (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
     (!Q. Q IN prime_fibre (k,l) h u
          ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
     fs1 u = (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
                        (extension_degree (k,l) h - 1)) *
                            cbd_regular_iwahori k u 0 x) /\
     w0 IN prime_fibre (k,l) h u /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) phn /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 fn /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pfn (\Q. if Q = w0 then
         cbd_regular_iwahori l w0 n else psl1 Q)
       fa1 ffn (\p. if p = u
            then (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u)
                pow
                        (extension_degree (k,l) h - 1)) *
                            cbd_regular_iwahori k u n x)
            else fs1 p) phn fn phn' fen
     ==> (!alpha beta s0 xi md tb v.
            is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xi /\ has_modulus k xi md /\
            v IN cbd_class_space k s0 xi Uk s (cbd_ktypes k) tb
            ==> conv_op k fen v =
                ITER n (cbd_iwahori_u k u) (conv_op k fe1 v)) /\
         (!alpha beta s0 xil md tbl v.
            is_slab_fundamental_domain l alpha beta s0 /\
            hecke_character l xil /\ has_modulus l xil md /\
            v IN cbd_class_space l s0 xil Ul (cbd_primes_above (k,l) h s)
                   (cbd_ktypes l) tbl
            ==> conv_op l phn' v =
                ITER n (cbd_iwahori_u l w0) (conv_op l ph1' v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "rl") (CONJUNCTS_THEN2 (LABEL_TAC "lev") (CONJUNCTS_THEN2
    (LABEL_TAC "kind") (CONJUNCTS_THEN2 (LABEL_TAC "ann") (CONJUNCTS_THEN2
     (LABEL_TAC "sub") (CONJUNCTS_THEN2 (LABEL_TAC "tl") (CONJUNCTS_THEN2
      (LABEL_TAC "tk") (CONJUNCTS_THEN2 (LABEL_TAC "lc") (CONJUNCTS_THEN2
       (LABEL_TAC "mt") (CONJUNCTS_THEN2 (LABEL_TAC "p0") (CONJUNCTS_THEN2
        (LABEL_TAC "f0") (CONJUNCTS_THEN2 (LABEL_TAC "w0") (CONJUNCTS_THEN2
         (LABEL_TAC "tln") (CONJUNCTS_THEN2 (LABEL_TAC "tkn")
          (LABEL_TAC "lcn")))))))))))))))) THEN
  CMPR_FAMILY_SETUP_TAC THEN
  (* further facts of the data *)
  USE_THEN "tk" (fun th -> LABEL_TAC "fin1"
    (el 0 (CONJUNCTS(GEN_REWRITE_RULE I [cbd_pure_test_fn] th)))) THEN
  USE_THEN "tl" (fun th -> LABEL_TAC "finl"
    (el 0 (CONJUNCTS(GEN_REWRITE_RULE I [cbd_pure_test_fn] th)))) THEN
  USE_THEN "sub" (fun sub -> USE_THEN "us" (fun us ->
    LABEL_TAC "us1" (MATCH_MP (REWRITE_RULE[SUBSET] sub) us))) THEN
  SUBGOAL_THEN `(w0:B->bool) IN cbd_primes_above (k:A ring,l:B ring) h s1`
  (LABEL_TAC "w0a1") THENL
   [REWRITE_TAC[CBD_PRIMES_ABOVE_MEMBER] THEN CMPR_EXISTS_TAC "u" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "iwl" (fun th -> USE_THEN "w0" (fun w0 ->
    LABEL_TAC "iw0" (MATCH_MP th w0))) THEN
  USE_THEN "p0" (fun th -> USE_THEN "w0" (fun w0 ->
    LABEL_TAC "p0w" (MATCH_MP th w0))) THEN
  USE_THEN "ann" (fun th -> USE_THEN "w0a" (fun wa ->
    LABEL_TAC "haw" (MATCH_MP
      (el 2 (CONJUNCTS(GEN_REWRITE_RULE I [cbd_annihilator_pair] th)))
      wa))) THEN
  SUBGOAL_THEN `~((a:A) IN u)` (LABEL_TAC "au") THENL
   [DISCH_TAC THEN
    CMPR_SPEC_TAC
     [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "sg"; cmpr_v "u";
      cmpr_v "s"; cmpr_v "Uk"; cmpr_v "Ul"; cmpr_v "M"; cmpr_v "a";
      cmpr_v "u"] CMP_ANN_PRIMES_OUTSIDE MP_TAC THEN
    ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM];
    ALL_TAC] THEN
  (* the terms of the two companions *)
  CMPR_SPEC_TAC
   [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "sg"; cmpr_v "u"; cmpr_v "s";
    cmpr_v "Uk"; cmpr_v "Ul"; cmpr_v "M"; cmpr_v "a"; cmpr_v "s1";
    cmpr_v "pa1"; cmpr_v "pf1"; cmpr_v "psl1"; cmpr_v "fa1"; cmpr_v "ff1";
    cmpr_v "fs1"; cmpr_v "ph1"; cmpr_v "f1"; cmpr_v "ph1'"; cmpr_v "fe1"]
   CMP_LOWER_TERMS MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CMPR_X_CHOOSE_THEN "pj" (CMPR_X_CHOOSE_THEN "ej"
   (CMPR_X_CHOOSE_THEN "faj" (CMPR_X_CHOOSE_THEN "dkj"
     (CONJUNCTS_THEN2 (LABEL_TAC "tj") (CONJUNCTS_THEN2 SUBST_ALL_TAC
       SUBST_ALL_TAC)))))) THEN
  USE_THEN "lcn" (fun th ->
    let args = snd(strip_comb(concl th)) in
    CMPR_SPEC_TAC
     [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "sg"; cmpr_v "u";
      cmpr_v "s"; cmpr_v "Uk"; cmpr_v "Ul"; cmpr_v "M"; cmpr_v "a";
      cmpr_v "s1"; cmpr_v "pa1"; cmpr_v "pfn"; cmpr_t (el 7 args);
      cmpr_v "fa1"; cmpr_v "ffn"; cmpr_t (el 10 args); cmpr_v "phn";
      cmpr_v "fn"; cmpr_v "phn'"; cmpr_v "fen"]
     CMP_LOWER_TERMS MP_TAC) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CMPR_X_CHOOSE_THEN "pjn" (CMPR_X_CHOOSE_THEN "ejn"
   (CMPR_X_CHOOSE_THEN "fajn" (CMPR_X_CHOOSE_THEN "dkjn"
     (CONJUNCTS_THEN2 (LABEL_TAC "tjn") (CONJUNCTS_THEN2 SUBST_ALL_TAC
       SUBST_ALL_TAC)))))) THEN
  CONJ_TAC THENL
   [(* over k *)
    MAP_EVERY CMPR_X_GEN_TAC
     ["alpha"; "beta"; "s0"; "xc"; "md"; "tb"; "v"] THEN
    STRIP_TAC THEN
    CMPR_SPEC_TAC
     [cmpr_v "k"; cmpr_v "alpha"; cmpr_v "beta"; cmpr_v "s0"; cmpr_v "xc";
      cmpr_v "md"; cmpr_v "Uk"; cmpr_v "s"; cmpr_v "tb"; cmpr_v "u";
      cmpr_v "s1"; cmpr_t `cbd_comp_card (l:B ring) ((h:A->B) a)`;
      cmpr_v "ej"; cmpr_v "ejn"; cmpr_v "n"; cmpr_v "v"]
     CMPR_ITER_SUM MP_TAC THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "tj" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "a3" (el 2 cs) THEN LABEL_TAC "a4" (el 3 cs) THEN
      LABEL_TAC "a6" (el 5 cs) THEN
      CMPR_X_CHOOSE_THEN "ffj" (LABEL_TAC "a7") (el 6 cs)) THEN
    USE_THEN "tjn" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "b3" (el 2 cs) THEN LABEL_TAC "b4" (el 3 cs) THEN
      LABEL_TAC "b6" (el 5 cs) THEN
      CMPR_X_CHOOSE_THEN "ffjn" (LABEL_TAC "b7") (el 6 cs)) THEN
    USE_THEN "a4" (fun a4 -> USE_THEN "b4" (fun b4 ->
      SUBST_ALL_TAC(MATCH_MP CBD_ARCH_PARTNER_UNIQUE (CONJ b4 a4)))) THEN
    ASM_REWRITE_TAC[] THEN
    CMPR_SPEC_TAC
     [cmpr_v "k"; cmpr_v "alpha"; cmpr_v "beta"; cmpr_v "s0"; cmpr_v "xc";
      cmpr_v "md"; cmpr_v "Uk"; cmpr_v "s"; cmpr_v "u"; cmpr_v "tb"]
     REG_IWAHORI_EIGENVALUES MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    USE_THEN "a7" (fun a7 -> USE_THEN "b7" (fun b7 ->
     USE_THEN "f0" (fun f0 ->
      let aa = snd(strip_comb(concl a7))
      and ba = snd(strip_comb(concl b7)) in
      let vol = lhand(snd(dest_abs(rand(concl f0)))) in
      DISCH_THEN(MP_TAC o SPECL
       [`n:num`; el 1 aa; vol; el 2 aa; el 3 aa; el 4 aa; el 5 aa;
        el 2 ba; el 4 ba])))) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CMPR_UNIT_FACTORIZATION_AGREE THEN
    USE_THEN "b7" (fun b7 -> EXISTS_TAC (rand(concl b7))) THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "b7" ACCEPT_TAC] THEN
    REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(p:A->bool) = u` THENL
     [POP_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    (* a prime of a: the two designated partners are equal *)
    USE_THEN "s1p" (fun th -> CMPR_SPEC_TAC [cmpr_v "p"] th MP_TAC) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `(p:A->bool) IN cbd_ann_primes (k:A ring) a`
    (LABEL_TAC "pann") THENL
     [ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]; ALL_TAC] THEN
    CMPR_SPEC_TAC
     [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "sg"; cmpr_v "u";
      cmpr_v "s"; cmpr_v "Uk"; cmpr_v "Ul"; cmpr_v "M"; cmpr_v "a";
      cmpr_v "p"] CMP_ANN_PRIMES_OUTSIDE MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "out" o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "a6" (fun a6 -> USE_THEN "b6" (fun b6 ->
      let ps_of th =
        rand(el 4 (snd(strip_comb(rand(snd(dest_forall(concl th))))))) in
      CMPR_SPEC_TAC
       [cmpr_v "k"; cmpr_v "l"; cmpr_v "h"; cmpr_v "sg"; cmpr_v "p";
        cmpr_t (ps_of a6); cmpr_t (ps_of b6);
        (fun (asl,w) -> lhand w); (fun (asl,w) -> rand w)]
       CMPR_LOCAL_PARTNER_UNIQUE_AGREE MP_TAC)) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "out" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      SIMP_TAC[];
      X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN
      REMOVE_THEN "out" (fun th -> CMPR_SPEC_TAC [cmpr_v "Q"] th MP_TAC) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "a6" MATCH_MP_TAC THEN USE_THEN "pann" ACCEPT_TAC;
      USE_THEN "b6" MATCH_MP_TAC THEN USE_THEN "pann" ACCEPT_TAC];
    (* over l *)
    MAP_EVERY CMPR_X_GEN_TAC
     ["alpha"; "beta"; "s0"; "xc"; "md"; "tb"; "v"] THEN
    STRIP_TAC THEN
    CMPR_ISPEC_TAC
     [cmpr_v "l"; cmpr_v "alpha"; cmpr_v "beta"; cmpr_v "s0"; cmpr_v "xc";
      cmpr_v "md"; cmpr_v "Ul";
      cmpr_t `cbd_primes_above (k:A ring,l:B ring) h s`; cmpr_v "tb";
      cmpr_v "w0"; cmpr_t `cbd_primes_above (k:A ring,l:B ring) h s1`;
      cmpr_t `cbd_comp_card (l:B ring) ((h:A->B) a)`;
      cmpr_v "pj"; cmpr_v "pjn"; cmpr_v "n"; cmpr_v "v"]
     CMPR_ITER_SUM MP_TAC THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "tj" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "a1" (el 0 cs) THEN
      CMPR_X_CHOOSE_THEN "pfj" (LABEL_TAC "a2") (el 1 cs)) THEN
    USE_THEN "tjn" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "b1" (el 0 cs) THEN
      CMPR_X_CHOOSE_THEN "pfjn" (LABEL_TAC "b2") (el 1 cs)) THEN
    ASM_REWRITE_TAC[] THEN
    CMPR_ISPEC_TAC
     [cmpr_v "l"; cmpr_v "alpha"; cmpr_v "beta"; cmpr_v "s0"; cmpr_v "xc";
      cmpr_v "md"; cmpr_v "Ul";
      cmpr_t `cbd_primes_above (k:A ring,l:B ring) h s`; cmpr_v "w0";
      cmpr_v "tb"]
     REG_IWAHORI_EIGENVALUES MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    USE_THEN "a2" (fun a2 -> USE_THEN "b2" (fun b2 ->
      let aa = snd(strip_comb(concl a2))
      and ba = snd(strip_comb(concl b2)) in
      DISCH_THEN(MP_TAC o SPECL
       [`n:num`; el 1 aa; `Cx(&1)`; el 2 aa; el 3 aa; el 4 aa; el 5 aa;
        el 2 ba; el 4 ba]))) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX] THEN
    MATCH_MP_TAC CMPR_UNIT_FACTORIZATION_AGREE THEN
    USE_THEN "b2" (fun b2 -> EXISTS_TAC (rand(concl b2))) THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "b2" ACCEPT_TAC] THEN
    REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(Q:B->bool) = w0` THENL
     [POP_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_cmp_regular_saved_interface;;
type_invention_error := cbd_cmp_regular_saved_tie;;
