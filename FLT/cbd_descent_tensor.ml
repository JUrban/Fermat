(* ========================================================================= *)
(* Langlands-Tunnell, the descent of tables: the statement D12_D1_TENSOR     *)
(* (the Hecke algebra half of D12_D1). This file loads                       *)
(* FLT/cbd_descent_trace.ml.                                                 *)
(*                                                                           *)
(* D12_D1_TENSOR: under the                                                  *)
(* hypotheses of D12_D1 there is ONE pure test function ph of the level Ul   *)
(* over the primes above s with a unit factorization whose archimedean       *)
(* factor is accepted and whose components at the primes above the primes    *)
(* of s with more than one prime above are the indicators of the local       *)
(* groups of Ul, such that the twisted trace of ph on the class space is     *)
(* not 0.                                                                    *)
(*                                                                           *)
(* ROUTE. W = the class space, R(f) = conv_op l f, J = the cut-off twist by  *)
(* the inverse of sg, pa = an accepted archimedean factor on which the       *)
(* character of the table is not 0. A tensor supported at a set tp of primes *)
(* (cbd_tensor_supported, the one definition of this file) is a pure test    *)
(* function of the level with archimedean factor pa whose components are     *)
(* bi-invariant under the local groups of the level and are their            *)
(* indicators off tp. The primes above s are cut into S1 (alone in their     *)
(* fibre) and the layers 0, .., n - 1 (the i-th translates by sg of one      *)
(* chosen prime in each fibre with several primes;                           *)
(* PRIME_FIBRE_GALOIS_CYCLE). The operators of the tensors supported at S1   *)
(* and at the layers are families that are closed under composition up to    *)
(* scalars,                                                                  *)
(* commute with each other (D1_TENSOR_COMPOSE, D1_TENSOR_COMMUTE),           *)
(* are irreducible on W together (cbd_class_simple, with D1_TENSOR_SPLIT:    *)
(* every pure test function acts as a scalar times a product of such         *)
(* tensors), and are permuted by the conjugation with J: S1 to S1 and layer  *)
(* i to layer i + 1 (D1_TWIST_CONJ and the transported tensor,               *)
(* D1C_TENSOR_TRANSPORT). The abstract theorem                               *)
(* ENDOMORPHISM_TWISTED_TRACE_NONZERO, in the form for families of operators *)
(* on a space of functions (OPERATOR_FAMILY_TWISTED_TRACE below), gives a    *)
(* tensor f supported at S1 with trace(R(f) o J) not 0.                      *)
(*                                                                           *)
(* GENERAL LEMMAS (first section): ENDOMORPHISM_SPAN_SCALAR_GENERATOR,       *)
(* ENDOMORPHISM_SUBALGEBRA_SPAN_SCALAR, ENDOMORPHISM_SPAN_COMMUTE_SPAN,      *)
(* ENDOMORPHISM_SPAN_CONJUGATION_SCALAR (spans of sets of endomorphisms      *)
(* that are closed up to scalars), COMPLEX_FUNCTION_SUBSPACE_VSUM_LT,        *)
(* COMPLEX_FUNCTION_SUBSPACE_UNSCALE, OPERATOR_FAMILY_GENERATORS,            *)
(* OPERATOR_FAMILY_SUBALGEBRA, OPERATOR_FAMILY_COMMUTE,                      *)
(* OPERATOR_FAMILY_CONJUGATION, OPERATOR_FAMILY_TWISTED_TRACE_MODULE,        *)
(* OPERATOR_FAMILY_TWISTED_TRACE (families of stable linear operators on a   *)
(* linear subspace of complex functions).                                    *)
(*                                                                           *)
(* The file uses STF_PURE_COMPONENTS, STF_CONV_OP_VSUM                       *)
(* (FLT/cbd_stf_testfn.ml); PRIME_FIBRE_GALOIS_CYCLE (FLT/splitfibre.ml);    *)
(* D12_D1_TWIST_OPERATOR, D12_CLASS_SPACE_SPAN_FINITE, D12_TWISTED_OP_CUT    *)
(* and 24 of its lemmas (FLT/cbd_descent_trace.ml); 4 of its lemmas          *)
(* (FLT/cbd_descent_levels.ml); LS_ARCH_TRANSPORT_CUTOFF                     *)
(* (FLT/cbd_split_tensors.ml); LS_TRANSPORT_LOCAL_GROUP                      *)
(* (FLT/cbd_split_transport.ml); LS_TRANSPORT_PURE_TEST_FN                   *)
(* (FLT/cbd_split_transport_pure.ml); STF_SIGMA_ACTION                       *)
(* (FLT/cbd_stf_twisted.ml). FLT/cbd_descent_levels.ml is loaded for its     *)
(* lemmas on the primes above a set and on the action of the Galois group.   *)
(* ========================================================================= *)

let cbd_descent_tensor_saved_tie = !type_invention_error;;
(* The file of d1 (the abstract trace theorem, the calculus of pure tensors  *)
(* on a class space, the twist) and the file of d2 (the primes above a set,  *)
(* the action of the Galois group).                                          *)
type_invention_error := false;;
needs "FLT/cbd_descent_trace.ml";;
type_invention_error := false;;
needs "FLT/cbd_descent_levels.ml";;
(* The definitions of FLT/cbd_defs.ml. The algebra of endomorphisms of       *)
(* a module.                                                                 *)
(* Test functions, unit factorizations, levels and their local groups.       *)
(* The primes above a split prime.                                           *)
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Library/endomorphism_algebras.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
(* LS_ARCH_TRANSPORT_CUTOFF.                                                 *)
type_invention_error := false;;
needs "FLT/cbd_split_tensors.ml";;
(* STF_SIGMA_ACTION.                                                         *)
type_invention_error := false;;
needs "FLT/cbd_stf_twisted.ml";;
(* LS_TRANSPORT_LOCAL_GROUP.                                                 *)
type_invention_error := false;;
needs "FLT/cbd_split_transport.ml";;
(* LS_TRANSPORT_PURE_TEST_FN.                                                *)
type_invention_error := false;;
needs "FLT/cbd_split_transport_pure.ml";;
type_invention_error := true;;

let cbd_descent_tensor_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Use an instance of a labelled assumption of the form                      *)
(* !x1 .. xn. P ==> Q: prove P from the assumptions (the tactic fails if     *)
(* rewriting with them does not prove it) and pass Q on.                     *)

let D1C_INST_THEN (lab:string) (tms:term list) (ttac:thm_tactic) : tactic =
  USE_THEN lab (MP_TAC o SPECL tms) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN ttac];;

(* From an assumption cbd_level k s U: s is finite (assumed) and consists of *)
(* nonzero primes (labelled "lpr").                                          *)

let D1C_LEVEL_PRIMES_TAC : tactic =
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_level] th) in
    ASSUME_TAC(el 3 cs) THEN LABEL_TAC "lpr" (el 4 cs));;

(* ========================================================================= *)
(* 1. Spans of sets of endomorphisms that are closed under composition and   *)
(* conjugation only up to scalar multiples: a scalar multiple of a generator *)
(* lies in the span; the span is a subalgebra; two spans commute when their  *)
(* generators do; conjugation passes from the generators to the spans.       *)
(* ========================================================================= *)

let ENDOMORPHISM_SPAN_SCALAR_GENERATOR = prove
 (`!r vs (e:A->B->B) s f a h.
        module r (vs,e) /\ a IN ring_carrier r /\
        f IN s /\ f IN EXTENSIONAL (group_carrier vs) /\
        module_homomorphism r ((vs,e),(vs,e)) f /\
        (!x. x IN group_carrier vs ==> h x = e a (f x))
        ==> RESTRICTION (group_carrier vs) h IN
            module_span r (hom_module r ((vs,e),(vs,e))) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `s:(B->B)->bool`]
    ENDOMORPHISM_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "sub" (CONJUNCT1(CONJUNCT2 th)) THEN
    MP_TAC(SPEC `f:B->B` (last(CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "sub" (MP_TAC o SPECL [`a:A`; `f:B->B`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[hom_module; SND] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[]);;

let ENDOMORPHISM_SUBALGEBRA_SPAN_SCALAR = prove
 (`!r vs (e:A->B->B) s.
        module r (vs,e) /\
        (!f. f IN s ==> f IN EXTENSIONAL (group_carrier vs)) /\
        (!f. f IN s ==> module_homomorphism r ((vs,e),(vs,e)) f) /\
        (?f a. f IN s /\ a IN ring_carrier r /\
               !x. x IN group_carrier vs ==> e a (f x) = x) /\
        (!f h. f IN s /\ h IN s
               ==> ?f' a. f' IN s /\ a IN ring_carrier r /\
                          !x. x IN group_carrier vs
                              ==> f(h x) = e a (f' x))
        ==> endomorphism_subalgebra r (vs,e)
              (module_span r (hom_module r ((vs,e),(vs,e))) s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "one")
     (LABEL_TAC "comp"))))) THEN
  MATCH_MP_TAC ENDOMORPHISM_SUBALGEBRA_SPAN THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REMOVE_THEN "one" (X_CHOOSE_THEN `f:B->B` (X_CHOOSE_THEN `a:A`
      STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC ENDOMORPHISM_SPAN_SCALAR_GENERATOR THEN
    MAP_EVERY EXISTS_TAC [`f:B->B`; `a:A`] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `h:B->B`] THEN STRIP_TAC THEN
    USE_THEN "comp" (MP_TAC o SPECL [`f:B->B`; `h:B->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f':B->B` (X_CHOOSE_THEN `a:A`
      STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC ENDOMORPHISM_SPAN_SCALAR_GENERATOR THEN
    MAP_EVERY EXISTS_TAC [`f':B->B`; `a:A`] THEN ASM_SIMP_TAC[]]);;

let ENDOMORPHISM_SPAN_COMMUTE_SPAN = prove
 (`!r vs (e:A->B->B) s t.
        module r (vs,e) /\
        (!h. h IN t ==> module_homomorphism r ((vs,e),(vs,e)) h) /\
        (!f h x. f IN s /\ h IN t /\ x IN group_carrier vs
                 ==> f(h x) = h(f x))
        ==> !f h x. f IN module_span r (hom_module r ((vs,e),(vs,e))) s /\
                    h IN module_span r (hom_module r ((vs,e),(vs,e))) t /\
                    x IN group_carrier vs
                    ==> f(h x) = h(f x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "comm"))) THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `s:(B->B)->bool`;
                 `t:(B->B)->bool`] ENDOMORPHISM_SPAN_COMMUTE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "a1")] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `t:(B->B)->bool`;
    `module_span r (hom_module r ((vs:B group,e:A->B->B),(vs,e)))
       (s:(B->B)->bool)`] ENDOMORPHISM_SPAN_COMMUTE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`;
                     `s:(B->B)->bool`] ENDOMORPHISM_SPAN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[el 3 (CONJUNCTS th)]);
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "a1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "a2") THEN REPEAT STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "a2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let ENDOMORPHISM_SPAN_CONJUGATION_SCALAR = prove
 (`!r vs (e:A->B->B) s t j j'.
        module r (vs,e) /\
        module_homomorphism r ((vs,e),(vs,e)) j /\
        module_homomorphism r ((vs,e),(vs,e)) j' /\
        (!f. f IN t ==> f IN EXTENSIONAL (group_carrier vs)) /\
        (!f. f IN t ==> module_homomorphism r ((vs,e),(vs,e)) f) /\
        (!f. f IN s
             ==> ?f' a. f' IN t /\ a IN ring_carrier r /\
                        !x. x IN group_carrier vs
                            ==> j(f(j' x)) = e a (f' x))
        ==> !f. f IN module_span r (hom_module r ((vs,e),(vs,e))) s
                ==> RESTRICTION (group_carrier vs) (\x. j(f(j' x))) IN
                    module_span r (hom_module r ((vs,e),(vs,e))) t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "gen" (last cs)) THEN
  MATCH_MP_TAC ENDOMORPHISM_SPAN_CONJUGATION THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN
  USE_THEN "gen" (MP_TAC o SPEC `f:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':B->B` (X_CHOOSE_THEN `a:A`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC ENDOMORPHISM_SPAN_SCALAR_GENERATOR THEN
  MAP_EVERY EXISTS_TAC [`f':B->B`; `a:A`] THEN ASM_SIMP_TAC[]);;

(* A linear subspace of complex functions is closed under finite sums.       *)

let COMPLEX_FUNCTION_SUBSPACE_VSUM_LT = prove
 (`!(N:(X->complex)->bool) (u:num->X->complex) (m:num).
        (\x. Cx(&0)) IN N /\
        (!v w. v IN N /\ w IN N ==> (\x. v x + w x) IN N) /\
        (!j. j < m ==> u j IN N)
        ==> (\x. vsum {j | j < m} (\j. u j x)) IN N`,
  GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(a /\ b ==> !m:num. c m ==> d m) ==> (!m. a /\ b /\ c m ==> d m)`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "add")) THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN
    ASM_REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0];
    POP_ASSUM(LABEL_TAC "ih")] THEN
  DISCH_THEN(LABEL_TAC "mem") THEN
  SUBGOAL_THEN `{j | j < SUC m} = m INSERT {j | j < m}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  USE_THEN "add" (MP_TAC o SPECL
   [`(u:num->X->complex) m`;
    `\x:X. vsum {j | j < m} (\j. (u:num->X->complex) j x)`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [USE_THEN "mem" MATCH_MP_TAC THEN REWRITE_TAC[LT];
    USE_THEN "ih" MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT]]);;

(* A function whose nonzero multiple lies in a subspace lies in it.          *)

let COMPLEX_FUNCTION_SUBSPACE_UNSCALE = prove
 (`!(N:(X->complex)->bool) a u.
        (!c v. v IN N ==> (\x. c * v x) IN N) /\ ~(a = Cx(&0)) /\
        (\x. a * u x) IN N
        ==> u IN N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "scl") STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "scl" (MP_TAC o SPECL
   [`inv(a:complex)`; `\x:X. a * (u:X->complex) x`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
               ETA_AX]);;

(* ========================================================================= *)
(* 2. Families of operators on a linear subspace of complex functions.       *)
(* (vs,e) is a module over complex_ring with pointwise scalars whose         *)
(* endomorphisms are the stable linear operators on its carrier (the module  *)
(* of trace_on: COMPLEX_FUNCTION_SUBMODULE_GENERATED_CLAUSES); R p, for the  *)
(* indices p with Q p, is a family of stable linear operators. The           *)
(* restrictions of the R p to the carrier generate a subalgebra when the     *)
(* family contains a nonzero scalar and is closed under composition up to    *)
(* scalars; commutation and conjugation pass to the spans.                   *)
(* ========================================================================= *)

let OPERATOR_FAMILY_GENERATORS = prove
 (`!(vs:(X->complex)group) e (R:Y->(X->complex)->X->complex) Q.
        module complex_ring (vs,e) /\
        (!tw. module_homomorphism complex_ring ((vs,e),(vs,e)) tw <=>
              is_stable_linear_on (group_carrier vs) tw) /\
        (!p. Q p ==> is_stable_linear_on (group_carrier vs) (R p))
        ==> (!f. f IN {RESTRICTION (group_carrier vs) (R p) | p | Q p}
                 ==> f IN EXTENSIONAL (group_carrier vs)) /\
            (!f. f IN {RESTRICTION (group_carrier vs) (R p) | p | Q p}
                 ==> module_homomorphism complex_ring ((vs,e),(vs,e)) f) /\
            (!p. Q p
                 ==> RESTRICTION (group_carrier vs) (R p) IN
                     module_span complex_ring
                       (hom_module complex_ring ((vs,e),(vs,e)))
                       {RESTRICTION (group_carrier vs) (R p) | p | Q p}) /\
            (!p v. Q p /\ v IN group_carrier vs
                   ==> R p v IN group_carrier vs /\
                       RESTRICTION (group_carrier vs) (R p) v = R p v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "homeq") (LABEL_TAC "st"))) THEN
  SUBGOAL_THEN
   `!p:Y. Q p
          ==> module_homomorphism complex_ring ((vs,e),(vs,e))
                (RESTRICTION (group_carrier vs)
                   ((R:Y->(X->complex)->X->complex) p))`
  (LABEL_TAC "rh") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_ENDOMORPHISM_RESTRICTION THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `p:Y` (SUBST1_TAC o CONJUNCT2)) THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
    GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `p:Y`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "rh" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `p:Y` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `vs:(X->complex)group`;
      `e:complex->(X->complex)->X->complex`;
      `{RESTRICTION (group_carrier vs)
          ((R:Y->(X->complex)->X->complex) p) | p | Q p}`]
     ENDOMORPHISM_SPAN) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `p:Y` THEN ASM_REWRITE_TAC[];
      USE_THEN "rh" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    D1C_INST_THEN "st" [`p:Y`]
     (MATCH_MP_TAC o CONJUNCT1 o REWRITE_RULE[is_stable_linear_on]) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let OPERATOR_FAMILY_SUBALGEBRA = prove
 (`!(vs:(X->complex)group) e (R:Y->(X->complex)->X->complex) Q.
        module complex_ring (vs,e) /\
        (!c v. e c v = (\x. c * v x)) /\
        (!tw. module_homomorphism complex_ring ((vs,e),(vs,e)) tw <=>
              is_stable_linear_on (group_carrier vs) tw) /\
        (!p. Q p ==> is_stable_linear_on (group_carrier vs) (R p)) /\
        (?p a. Q p /\ ~(a = Cx(&0)) /\
               !v. v IN group_carrier vs ==> R p v = (\x. a * v x)) /\
        (!p1 p2. Q p1 /\ Q p2
                 ==> ?p3 a. Q p3 /\
                            !v. v IN group_carrier vs
                                ==> R p1 (R p2 v) = (\x. a * R p3 v x))
        ==> endomorphism_subalgebra complex_ring (vs,e)
              (module_span complex_ring
                 (hom_module complex_ring ((vs,e),(vs,e)))
                 {RESTRICTION (group_carrier vs) (R p) | p | Q p})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let gs = CONJUNCTS(MATCH_MP OPERATOR_FAMILY_GENERATORS
               (CONJ (el 0 cs) (CONJ (el 2 cs) (el 3 cs)))) in
    ASSUME_TAC(el 0 cs) THEN LABEL_TAC "sc" (el 1 cs) THEN
    LABEL_TAC "one" (el 4 cs) THEN LABEL_TAC "comp" (el 5 cs) THEN
    LABEL_TAC "gext" (el 0 gs) THEN LABEL_TAC "ghom" (el 1 gs) THEN
    LABEL_TAC "gap" (el 3 gs)) THEN
  MATCH_MP_TAC ENDOMORPHISM_SUBALGEBRA_SPAN_SCALAR THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REMOVE_THEN "one" (X_CHOOSE_THEN `p:Y` (X_CHOOSE_THEN `a:complex`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`RESTRICTION (group_carrier vs) ((R:Y->(X->complex)->X->complex) p)`;
      `inv(a:complex)`] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM] THEN
    CONJ_TAC THENL [EXISTS_TAC `p:Y` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `v:X->complex` THEN DISCH_TAC THEN
    D1C_INST_THEN "gap" [`p:Y`; `v:X->complex`]
     (SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "sc" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                 ETA_AX];
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `p1:Y` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     (X_CHOOSE_THEN `p2:Y` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    D1C_INST_THEN "comp" [`p1:Y`; `p2:Y`]
     (X_CHOOSE_THEN `p3:Y` (X_CHOOSE_THEN `a:complex` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`RESTRICTION (group_carrier vs) ((R:Y->(X->complex)->X->complex) p3)`;
      `a:complex`] THEN
    CONJ_TAC THENL [EXISTS_TAC `p3:Y` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `v:X->complex` THEN DISCH_TAC THEN
    D1C_INST_THEN "gap" [`p3:Y`; `v:X->complex`]
     (SUBST1_TAC o CONJUNCT2) THEN
    D1C_INST_THEN "gap" [`p2:Y`; `v:X->complex`]
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    D1C_INST_THEN "gap"
     [`p1:Y`; `(R:Y->(X->complex)->X->complex) p2 v`]
     (SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "sc" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[]]);;

let OPERATOR_FAMILY_COMMUTE = prove
 (`!(vs:(X->complex)group) e (R:Y->(X->complex)->X->complex) Q Q'.
        module complex_ring (vs,e) /\
        (!tw. module_homomorphism complex_ring ((vs,e),(vs,e)) tw <=>
              is_stable_linear_on (group_carrier vs) tw) /\
        (!p. Q p ==> is_stable_linear_on (group_carrier vs) (R p)) /\
        (!p. Q' p ==> is_stable_linear_on (group_carrier vs) (R p)) /\
        (!p1 p2 v. Q p1 /\ Q' p2 /\ v IN group_carrier vs
                   ==> R p1 (R p2 v) = R p2 (R p1 v))
        ==> !f h x.
              f IN module_span complex_ring
                     (hom_module complex_ring ((vs,e),(vs,e)))
                     {RESTRICTION (group_carrier vs) (R p) | p | Q p} /\
              h IN module_span complex_ring
                     (hom_module complex_ring ((vs,e),(vs,e)))
                     {RESTRICTION (group_carrier vs) (R p) | p | Q' p} /\
              x IN group_carrier vs
              ==> f(h x) = h(f x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let g1 = CONJUNCTS(MATCH_MP OPERATOR_FAMILY_GENERATORS
               (CONJ (el 0 cs) (CONJ (el 1 cs) (el 2 cs))))
    and g2 = CONJUNCTS(MATCH_MP OPERATOR_FAMILY_GENERATORS
               (CONJ (el 0 cs) (CONJ (el 1 cs) (el 3 cs)))) in
    ASSUME_TAC(el 0 cs) THEN LABEL_TAC "cm" (el 4 cs) THEN
    LABEL_TAC "ap1" (el 3 g1) THEN LABEL_TAC "hom2" (el 1 g2) THEN
    LABEL_TAC "ap2" (el 3 g2)) THEN
  MATCH_MP_TAC ENDOMORPHISM_SPAN_COMMUTE_SPAN THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`f:(X->complex)->X->complex`; `h:(X->complex)->X->complex`;
    `v:X->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `p1:Y` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `p2:Y` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     ASSUME_TAC)) THEN
  D1C_INST_THEN "ap2" [`p2:Y`; `v:X->complex`]
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  D1C_INST_THEN "ap1" [`p1:Y`; `v:X->complex`]
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  D1C_INST_THEN "ap1" [`p1:Y`; `(R:Y->(X->complex)->X->complex) p2 v`]
   (SUBST1_TAC o CONJUNCT2) THEN
  D1C_INST_THEN "ap2" [`p2:Y`; `(R:Y->(X->complex)->X->complex) p1 v`]
   (SUBST1_TAC o CONJUNCT2) THEN
  USE_THEN "cm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let OPERATOR_FAMILY_CONJUGATION = prove
 (`!(vs:(X->complex)group) e (R:Y->(X->complex)->X->complex) Q Q' J J'.
        module complex_ring (vs,e) /\
        (!c v. e c v = (\x. c * v x)) /\
        (!tw. module_homomorphism complex_ring ((vs,e),(vs,e)) tw <=>
              is_stable_linear_on (group_carrier vs) tw) /\
        (!p. Q p ==> is_stable_linear_on (group_carrier vs) (R p)) /\
        (!p. Q' p ==> is_stable_linear_on (group_carrier vs) (R p)) /\
        is_stable_linear_on (group_carrier vs) J /\
        is_stable_linear_on (group_carrier vs) J' /\
        (!p. Q p
             ==> ?p' a. Q' p' /\
                        !v. v IN group_carrier vs
                            ==> J(R p (J' v)) = (\x. a * R p' v x))
        ==> !f. f IN module_span complex_ring
                       (hom_module complex_ring ((vs,e),(vs,e)))
                       {RESTRICTION (group_carrier vs) (R p) | p | Q p}
                ==> RESTRICTION (group_carrier vs) (\x. J(f(J' x))) IN
                    module_span complex_ring
                      (hom_module complex_ring ((vs,e),(vs,e)))
                      {RESTRICTION (group_carrier vs) (R p) | p | Q' p}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let g1 = CONJUNCTS(MATCH_MP OPERATOR_FAMILY_GENERATORS
               (CONJ (el 0 cs) (CONJ (el 2 cs) (el 3 cs))))
    and g2 = CONJUNCTS(MATCH_MP OPERATOR_FAMILY_GENERATORS
               (CONJ (el 0 cs) (CONJ (el 2 cs) (el 4 cs)))) in
    ASSUME_TAC(el 0 cs) THEN LABEL_TAC "sc" (el 1 cs) THEN
    LABEL_TAC "homeq" (el 2 cs) THEN LABEL_TAC "sJ" (el 5 cs) THEN
    LABEL_TAC "sJ'" (el 6 cs) THEN LABEL_TAC "cj" (el 7 cs) THEN
    LABEL_TAC "ap1" (el 3 g1) THEN LABEL_TAC "ext2" (el 0 g2) THEN
    LABEL_TAC "hom2" (el 1 g2) THEN LABEL_TAC "ap2" (el 3 g2)) THEN
  MATCH_MP_TAC ENDOMORPHISM_SPAN_CONJUGATION_SCALAR THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "homeq" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "homeq" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV] THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `p:Y` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  D1C_INST_THEN "cj" [`p:Y`]
   (X_CHOOSE_THEN `p':Y` (X_CHOOSE_THEN `a:complex` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`RESTRICTION (group_carrier vs) ((R:Y->(X->complex)->X->complex) p')`;
    `a:complex`] THEN
  CONJ_TAC THENL [EXISTS_TAC `p':Y` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `v:X->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(J':(X->complex)->X->complex) v IN group_carrier vs`
  ASSUME_TAC THENL
   [USE_THEN "sJ'" (MATCH_MP_TAC o CONJUNCT1 o
      REWRITE_RULE[is_stable_linear_on]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  D1C_INST_THEN "ap1" [`p:Y`; `(J':(X->complex)->X->complex) v`]
   (SUBST1_TAC o CONJUNCT2) THEN
  D1C_INST_THEN "ap2" [`p':Y`; `v:X->complex`] (SUBST1_TAC o CONJUNCT2) THEN
  USE_THEN "sc" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twisted trace for families of operators: the theorem                  *)
(* ENDOMORPHISM_TWISTED_TRACE_NONZERO for the spans of a family R p (P1 p)   *)
(* and of families R p (PL i p), i < n.                                      *)
(* ------------------------------------------------------------------------- *)

let OPERATOR_FAMILY_TWISTED_TRACE_MODULE = prove
 (`!(vs:(X->complex)group) e bs (n:num)
    (R:Y->(X->complex)->X->complex) P1 PL J J'.
        module complex_ring (vs,e) /\
        group_id vs = (\x. Cx(&0)) /\
        (!u v. group_mul vs u v = (\x. u x + v x)) /\
        (!c v. e c v = (\x. c * v x)) /\
        (!tw. module_homomorphism complex_ring ((vs,e),(vs,e)) tw <=>
              is_stable_linear_on (group_carrier vs) tw) /\
        ~(group_carrier vs SUBSET {(\x. Cx(&0))}) /\
        FINITE bs /\ module_basis complex_ring (vs,e) bs /\ ~(n = 0) /\
        (!p. P1 p ==> is_stable_linear_on (group_carrier vs) (R p)) /\
        (!i p. i < n /\ PL i p
               ==> is_stable_linear_on (group_carrier vs) (R p)) /\
        (?p a. P1 p /\ ~(a = Cx(&0)) /\
               !v. v IN group_carrier vs ==> R p v = (\x. a * v x)) /\
        (!i. i < n
             ==> ?p a. PL i p /\ ~(a = Cx(&0)) /\
                       !v. v IN group_carrier vs ==> R p v = (\x. a * v x)) /\
        (!p1 p2. P1 p1 /\ P1 p2
                 ==> ?p3 a. P1 p3 /\
                            !v. v IN group_carrier vs
                                ==> R p1 (R p2 v) = (\x. a * R p3 v x)) /\
        (!i p1 p2. i < n /\ PL i p1 /\ PL i p2
                   ==> ?p3 a. PL i p3 /\
                              !v. v IN group_carrier vs
                                  ==> R p1 (R p2 v) = (\x. a * R p3 v x)) /\
        (!i i' p1 p2 v.
             i < n /\ i' < n /\ ~(i = i') /\ PL i p1 /\ PL i' p2 /\
             v IN group_carrier vs
             ==> R p1 (R p2 v) = R p2 (R p1 v)) /\
        (!i p1 p2 v. i < n /\ PL i p1 /\ P1 p2 /\ v IN group_carrier vs
                     ==> R p1 (R p2 v) = R p2 (R p1 v)) /\
        (!N. N SUBSET group_carrier vs /\ (\x. Cx(&0)) IN N /\
             (!u v. u IN N /\ v IN N ==> (\x. u x + v x) IN N) /\
             (!c v. v IN N ==> (\x. c * v x) IN N) /\
             (!p v. P1 p /\ v IN N ==> R p v IN N) /\
             (!i p v. i < n /\ PL i p /\ v IN N ==> R p v IN N)
             ==> N SUBSET {(\x. Cx(&0))} \/ N = group_carrier vs) /\
        is_stable_linear_on (group_carrier vs) J /\
        is_stable_linear_on (group_carrier vs) J' /\
        (!v. v IN group_carrier vs ==> J(J' v) = v /\ J'(J v) = v) /\
        (!v. v IN group_carrier vs ==> ITER n J v = v) /\
        (!p. P1 p
             ==> ?p' a. P1 p' /\
                        !v. v IN group_carrier vs
                            ==> J(R p (J' v)) = (\x. a * R p' v x)) /\
        (!p. P1 p
             ==> ?p' a. P1 p' /\
                        !v. v IN group_carrier vs
                            ==> J'(R p (J v)) = (\x. a * R p' v x)) /\
        (!i p. SUC i < n /\ PL i p
               ==> ?p' a. PL (SUC i) p' /\
                          !v. v IN group_carrier vs
                              ==> J(R p (J' v)) = (\x. a * R p' v x)) /\
        (!i p. SUC i < n /\ PL (SUC i) p
               ==> ?p' a. PL i p' /\
                          !v. v IN group_carrier vs
                              ==> J'(R p (J v)) = (\x. a * R p' v x))
        ==> ?p. P1 p /\
                ~(module_trace complex_ring (vs,e) (\v. R p (J v)) =
                  Cx(&0))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "zid"; "mul"; "sc"; "homeq"; "nz"; "fin"; "bas"; "n0";
    "s1"; "sl"; "id1"; "idl"; "cp1"; "cpl"; "cml"; "cm1"; "irr"; "hJ";
    "hJ'"; "inv"; "itr"; "cj1"; "cj1'"; "cjl"; "cjl'"] THEN
  SUBGOAL_THEN
   `!i:num. i < n
            ==> !p:Y. PL i p
                      ==> is_stable_linear_on (group_carrier vs)
                            ((R:Y->(X->complex)->X->complex) p)`
  (LABEL_TAC "sli") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "sl" MATCH_MP_TAC THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier vs
        ==> (J:(X->complex)->X->complex) v IN group_carrier vs`
  (LABEL_TAC "Jin") THENL
   [USE_THEN "hJ" (ACCEPT_TAC o CONJUNCT1 o
      REWRITE_RULE[is_stable_linear_on]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `vs:(X->complex)group`;
    `e:complex->(X->complex)->X->complex`;
    `module_span complex_ring
       (hom_module complex_ring
          ((vs:(X->complex)group,e:complex->(X->complex)->X->complex),
           (vs,e)))
       {RESTRICTION (group_carrier vs)
          ((R:Y->(X->complex)->X->complex) p) | p | P1 p}`;
    `\i:num. module_span complex_ring
       (hom_module complex_ring
          ((vs:(X->complex)group,e:complex->(X->complex)->X->complex),
           (vs,e)))
       {RESTRICTION (group_carrier vs)
          ((R:Y->(X->complex)->X->complex) p) | p | PL i p}`;
    `n:num`; `J:(X->complex)->X->complex`; `J':(X->complex)->X->complex`]
   ENDOMORPHISM_TWISTED_TRACE_NONZERO) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING];
      REWRITE_TAC[RING_CHAR_COMPLEX_RING];
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC MODULE_BASIS_IMP_FINITELY_GENERATED THEN
      EXISTS_TAC `bs:(X->complex)->bool` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      (* the subalgebras *)
      MATCH_MP_TAC OPERATOR_FAMILY_SUBALGEBRA THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC OPERATOR_FAMILY_SUBALGEBRA THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [USE_THEN "sli" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "idl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "cpl" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      (* commutation *)
      MAP_EVERY X_GEN_TAC [`i:num`; `i':num`] THEN REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`vs:(X->complex)group`; `e:complex->(X->complex)->X->complex`;
        `R:Y->(X->complex)->X->complex`; `(PL:num->Y->bool) i`;
        `(PL:num->Y->bool) i'`] OPERATOR_FAMILY_COMMUTE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
         [USE_THEN "sli" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "sli" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          REPEAT STRIP_TAC THEN USE_THEN "cml" MATCH_MP_TAC THEN
          MAP_EVERY EXISTS_TAC [`i:num`; `i':num`] THEN ASM_REWRITE_TAC[]];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `i:num` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`vs:(X->complex)group`; `e:complex->(X->complex)->X->complex`;
        `R:Y->(X->complex)->X->complex`; `(PL:num->Y->bool) i`;
        `P1:Y->bool`] OPERATOR_FAMILY_COMMUTE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
         [USE_THEN "sli" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          REPEAT STRIP_TAC THEN USE_THEN "cm1" MATCH_MP_TAC THEN
          EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      (* irreducibility, from the generators *)
      MATCH_MP_TAC IRREDUCIBLE_ENDOMORPHISMS_MONO THEN
      EXISTS_TAC
       `{f | ?p:Y. (P1 p \/ ?i:num. i < n /\ PL i p) /\
                   f = RESTRICTION (group_carrier vs)
                         ((R:Y->(X->complex)->X->complex) p)}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[irreducible_endomorphisms] THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[trivial_group] THEN
          DISCH_THEN(fun th ->
            USE_THEN "nz" MP_TAC THEN REWRITE_TAC[th; SUBSET_REFL]);
          ALL_TAC] THEN
        X_GEN_TAC `N:(X->complex)->bool` THEN
        REWRITE_TAC[submodule; subgroup_of; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
        DISCH_THEN(fun th ->
          let cs = CONJUNCTS th in
          MAP_EVERY ASSUME_TAC (butlast cs) THEN
          LABEL_TAC "stab" (last cs)) THEN
        USE_THEN "irr" (MP_TAC o SPEC `N:(X->complex)->bool`) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
          STRIP_TAC THEN
          (SUBGOAL_THEN `(v:X->complex) IN group_carrier vs` ASSUME_TAC
           THENL
            [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
             FIRST_ASSUM ACCEPT_TAC;
             ALL_TAC]) THEN
          USE_THEN "stab" (MP_TAC o SPECL
           [`RESTRICTION (group_carrier vs)
               ((R:Y->(X->complex)->X->complex) p)`; `v:X->complex`]) THEN
          (ANTS_TAC THENL
            [ALL_TAC; ASM_REWRITE_TAC[RESTRICTION]]) THEN
          (CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC]) THEN
          EXISTS_TAC `p:Y` THEN REWRITE_TAC[] THENL
           [ASM_REWRITE_TAC[];
            DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
          USE_THEN "zid" (fun th -> REWRITE_TAC[th]) THEN
          MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN DISCH_TAC THEN
          MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SING_SUBSET]];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_UNIONS] THEN
        X_GEN_TAC `f:(X->complex)->X->complex` THEN
        DISCH_THEN(X_CHOOSE_THEN `p:Y`
         (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
        STRIP_TAC THENL
         [DISJ1_TAC THEN
          MP_TAC(ISPECL
           [`vs:(X->complex)group`; `e:complex->(X->complex)->X->complex`;
            `R:Y->(X->complex)->X->complex`; `P1:Y->bool`]
           OPERATOR_FAMILY_GENERATORS) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
            FIRST_ASSUM ACCEPT_TAC];
          DISJ2_TAC THEN
          EXISTS_TAC
           `module_span complex_ring
              (hom_module complex_ring
                 ((vs:(X->complex)group,
                   e:complex->(X->complex)->X->complex),(vs,e)))
              {RESTRICTION (group_carrier vs)
                 ((R:Y->(X->complex)->X->complex) p) | p | PL (i:num) p}`
          THEN
          CONJ_TAC THENL
           [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          MP_TAC(ISPECL
           [`vs:(X->complex)group`; `e:complex->(X->complex)->X->complex`;
            `R:Y->(X->complex)->X->complex`; `(PL:num->Y->bool) i`]
           OPERATOR_FAMILY_GENERATORS) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
            USE_THEN "sli" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
            FIRST_ASSUM ACCEPT_TAC]]];
      (* the twist and the conjugations *)
      USE_THEN "homeq" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "homeq" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC OPERATOR_FAMILY_CONJUGATION THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC OPERATOR_FAMILY_CONJUGATION THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN ASM_CASES_TAC `SUC i < n` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC OPERATOR_FAMILY_CONJUGATION THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [USE_THEN "sli" MATCH_MP_TAC THEN UNDISCH_TAC `SUC i < n` THEN
        ARITH_TAC;
        USE_THEN "sli" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "cjl" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `i:num` THEN ASM_CASES_TAC `SUC i < n` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC OPERATOR_FAMILY_CONJUGATION THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [USE_THEN "sli" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "sli" MATCH_MP_TAC THEN UNDISCH_TAC `SUC i < n` THEN
        ARITH_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "cjl'" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* from the span to one generator *)
  DISCH_THEN(X_CHOOSE_THEN `u:(X->complex)->X->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> (a ==> b)`] THEN
  DISCH_THEN(LABEL_TAC "z") THEN
  MP_TAC(ISPECL
   [`complex_ring`; `vs:(X->complex)group`;
    `e:complex->(X->complex)->X->complex`; `bs:(X->complex)->bool`;
    `{RESTRICTION (group_carrier vs)
        ((R:Y->(X->complex)->X->complex) p) | p | P1 p}`;
    `J:(X->complex)->X->complex`] ENDOMORPHISM_SPAN_TRACE_ZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "homeq" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:Y`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    TRANS_TAC EQ_TRANS
     `module_trace complex_ring
        (vs:(X->complex)group,e:complex->(X->complex)->X->complex)
        (\v. (R:Y->(X->complex)->X->complex) p (J v))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `v:X->complex` THEN DISCH_TAC THEN
      D1C_INST_THEN "Jin" [`v:X->complex`] ASSUME_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION];
      USE_THEN "z" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MP_TAC o SPEC `u:(X->complex)->X->complex`) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES]]);;

(* The same for trace_on of a linear subspace W of complex functions with a *)
(* finite basis.                                                             *)

let OPERATOR_FAMILY_TWISTED_TRACE = prove
 (`!(W:(X->complex)->bool) bs (n:num)
    (R:Y->(X->complex)->X->complex) P1 PL J J'.
        (\x. Cx(&0)) IN W /\
        (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
        (!c v. v IN W ==> (\x. c * v x) IN W) /\
        ~(W SUBSET {(\x. Cx(&0))}) /\
        FINITE bs /\
        module_basis complex_ring
          (submodule_generated complex_ring
             (product_module (:X) (\i. ring_module complex_ring)) W) bs /\
        ~(n = 0) /\
        (!p. P1 p ==> is_stable_linear_on W (R p)) /\
        (!i p. i < n /\ PL i p ==> is_stable_linear_on W (R p)) /\
        (?p a. P1 p /\ ~(a = Cx(&0)) /\
               !v. v IN W ==> R p v = (\x. a * v x)) /\
        (!i. i < n
             ==> ?p a. PL i p /\ ~(a = Cx(&0)) /\
                       !v. v IN W ==> R p v = (\x. a * v x)) /\
        (!p1 p2. P1 p1 /\ P1 p2
                 ==> ?p3 a. P1 p3 /\
                            !v. v IN W
                                ==> R p1 (R p2 v) = (\x. a * R p3 v x)) /\
        (!i p1 p2. i < n /\ PL i p1 /\ PL i p2
                   ==> ?p3 a. PL i p3 /\
                              !v. v IN W
                                  ==> R p1 (R p2 v) = (\x. a * R p3 v x)) /\
        (!i i' p1 p2 v.
             i < n /\ i' < n /\ ~(i = i') /\ PL i p1 /\ PL i' p2 /\ v IN W
             ==> R p1 (R p2 v) = R p2 (R p1 v)) /\
        (!i p1 p2 v. i < n /\ PL i p1 /\ P1 p2 /\ v IN W
                     ==> R p1 (R p2 v) = R p2 (R p1 v)) /\
        (!N. N SUBSET W /\ (\x. Cx(&0)) IN N /\
             (!u v. u IN N /\ v IN N ==> (\x. u x + v x) IN N) /\
             (!c v. v IN N ==> (\x. c * v x) IN N) /\
             (!p v. P1 p /\ v IN N ==> R p v IN N) /\
             (!i p v. i < n /\ PL i p /\ v IN N ==> R p v IN N)
             ==> N SUBSET {(\x. Cx(&0))} \/ N = W) /\
        is_stable_linear_on W J /\ is_stable_linear_on W J' /\
        (!v. v IN W ==> J(J' v) = v /\ J'(J v) = v) /\
        (!v. v IN W ==> ITER n J v = v) /\
        (!p. P1 p
             ==> ?p' a. P1 p' /\
                        !v. v IN W ==> J(R p (J' v)) = (\x. a * R p' v x)) /\
        (!p. P1 p
             ==> ?p' a. P1 p' /\
                        !v. v IN W ==> J'(R p (J v)) = (\x. a * R p' v x)) /\
        (!i p. SUC i < n /\ PL i p
               ==> ?p' a. PL (SUC i) p' /\
                          !v. v IN W
                              ==> J(R p (J' v)) = (\x. a * R p' v x)) /\
        (!i p. SUC i < n /\ PL (SUC i) p
               ==> ?p' a. PL i p' /\
                          !v. v IN W
                              ==> J'(R p (J v)) = (\x. a * R p' v x))
        ==> ?p. P1 p /\ ~(trace_on W (\v. R p (J v)) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let clo = CONJ (el 0 cs) (CONJ (el 1 cs) (el 2 cs)) in
    let cl = MATCH_MP COMPLEX_FUNCTION_SUBMODULE_GENERATED_CLAUSES clo
    and hm = GEN `tw:(X->complex)->X->complex`
              (MATCH_MP (SPECL [`W:(X->complex)->bool`;
                                `tw:(X->complex)->X->complex`]
                          COMPLEX_FUNCTION_SUBMODULE_HOMOMORPHISM) clo) in
    SUBGOAL_THEN
     `!tw. trace_on (W:(X->complex)->bool) tw =
           module_trace complex_ring
             (submodule_generated complex_ring
                (product_module (:X) (\i:X. ring_module complex_ring)) W)
             tw`
     (fun tr -> REWRITE_TAC[tr]) THENL
     [GEN_TAC THEN REWRITE_TAC[trace_on] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      EXISTS_TAC `bs:(X->complex)->bool` THEN
      REWRITE_TAC[el 4 cs; el 5 cs];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(submodule_generated complex_ring
             (product_module (:X) (\i:X. ring_module complex_ring))
             (W:(X->complex)->bool))`;
      `SND(submodule_generated complex_ring
             (product_module (:X) (\i:X. ring_module complex_ring))
             (W:(X->complex)->bool))`;
      `bs:(X->complex)->bool`; `n:num`; `R:Y->(X->complex)->X->complex`;
      `P1:Y->bool`; `PL:num->Y->bool`; `J:(X->complex)->X->complex`;
      `J':(X->complex)->X->complex`]
     OPERATOR_FAMILY_TWISTED_TRACE_MODULE) THEN
    REWRITE_TAC[cl; hm] THEN REWRITE_TAC[PAIR] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[th]));;

(* ========================================================================= *)
(* Small facts on the generator of the Galois group and its inverse: the     *)
(* inverse generates; a level that is stable under sg is stable under the    *)
(* inverse; the primes above a set are permuted; the cut-off twists by sg    *)
(* and by its inverse are inverse to each other on functions that vanish     *)
(* off GL2 of the adeles.                                                    *)
(* ========================================================================= *)

let D1C_CYCLIC_EXTENSION_INV = prove
 (`!(k:A ring) (l:B ring) h sg.
     cbd_cyclic_extension (k,l) h sg
     ==> cbd_cyclic_extension (k,l) h
           (group_inv (galois_group (k,l) h) sg) /\
         group_inv (galois_group (k,l) h)
           (group_inv (galois_group (k,l) h) sg) = sg`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_SUPERSET] THEN
  MP_TAC(ISPECL
   [`galois_group (k:A ring,l:B ring) h`;
    `group_carrier(subgroup_generated (galois_group (k:A ring,l:B ring) h)
       {group_inv (galois_group (k,l) h) sg})`;
    `{sg:B->B}`] SUBGROUP_GENERATED_MINIMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED; SING_SUBSET] THEN
  MP_TAC(ISPECL
   [`galois_group (k:A ring,l:B ring) h`;
    `group_carrier(subgroup_generated (galois_group (k:A ring,l:B ring) h)
       {group_inv (galois_group (k,l) h) sg})`;
    `group_inv (galois_group (k:A ring,l:B ring) h) sg`]
   IN_SUBGROUP_INV) THEN
  ASM_SIMP_TAC[GROUP_INV_INV; SUBGROUP_SUBGROUP_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
  ASM_SIMP_TAC[SING_SUBSET; IN_SING; GROUP_INV]);;

let D1C_LEVEL_STABLE_INV = prove
 (`!(k:A ring) (l:B ring) h sg sl Ul.
     cbd_cyclic_extension (k,l) h sg /\ cbd_level l sl Ul /\
     (!x. x IN Ul ==> sigma_adelic_act l sg x IN Ul)
     ==> !x. x IN Ul
             ==> sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) x
                 IN Ul`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "st"))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  FIRST_ASSUM(LABEL_TAC "sub" o GEN_REWRITE_RULE I [SUBSET] o
    CONJUNCT1 o CONJUNCT2 o MATCH_MP STF_LEVEL_FACTS) THEN
  SUBGOAL_THEN
   `!x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
        x IN group_carrier(general_linear_group(adele_ring (l:B ring)))
        ==> sigma_adelic_act l sg x IN
            group_carrier(general_linear_group(adele_ring l)) /\
            sigma_adelic_act l (group_inv (galois_group (k:A ring,l) h) sg)
              (sigma_adelic_act l sg x) = x`
  (LABEL_TAC "act") THENL
   [D1_X_GEN_TAC "x" THEN DISCH_TAC THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "k"; v "l"; v "h"; v "sg"; v "x"; v "x";
                     `ring_1(adele_ring (l:B ring))`]
        STF_SIGMA_ACTION)) THEN
    ASM_REWRITE_TAC[RING_UNIT_1] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(j:num)
     (x:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
        x IN Ul ==> ITER j (sigma_adelic_act (l:B ring) sg) x IN Ul`
  (LABEL_TAC "it") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN REPEAT STRIP_TAC THEN
    USE_THEN "st" MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  D1_X_GEN_TAC "x" THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(extension_degree (k:A ring,l:B ring) h = 0)` MP_TAC THENL
   [DISCH_THEN(fun th ->
      UNDISCH_TAC `prime(extension_degree (k:A ring,l:B ring) h)` THEN
      REWRITE_TAC[th; PRIME_0]);
    DISCH_THEN(X_CHOOSE_TAC `m:num` o MATCH_MP
     (MESON[num_CASES] `~(n = 0) ==> ?m. n = SUC m`))] THEN
  ABBREV_TAC
   `y = ITER m (sigma_adelic_act (l:B ring) sg)
          (x:(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)` THEN
  SUBGOAL_THEN
   `(y:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN Ul`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN USE_THEN "it" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  W(fun gl -> let v = d1_fv gl in
    D1C_INST_THEN "sub" [v "x"] ASSUME_TAC THEN
    D1C_INST_THEN "sub" [v "y"] ASSUME_TAC) THEN
  SUBGOAL_THEN
   `sigma_adelic_act (l:B ring) sg
      (y:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) = x`
  (SUBST1_TAC o SYM) THENL
   [EXPAND_TAC "y" THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM(CONJUNCT2 ITER)] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "k"; v "l"; v "h"; v "sg"; `SUC m`; v "x"]
        D1_SIGMA_ADELIC_ACT_ITER)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN D1_X_GEN_TAC "z" THEN DISCH_TAC THEN
      W(fun gl -> D1C_INST_THEN "act" [d1_fv gl "z"]
         (ACCEPT_TAC o CONJUNCT1));
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
      D1_GALOIS_ITER_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SIGMA_ADELIC_ACT_ONE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun gl -> D1C_INST_THEN "act" [d1_fv gl "y"]
     (SUBST1_TAC o CONJUNCT2)) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let D1C_PRIMES_ABOVE_STABLE = prove
 (`!(k:A ring) (l:B ring) h s f.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE s /\
     (!p. p IN s
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     f IN group_carrier(galois_group (k,l) h)
     ==> {q | prime_ideal (ring_of_integers l) q /\
              IMAGE f q IN cbd_primes_above (k,l) h s} =
         cbd_primes_above (k,l) h s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:(A->bool)->bool`]
    D2_PRIMES_ABOVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pr") (LABEL_TAC "gal"))) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `q:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`; `q:B->bool`]
      GALOIS_GROUP_IMAGE_IMAGE_INVERSE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC LAND_CONV [SYM(CONJUNCT2 th)]) THEN
    USE_THEN "gal" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `f:B->B`]
      GROUP_INV) THEN
    ASM_REWRITE_TAC[el 2 (CONJUNCTS GALOIS_GROUP)];
    DISCH_TAC THEN CONJ_TAC THENL
     [D1C_INST_THEN "pr" [`q:B->bool`] (ACCEPT_TAC o CONJUNCT1);
      USE_THEN "gal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* The cut-off twist by sg is stable linear on a set W of functions that     *)
(* vanish off GL2 of the adeles and is stable under the cut-off twist by the *)
(* inverse of sg; the two twists are inverse to each other on W.             *)

let D1C_TWIST_INVERSE = prove
 (`!(k:A ring) (l:B ring) h sg W.
     cbd_cyclic_extension (k,l) h sg /\
     (!v gx. v IN W /\
             ~(gx IN group_carrier(general_linear_group(adele_ring l)))
             ==> v gx = Cx(&0)) /\
     cbd_sigma_stable l (group_inv (galois_group (k,l) h) sg) W
     ==> is_stable_linear_on W
           (\v gx. if gx IN group_carrier(general_linear_group(adele_ring l))
                   then v(sigma_adelic_act l sg gx) else Cx(&0)) /\
         (!v. v IN W
              ==> (\gx. if gx IN
                           group_carrier(general_linear_group(adele_ring l))
                        then if sigma_adelic_act l
                                  (group_inv (galois_group (k,l) h) sg) gx IN
                                group_carrier
                                  (general_linear_group(adele_ring l))
                             then v(sigma_adelic_act l sg
                                     (sigma_adelic_act l
                                       (group_inv (galois_group (k,l) h) sg)
                                       gx))
                             else Cx(&0)
                        else Cx(&0)) = v /\
                  (\gx. if gx IN
                           group_carrier(general_linear_group(adele_ring l))
                        then if sigma_adelic_act l sg gx IN
                                group_carrier
                                  (general_linear_group(adele_ring l))
                             then v(sigma_adelic_act l
                                     (group_inv (galois_group (k,l) h) sg)
                                     (sigma_adelic_act l sg gx))
                             else Cx(&0)
                        else Cx(&0)) = v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "off") (LABEL_TAC "stab"))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  SUBGOAL_THEN
   `!x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
        x IN group_carrier(general_linear_group(adele_ring (l:B ring)))
        ==> sigma_adelic_act l sg x IN
            group_carrier(general_linear_group(adele_ring l)) /\
            sigma_adelic_act l (group_inv (galois_group (k:A ring,l) h) sg) x
            IN group_carrier(general_linear_group(adele_ring l)) /\
            sigma_adelic_act l (group_inv (galois_group (k,l) h) sg)
              (sigma_adelic_act l sg x) = x /\
            sigma_adelic_act l sg
              (sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) x) = x`
  (LABEL_TAC "act") THENL
   [D1_X_GEN_TAC "x" THEN DISCH_TAC THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "k"; v "l"; v "h"; v "sg"; v "x"; v "x";
                     `ring_1(adele_ring (l:B ring))`]
        STF_SIGMA_ACTION)) THEN
    ASM_REWRITE_TAC[RING_UNIT_1] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [D1_X_GEN_TAC "v" THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    CONJ_TAC THEN D1_X_GEN_TAC "gx" THEN
    ASM_CASES_TAC
     `(gx:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (l:B ring)))` THEN
    ASM_REWRITE_TAC[] THEN
    TRY(CONV_TAC SYM_CONV THEN USE_THEN "off" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    W(fun gl -> D1C_INST_THEN "act" [d1_fv gl "gx"] STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "inv")] THEN
  REWRITE_TAC[is_stable_linear_on] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]] THEN
  D1_X_GEN_TAC "u" THEN DISCH_TAC THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(SPECL [v "k"; v "l"; v "h"; v "sg"; v "W"]
      D12_D1_TWIST_OPERATOR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `tw = \(v:(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
          gx. if gx IN group_carrier(general_linear_group
                                       (adele_ring (l:B ring)))
              then v(sigma_adelic_act l
                       (group_inv (galois_group (k:A ring,l) h) sg) gx)
              else Cx(&0)` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "twin" o CONJUNCT1 o REWRITE_RULE[is_stable_linear_on])
   (LABEL_TAC "itn")) THEN
  SUBGOAL_THEN
   `!(j:num)
     (v:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex).
        v IN W ==> ITER j tw v IN W`
  (LABEL_TAC "itw") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN REPEAT STRIP_TAC THEN
    USE_THEN "twin" MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(extension_degree (k:A ring,l:B ring) h = 0)` MP_TAC THENL
   [DISCH_THEN(fun th ->
      UNDISCH_TAC `prime(extension_degree (k:A ring,l:B ring) h)` THEN
      REWRITE_TAC[th; PRIME_0]);
    DISCH_THEN(X_CHOOSE_TAC `m:num` o MATCH_MP
     (MESON[num_CASES] `~(n = 0) ==> ?m. n = SUC m`))] THEN
  SUBGOAL_THEN
   `?w:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex.
        w IN W /\
        (u:(((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex) =
        tw w`
  (X_CHOOSE_THEN
    `w:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THENL
   [EXISTS_TAC
     `ITER m tw
        (u:(((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)`
    THEN CONJ_TAC THENL
     [USE_THEN "itw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      W(fun gl -> D1C_INST_THEN "itn" [d1_fv gl "u"] MP_TAC) THEN
      ASM_REWRITE_TAC[ITER] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  EXPAND_TAC "tw" THEN REWRITE_TAC[] THEN
  W(fun gl -> D1C_INST_THEN "inv" [d1_fv gl "w"]
     (fun th -> REWRITE_TAC[th])) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* The one definition of this file: a tensor supported at a set tp of        *)
(* primes: a pure test function of the level U over s with a unit            *)
(* factorization with archimedean factor fa whose components are             *)
(* bi-invariant under the local groups of U and are the indicators of these  *)
(* groups at the primes of s outside tp. The rules of                        *)
(* FLT/cbd_descent_trace.ml for such tensors.                                *)
(* ========================================================================= *)

let cbd_tensor_supported = new_definition
 `cbd_tensor_supported (k:A ring)
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (s:(A->bool)->bool)
     (fa:((A->complex)->complex)^2^2->complex)
     (tp:(A->bool)->bool)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    cbd_pure_test_fn k (cbd_ktypes k) U s f /\
    ?ffn fs. is_unit_factorization k s f fa ffn fs /\
             (!p. p IN s ==> cbd_local_bi_invariant k p U (fs p)) /\
             (!p. p IN s /\ ~(p IN tp)
                  ==> fs p = (\x. if x IN IMAGE (local_at k p) U
                                  then Cx(&1) else Cx(&0)))`;;

let D1C_TENSOR_UNIT = prove
 (`!(l:B ring) sl Ul pa tp.
     number_field l /\ cbd_level l sl Ul /\
     pa IN cbd_arch_algebra l (cbd_ktypes l)
     ==> cbd_tensor_supported l Ul sl pa tp (cbd_level_unit l Ul pa)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_tensor_supported] THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "pa"] STF_LEVEL_UNIT_PURE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (D1_CHOOSE ["n0"] ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun gl -> EXISTS_TAC (d1_fv gl "n0")) THEN
  EXISTS_TAC
   `\q x. if x IN IMAGE (local_at (l:B ring) q) Ul
          then Cx(&1) else Cx(&0)` THEN
  ASM_REWRITE_TAC[] THEN D1_X_GEN_TAC "q" THEN DISCH_TAC THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "q"] D1_LEVEL_UNIT_BI)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

let D1C_TENSOR_SUPPORTED_MONO = prove
 (`!(k:A ring) U s fa tp tp' f.
     cbd_tensor_supported k U s fa tp f /\
     (!p. p IN s /\ p IN tp ==> p IN tp')
     ==> cbd_tensor_supported k U s fa tp' f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_tensor_supported] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) (LABEL_TAC "sub")) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 1 cs) THEN
    LABEL_TAC "off" (el 2 cs)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  USE_THEN "off" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  D1C_INST_THEN "sub" [`p:A->bool`] MP_TAC THEN ASM_REWRITE_TAC[]);;

let D1C_TENSOR_IMP_TEST_FN = prove
 (`!(k:A ring) U s fa tp f.
     cbd_tensor_supported k U s fa tp f
     ==> cbd_test_fn k (cbd_ktypes k) U s f`,
  SIMP_TAC[cbd_tensor_supported; STF_PURE_IMP_TEST_FN]);;

(* Composition (D1_TENSOR_COMPOSE) and commutation (D1_TENSOR_COMMUTE) for   *)
(* tensors supported at sets of primes.                                      *)

let D1C_TENSOR_ALGEBRA = prove
 (`!(l:B ring) xc sl Ul.
     number_field l /\ hecke_character l xc /\ cbd_level l sl Ul
     ==> ?c. &0 < c /\
             (!pa s0 ev chi chv v.
                pa IN cbd_arch_algebra l (cbd_ktypes l) /\
                v IN cbd_class_space l s0 xc Ul sl (cbd_ktypes l)
                       (ev,chi,chv)
                ==> conv_op l (cbd_level_unit l Ul pa) v =
                    (\gx. Cx c * chv pa * v gx)) /\
             (!pa tp p1 p2.
                pa IN cbd_arch_algebra l (cbd_ktypes l) /\
                cbd_tensor_supported l Ul sl pa tp p1 /\
                cbd_tensor_supported l Ul sl pa tp p2
                ==> ?r. cbd_tensor_supported l Ul sl pa tp r /\
                        !s0 ev chi chv v.
                           v IN cbd_class_space l s0 xc Ul sl (cbd_ktypes l)
                                  (ev,chi,chv)
                           ==> conv_op l p1 (conv_op l p2 v) =
                               (\gx. Cx c * chv pa * conv_op l r v gx))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP D1_TENSOR_COMPOSE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cmp"))) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_tensor_supported] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 3 cs] THEN
    D1_CHOOSE ["n1"; "c1"] (d1_label "a") (el 2 cs) THEN
    D1_CHOOSE ["n2"; "c2"] (d1_label "b") (el 4 cs)) THEN
  W(fun gl -> let v = d1_fv gl in
    USE_THEN "cmp" (MP_TAC o SPECL
     [v "pa"; v "tp"; v "p1"; v "p2"; v "n1"; v "n2"; v "c1"; v "c2"])) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN D1_X_GEN_TAC "q" THEN
    STRIP_TAC THEN
    W(fun gl -> let q = d1_fv gl "q" in
      MAP_EVERY (fun lab -> TRY(D1C_INST_THEN lab [q] ASSUME_TAC))
                ["a2"; "b2"; "a3"; "b3"]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(D1_CHOOSE ["r"; "nr"; "cr"] STRIP_ASSUME_TAC) THEN
  W(fun gl -> EXISTS_TAC (d1_fv gl "r")) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun gl -> let v = d1_fv gl in MAP_EVERY EXISTS_TAC [v "nr"; v "cr"]) THEN
  ASM_REWRITE_TAC[]);;

let D1C_TENSOR_COMMUTE = prove
 (`!(l:B ring) xc sl Ul pa tp tp' p1 p2 s0 U' s chis tb v.
     number_field l /\ hecke_character l xc /\ cbd_level l sl Ul /\
     cbd_tensor_supported l Ul sl pa tp p1 /\
     cbd_tensor_supported l Ul sl pa tp' p2 /\
     (!q. q IN sl ==> ~(q IN tp /\ q IN tp')) /\
     v IN cbd_class_space l s0 xc U' s chis tb
     ==> conv_op l p1 (conv_op l p2 v) = conv_op l p2 (conv_op l p1 v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_tensor_supported] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 5 cs; el 8 cs] THEN
    LABEL_TAC "dj" (el 7 cs) THEN
    D1_CHOOSE ["n1"; "c1"] (d1_label "a") (el 4 cs) THEN
    D1_CHOOSE ["n2"; "c2"] (d1_label "b") (el 6 cs)) THEN
  MATCH_MP_TAC D1_TENSOR_COMMUTE THEN
  W(fun gl -> let v = d1_fv gl in
    MAP_EVERY EXISTS_TAC
     [v "xc"; v "sl"; v "Ul"; v "pa"; v "n1"; v "n2"; v "c1"; v "c2";
      v "s0"; v "U'"; v "s"; v "chis"; v "tb"]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM cbd_local_bi_invariant] THEN
  REWRITE_TAC[ETA_AX] THEN D1_X_GEN_TAC "q" THEN DISCH_TAC THEN
  W(fun gl -> let q = d1_fv gl "q" in
    D1C_INST_THEN "a2" [q] ASSUME_TAC THEN
    D1C_INST_THEN "b2" [q] ASSUME_TAC) THEN
  ASM_CASES_TAC `(q:B->bool) IN tp` THEN ASM_REWRITE_TAC[] THENL
   [DISJ2_TAC THEN
    W(fun gl -> D1C_INST_THEN "dj" [d1_fv gl "q"] MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    W(fun gl -> D1C_INST_THEN "b3" [d1_fv gl "q"] ACCEPT_TAC);
    DISJ1_TAC THEN
    W(fun gl -> D1C_INST_THEN "a3" [d1_fv gl "q"] ACCEPT_TAC)]);;

(* conv_op of a function that is 0 on GL2 of the adeles is 0.                *)

let D1C_CONV_OP_ZERO = prove
 (`!(k:A ring) f v.
     number_field k /\
     (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
           ==> f gx = Cx(&0))
     ==> conv_op k f v = (\gx. Cx(&0))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `conv_op (k:A ring) (\x. Cx(&0) * f x) v` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC D1_CONV_OP_EQ_ON THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
    REWRITE_TAC[D1_CONV_OP_LMUL] THEN REWRITE_TAC[COMPLEX_MUL_LZERO]]);;

(* ========================================================================= *)
(* Two tools for pure tensors on a class space. Tensors with the same        *)
(* archimedean factor and components that agree on GL2 of the completions    *)
(* have the same operator. A pure test function that is not 0 on GL2 of the  *)
(* adeles has bi-invariant components (STF_PURE_COMPONENTS) and acts on a    *)
(* class space as a scalar times the tensor with the same components and a   *)
(* given archimedean factor pa (STF_PURE_EXISTS, STF_CLASS_ARCH_FACTOR).     *)
(* ========================================================================= *)

let D1C_CONV_OP_COMPONENTS_EQ = prove
 (`!(k:A ring) s f f' fa ffn ffn' fs fs' v.
     number_field k /\ FINITE s /\
     (!p. p IN s
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     is_unit_factorization k s f fa ffn fs /\
     is_unit_factorization k s f' fa ffn' fs' /\
     (!p x. p IN s /\
            x IN group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p)))
            ==> fs p x = fs' p x)
     ==> conv_op k f v = conv_op k f' v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC D1_CONV_OP_EQ_ON THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC D1_UNIT_FACT_EQ THEN
  W(fun gl -> let v = d1_fv gl in
    MAP_EVERY EXISTS_TAC
     [v "s"; v "fa"; v "ffn"; v "ffn'"; v "fs"; v "fs'"]) THEN
  ASM_REWRITE_TAC[]);;

let D1C_ARCH_REPLACE = prove
 (`!(l:B ring) xc sl Ul pa f fa ffn fs s0 ev chi chv.
     number_field l /\ cbd_level l sl Ul /\
     pa IN cbd_arch_algebra l (cbd_ktypes l) /\ ~(chv pa = Cx(&0)) /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul sl f /\
     is_unit_factorization l sl f fa ffn fs /\
     fa IN cbd_arch_algebra l (cbd_ktypes l) /\
     (?gx. gx IN group_carrier(general_linear_group(adele_ring l)) /\
           ~(f gx = Cx(&0)))
     ==> (!q. q IN sl
              ==> is_local_test_fn l q (fs q) /\
                  cbd_local_bi_invariant l q Ul (fs q)) /\
         ?f2 n2. cbd_pure_test_fn l (cbd_ktypes l) Ul sl f2 /\
                 is_unit_factorization l sl f2 pa n2 fs /\
                 !v. v IN cbd_class_space l s0 xc Ul sl (cbd_ktypes l)
                            (ev,chi,chv)
                     ==> conv_op l f v =
                         (\gx. chv fa / chv pa * conv_op l f2 v gx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "cnz" (el 3 cs) THEN
    LABEL_TAC "nz" (last cs)) THEN
  D1C_LEVEL_PRIMES_TAC THEN
  SUBGOAL_THEN
   `!q. q IN sl
        ==> is_local_test_fn (l:B ring) q (fs q) /\
            cbd_local_bi_invariant l q Ul (fs q)`
  (LABEL_TAC "cmp") THENL
   [D1_X_GEN_TAC "q" THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o
        GEN_REWRITE_RULE I [is_unit_factorization]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[cbd_local_bi_invariant] THEN
      W(fun gl -> let v = d1_fv gl in
        MATCH_MP_TAC(ISPECL
         [v "l"; v "sl"; v "Ul"; v "sl"; v "f"; v "fa"; v "ffn"; v "fs";
          v "q"] STF_PURE_COMPONENTS)) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "nz" MP_TAC THEN MESON_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "sl"; v "pa"; v "fs"]
      STF_PURE_EXISTS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN D1_X_GEN_TAC "q" THEN DISCH_TAC THEN
    W(fun gl -> D1C_INST_THEN "cmp" [d1_fv gl "q"] MP_TAC) THEN
    REWRITE_TAC[cbd_local_bi_invariant];
    ALL_TAC] THEN
  DISCH_THEN(D1_CHOOSE ["f2"; "n2"] STRIP_ASSUME_TAC) THEN
  W(fun gl -> let v = d1_fv gl in MAP_EVERY EXISTS_TAC [v "f2"; v "n2"]) THEN
  ASM_REWRITE_TAC[] THEN D1_X_GEN_TAC "v" THEN DISCH_TAC THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL
     [v "l"; v "s0"; v "xc"; v "Ul"; v "sl"; v "ev"; v "chi"; v "chv";
      v "sl"; v "fs"; v "v"] STF_CLASS_ARCH_FACTOR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(D1_CHOOSE ["t"] (LABEL_TAC "t")) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN D1_X_GEN_TAC "gx" THEN
  ASM_CASES_TAC
   `(gx:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring)))`
  THENL
   [W(fun gl -> let v = d1_fv gl in
      D1C_INST_THEN "t" [v "f2"; v "pa"; v "n2"] (MP_TAC o SPEC (v "gx")) THEN
      D1C_INST_THEN "t" [v "f"; v "fa"; v "ffn"] (MP_TAC o SPEC (v "gx")))
    THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "cnz" MP_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ASM_REWRITE_TAC[conv_op; COMPLEX_MUL_RZERO]]);;

(* ========================================================================= *)
(* The completion map of sg at a prime q of the level carries the local      *)
(* group of a level that is stable under sg and under its inverse onto the   *)
(* local group at the image of q (LS_TRANSPORT_LOCAL_GROUP: it is an         *)
(* isomorphism of the groups GL2 and commutes with local_at).                *)
(* ========================================================================= *)

let D1C_LOCAL_GROUP_TRANSPORT = prove
 (`!(k:A ring) (l:B ring) h sg sl Ul q y.
     cbd_cyclic_extension (k,l) h sg /\ cbd_level l sl Ul /\
     (!x. x IN Ul ==> sigma_adelic_act l sg x IN Ul) /\
     (!x. x IN Ul
          ==> sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) x
              IN Ul) /\
     q IN sl /\
     y IN group_carrier
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers l) q)))
     ==> (ring_matrix_map
            (adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q)) y
          IN IMAGE (local_at l (IMAGE sg q)) Ul <=>
          y IN IMAGE (local_at l q) Ul)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "cyc" (el 0 cs) THEN ASSUME_TAC (el 1 cs) THEN
    LABEL_TAC "st" (el 2 cs) THEN LABEL_TAC "sti" (el 3 cs) THEN
    ASSUME_TAC (el 4 cs) THEN ASSUME_TAC (el 5 cs)) THEN
  D1C_LEVEL_PRIMES_TAC THEN
  FIRST_ASSUM(LABEL_TAC "sub" o GEN_REWRITE_RULE I [SUBSET] o
    CONJUNCT1 o CONJUNCT2 o MATCH_MP STF_LEVEL_FACTS) THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL [v "k"; v "l"; v "h"; v "sg"; v "q"]
      LS_TRANSPORT_LOCAL_GROUP)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    W(fun gl -> D1C_INST_THEN "lpr" [d1_fv gl "q"] ACCEPT_TAC);
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "iso" (GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] (el 2 cs)) THEN
    LABEL_TAC "loc" (last cs)) THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "q"] D1_LOCAL_FACTS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [cbd_cyclic_extension]);
    ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
  REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(D1_CHOOSE ["u"]
     (CONJUNCTS_THEN2 (LABEL_TAC "e") ASSUME_TAC)) THEN
    W(fun gl -> let v = d1_fv gl in
      D1C_INST_THEN "sub" [v "u"] ASSUME_TAC THEN
      D1C_INST_THEN "sti" [v "u"] ASSUME_TAC THEN
      MP_TAC(ISPECL [v "k"; v "l"; v "h"; v "sg"; v "u"; v "u";
                     `ring_1(adele_ring (l:B ring))`]
        STF_SIGMA_ACTION)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
      ASSUME_TAC(el 3 (CONJUNCTS th))) THEN
    W(fun gl -> let v = d1_fv gl in
      EXISTS_TAC(mk_comb
       (`sigma_adelic_act (l:B ring)
           (group_inv (galois_group (k:A ring,l) h) sg)`,v "u"))) THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    USE_THEN "iso" (MATCH_MP_TAC o last o CONJUNCTS) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
        MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "e" SUBST1_TAC THEN
      W(fun gl -> let v = d1_fv gl in
        D1C_INST_THEN "loc"
         [mk_comb
           (`sigma_adelic_act (l:B ring)
               (group_inv (galois_group (k:A ring,l) h) sg)`,v "u")]
         (SUBST1_TAC o SYM)) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(D1_CHOOSE ["u"] (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    W(fun gl -> let v = d1_fv gl in
      EXISTS_TAC(mk_comb(`sigma_adelic_act (l:B ring) sg`,v "u")) THEN
      CONJ_TAC THENL
       [D1C_INST_THEN "sub" [v "u"] ASSUME_TAC THEN
        D1C_INST_THEN "loc" [v "u"] (ACCEPT_TAC o SYM);
        USE_THEN "st" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC])]);;

(* ========================================================================= *)
(* The transported tensor. For a tensor f supported at tp, the operator of   *)
(* f o (the action of sg) on a class space is a scalar times the operator of *)
(* a tensor supported at the primes q with IMAGE sg q IN tp: the function    *)
(* f o sg (cut off) is a pure test function with the components of f read    *)
(* through the completion maps (LS_TRANSPORT_PURE_TEST_FN) and with an       *)
(* archimedean factor in the algebra (LS_ARCH_TRANSPORT_CUTOFF); its         *)
(* components off the new support agree on GL2 with the units of the local   *)
(* groups (D1C_LOCAL_GROUP_TRANSPORT); the archimedean factor is put back by *)
(* D1C_ARCH_REPLACE.                                                         *)
(* ========================================================================= *)

let D1C_TENSOR_TRANSPORT =
  let psl2 =
   `\q. if IMAGE (sg:B->B) q IN tp
        then (\y. psl (IMAGE sg q)
                    (ring_matrix_map
                      (adic_completion_field_hom
                        (ring_of_integers (l:B ring),ring_of_integers l)
                        sg q (IMAGE sg q)) y))
        else (\x. if x IN IMAGE (local_at l q) Ul
                  then Cx(&1) else Cx(&0))`
  and args th = snd(strip_comb(concl th)) in
  let c2tm =
    (rand o concl o REDEPTH_CONV BETA_CONV)
     (vsubst
       [psl2,`PSL:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2
                  ->complex`]
       `!q. q IN sl
            ==> is_local_test_fn (l:B ring) q
                  ((PSL:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2
                        ->complex) q) /\
                cbd_local_bi_invariant l q Ul (PSL q)`) in
  prove
   (`!(k:A ring) (l:B ring) h sg xc sl Ul pa tp f s0 ev chi chv.
       cbd_cyclic_extension (k,l) h sg /\ cbd_level l sl Ul /\
       (!x. x IN Ul ==> sigma_adelic_act l sg x IN Ul) /\
       (!x. x IN Ul
            ==> sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) x
                IN Ul) /\
       {q | prime_ideal (ring_of_integers l) q /\ IMAGE sg q IN sl} = sl /\
       pa IN cbd_arch_algebra l (cbd_ktypes l) /\ ~(chv pa = Cx(&0)) /\
       cbd_tensor_supported l Ul sl pa tp f
       ==> ?f2 a.
             cbd_tensor_supported l Ul sl pa {q | IMAGE sg q IN tp} f2 /\
             !v. v IN cbd_class_space l s0 xc Ul sl (cbd_ktypes l)
                        (ev,chi,chv)
                 ==> conv_op l (\y. f(sigma_adelic_act l sg y)) v =
                     (\gx. a * conv_op l f2 v gx)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "cyc" (el 0 cs) THEN ASSUME_TAC(el 1 cs) THEN
      LABEL_TAC "st" (el 2 cs) THEN LABEL_TAC "sti" (el 3 cs) THEN
      LABEL_TAC "seq" (el 4 cs) THEN ASSUME_TAC(el 5 cs) THEN
      LABEL_TAC "cnz" (el 6 cs) THEN
      MP_TAC(REWRITE_RULE[cbd_tensor_supported] (el 7 cs))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (D1_CHOOSE ["ffn"; "psl"] (d1_label "a"))) THEN
    USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
    D1C_LEVEL_PRIMES_TAC THEN
    SUBGOAL_THEN `!q:B->bool. q IN sl ==> IMAGE (sg:B->B) q IN sl`
    (LABEL_TAC "img") THENL
     [GEN_TAC THEN
      USE_THEN "seq" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `?gx:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
          gx IN group_carrier(general_linear_group(adele_ring (l:B ring))) /\
          ~(f(sigma_adelic_act l sg gx) = Cx(&0))`
    THENL
     [FIRST_X_ASSUM(D1_CHOOSE ["gz"] STRIP_ASSUME_TAC);
      FIRST_X_ASSUM(LABEL_TAC "z" o
        REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> (a ==> b)`] o
        check (fun th -> is_neg(concl th) && is_exists(rand(concl th)))) THEN
      EXISTS_TAC `cbd_level_unit (l:B ring) Ul pa` THEN
      EXISTS_TAC `Cx(&0)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC D1C_TENSOR_UNIT THEN ASM_REWRITE_TAC[];
        D1_X_GEN_TAC "v" THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
        MATCH_MP_TAC D1C_CONV_OP_ZERO THEN ASM_REWRITE_TAC[]]] THEN
    (* the transported function, its factorization, its archimedean factor *)
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL
       [v "k"; v "l"; v "h"; v "sg"; v "sl"; v "Ul"; v "sl"; v "f"; v "pa";
        v "ffn"; v "psl"] LS_TRANSPORT_PURE_TEST_FN)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "seq" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "u1")) THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL [v "k"; v "l"; v "h"; v "sg"; v "pa"]
        LS_ARCH_TRANSPORT_CUTOFF)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    W(fun gl -> let v = d1_fv gl in
      USE_THEN "u1" (fun th ->
        let a = args th in
        MP_TAC(ISPECL
         [v "l"; v "xc"; v "sl"; v "Ul"; v "pa"; el 2 a; el 3 a; el 4 a;
          el 5 a; v "s0"; v "ev"; v "chi"; v "chv"] D1C_ARCH_REPLACE))) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN W(fun gl -> EXISTS_TAC (d1_fv gl "gz")) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1")
     (D1_CHOOSE ["f3"; "n3"] (d1_label "b"))) THEN
    (* the new components *)
    SUBGOAL_THEN c2tm (LABEL_TAC "c2") THENL
     [D1_X_GEN_TAC "q" THEN DISCH_TAC THEN
      ASM_CASES_TAC `IMAGE (sg:B->B) q IN tp` THEN ASM_REWRITE_TAC[] THENL
       [W(fun gl -> D1C_INST_THEN "c1" [d1_fv gl "q"] ACCEPT_TAC);
        MATCH_MP_TAC D1_LEVEL_UNIT_BI THEN
        EXISTS_TAC `sl:(B->bool)->bool` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "sl"; v "pa"; psl2]
        STF_PURE_EXISTS)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_REFL] THEN D1_X_GEN_TAC "q" THEN DISCH_TAC THEN
      W(fun gl -> D1C_INST_THEN "c2" [d1_fv gl "q"] MP_TAC) THEN
      REWRITE_TAC[cbd_local_bi_invariant];
      ALL_TAC] THEN
    DISCH_THEN(D1_CHOOSE ["f2"; "n2"]
     (CONJUNCTS_THEN2 (LABEL_TAC "u2") (LABEL_TAC "p2"))) THEN
    W(fun gl -> let v = d1_fv gl in
      EXISTS_TAC (v "f2") THEN
      USE_THEN "u1" (fun th ->
        EXISTS_TAC
         (mk_binop `(/):complex->complex->complex`
           (mk_comb(v "chv",el 3 (args th)))
           (mk_comb(v "chv",v "pa"))))) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[cbd_tensor_supported] THEN
      CONJ_TAC THENL [USE_THEN "p2" ACCEPT_TAC; ALL_TAC] THEN
      W(fun gl -> EXISTS_TAC (d1_fv gl "n2")) THEN EXISTS_TAC psl2 THEN
      CONJ_TAC THENL [USE_THEN "u2" ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN D1_X_GEN_TAC "q" THEN
      STRIP_TAC THENL
       [W(fun gl -> D1C_INST_THEN "c2" [d1_fv gl "q"] MP_TAC) THEN
        SIMP_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    (* the operators *)
    D1_X_GEN_TAC "v" THEN DISCH_TAC THEN
    W(fun (asl,w as gl) -> let v = d1_fv gl in
      USE_THEN "u1" (fun th ->
        MP_TAC(ISPECL [v "l"; rand(rator(lhand w)); el 2 (args th); v "v"]
          D1_CONV_OP_EQ_ON))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    W(fun gl -> D1C_INST_THEN "b3" [d1_fv gl "v"] SUBST1_TAC) THEN
    W(fun gl -> let v = d1_fv gl in
      USE_THEN "b2" (fun th ->
        MP_TAC(ISPECL
         [v "l"; v "sl"; v "f3"; v "f2"; v "pa"; v "n3"; v "n2";
          el 5 (args th); psl2; v "v"] D1C_CONV_OP_COMPONENTS_EQ))) THEN
    ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY D1_X_GEN_TAC ["q"; "x"] THEN STRIP_TAC THEN
    ASM_CASES_TAC `IMAGE (sg:B->B) q IN tp` THEN ASM_REWRITE_TAC[] THEN
    D1C_INST_THEN "img" [`q:B->bool`] ASSUME_TAC THEN
    D1C_INST_THEN "a3" [`IMAGE (sg:B->B) (q:B->bool)`] SUBST1_TAC THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL
       [v "k"; v "l"; v "h"; v "sg"; v "sl"; v "Ul"; v "q"; v "x"]
       D1C_LOCAL_GROUP_TRANSPORT)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ========================================================================= *)
(* Irreducibility. A subspace N of a class space that is stable under the    *)
(* tensors supported at tp0 and at tps 0, .., tps (n - 1) (pairwise disjoint *)
(* sets of primes that cover the bad set) is stable under every test         *)
(* function of the level: a tensor with bi-invariant components fs is, up to *)
(* nonzero scalars, the product of its parts at tp0, tps 0, ..               *)
(* (D1_TENSOR_SPLIT, induction); a pure test function that is not 0 acts as  *)
(* a scalar times such a tensor (D1C_ARCH_REPLACE); a test function is a     *)
(* finite sum of pure ones (STF_CONV_OP_VSUM).                               *)
(* ========================================================================= *)

(* The tensor with the components fs on tp and the units elsewhere.          *)

let D1C_TENSOR_EXISTS =
  let e2 =
   `\q. if q IN tp then fs q
        else (\x. if x IN IMAGE (local_at (l:B ring) q) Ul
                  then Cx(&1) else Cx(&0))` in
  prove
   (`!(l:B ring) sl Ul pa fs tp.
       number_field l /\ cbd_level l sl Ul /\
       pa IN cbd_arch_algebra l (cbd_ktypes l) /\
       (!q. q IN sl
            ==> is_local_test_fn l q (fs q) /\
                cbd_local_bi_invariant l q Ul (fs q))
       ==> ?r nn. cbd_pure_test_fn l (cbd_ktypes l) Ul sl r /\
                  is_unit_factorization l sl r pa nn
                    (\q. if q IN tp then fs q
                         else (\x. if x IN IMAGE (local_at l q) Ul
                                   then Cx(&1) else Cx(&0))) /\
                  cbd_tensor_supported l Ul sl pa tp r`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "fs" (last cs)) THEN
    D1C_LEVEL_PRIMES_TAC THEN
    SUBGOAL_THEN
     `!q. q IN sl
          ==> is_local_test_fn (l:B ring) q
                (if q IN tp then fs q
                 else (\x. if x IN IMAGE (local_at l q) Ul
                           then Cx(&1) else Cx(&0))) /\
              cbd_local_bi_invariant l q Ul
                (if q IN tp then fs q
                 else (\x. if x IN IMAGE (local_at l q) Ul
                           then Cx(&1) else Cx(&0)))`
    (LABEL_TAC "cmp") THENL
     [D1_X_GEN_TAC "q" THEN DISCH_TAC THEN COND_CASES_TAC THENL
       [W(fun gl -> D1C_INST_THEN "fs" [d1_fv gl "q"] ACCEPT_TAC);
        MATCH_MP_TAC D1_LEVEL_UNIT_BI THEN
        EXISTS_TAC `sl:(B->bool)->bool` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "sl"; v "pa"; e2]
        STF_PURE_EXISTS)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_REFL] THEN D1_X_GEN_TAC "q" THEN DISCH_TAC THEN
      W(fun gl -> D1C_INST_THEN "cmp" [d1_fv gl "q"] MP_TAC) THEN
      REWRITE_TAC[cbd_local_bi_invariant];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN D1_X_GEN_TAC "r" THEN
    MATCH_MP_TAC MONO_EXISTS THEN D1_X_GEN_TAC "nn" THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[cbd_tensor_supported] THEN
    W(fun gl -> EXISTS_TAC (d1_fv gl "nn")) THEN EXISTS_TAC e2 THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN D1_X_GEN_TAC "q" THEN
    STRIP_TAC THENL
     [W(fun gl -> D1C_INST_THEN "cmp" [d1_fv gl "q"]
         (ACCEPT_TAC o CONJUNCT2));
      ASM_REWRITE_TAC[]]);;

(* The induction: the tensor with the components fs on tp0 and on tps i',    *)
(* i' < i, maps N into N.                                                    *)

let D1C_TENSOR_TOWER =
  let args th = snd(strip_comb(concl th)) in
  prove
   (`!(l:B ring) xc sl Ul pa s0 ev chi chv (n:num) tp0 tps N fs.
       number_field l /\ hecke_character l xc /\ cbd_level l sl Ul /\
       pa IN cbd_arch_algebra l (cbd_ktypes l) /\ ~(chv pa = Cx(&0)) /\
       (!q i. q IN sl /\ i < n ==> ~(q IN tp0 /\ q IN tps i)) /\
       (!q i i'. q IN sl /\ i < n /\ i' < i
                 ==> ~(q IN tps i /\ q IN tps i')) /\
       N SUBSET cbd_class_space l s0 xc Ul sl (cbd_ktypes l) (ev,chi,chv) /\
       (!c v. v IN N ==> (\x. c * v x) IN N) /\
       (!f v. cbd_tensor_supported l Ul sl pa tp0 f /\ v IN N
              ==> conv_op l f v IN N) /\
       (!i f v. i < n /\ cbd_tensor_supported l Ul sl pa (tps i) f /\
                v IN N
                ==> conv_op l f v IN N) /\
       (!q. q IN sl
            ==> is_local_test_fn l q (fs q) /\
                cbd_local_bi_invariant l q Ul (fs q))
       ==> !i. i <= n
               ==> !p3 n3 c3.
                      cbd_pure_test_fn l (cbd_ktypes l) Ul sl p3 /\
                      is_unit_factorization l sl p3 pa n3 c3 /\
                      (!q. q IN sl
                           ==> c3 q =
                               if q IN tp0 \/ (?i'. i' < i /\ q IN tps i')
                               then fs q
                               else (\x. if x IN IMAGE (local_at l q) Ul
                                         then Cx(&1) else Cx(&0)))
                      ==> !v. v IN N ==> conv_op l p3 v IN N`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 3 cs] THEN
      LABEL_TAC "cnz" (el 4 cs) THEN LABEL_TAC "d0" (el 5 cs) THEN
      LABEL_TAC "dl" (el 6 cs) THEN
      LABEL_TAC "NW" (GEN_REWRITE_RULE I [SUBSET] (el 7 cs)) THEN
      LABEL_TAC "scl" (el 8 cs) THEN LABEL_TAC "g0" (el 9 cs) THEN
      LABEL_TAC "gl" (el 10 cs) THEN LABEL_TAC "fs" (el 11 cs)) THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL [v "l"; v "xc"; v "sl"; v "Ul"] D1_TENSOR_SPLIT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "split"))) THEN
    INDUCT_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[LT] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c3"))) THEN
      D1_X_GEN_TAC "v" THEN DISCH_TAC THEN
      USE_THEN "g0" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[cbd_tensor_supported] THEN
      W(fun gl -> let v = d1_fv gl in
        MAP_EVERY EXISTS_TAC [v "n3"; v "c3"]) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN D1_X_GEN_TAC "q" THEN
      STRIP_TAC THEN
      W(fun gl -> D1C_INST_THEN "c3" [d1_fv gl "q"] SUBST1_TAC) THENL
       [COND_CASES_TAC THENL
         [W(fun gl -> D1C_INST_THEN "fs" [d1_fv gl "q"]
             (ACCEPT_TAC o CONJUNCT2));
          W(fun gl -> let v = d1_fv gl in
            MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "q"]
              D1_LEVEL_UNIT_BI)) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
        ASM_REWRITE_TAC[]];
      POP_ASSUM(LABEL_TAC "ih")] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(i:num) < n /\ i <= n` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `SUC i <= n` THEN ARITH_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c3"))) THEN
    (* the tensors on the part below i and on tps i *)
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL
       [v "l"; v "sl"; v "Ul"; v "pa"; v "fs";
        `{q:B->bool | q IN tp0 \/
                      ?i':num. i' < i /\ q IN (tps:num->(B->bool)->bool) i'}`]
       D1C_TENSOR_EXISTS)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(D1_CHOOSE ["p1"; "n1"] (d1_label "x")) THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL
       [v "l"; v "sl"; v "Ul"; v "pa"; v "fs";
        `(tps:num->(B->bool)->bool) i`] D1C_TENSOR_EXISTS)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(D1_CHOOSE ["p2"; "n2"] (d1_label "y")) THEN
    (* the splitting rule *)
    W(fun gl -> let v = d1_fv gl in
      USE_THEN "x2" (fun x2 -> USE_THEN "y2" (fun y2 ->
        USE_THEN "split" (MP_TAC o SPECL
         [v "pa";
          `{q:B->bool | q IN tp0 \/
                        ?i':num. i' < i /\
                                 q IN (tps:num->(B->bool)->bool) i'}`;
          `(tps:num->(B->bool)->bool) i`; v "fs"; v "p1"; v "p2"; v "p3";
          v "n1"; v "n2"; v "n3"; el 5 (args x2); el 5 (args y2);
          v "c3"])))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN D1_X_GEN_TAC "q" THEN
      DISCH_TAC THENL
       [W(fun gl -> D1C_INST_THEN "fs" [d1_fv gl "q"]
           (ACCEPT_TAC o CONJUNCT2));
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THENL
         [D1C_INST_THEN "d0" [`q:B->bool`; `i:num`] MP_TAC THEN
          ASM_REWRITE_TAC[];
          D1C_INST_THEN "dl" [`q:B->bool`; `i:num`; `i':num`] MP_TAC THEN
          ASM_REWRITE_TAC[]];
        W(fun gl -> D1C_INST_THEN "c3" [d1_fv gl "q"] SUBST1_TAC) THEN
        REWRITE_TAC[IN_ELIM_THM; LT] THEN
        AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN MESON_TAC[]];
      DISCH_THEN(LABEL_TAC "eq")] THEN
    D1_X_GEN_TAC "v" THEN DISCH_TAC THEN
    MATCH_MP_TAC COMPLEX_FUNCTION_SUBSPACE_UNSCALE THEN
    W(fun gl -> let v = d1_fv gl in
      EXISTS_TAC(mk_binop `( * ):complex->complex->complex`
        `Cx c` (mk_comb(v "chv",v "pa")))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "scl" ACCEPT_TAC;
      REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; DE_MORGAN_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "cnz" ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    W(fun gl -> let v = d1_fv gl in
      D1C_INST_THEN "NW" [v "v"] ASSUME_TAC THEN
      D1C_INST_THEN "eq" [v "s0"; v "ev"; v "chi"; v "chv"; v "v"]
       (SUBST1_TAC o SYM)) THEN
    (* the two factors map N into N *)
    W(fun gl -> let v = d1_fv gl in
      USE_THEN "x2" (fun x2 ->
        D1C_INST_THEN "ih" []
         (MP_TAC o SPECL [v "p1"; v "n1"; el 5 (args x2)]))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM]; DISCH_THEN MATCH_MP_TAC] THEN
    USE_THEN "gl" MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[]);;

let D1C_CLASS_STABLE_TEST_FN = prove
 (`!(l:B ring) xc sl Ul pa s0 ev chi chv (n:num) tp0 tps N.
     number_field l /\ hecke_character l xc /\ cbd_level l sl Ul /\
     pa IN cbd_arch_algebra l (cbd_ktypes l) /\ ~(chv pa = Cx(&0)) /\
     (!q. q IN sl ==> q IN tp0 \/ ?i. i < n /\ q IN tps i) /\
     (!q i. q IN sl /\ i < n ==> ~(q IN tp0 /\ q IN tps i)) /\
     (!q i i'. q IN sl /\ i < n /\ i' < i
               ==> ~(q IN tps i /\ q IN tps i')) /\
     N SUBSET cbd_class_space l s0 xc Ul sl (cbd_ktypes l) (ev,chi,chv) /\
     (\x. Cx(&0)) IN N /\
     (!u v. u IN N /\ v IN N ==> (\x. u x + v x) IN N) /\
     (!c v. v IN N ==> (\x. c * v x) IN N) /\
     (!f v. cbd_tensor_supported l Ul sl pa tp0 f /\ v IN N
            ==> conv_op l f v IN N) /\
     (!i f v. i < n /\ cbd_tensor_supported l Ul sl pa (tps i) f /\ v IN N
              ==> conv_op l f v IN N)
     ==> !f v. cbd_test_fn l (cbd_ktypes l) Ul sl f /\ v IN N
               ==> conv_op l f v IN N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 9 cs] THEN
    LABEL_TAC "cnz" (el 4 cs) THEN LABEL_TAC "cov" (el 5 cs) THEN
    LABEL_TAC "NW" (GEN_REWRITE_RULE I [SUBSET] (el 8 cs)) THEN
    LABEL_TAC "add" (el 10 cs) THEN LABEL_TAC "scl" (el 11 cs) THEN
    LABEL_TAC "all" th) THEN
  (* pure test functions *)
  SUBGOAL_THEN
   `!f v. cbd_pure_test_fn (l:B ring) (cbd_ktypes l) Ul sl f /\ v IN N
          ==> conv_op l f v IN N`
  (LABEL_TAC "pure") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pf") ASSUME_TAC) THEN
    USE_THEN "pf" (D1_CHOOSE ["fa"; "ffn"; "fs"] STRIP_ASSUME_TAC o
      last o CONJUNCTS o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
    ASM_CASES_TAC
     `?gx:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
          gx IN group_carrier(general_linear_group(adele_ring (l:B ring))) /\
          ~(f gx = Cx(&0))`
    THENL
     [ALL_TAC;
      FIRST_X_ASSUM(ASSUME_TAC o
        REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> (a ==> b)`] o
        check (fun th -> is_neg(concl th) && is_exists(rand(concl th)))) THEN
      W(fun gl -> let v = d1_fv gl in
        MP_TAC(ISPECL [v "l"; v "f"; v "v"] D1C_CONV_OP_ZERO)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL
       [v "l"; v "xc"; v "sl"; v "Ul"; v "pa"; v "f"; v "fa"; v "ffn";
        v "fs"; v "s0"; v "ev"; v "chi"; v "chv"] D1C_ARCH_REPLACE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cmp")
     (D1_CHOOSE ["f2"; "n2"] (d1_label "b"))) THEN
    W(fun gl -> let v = d1_fv gl in
      D1C_INST_THEN "NW" [v "v"] ASSUME_TAC THEN
      D1C_INST_THEN "b3" [v "v"] SUBST1_TAC) THEN
    USE_THEN "scl" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    W(fun gl -> let v = d1_fv gl in
      USE_THEN "all" (fun th -> USE_THEN "cmp" (fun cmp ->
        let cs = CONJUNCTS th in
        let tow = MATCH_MP D1C_TENSOR_TOWER
          (end_itlist CONJ
            [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs; el 6 cs; el 7 cs;
             el 8 cs; el 11 cs; el 12 cs; el 13 cs; cmp]) in
        MP_TAC(SPECL [v "f2"; v "n2"; v "fs"]
          (MATCH_MP (SPEC `n:num` tow) (SPEC `n:num` LE_REFL)))))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN D1_X_GEN_TAC "q" THEN DISCH_TAC THEN
      W(fun gl -> D1C_INST_THEN "cov" [d1_fv gl "q"]
         (fun th -> REWRITE_TAC[th]));
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* finite sums *)
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[cbd_test_fn] THEN
  DISCH_THEN(D1_CHOOSE ["m"; "fj"]
   (CONJUNCTS_THEN2 (LABEL_TAC "pj") SUBST1_TAC)) THEN
  W(fun gl -> let v = d1_fv gl in
    D1C_INST_THEN "NW" [v "v"]
     (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP D1_CLASS_MEMBER_FACTS)
    THEN
    MP_TAC(ISPECL [v "l"; v "m"; v "fj"; v "v"] STF_CONV_OP_VSUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN D1_X_GEN_TAC "j" THEN DISCH_TAC THEN
    W(fun gl -> D1C_INST_THEN "pj" [d1_fv gl "j"] (fun th ->
      let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_pure_test_fn] th) in
      REWRITE_TAC[el 2 cs; el 3 cs]));
    DISCH_THEN SUBST1_TAC] THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL
     [v "N"; `\j:num. conv_op (l:B ring) (fj j) v`; v "m"]
     COMPLEX_FUNCTION_SUBSPACE_VSUM_LT)) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  D1_X_GEN_TAC "j" THEN DISCH_TAC THEN USE_THEN "pure" MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [W(fun gl -> D1C_INST_THEN "pj" [d1_fv gl "j"] ACCEPT_TAC);
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* The primes above s in layers. The primes that are alone in their fibre,   *)
(* and for i < n the layer i: the translates by ITER i sg of one chosen      *)
(* prime in each fibre with several primes. The layers and the first set     *)
(* are pairwise disjoint and cover the primes above s                        *)
(* (PRIME_FIBRE_GALOIS_CYCLE, PRIME_FIBRE_UNIQUE_BELOW); the image under sg  *)
(* of the layer i is the layer i + 1.                                        *)
(* ========================================================================= *)

(* The two sets as terms (free variables k, l, h, sg, s): they are used in   *)
(* the statement of D1C_LAYERS and in the proof of D12_D1_TENSOR.            *)

let d1c_single_primes_tm =
  `{Q | ?p. p IN s /\ prime_fibre (k:A ring,l:B ring) h p = {Q}}`;;

let d1c_layer_tm =
  `\i. {Q | ?p. p IN s /\
              ~(?w. prime_fibre (k:A ring,l:B ring) h p = {w}) /\
              Q IN prime_fibre (k,l) h p /\
              Q = IMAGE (ITER i (sg:B->B))
                        (@w. w IN prime_fibre (k,l) h p)}`;;

let D1C_LAYERS =
  let tm =
    (rand o concl o REDEPTH_CONV BETA_CONV)
     (vsubst
       [d1c_single_primes_tm,`S1:(B->bool)->bool`;
        d1c_layer_tm,`LAY:num->(B->bool)->bool`]
       `cbd_cyclic_extension (k:A ring,l:B ring) h sg /\ FINITE s /\
        (!p. p IN s
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
        ==> (!Q. Q IN cbd_primes_above (k,l) h s
                 ==> Q IN S1 \/
                     ?i. i < extension_degree (k,l) h /\ Q IN LAY i) /\
            (!Q i. ~(Q IN (S1:(B->bool)->bool) /\ Q IN LAY (i:num))) /\
            (!Q i i'. i < extension_degree (k,l) h /\
                      i' < extension_degree (k,l) h /\ ~(i = i')
                      ==> ~(Q IN (LAY:num->(B->bool)->bool) i /\
                            Q IN LAY i')) /\
            (!Q. IMAGE sg Q IN S1 ==> Q IN S1) /\
            (!Q. IMAGE (group_inv (galois_group (k,l) h) sg) Q IN S1
                 ==> Q IN S1) /\
            (!Q i. IMAGE (group_inv (galois_group (k,l) h) sg) Q IN LAY i
                   ==> Q IN LAY (SUC i)) /\
            (!Q i. IMAGE sg Q IN LAY (SUC i) ==> Q IN LAY i) /\
            (!p Q. p IN s /\ ~(?w. prime_fibre (k,l) h p = {w}) /\
                   Q IN prime_fibre (k,l) h p
                   ==> Q IN cbd_primes_above (k,l) h s /\ ~(Q IN S1))`) in
  prove
   (list_mk_forall
     ([`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `s:(A->bool)->bool`],tm),
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "spr"))) THEN
    USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
    ABBREV_TAC `ti = group_inv (galois_group (k:A ring,l:B ring) h) sg` THEN
    SUBGOAL_THEN
     `(ti:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h)`
    ASSUME_TAC THENL
     [EXPAND_TAC "ti" THEN MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q0:B->bool. IMAGE (sg:B->B) (IMAGE ti q0) = q0 /\
                   IMAGE ti (IMAGE sg q0) = q0`
    (LABEL_TAC "ii") THENL
     [GEN_TAC THEN EXPAND_TAC "ti" THEN
      REWRITE_TAC[el 2 (CONJUNCTS GALOIS_GROUP)] THEN
      MATCH_MP_TAC GALOIS_GROUP_IMAGE_IMAGE_INVERSE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f p Q. f IN group_carrier(galois_group (k:A ring,l:B ring) h) /\
              p IN s /\ Q IN prime_fibre (k,l) h p
              ==> IMAGE f Q IN prime_fibre (k,l) h p`
    (LABEL_TAC "gf") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_PRIME_FIBRE_IMAGE THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      D1C_INST_THEN "spr" [`p:A->bool`] (ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p p' Q. p IN s /\ p' IN s /\
               Q IN prime_fibre (k:A ring,l:B ring) h p /\
               Q IN prime_fibre (k,l) h p'
               ==> p = p'`
    (LABEL_TAC "ub") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PRIME_FIBRE_UNIQUE_BELOW THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`] THEN
      D1C_INST_THEN "spr" [`p:A->bool`] STRIP_ASSUME_TAC THEN
      D1C_INST_THEN "spr" [`p':A->bool`] STRIP_ASSUME_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p Q. Q IN prime_fibre (k:A ring,l:B ring) h p
            ==> (@w. w IN prime_fibre (k,l) h p) IN prime_fibre (k,l) h p`
    (LABEL_TAC "sel") THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `Q:B->bool` THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p Q. p IN s /\ ~(?w. prime_fibre (k:A ring,l:B ring) h p = {w}) /\
            Q IN prime_fibre (k,l) h p
            ==> ?!i. i < extension_degree (k,l) h /\
                     Q = IMAGE (ITER i (sg:B->B))
                               (@w. w IN prime_fibre (k,l) h p)`
    (LABEL_TAC "cy") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
        `@w. w IN prime_fibre (k:A ring,l:B ring) h p`]
       PRIME_FIBRE_GALOIS_CYCLE) THEN
      ANTS_TAC THENL
       [D1C_INST_THEN "spr" [`p:A->bool`] STRIP_ASSUME_TAC THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "sel" MATCH_MP_TAC THEN
        EXISTS_TAC `Q:B->bool` THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; D2_IN_PRIMES_ABOVE] THEN REPEAT CONJ_TAC THENL
     [(* the cover *)
      X_GEN_TAC `Q:B->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
      ASM_CASES_TAC `?w:B->bool. prime_fibre (k:A ring,l:B ring) h p = {w}`
      THENL
       [FIRST_X_ASSUM(X_CHOOSE_TAC `w:B->bool`) THEN
        UNDISCH_TAC `(Q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p` THEN
        ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
        DISJ1_TAC THEN EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
        DISJ2_TAC THEN
        USE_THEN "cy" (MP_TAC o SPECL [`p:A->bool`; `Q:B->bool`]) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
        EXISTS_TAC `i:num` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        EXISTS_TAC `p:A->bool` THEN REPEAT CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      (* the single primes are in no layer *)
      REPEAT GEN_TAC THEN
      REWRITE_TAC[TAUT `~(a /\ b) <=> a ==> b ==> F`] THEN
      DISCH_THEN(X_CHOOSE_THEN `p1:A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f1"))) THEN
      DISCH_THEN(X_CHOOSE_THEN `p2:A->bool` (fun th ->
        let cs = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs])) THEN
      SUBGOAL_THEN `(Q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p1`
      ASSUME_TAC THENL
       [USE_THEN "f1" SUBST1_TAC THEN REWRITE_TAC[IN_SING]; ALL_TAC] THEN
      USE_THEN "ub" (MP_TAC o SPECL
       [`p1:A->bool`; `p2:A->bool`; `Q:B->bool`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST_ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
      EXISTS_TAC `Q:B->bool` THEN USE_THEN "f1" ACCEPT_TAC;
      (* two layers are disjoint *)
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[TAUT `~(a /\ b) <=> a ==> b ==> F`] THEN
      DISCH_THEN(X_CHOOSE_THEN `p1:A->bool` (d1_label "u")) THEN
      DISCH_THEN(X_CHOOSE_THEN `p2:A->bool` (d1_label "v")) THEN
      USE_THEN "ub" (MP_TAC o SPECL
       [`p1:A->bool`; `p2:A->bool`; `Q:B->bool`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST_ALL_TAC] THEN
      USE_THEN "cy" (MP_TAC o SPECL [`p2:A->bool`; `Q:B->bool`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`i:num`; `i':num`] o CONJUNCT2) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o
          check (fun th -> is_neg(concl th) && is_eq(rand(concl th))))];
      (* the single primes are carried to single primes: by sg, by ti *)
      X_GEN_TAC `Q:B->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f1"))) THEN
      EXISTS_TAC `p:A->bool` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `IMAGE (sg:B->B) Q = Q`
       (fun th -> USE_THEN "f1" MP_TAC THEN REWRITE_TAC[th]) THEN
      USE_THEN "gf" (MP_TAC o SPECL
       [`ti:B->B`; `p:A->bool`; `IMAGE (sg:B->B) Q`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
      USE_THEN "ii" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "f1" SUBST1_TAC THEN REWRITE_TAC[IN_SING] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      X_GEN_TAC `Q:B->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f1"))) THEN
      EXISTS_TAC `p:A->bool` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `IMAGE (ti:B->B) Q = Q`
       (fun th -> USE_THEN "f1" MP_TAC THEN REWRITE_TAC[th]) THEN
      USE_THEN "gf" (MP_TAC o SPECL
       [`sg:B->B`; `p:A->bool`; `IMAGE (ti:B->B) Q`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
      USE_THEN "ii" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "f1" SUBST1_TAC THEN REWRITE_TAC[IN_SING] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      (* the layer i is carried to the layer i + 1, and back *)
      REPEAT GEN_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A->bool` (d1_label "u")) THEN
      EXISTS_TAC `p:A->bool` THEN REPEAT CONJ_TAC THENL
       [USE_THEN "u1" ACCEPT_TAC;
        USE_THEN "u2" ACCEPT_TAC;
        USE_THEN "gf" (MP_TAC o SPECL
         [`sg:B->B`; `p:A->bool`; `IMAGE (ti:B->B) Q`]) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "ii" (fun th -> REWRITE_TAC[th])];
        REWRITE_TAC[ITER_POINTLESS; IMAGE_o] THEN
        USE_THEN "u4" (SUBST1_TAC o SYM) THEN
        USE_THEN "ii" (fun th -> REWRITE_TAC[th])];
      REPEAT GEN_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `p:A->bool` (d1_label "u")) THEN
      EXISTS_TAC `p:A->bool` THEN REPEAT CONJ_TAC THENL
       [USE_THEN "u1" ACCEPT_TAC;
        USE_THEN "u2" ACCEPT_TAC;
        USE_THEN "gf" (MP_TAC o SPECL
         [`ti:B->B`; `p:A->bool`; `IMAGE (sg:B->B) Q`]) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "ii" (fun th -> REWRITE_TAC[th])];
        USE_THEN "u4" (MP_TAC o AP_TERM `IMAGE (ti:B->B)`) THEN
        REWRITE_TAC[ITER_POINTLESS; IMAGE_o] THEN
        USE_THEN "ii" (fun th -> REWRITE_TAC[th])];
      (* a prime above a prime with several primes above is not single *)
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      GEN_REWRITE_TAC I [TAUT `~p <=> (p ==> F)`] THEN
      DISCH_THEN(X_CHOOSE_THEN `p1:A->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f1"))) THEN
      SUBGOAL_THEN `(Q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p1`
      ASSUME_TAC THENL
       [USE_THEN "f1" SUBST1_TAC THEN REWRITE_TAC[IN_SING]; ALL_TAC] THEN
      USE_THEN "ub" (MP_TAC o SPECL
       [`p1:A->bool`; `p:A->bool`; `Q:B->bool`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST_ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
      EXISTS_TAC `Q:B->bool` THEN USE_THEN "f1" ACCEPT_TAC]);;

(* ========================================================================= *)
(* D12_D1_TENSOR: a pure tensor with                                         *)
(* an accepted archimedean factor, unit components at the primes above the   *)
(* primes with several primes above, and nonzero twisted trace.              *)
(* ========================================================================= *)

let D12_D1_TENSOR =
  let sS = `cbd_primes_above (k:A ring,l:B ring) h s`
  and wtm =
   `cbd_class_space (l:B ring) s0l xil Ul
      (cbd_primes_above (k:A ring,l) h s) (cbd_ktypes l) (ev,chi,chv)`
  and ti = `group_inv (galois_group (k:A ring,l:B ring) h) sg`
  and ts =
   `cbd_tensor_supported (l:B ring) Ul (cbd_primes_above (k:A ring,l) h s)
      pa0`
  and s1 = d1c_single_primes_tm
  and lay j = (rand o concl o BETA_CONV) (mk_comb(d1c_layer_tm,j))
  and args th = snd(strip_comb(concl th)) in
  let ww =
   `WW:((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
       ->bool`
  and tsv =
   `TS:((B->bool)->bool)
       ->((((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
       ->bool` in
  let jtm t =
    vsubst [t,`t9:B->B`]
     `\(v:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
       gx. if gx IN group_carrier(general_linear_group(adele_ring (l:B ring)))
           then v(sigma_adelic_act l (t9:B->B) gx) else Cx(&0)` in
  let offtm =
    vsubst [wtm,ww]
     `!v gx. v IN
             (WW:((((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                  ->complex)->bool) /\
             ~(gx IN
               group_carrier(general_linear_group(adele_ring (l:B ring))))
             ==> v gx = Cx(&0)`
  and sltm =
    vsubst [wtm,ww; ts,tsv]
     `!tp p. (TS:((B->bool)->bool)
                 ->((((B->complex)->complex)#
                     ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                    ->complex)->bool) tp p
             ==> is_stable_linear_on
                   (WW:((((B->complex)->complex)#
                         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                        ->complex)->bool) (conv_op (l:B ring) p)`
  and trtm t1 t2 =
    vsubst [wtm,ww; ts,tsv; t1,`t8:B->B`; t2,`t9:B->B`]
     `!tp tp' p.
        (TS:((B->bool)->bool)
            ->((((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
               ->complex)->bool) tp p /\
        (!q:B->bool. IMAGE (t8:B->B) q IN tp ==> q IN tp')
        ==> ?p' a.
              TS tp' p' /\
              !v. v IN
                  (WW:((((B->complex)->complex)#
                        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                       ->complex)->bool)
                  ==> (\gx. if gx IN
                               group_carrier
                                 (general_linear_group(adele_ring (l:B ring)))
                            then conv_op l p
                                   (\gx. if gx IN
                                            group_carrier
                                              (general_linear_group
                                                 (adele_ring l))
                                         then v(sigma_adelic_act l
                                                  (t9:B->B) gx)
                                         else Cx(&0))
                                   (sigma_adelic_act l t8 gx)
                            else Cx(&0)) =
                      (\x. a * conv_op l p' v x)` in
  (* the conjugation of a tensor: t1 the generator that moves the support,   *)
  (* t2 its inverse                                                          *)
  let TR_TAC (t1:term) (t2:term) : tactic =
    MAP_EVERY D1_X_GEN_TAC ["tp"; "tp'"; "p"] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup")) THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL
       [v "k"; v "l"; v "h"; t1; v "xil"; sS; v "Ul"; v "pa0"; v "tp";
        v "p"; v "s0l"; v "ev"; v "chi"; v "chv"] D1C_TENSOR_TRANSPORT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(D1_CHOOSE ["p2"; "a"]
     (CONJUNCTS_THEN2 (LABEL_TAC "ts2") (LABEL_TAC "e"))) THEN
    W(fun gl -> let v = d1_fv gl in
      MAP_EVERY EXISTS_TAC [v "p2"; v "a"]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC D1C_TENSOR_SUPPORTED_MONO THEN
      USE_THEN "ts2" (fun th -> EXISTS_TAC (el 4 (args th))) THEN
      CONJ_TAC THENL [USE_THEN "ts2" ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "sup" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    D1_X_GEN_TAC "v" THEN DISCH_TAC THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL [v "k"; v "l"; v "h"; t2; v "p"; v "v"] D1_TWIST_CONJ)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ginv" (fun gi ->
      DISCH_THEN(SUBST1_TAC o REWRITE_RULE[gi])) THEN
    USE_THEN "e" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC in
  prove
   (`!(k:A ring) (l:B ring) h sg u s Uk0 Ul alphal betal s0l xil md tbl.
       cbd_cyclic_extension (k,l) h sg /\
       is_slab_fundamental_domain l alphal betal s0l /\
       hecke_character l xil /\ has_modulus l xil md /\
       (!z. ring_unit (adele_ring l) z
            ==> xil(adele_transport (l,l) sg z) = xil z) /\
       real_infinite_places l = {} /\
       cbd_comparison_levels (k,l) h sg u s Uk0 Ul /\
       ~(cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
           (cbd_ktypes l) tbl SUBSET {(\g. Cx(&0))}) /\
       cbd_class_simple l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s)
         (cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
            (cbd_ktypes l) tbl) /\
       cbd_sigma_stable l (group_inv (galois_group (k,l) h) sg)
         (cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
            (cbd_ktypes l) tbl) /\
       cbd_table_spherical l (cbd_ktypes l) tbl /\ cbd_arch_kind (k,l) h /\
       (extension_degree (k,l) h = 2 \/ extension_degree (k,l) h = 3)
       ==> ?ph pa pf psl.
             cbd_pure_test_fn l (cbd_ktypes l) Ul
               (cbd_primes_above (k,l) h s) ph /\
             is_unit_factorization l (cbd_primes_above (k,l) h s) ph pa pf
               psl /\
             pa IN cbd_arch_accepted l /\
             (!p Q. p IN s /\ ~(?w. prime_fibre (k,l) h p = {w}) /\
                    Q IN prime_fibre (k,l) h p
                    ==> psl Q = (\x. if x IN IMAGE (local_at l Q) Ul
                                     then Cx(&1) else Cx(&0))) /\
             ~(twisted_conv_trace_on l (group_inv (galois_group (k,l) h) sg)
                 (cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
                    (cbd_ktypes l) tbl) ph = Cx(&0))`,
    REPEAT GEN_TAC THEN
    W(fun gl -> D1_CHOOSE ["ev"; "tb2"] SUBST1_TAC
       (ISPEC (d1_fv gl "tbl") PAIR_SURJECTIVE)) THEN
    W(fun gl -> D1_CHOOSE ["chi"; "chv"] SUBST1_TAC
       (ISPEC (d1_fv gl "tb2") PAIR_SURJECTIVE)) THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      let lv = CONJUNCTS(REWRITE_RULE[cbd_comparison_levels] (el 6 cs)) in
      let lk = CONJUNCTS(GEN_REWRITE_RULE I [cbd_level] (el 0 lv)) in
      LABEL_TAC "cyc" (el 0 cs) THEN
      MAP_EVERY ASSUME_TAC [el 1 cs; el 2 cs; el 3 cs; el 1 lv; el 3 lk] THEN
      LABEL_TAC "st" (el 2 lv) THEN LABEL_TAC "spr" (el 4 lk) THEN
      LABEL_TAC "nzw" (el 7 cs) THEN LABEL_TAC "simple" (el 8 cs) THEN
      LABEL_TAC "sst" (el 9 cs) THEN
      D1_CHOOSE ["pa0"]
       (CONJUNCTS_THEN2 (LABEL_TAC "acc") (LABEL_TAC "cnz"))
       (REWRITE_RULE[cbd_table_spherical] (el 10 cs))) THEN
    USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
    USE_THEN "acc" (ASSUME_TAC o CONJUNCT1 o
      REWRITE_RULE[cbd_arch_accepted; IN_ELIM_THM]) THEN
    USE_THEN "cyc" (fun th ->
      let ci = MATCH_MP D1C_CYCLIC_EXTENSION_INV th in
      LABEL_TAC "cyi" (CONJUNCT1 ci) THEN LABEL_TAC "ginv" (CONJUNCT2 ci)) THEN
    SUBGOAL_THEN `~(extension_degree (k:A ring,l:B ring) h = 0)`
    (LABEL_TAC "n0") THENL
     [DISCH_THEN(fun th ->
        UNDISCH_TAC `prime(extension_degree (k:A ring,l:B ring) h)` THEN
        REWRITE_TAC[th; PRIME_0]);
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(mk_comb
      (`(IN):(B->B)->((B->B)->bool)->bool`,ti),
       `group_carrier(galois_group (k:A ring,l:B ring) h)`))
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    (* the level, the primes above s, the class space *)
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL [v "k"; v "l"; v "h"; v "sg"; sS; v "Ul"]
        D1C_LEVEL_STABLE_INV)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "sti")] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL [v "k"; v "l"; v "h"; v "s"; v "sg"]
        D1C_PRIMES_ABOVE_STABLE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "seq1")] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL [v "k"; v "l"; v "h"; v "s"; ti]
        D1C_PRIMES_ABOVE_STABLE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "seq2")] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL
       [v "l"; v "s0l"; v "xil"; sS; v "Ul";
        mk_pair(v "ev",mk_pair(v "chi",v "chv"))]
       D1_GPS_CLASS_SUBSPACE_B)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(d1_label "w")] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL
       [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md"; v "Ul"; sS;
        mk_pair(v "ev",mk_pair(v "chi",v "chv"))]
       D12_CLASS_SPACE_SPAN_FINITE)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[cbd_table_spherical] THEN
      W(fun gl -> EXISTS_TAC (d1_fv gl "pa0")) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(D1_CHOOSE ["bs"] STRIP_ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN offtm (LABEL_TAC "off") THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP D1_CLASS_MEMBER_FACTS) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    (* the twists *)
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL [v "k"; v "l"; v "h"; v "sg"; wtm]
        D12_D1_TWIST_OPERATOR)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tw1") (LABEL_TAC "tw2"))] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL [v "k"; v "l"; v "h"; v "sg"; wtm] D1C_TWIST_INVERSE)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ti1") (LABEL_TAC "ti2"))] THEN
    USE_THEN "tw1" (LABEL_TAC "JW" o CONJUNCT1 o
      REWRITE_RULE[is_stable_linear_on]) THEN
    (* the rules for tensors, the layers *)
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL [v "l"; v "xil"; sS; v "Ul"] D1C_TENSOR_ALGEBRA)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lu") (LABEL_TAC "cmp")))) THEN
    W(fun gl -> let v = d1_fv gl in
      SUBGOAL_THEN
       (mk_neg(mk_eq(mk_binop `( * ):complex->complex->complex`
          `Cx c` (mk_comb(v "chv",v "pa0")),`Cx(&0)`)))
       (LABEL_TAC "anz")) THENL
     [REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; DE_MORGAN_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "cnz" ACCEPT_TAC];
      ALL_TAC] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(SPECL [v "k"; v "l"; v "h"; v "sg"; v "s"] D1C_LAYERS)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(d1_label "l")] THEN
    (* operators of tensors are stable linear; conjugation by the twists *)
    SUBGOAL_THEN sltm (LABEL_TAC "sl") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC D1_CONV_OP_STABLE_LINEAR THEN
      W(fun gl -> let v = d1_fv gl in
        MAP_EVERY EXISTS_TAC [v "alphal"; v "betal"; v "md"; sS]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC D1C_TENSOR_IMP_TEST_FN THEN
      W(fun gl -> let v = d1_fv gl in
        MAP_EVERY EXISTS_TAC [v "pa0"; v "tp"]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (trtm ti `sg:B->B`) (LABEL_TAC "trJ") THENL
     [TR_TAC ti `sg:B->B`; ALL_TAC] THEN
    SUBGOAL_THEN (trtm `sg:B->B` ti) (LABEL_TAC "trJ'") THENL
     [TR_TAC `sg:B->B` ti; ALL_TAC] THEN
    (* the abstract theorem *)
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL
       [wtm; v "bs"; `extension_degree (k:A ring,l:B ring) h`;
        `conv_op (l:B ring)`; mk_comb(ts,s1);
        mk_abs(`i:num`,mk_comb(ts,mk_comb(d1c_layer_tm,`i:num`)));
        jtm ti; jtm `sg:B->B`] OPERATOR_FAMILY_TWISTED_TRACE)) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "w1" ACCEPT_TAC;
        USE_THEN "w2" ACCEPT_TAC;
        USE_THEN "w3" ACCEPT_TAC;
        USE_THEN "nzw" ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "n0" ACCEPT_TAC;
        (* stable linear *)
        D1_X_GEN_TAC "p" THEN DISCH_TAC THEN USE_THEN "sl" MATCH_MP_TAC THEN
        EXISTS_TAC s1 THEN FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY D1_X_GEN_TAC ["i"; "p"] THEN STRIP_TAC THEN
        USE_THEN "sl" MATCH_MP_TAC THEN EXISTS_TAC (lay `i:num`) THEN
        FIRST_ASSUM ACCEPT_TAC;
        (* the level unit acts by a nonzero scalar *)
        W(fun gl -> let v = d1_fv gl in
          EXISTS_TAC `cbd_level_unit (l:B ring) Ul pa0` THEN
          EXISTS_TAC (mk_binop `( * ):complex->complex->complex`
            `Cx c` (mk_comb(v "chv",v "pa0")))) THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC D1C_TENSOR_UNIT THEN ASM_REWRITE_TAC[];
          USE_THEN "anz" ACCEPT_TAC;
          D1_X_GEN_TAC "v" THEN DISCH_TAC THEN
          REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
          USE_THEN "lu" MATCH_MP_TAC THEN
          W(fun gl -> let v = d1_fv gl in
            MAP_EVERY EXISTS_TAC [v "s0l"; v "ev"; v "chi"]) THEN
          ASM_REWRITE_TAC[]];
        D1_X_GEN_TAC "i" THEN DISCH_TAC THEN
        W(fun gl -> let v = d1_fv gl in
          EXISTS_TAC `cbd_level_unit (l:B ring) Ul pa0` THEN
          EXISTS_TAC (mk_binop `( * ):complex->complex->complex`
            `Cx c` (mk_comb(v "chv",v "pa0")))) THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC D1C_TENSOR_UNIT THEN ASM_REWRITE_TAC[];
          USE_THEN "anz" ACCEPT_TAC;
          D1_X_GEN_TAC "v" THEN DISCH_TAC THEN
          REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
          USE_THEN "lu" MATCH_MP_TAC THEN
          W(fun gl -> let v = d1_fv gl in
            MAP_EVERY EXISTS_TAC [v "s0l"; v "ev"; v "chi"]) THEN
          ASM_REWRITE_TAC[]];
        (* composition *)
        MAP_EVERY D1_X_GEN_TAC ["p1"; "p2"] THEN STRIP_TAC THEN
        W(fun gl -> let v = d1_fv gl in
          D1C_INST_THEN "cmp" [v "pa0"; s1; v "p1"; v "p2"]
           (D1_CHOOSE ["r"] (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e")))) THEN
        W(fun gl -> let v = d1_fv gl in
          EXISTS_TAC (v "r") THEN
          EXISTS_TAC (mk_binop `( * ):complex->complex->complex`
            `Cx c` (mk_comb(v "chv",v "pa0")))) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        D1_X_GEN_TAC "v" THEN DISCH_TAC THEN
        REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
        USE_THEN "e" MATCH_MP_TAC THEN
        W(fun gl -> let v = d1_fv gl in
          MAP_EVERY EXISTS_TAC [v "s0l"; v "ev"; v "chi"]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY D1_X_GEN_TAC ["i"; "p1"; "p2"] THEN STRIP_TAC THEN
        W(fun gl -> let v = d1_fv gl in
          D1C_INST_THEN "cmp" [v "pa0"; lay `i:num`; v "p1"; v "p2"]
           (D1_CHOOSE ["r"] (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e")))) THEN
        W(fun gl -> let v = d1_fv gl in
          EXISTS_TAC (v "r") THEN
          EXISTS_TAC (mk_binop `( * ):complex->complex->complex`
            `Cx c` (mk_comb(v "chv",v "pa0")))) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        D1_X_GEN_TAC "v" THEN DISCH_TAC THEN
        REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
        USE_THEN "e" MATCH_MP_TAC THEN
        W(fun gl -> let v = d1_fv gl in
          MAP_EVERY EXISTS_TAC [v "s0l"; v "ev"; v "chi"]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        (* commutation *)
        MAP_EVERY D1_X_GEN_TAC ["i"; "i'"; "p1"; "p2"; "v"] THEN
        STRIP_TAC THEN MATCH_MP_TAC D1C_TENSOR_COMMUTE THEN
        W(fun gl -> let v = d1_fv gl in
          MAP_EVERY EXISTS_TAC
           [v "xil"; sS; v "Ul"; v "pa0"; lay `i:num`; lay `i':num`;
            v "s0l"; v "Ul"; sS; `cbd_ktypes (l:B ring)`;
            mk_pair(v "ev",mk_pair(v "chi",v "chv"))]) THEN
        ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
        USE_THEN "l3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MAP_EVERY D1_X_GEN_TAC ["i"; "p1"; "p2"; "v"] THEN
        STRIP_TAC THEN MATCH_MP_TAC D1C_TENSOR_COMMUTE THEN
        W(fun gl -> let v = d1_fv gl in
          MAP_EVERY EXISTS_TAC
           [v "xil"; sS; v "Ul"; v "pa0"; lay `i:num`; s1;
            v "s0l"; v "Ul"; sS; `cbd_ktypes (l:B ring)`;
            mk_pair(v "ev",mk_pair(v "chi",v "chv"))]) THEN
        ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [CONJ_SYM] THEN
        USE_THEN "l2" MATCH_ACCEPT_TAC;
        (* irreducibility *)
        D1_X_GEN_TAC "N" THEN
        DISCH_THEN(fun th ->
          MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
        W(fun gl -> USE_THEN "simple" (fun th ->
          MP_TAC(SPEC (d1_fv gl "N") (REWRITE_RULE[cbd_class_simple] th))))
        THEN
        ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        MATCH_MP_TAC D1C_CLASS_STABLE_TEST_FN THEN
        W(fun gl -> let v = d1_fv gl in
          MAP_EVERY EXISTS_TAC
           [v "xil"; v "pa0"; v "s0l"; v "ev"; v "chi"; v "chv";
            `extension_degree (k:A ring,l:B ring) h`; s1; d1c_layer_tm]) THEN
        REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
         [REPEAT GEN_TAC THEN DISCH_TAC THEN USE_THEN "l2" MATCH_ACCEPT_TAC;
          REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "l3" MATCH_MP_TAC THEN
          MAP_EVERY UNDISCH_TAC
           [`(i':num) < i`; `i < extension_degree (k:A ring,l:B ring) h`] THEN
          ARITH_TAC];
        (* the twists *)
        USE_THEN "tw1" ACCEPT_TAC;
        USE_THEN "ti1" ACCEPT_TAC;
        USE_THEN "ti2" ACCEPT_TAC;
        USE_THEN "tw2" ACCEPT_TAC;
        (* the conjugations *)
        D1_X_GEN_TAC "p" THEN DISCH_TAC THEN USE_THEN "trJ" MATCH_MP_TAC THEN
        EXISTS_TAC s1 THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "l5" ACCEPT_TAC];
        D1_X_GEN_TAC "p" THEN DISCH_TAC THEN USE_THEN "trJ'" MATCH_MP_TAC THEN
        EXISTS_TAC s1 THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "l4" ACCEPT_TAC];
        MAP_EVERY D1_X_GEN_TAC ["i"; "p"] THEN STRIP_TAC THEN
        USE_THEN "trJ" MATCH_MP_TAC THEN EXISTS_TAC (lay `i:num`) THEN
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          GEN_TAC THEN USE_THEN "l6" MATCH_ACCEPT_TAC];
        MAP_EVERY D1_X_GEN_TAC ["i"; "p"] THEN STRIP_TAC THEN
        USE_THEN "trJ'" MATCH_MP_TAC THEN EXISTS_TAC (lay `SUC i`) THEN
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          GEN_TAC THEN USE_THEN "l7" MATCH_ACCEPT_TAC]];
      ALL_TAC] THEN
    (* the tensor, its components, its twisted trace *)
    DISCH_THEN(D1_CHOOSE ["ph"]
     (CONJUNCTS_THEN2 (LABEL_TAC "tph") (LABEL_TAC "tr"))) THEN
    USE_THEN "tph" (fun th ->
      let cs = CONJUNCTS(REWRITE_RULE[cbd_tensor_supported] th) in
      ASSUME_TAC(el 0 cs) THEN
      D1_CHOOSE ["pf"; "psl"] (d1_label "a") (el 1 cs)) THEN
    W(fun gl -> let v = d1_fv gl in
      D1C_INST_THEN "sl" [s1; v "ph"]
       (LABEL_TAC "phW" o CONJUNCT1 o REWRITE_RULE[is_stable_linear_on]) THEN
      MAP_EVERY EXISTS_TAC [v "ph"; v "pa0"; v "pf"; v "psl"]) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "a1" ACCEPT_TAC;
      USE_THEN "acc" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`p:A->bool`; `Q:B->bool`] THEN DISCH_TAC THEN
      USE_THEN "a3" MATCH_MP_TAC THEN USE_THEN "l8" MATCH_MP_TAC THEN
      EXISTS_TAC `p:A->bool` THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[twisted_conv_trace_on] THEN
    SUBGOAL_THEN
     (vsubst [ti,`t9:B->B`]
       `twisted_conv_op (l:B ring) (t9:B->B) ph =
        (\v. conv_op l ph
              (\gx. if gx IN
                       group_carrier(general_linear_group(adele_ring l))
                    then v(sigma_adelic_act l t9 gx) else Cx(&0)))`)
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC D12_TWISTED_OP_CUT THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [USE_THEN "tr" ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_forall(rand(concl th)))) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    D1_X_GEN_TAC "u" THEN DISCH_TAC THEN USE_THEN "phW" MATCH_MP_TAC THEN
    USE_THEN "JW" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

the_interface := cbd_descent_tensor_saved_interface;;
type_invention_error := cbd_descent_tensor_saved_tie;;
