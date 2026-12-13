(* ========================================================================= *)
(* Langlands-Tunnell, the descent of tables: towards D12_D1 (a pair of the   *)
(* class matching with nonzero twisted trace).                               *)
(*                                                                           *)
(* STATEMENTS PROVED HERE:                                                   *)
(*   D12_TWISTED_OP_CUT           twisted_conv_op l ti ph v is conv_op l ph  *)
(*                                of the cut-off twist of v.                 *)
(*   D12_CLASS_SPACE_SPAN_FINITE  a class space of a spherical table has a   *)
(*                                finite basis and is stable under the test  *)
(*                                functions of its level.                    *)
(*   D12_D1_TWIST_OPERATOR        the cut-off twist by the inverse of the    *)
(*                                generator is stable linear on a stable set *)
(*                                and its power of exponent the degree is    *)
(*                                the identity there.                        *)
(* NOT HERE: D12_D1_TENSOR, the                                              *)
(* statement into which D12_D1 was cut: one pure tensor with an accepted     *)
(* archimedean factor, unit components at the primes above the primes with   *)
(* several primes above, and nonzero twisted trace. Its ingredients are      *)
(* here; it is left to the file FLT/cbd_descent_tensor.ml.                   *)
(*                                                                           *)
(* GENERAL LEMMAS (first sections):                                          *)
(*   COMPLEX_FUNCTION_SUBMODULE_GENERATED_CLAUSES,                           *)
(*   COMPLEX_FUNCTION_SUBMODULE_HOMOMORPHISM: the module of                  *)
(*     trace_on for a linear subspace W of complex functions has carrier W   *)
(*     and pointwise operations; its endomorphisms are the stable linear     *)
(*     operators (is_stable_linear_on).                                      *)
(*   MODULE_SPAN_HOMOMORPHISM_INTO, ENDOMORPHISM_SPAN,                       *)
(*   ENDOMORPHISM_SUBALGEBRA_SPAN, ENDOMORPHISM_SPAN_COMMUTE,                *)
(*   ENDOMORPHISM_SPAN_CONJUGATION, ENDOMORPHISM_SPAN_TRACE_ZERO: spans of   *)
(*     sets of endomorphisms in the module of endomorphisms.                 *)
(*   ENDOMORPHISM_TWISTED_TRACE_NONZERO: V finite dimensional over an        *)
(*     algebraically closed field of characteristic 0, la and l 0, ..,       *)
(*     l (n - 1) pairwise commuting subalgebras of End(V) under which V is   *)
(*     irreducible, j an automorphism of V with j^n = 1 that normalizes la   *)
(*     and carries l i to l (i + 1): then trace(u o j) is not 0 for some u   *)
(*     in la. (The algebra of the proof of D12_D1: la = the operators of the *)
(*     tensors at the primes with one prime above, l i = those at the i-th   *)
(*     primes above the primes with several primes above, j = the twist.)    *)
(*   HAAR_MEASURE_CONVOLUTION_UNIT_LEFT, _RIGHT, _BI_INVARIANT,              *)
(*   IN_SUBGROUP_DOUBLE_TRANSLATE: convolution with the indicator of a       *)
(*     subgroup of finite Haar measure; invariance of convolutions.          *)
(*                                                                           *)
(* THE HECKE SIDE (lemmas D1_..): conv_op is linear in both arguments and    *)
(* reads its arguments on GL2 of the adeles only; two functions with unit    *)
(* factorizations with the same archimedean factor and components equal on   *)
(* GL2 of the completions are equal on GL2 of the adeles (D1_UNIT_FACT_EQ);  *)
(* local convolutions with the unit of the local group of a level; on a      *)
(* class space the level unit acts by a scalar, composition of operators of  *)
(* test functions is convolution, and so pure tensors with one archimedean   *)
(* factor multiply by the local convolutions of their components             *)
(* (D1_TENSOR_PRODUCT, _COMPOSE, _SPLIT), commute when their supports are    *)
(* disjoint (D1_TENSOR_COMMUTE), and are conjugated by the twist into        *)
(* conv_op of the transported function (D1_TWIST_CONJ).                      *)
(*                                                                           *)
(* One definition: cbd_local_bi_invariant (a shorthand).                     *)
(*                                                                           *)
(* The file uses STF_CONVOLUTION, STF_CONV_PURE                              *)
(* (FLT/cbd_stf_convolution.ml); LS_TRANSPORT_CONV_OP                        *)
(* (FLT/cbd_split_transport_pure.ml); STF_STABLE (FLT/cbd_stf_action.ml);    *)
(* STF_SIGMA_ACTION (FLT/cbd_stf_twisted.ml); GPS_CLASS_SUBSPACE,            *)
(* GPS_FINDIM (FLT/cbd_gps_class.ml).                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 50 of the 51 theorems of this file are kept.  *)

let cbd_descent_trace_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
(* Library/endomorphism_algebras.ml is loaded with the constant eta of       *)
(* Autoformalization/fourier_transform.ml hidden (its chain uses eta as a    *)
(* variable).                                                                *)
hide_constant "eta";;
type_invention_error := false;;
needs "Library/endomorphism_algebras.ml";;
unhide_constant "eta";;
(* Test functions, unit factorizations, levels and their local groups.       *)
(* The primes above a split prime.                                           *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
(* Convolutions of pure tensors and flats. STF_CONVOLUTION, STF_CONV_PURE.   *)
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
(* STF_STABLE.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_stf_action.ml";;
(* STF_SIGMA_ACTION.                                                         *)
type_invention_error := false;;
needs "FLT/cbd_stf_twisted.ml";;
(* LS_TRANSPORT_CONV_OP.                                                     *)
type_invention_error := false;;
needs "FLT/cbd_split_transport_pure.ml";;
(* GPS_CLASS_SUBSPACE, GPS_FINDIM.                                           *)
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
type_invention_error := true;;

let cbd_descent_trace_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* the free variable of a goal with a given name                             *)

let d1_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("d1_fv: no free variable "^name);;

(* strip existential quantifiers, with the given names                       *)

let rec D1_CHOOSE (names:string list) (ttac:thm_tactic) (th:thm) : tactic =
  match names with
    [] -> ttac th
  | n::rest -> let v = fst(dest_exists(concl th)) in
               X_CHOOSE_THEN (mk_var(n,type_of v)) (D1_CHOOSE rest ttac) th;;

(* label the conjuncts of a theorem: s1, s2, ..                              *)

let d1_label (s:string) : thm_tactic =
  fun th ->
    let cs = CONJUNCTS th in
    EVERY(map2 (fun i c -> LABEL_TAC (s ^ string_of_int i) c)
               (1--length cs) cs);;

(* X_GEN_TAC with a name only (the type is that of the bound variable)       *)

let D1_X_GEN_TAC (name:string) : tactic =
  fun (asl,w) ->
    let v = fst(dest_forall w) in
    X_GEN_TAC (mk_var(name,type_of v)) (asl,w);;

(* ========================================================================= *)
(* 1. The module of a linear subspace of complex functions (the module of    *)
(* trace_on, FLT/cuttrace.ml): its carrier and its operations, and its       *)
(* endomorphisms are the stable linear operators.                            *)
(* ========================================================================= *)

let COMPLEX_FUNCTION_SUBMODULE_GENERATED_CLAUSES = prove
 (`!W:(X->complex)->bool.
        (\x. Cx(&0)) IN W /\
        (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
        (!c v. v IN W ==> (\x. c * v x) IN W)
        ==> module complex_ring
              (FST(submodule_generated complex_ring
                    (product_module (:X) (\i. ring_module complex_ring)) W),
               SND(submodule_generated complex_ring
                    (product_module (:X) (\i. ring_module complex_ring)) W)) /\
            group_carrier
              (FST(submodule_generated complex_ring
                    (product_module (:X) (\i. ring_module complex_ring)) W)) =
            W /\
            group_id
              (FST(submodule_generated complex_ring
                    (product_module (:X) (\i. ring_module complex_ring)) W)) =
            (\x. Cx(&0)) /\
            (!u v. group_mul
                    (FST(submodule_generated complex_ring
                      (product_module (:X) (\i. ring_module complex_ring)) W))
                    u v = (\x. u x + v x)) /\
            (!v. group_inv
                  (FST(submodule_generated complex_ring
                    (product_module (:X) (\i. ring_module complex_ring)) W))
                  v = (\x. --(v x))) /\
            (!c v. SND(submodule_generated complex_ring
                    (product_module (:X) (\i. ring_module complex_ring)) W)
                   c v = (\x. c * v x))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module complex_ring
      (product_module (:X) (\i:X. ring_module complex_ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
    REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule complex_ring
      (product_module (:X) (\i:X. ring_module complex_ring))
      (W:(X->complex)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBMODULE_GEN; subgroup_of; COMPLEX_FUNCTION_MODULE_CLAUSES;
                SUBSET_UNIV] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `v:X->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`--Cx(&1)`; `v:X->complex`]) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[PAIR; SUBMODULE_GENERATED; COMPLEX_FUNCTION_MODULE_CLAUSES] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; CARRIER_SUBMODULE_GENERATED;
               MODULE_SPAN_EQ_SELF]);;

let COMPLEX_FUNCTION_SUBMODULE_HOMOMORPHISM = prove
 (`!(W:(X->complex)->bool) tw.
        (\x. Cx(&0)) IN W /\
        (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
        (!c v. v IN W ==> (\x. c * v x) IN W)
        ==> (module_homomorphism complex_ring
              ((FST(submodule_generated complex_ring
                     (product_module (:X) (\i. ring_module complex_ring)) W),
                SND(submodule_generated complex_ring
                     (product_module (:X) (\i. ring_module complex_ring)) W)),
               (FST(submodule_generated complex_ring
                     (product_module (:X) (\i. ring_module complex_ring)) W),
                SND(submodule_generated complex_ring
                     (product_module (:X) (\i. ring_module complex_ring)) W)))
              tw <=>
             is_stable_linear_on W tw)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    MATCH_MP COMPLEX_FUNCTION_SUBMODULE_GENERATED_CLAUSES) THEN
  ASM_REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM;
                  is_stable_linear_on; SUBSET; FORALL_IN_IMAGE;
                  COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 2. Spans of sets of endomorphisms of a module (in the module of           *)
(* endomorphisms): a linear map sends the span of a set into a submodule     *)
(* that contains the images of the set; the span of a set that is closed     *)
(* under composition up to the span is a subalgebra; commutation,            *)
(* conjugation and the vanishing of twisted traces pass from the generators  *)
(* to the span.                                                              *)
(* ========================================================================= *)

let MODULE_SPAN_HOMOMORPHISM_INTO = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f s t.
        module r M /\ module r N /\ module_homomorphism r (M,N) f /\
        submodule r N t /\
        (!x. x IN s /\ x IN group_carrier(FST M) ==> f x IN t)
        ==> !x. x IN module_span r M s ==> f x IN t`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `f:B->C`; `s:B->bool`; `t:C->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
    `{x:B | x IN group_carrier G /\ (f:B->C) x IN t}`]
   MODULE_SPAN_MINIMAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
      MAP_EVERY EXISTS_TAC [`G':C group`; `e':A->C->C`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);;

let MODULE_TRACE_RESTRICTION = prove
 (`!r vs (e:A->B->B) f.
        module_trace r (vs,e) (RESTRICTION (group_carrier vs) f) =
        module_trace r (vs,e) f`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC MODULE_TRACE_EQ THEN
  SIMP_TAC[FST; RESTRICTION]);;

let ENDOMORPHISM_SPAN = prove
 (`!r vs (e:A->B->B) s.
        module r (vs,e)
        ==> module r (hom_module r ((vs,e),(vs,e))) /\
            submodule r (hom_module r ((vs,e),(vs,e)))
              (module_span r (hom_module r ((vs,e),(vs,e))) s) /\
            (!f. f IN module_span r (hom_module r ((vs,e),(vs,e))) s
                 ==> f IN EXTENSIONAL (group_carrier vs)) /\
            (!f. f IN module_span r (hom_module r ((vs,e),(vs,e))) s
                 ==> module_homomorphism r ((vs,e),(vs,e)) f) /\
            (!f. f IN s /\ f IN EXTENSIONAL (group_carrier vs) /\
                 module_homomorphism r ((vs,e),(vs,e)) f
                 ==> f IN module_span r (hom_module r ((vs,e),(vs,e))) s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `module r (hom_module r ((vs:B group,e:A->B->B),(vs,e)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOM_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(hom_module r ((vs:B group,e:A->B->B),(vs,e)))`;
    `SND(hom_module r ((vs:B group,e:A->B->B),(vs,e)))`; `s:(B->B)->bool`]
   MODULE_SPAN_SUBSET) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(hom_module r ((vs:B group,e:A->B->B),(vs,e)))`;
    `SND(hom_module r ((vs:B group,e:A->B->B),(vs,e)))`; `s:(B->B)->bool`]
   MODULE_SPAN_SUPERSET_GEN) THEN
  ASM_REWRITE_TAC[PAIR; SUBSET; IN_INTER] THEN
  ASM_SIMP_TAC[IN_HOM_MODULE_ENDOMORPHISMS] THEN MESON_TAC[]);;

let ENDOMORPHISM_SUBALGEBRA_SPAN = prove
 (`!r vs (e:A->B->B) s.
        module r (vs,e) /\
        (!f. f IN s ==> f IN EXTENSIONAL (group_carrier vs)) /\
        (!f. f IN s ==> module_homomorphism r ((vs,e),(vs,e)) f) /\
        RESTRICTION (group_carrier vs) (\x. x) IN
        module_span r (hom_module r ((vs,e),(vs,e))) s /\
        (!f h. f IN s /\ h IN s
               ==> RESTRICTION (group_carrier vs) (\x. f(h x)) IN
                   module_span r (hom_module r ((vs,e),(vs,e))) s)
        ==> endomorphism_subalgebra r (vs,e)
              (module_span r (hom_module r ((vs,e),(vs,e))) s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ext")
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "comp"))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `s:(B->B)->bool`]
    ENDOMORPHISM_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sext") (CONJUNCTS_THEN2 (LABEL_TAC "shom")
     (LABEL_TAC "sup"))))) THEN
  SUBGOAL_THEN
   `!h f:B->B.
        h IN s /\ f IN module_span r (hom_module r ((vs,e),(vs,e))) s
        ==> RESTRICTION (group_carrier vs) (\x. f(h x)) IN
            module_span r (hom_module r ((vs:B group,e:A->B->B),(vs,e))) s`
  (LABEL_TAC "A") THENL
   [GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `hom_module r ((vs:B group,e:A->B->B),(vs,e))`;
      `hom_module r ((vs:B group,e:A->B->B),(vs,e))`;
      `\f:B->B. RESTRICTION (group_carrier vs) (f o (h:B->B))`;
      `s:(B->B)->bool`;
      `module_span r (hom_module r ((vs:B group,e:A->B->B),(vs,e))) s`]
     MODULE_SPAN_HOMOMORPHISM_INTO) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `vs:B group`; `e:A->B->B`; `vs:B group`; `e:A->B->B`;
        `vs:B group`; `e:A->B->B`; `h:B->B`] HOM_MODULE_PRECOMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "hom" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN
      USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[endomorphism_subalgebra] THEN
  MAP_EVERY X_GEN_TAC [`f:B->B`; `h:B->B`] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(h:B->B) IN module_span r (hom_module r ((vs,e:A->B->B),(vs,e))) s` THEN
  SPEC_TAC(`h:B->B`,`h:B->B`) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `hom_module r ((vs:B group,e:A->B->B),(vs,e))`;
    `hom_module r ((vs:B group,e:A->B->B),(vs,e))`;
    `\h:B->B. RESTRICTION (group_carrier vs) ((f:B->B) o h)`;
    `s:(B->B)->bool`;
    `module_span r (hom_module r ((vs:B group,e:A->B->B),(vs,e))) s`]
   MODULE_SPAN_HOMOMORPHISM_INTO) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `vs:B group`; `e:A->B->B`;
      `vs:B group`; `e:A->B->B`; `f:B->B`] HOM_MODULE_POSTCOMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "shom" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `h:B->B` THEN STRIP_TAC THEN
    USE_THEN "A" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ENDOMORPHISM_SPAN_COMMUTE = prove
 (`!r vs (e:A->B->B) s t.
        module r (vs,e) /\
        (!h. h IN t ==> module_homomorphism r ((vs,e),(vs,e)) h) /\
        (!f h x. f IN s /\ h IN t /\ x IN group_carrier vs
                 ==> f(h x) = h(f x))
        ==> !f h x. f IN module_span r (hom_module r ((vs,e),(vs,e))) s /\
                    h IN t /\ x IN group_carrier vs
                    ==> f(h x) = h(f x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "comm"))) THEN
  MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`;
                 `(vs:B group,e:A->B->B)`] HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(hom_module r ((vs:B group,e:A->B->B),(vs,e)))`;
    `SND(hom_module r ((vs:B group,e:A->B->B),(vs,e)))`; `s:(B->B)->bool`;
    `{f:B->B | f IN EXTENSIONAL (group_carrier vs) /\
               module_homomorphism r ((vs,e:A->B->B),(vs,e)) f /\
               !h x. h IN t /\ x IN group_carrier vs ==> f(h x) = h(f x)}`]
   MODULE_SPAN_MINIMAL) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of] THEN
  ASM_REWRITE_TAC[HOM_MODULE_ID; HOM_MODULE_INV; FST; SND; SUBSET;
                  IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  TRY(MATCH_MP_TAC MODULE_ENDOMORPHISM_RESTRICTION THEN
      ASM_REWRITE_TAC[] THEN MODULE_ENDOMORPHISM_TAC THEN NO_TAC) THEN
  (SUBGOAL_THEN `module_homomorphism r ((vs,e:A->B->B),(vs,e)) (h:B->B)`
   ASSUME_TAC THENL
    [USE_THEN "hom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS th)
    with Failure _ -> ALL_TAC) THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let ENDOMORPHISM_SPAN_CONJUGATION = prove
 (`!r vs (e:A->B->B) s t j j'.
        module r (vs,e) /\
        module_homomorphism r ((vs,e),(vs,e)) j /\
        module_homomorphism r ((vs,e),(vs,e)) j' /\
        (!f. f IN s /\ f IN EXTENSIONAL (group_carrier vs) /\
             module_homomorphism r ((vs,e),(vs,e)) f
             ==> RESTRICTION (group_carrier vs) (\x. j(f(j' x))) IN
                 module_span r (hom_module r ((vs,e),(vs,e))) t)
        ==> !f. f IN module_span r (hom_module r ((vs,e),(vs,e))) s
                ==> RESTRICTION (group_carrier vs) (\x. j(f(j' x))) IN
                    module_span r (hom_module r ((vs,e),(vs,e))) t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gen")))) THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `t:(B->B)->bool`]
    ENDOMORPHISM_SPAN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `hom_module r ((vs:B group,e:A->B->B),(vs,e))`;
    `hom_module r ((vs:B group,e:A->B->B),(vs,e))`;
    `\f:B->B. RESTRICTION (group_carrier vs) ((j:B->B) o f o (j':B->B))`;
    `s:(B->B)->bool`;
    `module_span r (hom_module r ((vs:B group,e:A->B->B),(vs,e))) t`]
   MODULE_SPAN_HOMOMORPHISM_INTO) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `(vs:B group,e:A->B->B)`; `(vs:B group,e:A->B->B)`;
      `(vs:B group,e:A->B->B)`; `(vs:B group,e:A->B->B)`;
      `j':B->B`; `j:B->B`] HOM_MODULE_PREPOSTCOMPOSE) THEN
    ASM_REWRITE_TAC[FST; o_DEF];
    ASM_SIMP_TAC[IN_HOM_MODULE_ENDOMORPHISMS] THEN
    TRY(USE_THEN "gen" MATCH_ACCEPT_TAC)]);;

let ENDOMORPHISM_SPAN_TRACE_ZERO = prove
 (`!r vs (e:A->B->B) b s j.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b /\
        module_homomorphism r ((vs,e),(vs,e)) j /\
        (!f. f IN s /\ f IN EXTENSIONAL (group_carrier vs) /\
             module_homomorphism r ((vs,e),(vs,e)) f
             ==> module_trace r (vs,e) (\x. f(j x)) = ring_0 r)
        ==> !f. f IN module_span r (hom_module r ((vs,e),(vs,e))) s
                ==> module_trace r (vs,e) (\x. f(j x)) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "gen"))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `s:(B->B)->bool`]
    ENDOMORPHISM_SPAN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `hom_module r ((vs:B group,e:A->B->B),(vs,e))`;
    `ring_module (r:A ring)`;
    `\f:B->B. module_trace r (vs:B group,e:A->B->B)
                (RESTRICTION (group_carrier vs) (\x. f((j:B->B) x)))`;
    `s:(B->B)->bool`; `{ring_0 r:A}`]
   MODULE_SPAN_HOMOMORPHISM_INTO) THEN
  REWRITE_TAC[IN_SING; MODULE_TRACE_RESTRICTION] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `hom_module r ((vs:B group,e:A->B->B),(vs,e))`;
      `hom_module r ((vs:B group,e:A->B->B),(vs,e))`;
      `ring_module (r:A ring)`;
      `\f:B->B. RESTRICTION (group_carrier vs) (f o (j:B->B))`;
      `module_trace r (vs:B group,e:A->B->B)`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    REWRITE_TAC[o_DEF; MODULE_TRACE_RESTRICTION] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `vs:B group`; `e:A->B->B`; `vs:B group`; `e:A->B->B`;
        `vs:B group`; `e:A->B->B`; `j:B->B`] HOM_MODULE_PRECOMPOSE) THEN
      ASM_REWRITE_TAC[o_DEF];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_MODULE_TRACE THEN
      EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group (r:A ring)`;
                   `ring_mul (r:A ring)`] SUBMODULE_TRIVIAL) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP];
    ASM_SIMP_TAC[IN_HOM_MODULE_ENDOMORPHISMS] THEN
    TRY(USE_THEN "gen" MATCH_ACCEPT_TAC)]);;

(* ========================================================================= *)
(* 3. The twisted trace on a normalized subalgebra. V a finite dimensional   *)
(* space over an algebraically closed field of characteristic 0, la and l    *)
(* 0, .., l (n - 1) pairwise commuting subalgebras of End(V) under which V   *)
(* is irreducible, j an automorphism of V with j^n = 1 that normalizes la    *)
(* and carries l i to l (i + 1). Then trace(u o j) is not 0 for some u in    *)
(* la. Proof: la is a matrix algebra                                         *)
(* (ENDOMORPHISM_SUBALGEBRA_MATRIX_UNITS), conjugation by j on it is         *)
(* conjugation by a unit u of la (ENDOMORPHISM_SUBALGEBRA_NORMALIZER), so    *)
(* u^-1 o j commutes with la and still carries l i to l (i + 1); its n-th    *)
(* power lies in la and commutes with everything, so it is a scalar          *)
(* (Schur), not 0; and the trace of such a cyclic permutation is not 0       *)
(* (MODULE_TRACE_CYCLIC_PERMUTATION at the identity).                        *)
(* ========================================================================= *)

let d1_endo_carrier th =
  CONJUNCT1(MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS th);;

let ENDOMORPHISM_TWISTED_TRACE_NONZERO = prove
 (`!k vs (e:A->B->B) la l (n:num) j j'.
        algebraically_closed_field k /\ ring_char k = 0 /\
        module k (vs,e) /\ finitely_generated_module k (vs,e) /\
        ~(n = 0) /\
        endomorphism_subalgebra k (vs,e) la /\
        (!i. i < n ==> endomorphism_subalgebra k (vs,e) (l i)) /\
        (!i i' f h x.
             i < n /\ i' < n /\ ~(i = i') /\ f IN l i /\ h IN l i' /\
             x IN group_carrier vs
             ==> f(h x) = h(f x)) /\
        (!i f h x. i < n /\ f IN l i /\ h IN la /\ x IN group_carrier vs
                   ==> f(h x) = h(f x)) /\
        irreducible_endomorphisms k (vs,e) (la UNION UNIONS {l i | i < n}) /\
        module_homomorphism k ((vs,e),(vs,e)) j /\
        module_homomorphism k ((vs,e),(vs,e)) j' /\
        (!x. x IN group_carrier vs ==> j(j' x) = x /\ j'(j x) = x) /\
        (!f. f IN la
             ==> RESTRICTION (group_carrier vs) (\x. j(f(j' x))) IN la) /\
        (!f. f IN la
             ==> RESTRICTION (group_carrier vs) (\x. j'(f(j x))) IN la) /\
        (!i f. SUC i < n /\ f IN l i
               ==> RESTRICTION (group_carrier vs) (\x. j(f(j' x)))
                   IN l (SUC i)) /\
        (!i f. SUC i < n /\ f IN l (SUC i)
               ==> RESTRICTION (group_carrier vs) (\x. j'(f(j x)))
                   IN l i) /\
        (!x. x IN group_carrier vs ==> ITER n j x = x)
        ==> ?u. u IN la /\
                ~(module_trace k (vs,e) (\x. u(j x)) = ring_0 k)`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["ack"; "char"; "mod"; "fg"; "n0"; "sa"; "sl"; "lcom"; "lacom"; "irr";
    "hj"; "hj'"; "jj"; "na"; "na'"; "fw"; "bw"; "jn"] THEN
  USE_THEN "ack" (LABEL_TAC "fld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `?b:B->bool. FINITE b /\ module_basis k (vs,e:A->B->B) b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`]
      FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN group_carrier vs ==> (j:B->B)(j' x) = x) /\
    (!x:B. x IN group_carrier vs ==> (j':B->B)(j x) = x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "jj1") (LABEL_TAC "jj2")) THENL
   [USE_THEN "jj" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  USE_THEN "hj" (LABEL_TAC "cj" o d1_endo_carrier) THEN
  USE_THEN "hj'" (LABEL_TAC "cj'" o d1_endo_carrier) THEN
  (* the subalgebras in pointwise terms *)
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `la:(B->B)->bool`]
    ENDOMORPHISM_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "aeh" (el 0 cs) THEN LABEL_TAC "aid" (el 2 cs) THEN
    LABEL_TAC "acomp" (el 6 cs)) THEN
  SUBGOAL_THEN
   `!f:B->B. f IN la ==> module_homomorphism k ((vs,e:A->B->B),(vs,e)) f`
  (LABEL_TAC "ahom") THENL
   [USE_THEN "aeh" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i f:B->B. i < n /\ f IN l i
                ==> module_homomorphism k ((vs,e:A->B->B),(vs,e)) f) /\
    (!i:num. i < n ==> RESTRICTION (group_carrier vs) (\x:B. x) IN l i)`
  (CONJUNCTS_THEN2 (LABEL_TAC "lhom") (LABEL_TAC "lid")) THENL
   [REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `(i:num) < n` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sl" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "mod" (fun th ->
      REWRITE_TAC[MATCH_MP ENDOMORPHISM_SUBALGEBRA th]) THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:B->B. h IN UNIONS {(l:num->(B->B)->bool) i | i < n} <=>
             ?i. i < n /\ h IN l i`
  (LABEL_TAC "un") THENL
   [GEN_TAC THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `i:num` THEN
      UNDISCH_TAC `(h:B->B) IN t` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(l:num->(B->B)->bool) i` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* la is a matrix algebra; Skolem-Noether *)
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `la:(B->B)->bool`;
                 `UNIONS {(l:num->(B->B)->bool) i | i < n}`]
    ENDOMORPHISM_SUBALGEBRA_MATRIX_UNITS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      USE_THEN "lhom" MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`f:B->B`; `h:B->B`; `x:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "lacom" MATCH_MP_TAC THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->bool` (X_CHOOSE_THEN `mt:B->B->B->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "mu") (CONJUNCTS_THEN2 (LABEL_TAC "dne")
     (CONJUNCTS_THEN2 (LABEL_TAC "mil") (LABEL_TAC "span")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `la:(B->B)->bool`;
                 `d:B->bool`; `mt:B->B->B->B`; `j:B->B`; `j':B->B`]
    ENDOMORPHISM_SUBALGEBRA_NORMALIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B->B` (X_CHOOSE_THEN `u':B->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "ua") (CONJUNCTS_THEN2 (LABEL_TAC "u'a")
     (CONJUNCTS_THEN2 (LABEL_TAC "uu") (LABEL_TAC "conj")))))) THEN
  SUBGOAL_THEN
   `(!x:B. x IN group_carrier vs ==> (u:B->B)(u' x) = x) /\
    (!x:B. x IN group_carrier vs ==> (u':B->B)(u x) = x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "uu1") (LABEL_TAC "uu2")) THENL
   [USE_THEN "uu" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k ((vs,e:A->B->B),(vs,e)) (u:B->B) /\
    module_homomorphism k ((vs,e:A->B->B),(vs,e)) (u':B->B)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hu") (LABEL_TAC "hu'")) THENL
   [CONJ_TAC THEN USE_THEN "ahom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "hu" (LABEL_TAC "cu" o d1_endo_carrier) THEN
  USE_THEN "hu'" (LABEL_TAC "cu'" o d1_endo_carrier) THEN
  SUBGOAL_THEN
   `module_homomorphism k ((vs,e:A->B->B),(vs,e))
      (\x:B. (u':B->B)((j:B->B) x)) /\
    module_homomorphism k ((vs,e:A->B->B),(vs,e))
      (\x:B. (j':B->B)((u:B->B) x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "hJ") (LABEL_TAC "hJ'")) THENL
   [CONJ_TAC THEN MODULE_ENDOMORPHISM_TAC; ALL_TAC] THEN
  (* J = u' o j commutes with la *)
  SUBGOAL_THEN
   `!h x:B. h IN la /\ x IN group_carrier vs
            ==> (u':B->B)((j:B->B)(h x)) = h(u'(j x))`
  (LABEL_TAC "Jcom") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `module_homomorphism k ((vs,e:A->B->B),(vs,e)) (h:B->B)`
    ASSUME_TAC THENL
     [USE_THEN "ahom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(j:B->B) x IN group_carrier vs /\
      (h:B->B)((u':B->B)((j:B->B) x)) IN group_carrier vs`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MODULE_CARRIER_TAC; ALL_TAC] THEN
    USE_THEN "conj" (MP_TAC o SPECL [`h:B->B`; `(j:B->B) x`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    INST_SUBST_TAC "jj2" [`x:B`] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "uu2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* conjugation by J and its inverse on the l i *)
  SUBGOAL_THEN
   `!i f:B->B.
        SUC i < n /\ f IN l i
        ==> RESTRICTION (group_carrier vs)
              (\x:B. (\x. (u':B->B)((j:B->B) x))
                       (f((\x. (j':B->B)((u:B->B) x)) x))) IN l (SUC i)`
  (LABEL_TAC "Jfw") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    ABBREV_TAC
     `cg:B->B = RESTRICTION (group_carrier vs)
                 (\x:B. (j:B->B)((f:B->B)((j':B->B) x)))` THEN
    SUBGOAL_THEN `(cg:B->B) IN l (SUC i)` ASSUME_TAC THENL
     [EXPAND_TAC "cg" THEN USE_THEN "fw" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:B. x IN group_carrier vs
            ==> (cg:B->B) x = (j:B->B)((f:B->B)((j':B->B) x))`
    (LABEL_TAC "gx") THENL
     [EXPAND_TAC "cg" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier vs)
        (\x:B. (u':B->B)((j:B->B)((f:B->B)((j':B->B)((u:B->B) x))))) = cg`
    SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "cg" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:B->B) x IN group_carrier vs` ASSUME_TAC THENL
     [USE_THEN "cu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(u':B->B)((cg:B->B)((u:B->B) x))` THEN CONJ_TAC THENL
     [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "gx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(cg:B->B)((u':B->B)((u:B->B) x))` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "lacom" MATCH_MP_TAC THEN
      EXISTS_TAC `SUC i` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    INST_SUBST_TAC "uu2" [`x:B`] THEN
    USE_THEN "gx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i f:B->B.
        SUC i < n /\ f IN l (SUC i)
        ==> RESTRICTION (group_carrier vs)
              (\x:B. (\x. (j':B->B)((u:B->B) x))
                       (f((\x. (u':B->B)((j:B->B) x)) x))) IN l i`
  (LABEL_TAC "Jbw") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier vs)
        (\x:B. (j':B->B)((u:B->B)((f:B->B)((u':B->B)((j:B->B) x))))) =
      RESTRICTION (group_carrier vs) (\x. j'(f(j x)))`
    SUBST1_TAC THENL
     [ALL_TAC; USE_THEN "bw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `(j:B->B) x IN group_carrier vs /\
      (u':B->B)((j:B->B) x) IN group_carrier vs`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MODULE_CARRIER_TAC; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(f:B->B)((u:B->B)((u':B->B)((j:B->B) x)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "lacom" MATCH_MP_TAC THEN
      EXISTS_TAC `SUC i` THEN ASM_REWRITE_TAC[];
      INST_SUBST_TAC "uu1" [`(j:B->B) x`] THEN REFL_TAC];
    ALL_TAC] THEN
  (* the inverse of J, and the iterates of J *)
  SUBGOAL_THEN
   `!x:B. x IN group_carrier vs
          ==> (\x. (u':B->B)((j:B->B) x))
              ((\x. (j':B->B)((u:B->B) x)) x) = x /\
              (\x. (j':B->B)((u:B->B) x))
              ((\x. (u':B->B)((j:B->B) x)) x) = x`
  (LABEL_TAC "JJ") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(u:B->B) x IN group_carrier vs /\ (j:B->B) x IN group_carrier vs`
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MODULE_CARRIER_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [INST_SUBST_TAC "jj1" [`(u:B->B) x`] THEN
      USE_THEN "uu2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      INST_SUBST_TAC "uu1" [`(j:B->B) x`] THEN
      USE_THEN "jj2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(m:num) x:B.
        x IN group_carrier vs
        ==> ITER m (\x. (u':B->B)((j:B->B) x)) x IN group_carrier vs /\
            ITER m (j:B->B) x IN group_carrier vs`
  (LABEL_TAC "cit") THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`;
                     `\x:B. (u':B->B)((j:B->B) x)`; `m:num`]
        MODULE_ENDOMORPHISM_ITER);
      MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `j:B->B`;
                     `m:num`] MODULE_ENDOMORPHISM_ITER)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B` o d1_endo_carrier) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?p:B->B. p IN la /\
             !x. x IN group_carrier vs
                 ==> ITER n (\x. (u':B->B)((j:B->B) x)) x = p x`
  (X_CHOOSE_THEN `p:B->B`
    (CONJUNCTS_THEN2 (LABEL_TAC "pa") (LABEL_TAC "pn"))) THENL
   [SUBGOAL_THEN
     `!m:num. ?p:B->B.
          p IN la /\
          !x. x IN group_carrier vs
              ==> ITER m (\x. (u':B->B)((j:B->B) x)) x = p(ITER m j x)`
    (MP_TAC o SPEC `n:num`) THENL
     [INDUCT_TAC THENL
       [EXISTS_TAC `RESTRICTION (group_carrier vs) (\x:B. x)` THEN
        ASM_REWRITE_TAC[ITER] THEN SIMP_TAC[RESTRICTION];
        ALL_TAC] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `p:B->B`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
      EXISTS_TAC
       `RESTRICTION (group_carrier vs)
          (\x:B. (u':B->B)
                  (RESTRICTION (group_carrier vs)
                     (\x. (j:B->B)((p:B->B)((j':B->B) x))) x))` THEN
      CONJ_TAC THENL
       [USE_THEN "acomp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN
        USE_THEN "na" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[ITER] THEN
      USE_THEN "cit" (MP_TAC o SPECL [`m:num`; `x:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN `(j:B->B)(ITER m j x) IN group_carrier vs`
      ASSUME_TAC THENL
       [USE_THEN "cj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      INST_SUBST_TAC "ih" [`x:B`] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      INST_SUBST_TAC "jj2" [`ITER m (j:B->B) x`] THEN REFL_TAC;
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:B->B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pm")) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      INST_SUBST_TAC "pm" [`x:B`] THEN AP_TERM_TAC THEN
      USE_THEN "jn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(m:num) h x:B.
        h IN la /\ x IN group_carrier vs
        ==> ITER m (\x. (u':B->B)((j:B->B) x)) (h x) =
            h(ITER m (\x. (u':B->B)((j:B->B) x)) x)`
  (LABEL_TAC "itcom") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN
    POP_ASSUM(LABEL_TAC "ih") THEN REPEAT STRIP_TAC THEN
    USE_THEN "ih" (MP_TAC o SPECL [`h:B->B`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "Jcom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cit" (MP_TAC o SPECL [`m:num`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* the n-th iterate of J is a scalar *)
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`;
    `la UNION UNIONS {(l:num->(B->B)->bool) i | i < n}`;
    `ITER n (\x:B. (u':B->B)((j:B->B) x))`] SCHUR_LEMMA_ENDOMORPHISMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_UNION] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN STRIP_TAC THENL
       [USE_THEN "ahom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "lhom" MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC MODULE_ENDOMORPHISM_ITER THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`f:B->B`; `x:B`] THEN STRIP_TAC THENL
       [USE_THEN "itcom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `module_homomorphism k ((vs,e:A->B->B),(vs,e)) (f:B->B)`
      ASSUME_TAC THENL
       [USE_THEN "lhom" MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(f:B->B) x IN group_carrier vs` ASSUME_TAC THENL
       [MODULE_CARRIER_TAC; ALL_TAC] THEN
      INST_SUBST_TAC "pn" [`(f:B->B) x`] THEN
      INST_SUBST_TAC "pn" [`x:B`] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "lacom" MATCH_MP_TAC THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:A`
   (CONJUNCTS_THEN2 (LABEL_TAC "lamk") (LABEL_TAC "lam"))) THEN
  (* the iterates of the inverse of J undo those of J *)
  SUBGOAL_THEN
   `!(m:num) x:B.
        x IN group_carrier vs
        ==> ITER m (\x. (j':B->B)((u:B->B) x))
              (ITER m (\x. (u':B->B)((j:B->B) x)) x) = x`
  (LABEL_TAC "Jinv") THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ITER]; ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT2 ITER] THEN
    GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 ITER_ALT] THEN
    REWRITE_TAC[] THEN
    USE_THEN "cit" (MP_TAC o SPECL [`m:num`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(j:B->B)(ITER m (\x. (u':B->B)((j:B->B) x)) x) IN group_carrier vs`
    ASSUME_TAC THENL
     [USE_THEN "cj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    INST_SUBST_TAC "uu1"
     [`(j:B->B)(ITER m (\x. (u':B->B)((j:B->B) x)) x)`] THEN
    INST_SUBST_TAC "jj2" [`ITER m (\x. (u':B->B)((j:B->B) x)) (x:B)`] THEN
    USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the trace of the cyclic permutation J *)
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `l:num->(B->B)->bool`; `n:num`;
    `la:(B->B)->bool`; `\x:B. (u':B->B)((j:B->B) x)`;
    `\x:B. (j':B->B)((u:B->B) x)`; `lam:A`]
   MODULE_TRACE_CYCLIC_PERMUTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` (X_CHOOSE_THEN `dg:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "c0k") (CONJUNCTS_THEN2 (LABEL_TAC "c0n")
     (CONJUNCTS_THEN2 (LABEL_TAC "dg0")
       (MP_TAC o SPEC `RESTRICTION (group_carrier vs) (\x:B. x)`)))))) THEN
  ANTS_TAC THENL
   [USE_THEN "lid" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
  REWRITE_TAC[MODULE_TRACE_RESTRICTION] THEN
  SUBGOAL_THEN
   `module_trace k (vs,e:A->B->B)
      (\x:B. (u':B->B)((j:B->B)(RESTRICTION (group_carrier vs) (\x. x) x))) =
    module_trace k (vs,e) (\x. u'(j x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN SIMP_TAC[FST; RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(vs:B group,e:A->B->B)`; `b:B->bool`]
    MODULE_TRACE_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "tr") THEN
  USE_THEN "fld" (ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~trivial_group (vs:B group)` (LABEL_TAC "nt") THENL
   [USE_THEN "irr" (MP_TAC o GEN_REWRITE_RULE I [irreducible_endomorphisms])
    THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k (CARD(b:B->bool)) = ring_0 k:A)`
  (LABEL_TAC "dim") THENL
   [USE_THEN "char" (fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
      MODULE_BASIS_EMPTY) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c0:A = ring_0 k)` (LABEL_TAC "c00") THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `lam:A = ring_0 k` ASSUME_TAC THENL
     [REMOVE_THEN "c0n" (SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[RING_POW_ZERO];
      ALL_TAC] THEN
    USE_THEN "nt" MP_TAC THEN
    REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "Jinv" (MP_TAC o SPECL [`n:num`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    INST_SUBST_TAC "lam" [`x:B`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mod" (fun th ->
      MP_TAC(SPEC `x:B` (MATCH_MP MODULE_0_SMUL th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`;
                   `\x:B. (j':B->B)((u:B->B) x)`; `n:num`]
      MODULE_ENDOMORPHISM_ITER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  EXISTS_TAC `u':B->B` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "tr" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM] THEN
  GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM]);;

(* ========================================================================= *)
(* The operator conv_op k f: linearity in the function v and in the kernel   *)
(* f, and the values of f and v that it reads (those on GL2 of the adeles).  *)
(* ========================================================================= *)

let D1_CONV_INTEGRABLE = prove
 (`!(G:A group) top m (f:A->complex) (v:A->complex) cpt x.
     haar_measure G top m /\
     continuous_map (top,euclidean) f /\
     compact_in top cpt /\
     (!z. z IN group_carrier G /\ ~(z IN cpt) ==> f z = Cx(&0)) /\
     continuous_map (top,euclidean) v /\
     x IN group_carrier G
     ==> measure_integrable m (\y. v(group_mul G x y) * f y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o
    MATCH_MP HAAR_MEASURE_CONVOLUTION_INTEGRAND));;

let D1_CONV_OP_ADD = prove
 (`!(k:A ring)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (u:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (w:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
     number_field k /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       f /\
     (?cpt. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              cpt /\
            !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       u /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       w
     ==> conv_op k f (\x. u x + w x) =
         (\x. conv_op k f u x + conv_op k f w x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN
      `cpt:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
      STRIP_ASSUME_TAC) STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  REWRITE_TAC[FUN_EQ_THM; conv_op] THEN
  X_GEN_TAC `gx:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN
  REWRITE_TAC[right_convolution; COMPLEX_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_ADD]
   `measure_integrable m (f:A->complex) /\ measure_integrable m h
    ==> measure_integral m (\x. f x + h x) =
        measure_integral m f + measure_integral m h`) THEN
  CONJ_TAC THEN MATCH_MP_TAC D1_CONV_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `cpt:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
  ASM_SIMP_TAC[]);;

let D1_CONV_OP_CMUL = prove
 (`!(k:A ring) f u c.
     conv_op k f (\x. c * u x) = (\x. c * conv_op k f u x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; conv_op] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[right_convolution; GSYM COMPLEX_MUL_ASSOC;
              MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

let D1_CONV_OP_LMUL = prove
 (`!(k:A ring) f u c.
     conv_op k (\x. c * f x) u = (\x. c * conv_op k f u x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; conv_op] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[right_convolution] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV)
   [COMPLEX_RING `(a:complex) * c * b = c * a * b`] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

let D1_CONV_OP_EQ_ON = prove
 (`!(k:A ring) f f' v.
     number_field k /\
     (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
           ==> f gx = f' gx)
     ==> conv_op k f v = conv_op k f' v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  REWRITE_TAC[FUN_EQ_THM; conv_op] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[right_convolution] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_SIMP_TAC[]);;

let D1_CONV_OP_EQ_ON_ARG = prove
 (`!(k:A ring) f v v'.
     number_field k /\
     (!gx. gx IN group_carrier(general_linear_group(adele_ring k))
           ==> v gx = v' gx)
     ==> conv_op k f v = conv_op k f v'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  REWRITE_TAC[FUN_EQ_THM; conv_op] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[right_convolution] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Members of a class space: continuous, 0 off GL2 of the adeles, functions  *)
(* with the central character of the space; the class space as a module.     *)
(* ------------------------------------------------------------------------- *)

let D1_CLASS_MEMBER_FACTS = prove
 (`!(k:A ring) s0 xc U s chis tb v.
     v IN cbd_class_space k s0 xc U s chis tb
     ==> (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k)))
               ==> v gx = Cx(&0)) /\
         continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) v /\
         is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc v`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_class_space; IN_ELIM_THM;
              production_pins_of; isotypic_cusp_form_at; adelic_cusp_form;
              automorphic_function; is_ls_xi_function] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The one-field statements of other files at the type of the upper field.   *)
(* ========================================================================= *)

let D1_GPS_FINDIM_B = INST_TYPE [`:B`,`:A`] GPS_FINDIM;;
let D1_GPS_CLASS_SUBSPACE_B = INST_TYPE [`:B`,`:A`] GPS_CLASS_SUBSPACE;;
let D1_STF_STABLE_B = INST_TYPE [`:B`,`:A`] STF_STABLE;;
let D1_STF_CONVOLUTION_B = INST_TYPE [`:B`,`:A`] STF_CONVOLUTION;;
let D1_STF_CONV_PURE_B = INST_TYPE [`:B`,`:A`] STF_CONV_PURE;;

(* ========================================================================= *)
(* D12_TWISTED_OP_CUT, D12_CLASS_SPACE_SPAN_FINITE.                          *)
(* ========================================================================= *)

let D12_TWISTED_OP_CUT = prove
 (`!(l:B ring) (ti:B->B) ph v.
   number_field l
   ==> twisted_conv_op l ti ph v =
       conv_op l ph
         (\y. if y IN group_carrier(general_linear_group(adele_ring l)) then
           v(sigma_adelic_act l ti y) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[twisted_conv_op; sigma_section_act_on] THEN
  MATCH_MP_TAC D1_CONV_OP_EQ_ON_ARG THEN ASM_SIMP_TAC[]);;

let D12_CLASS_SPACE_SPAN_FINITE = prove
 (`!(l:B ring) alphal betal s0l xil md Ul sl tbl.
   number_field l /\ is_slab_fundamental_domain l alphal betal s0l /\
   hecke_character l xil /\ has_modulus l xil md /\ cbd_level l sl Ul /\
   cbd_table_spherical l (cbd_ktypes l) tbl
   ==> (?bs. FINITE bs /\
             module_basis complex_ring
               (submodule_generated complex_ring
                  (product_module
                    (:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(
                    num->B->bool)->bool))^2^2) (\i. ring_module complex_ring))
                  (cbd_class_space l s0l xil Ul sl (cbd_ktypes l) tbl))
               bs) /\
       (!f v. cbd_test_fn l (cbd_ktypes l) Ul sl f /\
              v IN cbd_class_space l s0l xil Ul sl (cbd_ktypes l) tbl
              ==> conv_op l f v IN
                  cbd_class_space l s0l xil Ul sl (cbd_ktypes l) tbl)`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_table_spherical] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN MP_TAC (last cs)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:((B->complex)->complex)^2^2->complex`
   (CONJUNCTS_THEN2
     (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[cbd_arch_accepted; IN_ELIM_THM])
     ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC D1_GPS_FINDIM_B THEN
    MAP_EVERY EXISTS_TAC
     [`alphal:real`; `betal:real`; `md:real`;
      `fa:((B->complex)->complex)^2^2->complex`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC D1_STF_STABLE_B THEN
    MAP_EVERY EXISTS_TAC
     [`alphal:real`; `betal:real`; `md:real`; `sl:(B->bool)->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* D12_D1_TWIST_OPERATOR: the cut-off twist by the inverse of the generator  *)
(* is stable linear on a stable set of functions that vanish off GL2 of the  *)
(* adeles, and its power of exponent the degree is the identity there.       *)
(* ========================================================================= *)

(* The iterates of an element of the Galois group act on GL2 of the adeles   *)
(* as the iterates of its action.                                            *)

let D1_SIGMA_ADELIC_ACT_ITER = prove
 (`!(k:A ring) (l:B ring) h t (m:num) gx.
     number_field l /\ t IN group_carrier(galois_group (k,l) h) /\
     (!x. x IN group_carrier(general_linear_group(adele_ring l))
          ==> sigma_adelic_act l t x IN
              group_carrier(general_linear_group(adele_ring l))) /\
     gx IN group_carrier(general_linear_group(adele_ring l))
     ==> ITER m (sigma_adelic_act l t) gx IN
         group_carrier(general_linear_group(adele_ring l)) /\
         ITER m (sigma_adelic_act l t) gx = sigma_adelic_act l (ITER m t) gx`,
  REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ] THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  SUBGOAL_THEN
   `!m:num. ring_automorphism l (ITER m (t:B->B))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC GALOIS_GROUP_RING_AUTOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN
    MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `t:B->B`; `m:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_POW];
    ALL_TAC] THEN
  INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THENL
   [ASM_REWRITE_TAC[ITER; ITER_POINTLESS] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SIGMA_ADELIC_ACT_ONE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `gx:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ITER] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ITER_POINTLESS] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SIGMA_ADELIC_ACT_MUL THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
  REWRITE_TAC[num_CONV `1`; ITER_POINTLESS; I_O_ID]);;

(* The n-th iterate of an element of the Galois group of a Galois extension  *)
(* of number fields of degree n is the identity.                             *)

let D1_GALOIS_ITER_DEGREE = prove
 (`!(k:A ring) (l:B ring) h t.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ t IN group_carrier(galois_group (k,l) h)
     ==> ITER (extension_degree (k,l) h) t = I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `finite_extension(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `t:B->B`]
    GROUP_POW_GROUP_ORDER) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GALOIS_GROUP_POW;
               CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]);;

let D12_D1_TWIST_OPERATOR = prove
 (`!(k:A ring) (l:B ring) h sg W.
   cbd_cyclic_extension (k,l) h sg /\
   (!v gx. v IN W /\
           ~(gx IN group_carrier(general_linear_group(adele_ring l)))
           ==> v gx = Cx(&0)) /\
   cbd_sigma_stable l (group_inv (galois_group (k,l) h) sg) W
   ==> is_stable_linear_on W
         (\v gx. if gx IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l
                          (group_inv (galois_group (k,l) h) sg) gx)
                 else Cx(&0)) /\
       (!v. v IN W
            ==> ITER (extension_degree (k,l) h)
                  (\v gx. if gx IN
                             group_carrier(general_linear_group(adele_ring l))
                          then v(sigma_adelic_act l
                                   (group_inv (galois_group (k,l) h) sg) gx)
                          else Cx(&0)) v = v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") (CONJUNCTS_THEN2
   (LABEL_TAC "off") (LABEL_TAC "stab"))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  ABBREV_TAC `ti:B->B = group_inv (galois_group (k:A ring,l:B ring) h) sg` THEN
  SUBGOAL_THEN
   `(ti:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ti" THEN MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(adele_ring (l:B ring)))
        ==> sigma_adelic_act l (ti:B->B) x IN
            group_carrier(general_linear_group(adele_ring l))`
  (LABEL_TAC "act") THENL
   [D1_X_GEN_TAC "x" THEN DISCH_TAC THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "k"; v "l"; v "h"; v "sg"; v "x"; v "x";
                     `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION)) THEN
    ASM_REWRITE_TAC[RING_UNIT_1] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `tw = \v gx. if gx IN group_carrier(general_linear_group
                                        (adele_ring (l:B ring)))
                then v(sigma_adelic_act l (ti:B->B) gx) else Cx(&0)` THEN
  SUBGOAL_THEN
   `!v gx. tw v gx =
           if gx IN group_carrier(general_linear_group(adele_ring (l:B ring)))
           then v(sigma_adelic_act l (ti:B->B) gx) else Cx(&0)`
  (LABEL_TAC "twd") THENL
   [EXPAND_TAC "tw" THEN REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[is_stable_linear_on] THEN REPEAT CONJ_TAC THENL
     [D1_X_GEN_TAC "v" THEN DISCH_TAC THEN
      W(fun gl -> USE_THEN "stab" (MP_TAC o SPEC (d1_fv gl "v") o
                                   REWRITE_RULE[cbd_sigma_stable])) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_ADD_LID];
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(m:num)
     (v:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex) gx.
        gx IN group_carrier(general_linear_group(adele_ring (l:B ring)))
        ==> ITER m tw v gx = v(ITER m (sigma_adelic_act l (ti:B->B)) gx)`
  (LABEL_TAC "it") THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ITER]; ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "ih") THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [CONJUNCT2 ITER_ALT] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [CONJUNCT2 ITER] THEN
    W(fun (asl,w) -> USE_THEN "ih"
       (MP_TAC o SPECL [rand(rator(lhand w)); rand(lhand w)])) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "twd" (fun th -> REWRITE_TAC[th]) THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "k"; v "l"; v "h"; v "ti"; v "m"; v "gx"]
        D1_SIGMA_ADELIC_ACT_ITER)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]);
    ALL_TAC] THEN
  D1_X_GEN_TAC "v" THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  D1_X_GEN_TAC "gx" THEN
  ASM_CASES_TAC
   `(gx:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring)))` THENL
   [W(fun gl -> let v = d1_fv gl in
      INST_SUBST_TAC "it" [`extension_degree (k:A ring,l:B ring) h`;
                           v "v"; v "gx"]) THEN
    AP_TERM_TAC THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "k"; v "l"; v "h"; v "ti";
                     `extension_degree (k:A ring,l:B ring) h`; v "gx"]
        D1_SIGMA_ADELIC_ACT_ITER)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ti:B->B`]
      D1_GALOIS_ITER_DEGREE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SIGMA_ADELIC_ACT_ONE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(m:num)
     (v:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex).
        v gx = Cx(&0) ==> ITER m tw v gx = Cx(&0)`
  (LABEL_TAC "zero") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  W(fun gl -> let v = d1_fv gl in
    USE_THEN "off" (MP_TAC o SPECL [v "v"; v "gx"])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "zero" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Two functions with unit factorizations over the same primes, with the     *)
(* same archimedean factor and with components that agree on GL2 of the      *)
(* completions, agree on GL2 of the adeles (so their operators are equal).   *)
(* ========================================================================= *)

let D1_UNIT_FACT_EQ = prove
 (`!(k:A ring) s1 f f' fa ffn ffn' fs fs'.
     FINITE s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     is_unit_factorization k s1 f fa ffn fs /\
     is_unit_factorization k s1 f' fa ffn' fs' /\
     (!p x. p IN s1 /\
            x IN group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p)))
            ==> fs p x = fs' p x)
     ==> !gx. gx IN group_carrier(general_linear_group(adele_ring k))
              ==> f gx = f' gx`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN LABEL_TAC "pr" (el 1 cs) THEN
    LABEL_TAC "a1" (el 5 cs) THEN LABEL_TAC "a2" (el 6 cs) THEN
    LABEL_TAC "a3" (el 7 cs) THEN LABEL_TAC "b1" (el 11 cs) THEN
    LABEL_TAC "b2" (el 12 cs) THEN LABEL_TAC "b3" (el 13 cs) THEN
    LABEL_TAC "agr" (el 14 cs)) THEN
  SUBGOAL_THEN
   `!b. b IN group_carrier
              (general_linear_group
                (finite_adele_ring(ring_of_integers (k:A ring))))
        ==> (ffn:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2
                 ->complex) b = ffn' b`
  (LABEL_TAC "fin") THENL
   [D1_X_GEN_TAC "b" THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `!p. prime_ideal (ring_of_integers (k:A ring)) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
          ==> (lambda i j.
                 ((b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                  $i$j) p) IN local_integral_set k p`
    THENL
     [W(fun gl -> USE_THEN "a1" (MP_TAC o SPEC (d1_fv gl "b"))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      W(fun gl -> USE_THEN "b1" (MP_TAC o SPEC (d1_fv gl "b"))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "agr" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STF_COMPONENT_CLAUSES) THEN
      ANTS_TAC THENL
       [USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[RING_OF_INTEGERS]];
        ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
      REWRITE_TAC[NOT_IMP; GSYM CONJ_ASSOC] THEN DISCH_TAC THEN
      W(fun gl -> USE_THEN "a2" (MP_TAC o SPEC (d1_fv gl "b"))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      W(fun gl -> USE_THEN "b2" (MP_TAC o SPEC (d1_fv gl "b"))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REFL_TAC];
    ALL_TAC] THEN
  D1_X_GEN_TAC "gx" THEN DISCH_TAC THEN
  W(fun gl -> USE_THEN "a3" (MP_TAC o SPEC (d1_fv gl "gx"))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  W(fun gl -> USE_THEN "b3" (MP_TAC o SPEC (d1_fv gl "gx"))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN USE_THEN "fin" MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM ring_matrix_map] THEN ASM_SIMP_TAC[STF_FRAME_CLAUSES]);;

(* ========================================================================= *)
(* 4. Convolution with the indicator of a subgroup of finite Haar measure,   *)
(* on either side, multiplies an invariant function by the measure of the    *)
(* subgroup.                                                                 *)
(* ========================================================================= *)

let HAAR_MEASURE_CONVOLUTION_UNIT_LEFT = prove
 (`!(G:A group) top m u (f:A->complex) x.
     haar_measure G top m /\ u subgroup_of G /\ u IN measure_finite m /\
     (!y z. y IN u /\ z IN group_carrier G ==> f(group_mul G y z) = f z) /\
     x IN group_carrier G
     ==> measure_integral m
           (\y. (if y IN u then Cx(&1) else Cx(&0)) *
                f(group_mul G (group_inv G y) x)) =
         Cx(measure_value m u) * f x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP HAAR_MEASURE_CARRIER_BOREL_COMPACT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  TRANS_TAC EQ_TRANS
   `measure_integral m (\y:A. if y IN u then (f:A->complex) x else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0; COMPLEX_MUL_LID] THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[MEASURE_INTEGRAL_INDICATOR_CONST; COMPLEX_CMUL]]);;

let HAAR_MEASURE_CONVOLUTION_UNIT_RIGHT = prove
 (`!(G:A group) top m u (f:A->complex) x.
     haar_measure G top m /\ u subgroup_of G /\ u IN measure_finite m /\
     (!y z. y IN u /\ z IN group_carrier G ==> f(group_mul G z y) = f z) /\
     x IN group_carrier G
     ==> measure_integral m
           (\y. f y *
                (if group_mul G (group_inv G y) x IN u
                 then Cx(&1) else Cx(&0))) =
         Cx(measure_value m u) * f x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP HAAR_MEASURE_CARRIER_BOREL_COMPACT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`;
    `\y:A. (f:A->complex) y *
           (if group_mul G (group_inv G y) x IN u then Cx(&1) else Cx(&0))`;
    `x:A`] STF_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `measure_integral m (\y:A. if y IN u then (f:A->complex) x else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[STF_GROUP_INV_MUL_MUL] THEN
    SUBGOAL_THEN `group_inv G (y:A) IN u <=> y IN u` SUBST1_TAC THENL
     [EQ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN `y = group_inv G (group_inv G (y:A))` SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SIMP_TAC[]];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0; COMPLEX_MUL_RID] THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[MEASURE_INTEGRAL_INDICATOR_CONST; COMPLEX_CMUL]]);;

(* The convolution of a left invariant with a right invariant function is    *)
(* invariant on both sides; a double translate by a subgroup lies in the     *)
(* subgroup iff the element does.                                            *)

let HAAR_MEASURE_CONVOLUTION_BI_INVARIANT =
  let g1 = GROUP_RULE
   `!G (w:A) x y z.
        w IN group_carrier G /\ x IN group_carrier G /\
        y IN group_carrier G /\ z IN group_carrier G
        ==> group_mul G (group_inv G w) (group_mul G y (group_mul G x z)) =
            group_mul G (group_mul G (group_inv G w) (group_mul G y x)) z`
  and g2 = GROUP_RULE
   `!G (w:A) x y.
        w IN group_carrier G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_inv G (group_mul G y w)) (group_mul G y x) =
            group_mul G (group_inv G w) x` in
  prove
   (`!(G:A group) top m u (f1:A->complex) (f2:A->complex) x y z.
       haar_measure G top m /\ u subgroup_of G /\
       (!a b. a IN u /\ b IN group_carrier G
              ==> f1(group_mul G a b) = f1 b) /\
       (!a b. a IN u /\ b IN group_carrier G
              ==> f2(group_mul G b a) = f2 b) /\
       x IN group_carrier G /\ y IN u /\ z IN u
       ==> measure_integral m
             (\w. f1 w *
                  f2(group_mul G (group_inv G w)
                       (group_mul G y (group_mul G x z)))) =
           measure_integral m
             (\w. f1 w * f2(group_mul G (group_inv G w) x))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "l") (CONJUNCTS_THEN2 (LABEL_TAC "r")
       STRIP_ASSUME_TAC)))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP HAAR_MEASURE_CARRIER_BOREL_COMPACT) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G /\ z IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `measure_integral m
        (\w:A. (f1:A->complex) w *
               f2(group_mul G (group_inv G w) (group_mul G y x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[g1] THEN USE_THEN "r" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`;
      `\w:A. (f1:A->complex) w *
             f2(group_mul G (group_inv G w) (group_mul G y x))`;
      `y:A`] STF_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:A` THEN DISCH_TAC THEN BINOP_TAC THENL
     [USE_THEN "l" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      AP_TERM_TAC THEN ASM_SIMP_TAC[g2]]);;

let IN_SUBGROUP_DOUBLE_TRANSLATE =
  let g3 = GROUP_RULE
   `!G (x:A) y z.
        x IN group_carrier G /\ y IN group_carrier G /\ z IN group_carrier G
        ==> group_mul G (group_inv G y)
              (group_mul G (group_mul G y (group_mul G x z)) (group_inv G z)) =
            x` in
  prove
   (`!(G:A group) u x y z.
       u subgroup_of G /\ x IN group_carrier G /\ y IN u /\ z IN u
       ==> (group_mul G y (group_mul G x z) IN u <=> x IN u)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G /\ z IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `z:A`] g3) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The local group IMAGE (local_at k p) U of a level at a prime p of its bad *)
(* set, its indicator, and local convolutions with it.                       *)
(* ========================================================================= *)

let D1_LOCAL_FACTS = prove
 (`!(k:A ring) s U p.
     number_field k /\ cbd_level k s U /\ p IN s
     ==> prime_ideal (ring_of_integers k) p /\
         ~(p = {ring_0(ring_of_integers k)}) /\
         haar_measure
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
           (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p))
           (local_haar k p) /\
         compact_in
           (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p))
           (IMAGE (local_at k p) U) /\
         open_in
           (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p))
           (IMAGE (local_at k p) U) /\
         IMAGE (local_at k p) U subgroup_of
         general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p)) /\
         IMAGE (local_at k p) U IN measure_finite (local_haar k p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
                 `U:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                    ->bool`; `p:A->bool`] STF_LEVEL_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
                 `U:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                    ->bool`; `p:A->bool`]
    STF_LEVEL_LOCAL_IMAGE_COMPACT_OPEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STF_LEVEL_LOCAL_IMAGE_SUBGROUP THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP HAAR_MEASURE_CARRIER_BOREL_COMPACT) THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[]]);;

let IS_LOCAL_TEST_FN_CMUL = prove
 (`!(k:A ring) p fv a.
     is_local_test_fn k p fv ==> is_local_test_fn k p (\x. a * fv x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lc")
   (X_CHOOSE_THEN
     `c0:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
     STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [D1_X_GEN_TAC "y" THEN DISCH_TAC THEN
    W(fun gl -> USE_THEN "lc" (MP_TAC o SPEC (d1_fv gl "y"))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `c0:((num->A->bool)#(num->A->bool)->bool)^2^2->bool` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

let D1_LEVEL_UNIT_COMPONENT = prove
 (`!(k:A ring) s U p.
     number_field k /\ cbd_level k s U /\ p IN s
     ==> is_local_test_fn k p
           (\x. if x IN IMAGE (local_at k p) U then Cx(&1) else Cx(&0)) /\
         (!x y z.
            x IN group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p))) /\
            y IN IMAGE (local_at k p) U /\ z IN IMAGE (local_at k p) U
            ==> (if group_mul
                      (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p))) y
                      (group_mul
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) p)))
                        x z) IN IMAGE (local_at k p) U
                 then Cx(&1) else Cx(&0)) =
                (if x IN IMAGE (local_at k p) U then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP D1_LOCAL_FACTS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STF_LOCAL_INDICATOR_TEST_FN THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_DOUBLE_TRANSLATE]]);;

let D1_LOCAL_CONV_UNIT = prove
 (`!(k:A ring) s U p fx.
     number_field k /\ cbd_level k s U /\ p IN s /\
     (!x y z.
        x IN group_carrier
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) p))) /\
        y IN IMAGE (local_at k p) U /\ z IN IMAGE (local_at k p) U
        ==> fx(group_mul
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p))) y
                (group_mul
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p)))
                  x z)) = fx x)
     ==> !x. x IN group_carrier
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p)))
             ==> cbd_local_convolution k p
                   (\x. if x IN IMAGE (local_at k p) U
                        then Cx(&1) else Cx(&0)) fx x =
                 Cx(measure_value (local_haar k p)
                      (IMAGE (local_at k p) U)) * fx x /\
                 cbd_local_convolution k p fx
                   (\x. if x IN IMAGE (local_at k p) U
                        then Cx(&1) else Cx(&0)) x =
                 Cx(measure_value (local_haar k p)
                      (IMAGE (local_at k p) U)) * fx x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC cs THEN
    STRIP_ASSUME_TAC(MATCH_MP D1_LOCAL_FACTS
      (CONJ (el 0 cs) (CONJ (el 1 cs) (el 2 cs))))) THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL [v "k"; v "s"; v "U"; v "p"; v "fx"]
      STF_LOCAL_INVARIANT_SIDES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "li") (LABEL_TAC "ri")) THEN
  D1_X_GEN_TAC "x" THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[cbd_local_convolution] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_CONVOLUTION_UNIT_LEFT;
    MATCH_MP_TAC HAAR_MEASURE_CONVOLUTION_UNIT_RIGHT] THEN
  EXISTS_TAC
   `general_linear_topology
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
      (adic_completion_field_topology (ring_of_integers k) p)
    :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology` THEN
  ASM_SIMP_TAC[]);;

let D1_LOCAL_CONV_BI_INVARIANT = prove
 (`!(k:A ring) s U p fx fy.
     number_field k /\ cbd_level k s U /\ p IN s /\
     (!x y z.
        x IN group_carrier
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) p))) /\
        y IN IMAGE (local_at k p) U /\ z IN IMAGE (local_at k p) U
        ==> fx(group_mul
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p))) y
                (group_mul
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p)))
                  x z)) = fx x) /\
     (!x y z.
        x IN group_carrier
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) p))) /\
        y IN IMAGE (local_at k p) U /\ z IN IMAGE (local_at k p) U
        ==> fy(group_mul
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p))) y
                (group_mul
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p)))
                  x z)) = fy x)
     ==> !x y z.
           x IN group_carrier
                 (general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p))) /\
           y IN IMAGE (local_at k p) U /\ z IN IMAGE (local_at k p) U
           ==> cbd_local_convolution k p fx fy
                 (group_mul
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p))) y
                   (group_mul
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) p)))
                     x z)) =
               cbd_local_convolution k p fx fy x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC cs THEN
    STRIP_ASSUME_TAC(MATCH_MP D1_LOCAL_FACTS
      (CONJ (el 0 cs) (CONJ (el 1 cs) (el 2 cs))))) THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL [v "k"; v "s"; v "U"; v "p"; v "fx"]
      STF_LOCAL_INVARIANT_SIDES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "li" o CONJUNCT1) THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL [v "k"; v "s"; v "U"; v "p"; v "fy"]
      STF_LOCAL_INVARIANT_SIDES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ri" o CONJUNCT2) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `(y:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
    group_carrier
          (general_linear_group
            (fraction_ring
              (adic_completion_ring (ring_of_integers (k:A ring)) p))) /\
    (z:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
    group_carrier
          (general_linear_group
            (fraction_ring
              (adic_completion_ring (ring_of_integers (k:A ring)) p)))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[cbd_local_convolution] THEN ASM_SIMP_TAC[GROUP_MUL] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC HAAR_MEASURE_CONVOLUTION_BI_INVARIANT THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_topology
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
      (adic_completion_field_topology (ring_of_integers k) p)
    :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
    `IMAGE (local_at (k:A ring) p)
           (U:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
              ->bool)`] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Operators of pure tensors on a class space: the level unit acts by a      *)
(* scalar; composition is convolution; convolutions of pure tensors with the *)
(* same archimedean factors and equal local convolutions are equal.          *)
(* ========================================================================= *)

let D1_CLASS_MEMBER_INVARIANT = prove
 (`!(k:A ring) s0 xc U s chis tb v.
     v IN cbd_class_space k s0 xc U s chis tb
     ==> !y x. y IN group_carrier(general_linear_group(adele_ring k)) /\
               x IN U
               ==> v(ring_matrix_mul (adele_ring k) y x) = v y`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_class_space; IN_ELIM_THM;
              production_pins_of; isotypic_cusp_form_at] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let D1_CLASS_LEVEL_UNIT = prove
 (`!(l:B ring) sl Ul.
     number_field l /\ cbd_level l sl Ul
     ==> ?c. &0 < c /\
             !s0 xc s ev chi chv pa v.
                pa IN cbd_arch_algebra l (cbd_ktypes l) /\
                v IN cbd_class_space l s0 xc Ul s (cbd_ktypes l) (ev,chi,chv)
                ==> conv_op l (cbd_level_unit l Ul pa) v =
                    (\gx. Cx c * chv pa * v gx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP STF_LEVEL_UNIT) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lu")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP D1_CLASS_MEMBER_INVARIANT) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN D1_X_GEN_TAC "gx" THEN
  ASM_CASES_TAC
   `(gx:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring)))`
  THENL
   [W(fun gl -> let v = d1_fv gl in
      USE_THEN "lu" (MP_TAC o SPECL [v "pa"; v "v"; v "gx"])) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[conv_op; COMPLEX_MUL_RZERO]]);;

let D1_CLASS_CONV_PRODUCT = prove
 (`!(l:B ring) xc sl Ul f1 f2 s0 U' s chis tb v.
     number_field l /\ hecke_character l xc /\ cbd_level l sl Ul /\
     cbd_test_fn l (cbd_ktypes l) Ul sl f1 /\
     cbd_test_fn l (cbd_ktypes l) Ul sl f2 /\
     v IN cbd_class_space l s0 xc U' s chis tb
     ==> conv_op l f1 (conv_op l f2 v) =
         conv_op l (cbd_convolution l f1 f2) v`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP D1_CLASS_MEMBER_FACTS) THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(SPECL [v "l"; v "xc"; v "Ul"; v "sl"; v "f1"; v "f2"]
      D1_STF_CONVOLUTION_B)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

let D1_TENSOR_CONVOLUTION_EQ = prove
 (`!(l:B ring) s p1 p2 p3 p4 a1 a2 n1 n2 n3 n4 c1 c2 c3 c4.
     number_field l /\ FINITE s /\
     (!q. q IN s
          ==> prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})) /\
     is_unit_factorization l s p1 a1 n1 c1 /\
     is_unit_factorization l s p2 a2 n2 c2 /\
     is_unit_factorization l s p3 a1 n3 c3 /\
     is_unit_factorization l s p4 a2 n4 c4 /\
     (!q x. q IN s /\
            x IN group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers l) q)))
            ==> cbd_local_convolution l q (c1 q) (c2 q) x =
                cbd_local_convolution l q (c3 q) (c4 q) x)
     ==> !gx. gx IN group_carrier(general_linear_group(adele_ring l))
              ==> cbd_convolution l p1 p2 gx = cbd_convolution l p3 p4 gx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP D1_STF_CONV_PURE_B) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cp"))) THEN
  W(fun gl -> let v = d1_fv gl in
    USE_THEN "cp" (MP_TAC o SPECL
      [v "s"; v "p1"; v "a1"; v "n1"; v "c1";
       v "p2"; v "a2"; v "n2"; v "c2"])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `m1:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`) THEN
  W(fun gl -> let v = d1_fv gl in
    USE_THEN "cp" (MP_TAC o SPECL
      [v "s"; v "p3"; v "a1"; v "n3"; v "c3";
       v "p4"; v "a2"; v "n4"; v "c4"])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `m2:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`) THEN
  MATCH_MP_TAC D1_UNIT_FACT_EQ THEN
  W(fun gl -> let v = d1_fv gl in
    MAP_EVERY EXISTS_TAC
     [v "s";
      `\x. Cx c * cbd_arch_convolution (l:B ring) a1 a2 x`;
      v "m1"; v "m2";
      `\q. cbd_local_convolution (l:B ring) q (c1 q) (c2 q)`;
      `\q. cbd_local_convolution (l:B ring) q (c3 q) (c4 q)`]) THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* The product rule: if r (times the level unit) and p1, p2 have equal local *)
(* convolutions, then R(p1) o R(p2) = c * chv pa * R(r) on the class space.  *)

let D1_TENSOR_PRODUCT = prove
 (`!(l:B ring) xc sl Ul.
     number_field l /\ hecke_character l xc /\ cbd_level l sl Ul
     ==> ?c. &0 < c /\
             (!pa s0 ev chi chv v.
                pa IN cbd_arch_algebra l (cbd_ktypes l) /\
                v IN cbd_class_space l s0 xc Ul sl (cbd_ktypes l)
                       (ev,chi,chv)
                ==> conv_op l (cbd_level_unit l Ul pa) v =
                    (\gx. Cx c * chv pa * v gx)) /\
             !pa p1 p2 n1 n2 c1 c2 r nr cr s0 ev chi chv v.
                pa IN cbd_arch_algebra l (cbd_ktypes l) /\
                cbd_pure_test_fn l (cbd_ktypes l) Ul sl p1 /\
                is_unit_factorization l sl p1 pa n1 c1 /\
                cbd_pure_test_fn l (cbd_ktypes l) Ul sl p2 /\
                is_unit_factorization l sl p2 pa n2 c2 /\
                cbd_pure_test_fn l (cbd_ktypes l) Ul sl r /\
                is_unit_factorization l sl r pa nr cr /\
                (!q x. q IN sl /\
                       x IN group_carrier
                             (general_linear_group
                               (fraction_ring
                                 (adic_completion_ring
                                   (ring_of_integers l) q)))
                       ==> cbd_local_convolution l q (cr q)
                             (\x. if x IN IMAGE (local_at l q) Ul
                                  then Cx(&1) else Cx(&0)) x =
                           cbd_local_convolution l q (c1 q) (c2 q) x) /\
                v IN cbd_class_space l s0 xc Ul sl (cbd_ktypes l)
                       (ev,chi,chv)
                ==> conv_op l p1 (conv_op l p2 v) =
                    (\gx. Cx c * chv pa * conv_op l r v gx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `sl:(B->bool)->bool`;
                 `Ul:(((B->complex)->complex)#
                      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                     ->bool`] D1_CLASS_LEVEL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lu")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast (butlast cs)) THEN
    LABEL_TAC "cmp" (el 7 cs) THEN ASSUME_TAC (el 8 cs)) THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "pa"] STF_LEVEL_UNIT_PURE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC
   `n0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`)) THEN
  SUBGOAL_THEN
   `FINITE (sl:(B->bool)->bool) /\
    !q. q IN sl
        ==> prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l})`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `cbd_level (l:B ring) sl
        (Ul:(((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool)` THEN
    REWRITE_TAC[cbd_level] THEN SIMP_TAC[];
    ALL_TAC] THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(SPECL
     [v "l"; v "xc"; v "sl"; v "Ul"; v "p1"; v "p2"; v "s0"; v "Ul";
      v "sl"; `cbd_ktypes (l:B ring)`;
      mk_pair(v "ev",mk_pair(v "chi",v "chv")); v "v"]
     D1_CLASS_CONV_PRODUCT)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[STF_PURE_IMP_TEST_FN]; DISCH_THEN SUBST1_TAC] THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(SPECL
     [v "l"; v "xc"; v "sl"; v "Ul"; v "r";
      `cbd_level_unit (l:B ring) Ul pa`; v "s0"; v "Ul";
      v "sl"; `cbd_ktypes (l:B ring)`;
      mk_pair(v "ev",mk_pair(v "chi",v "chv")); v "v"]
     D1_CLASS_CONV_PRODUCT)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[STF_PURE_IMP_TEST_FN]; ALL_TAC] THEN
  W(fun gl -> let v = d1_fv gl in
    USE_THEN "lu" (MP_TAC o SPECL
     [v "s0"; v "xc"; v "sl"; v "ev"; v "chi"; v "chv"; v "pa"; v "v"])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; D1_CONV_OP_CMUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC D1_CONV_OP_EQ_ON THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC D1_TENSOR_CONVOLUTION_EQ THEN
  W(fun gl -> let v = d1_fv gl in
    MAP_EVERY EXISTS_TAC
     [v "sl"; v "pa"; v "pa"; v "n1"; v "n2"; v "nr"; v "n0";
      v "c1"; v "c2"; v "cr";
      `\q x. if x IN IMAGE (local_at (l:B ring) q) Ul
             then Cx(&1) else Cx(&0)`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  USE_THEN "cmp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let D1_LOCAL_VOLUME_NONZERO = prove
 (`!(k:A ring) s U p.
     number_field k /\ cbd_level k s U /\ p IN s
     ==> ~(measure_value (local_haar k p) (IMAGE (local_at k p) U) = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP D1_LOCAL_FACTS) THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `general_linear_topology
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
      (adic_completion_field_topology (ring_of_integers k) p)
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
    `local_haar (k:A ring) p`;
    `IMAGE (local_at (k:A ring) p)
           (U:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
              ->bool)`] HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[measure_null] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [subgroup_of]) THEN
  MESON_TAC[]);;

let D1_LOCAL_CONV_LMUL = prove
 (`!(k:A ring) p f1 f2 a.
     cbd_local_convolution k p (\x. a * f1 x) f2 =
     (\x. a * cbd_local_convolution k p f1 f2 x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_local_convolution; FUN_EQ_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; GSYM COMPLEX_MUL_ASSOC;
              MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

(* conv_op of a test function is a stable linear operator on a class space   *)

let D1_CONV_OP_STABLE_LINEAR = prove
 (`!(l:B ring) alpha beta s0 xc md Ul sl s' tb f.
     number_field l /\ is_slab_fundamental_domain l alpha beta s0 /\
     hecke_character l xc /\ has_modulus l xc md /\ cbd_level l sl Ul /\
     cbd_test_fn l (cbd_ktypes l) Ul s' f
     ==> is_stable_linear_on
           (cbd_class_space l s0 xc Ul sl (cbd_ktypes l) tb) (conv_op l f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[is_stable_linear_on; D1_CONV_OP_CMUL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC D1_STF_STABLE_B THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `md:real`; `s':(B->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC D1_CONV_OP_ADD THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP D1_CLASS_MEMBER_FACTS)) THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `cpt:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* Pure tensors with the same archimedean factor commute on a class space    *)
(* when at every prime one of the two components is the unit of the local    *)
(* group and the other is bi-invariant.                                      *)

let D1_TENSOR_COMMUTE = prove
 (`!(l:B ring) xc sl Ul pa p1 p2 n1 n2 c1 c2 s0 U' s chis tb v.
     number_field l /\ hecke_character l xc /\ cbd_level l sl Ul /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul sl p1 /\
     is_unit_factorization l sl p1 pa n1 c1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul sl p2 /\
     is_unit_factorization l sl p2 pa n2 c2 /\
     (!q. q IN sl
          ==> (c1 q = (\x. if x IN IMAGE (local_at l q) Ul
                           then Cx(&1) else Cx(&0)) /\
               (!x y z.
                  x IN group_carrier
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers l) q))) /\
                  y IN IMAGE (local_at l q) Ul /\
                  z IN IMAGE (local_at l q) Ul
                  ==> c2 q (group_mul
                              (general_linear_group
                                (fraction_ring
                                  (adic_completion_ring
                                     (ring_of_integers l) q))) y
                              (group_mul
                                (general_linear_group
                                  (fraction_ring
                                    (adic_completion_ring
                                       (ring_of_integers l) q))) x z)) =
                      c2 q x)) \/
              (c2 q = (\x. if x IN IMAGE (local_at l q) Ul
                           then Cx(&1) else Cx(&0)) /\
               (!x y z.
                  x IN group_carrier
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers l) q))) /\
                  y IN IMAGE (local_at l q) Ul /\
                  z IN IMAGE (local_at l q) Ul
                  ==> c1 q (group_mul
                              (general_linear_group
                                (fraction_ring
                                  (adic_completion_ring
                                     (ring_of_integers l) q))) y
                              (group_mul
                                (general_linear_group
                                  (fraction_ring
                                    (adic_completion_ring
                                       (ring_of_integers l) q))) x z)) =
                      c1 q x))) /\
     v IN cbd_class_space l s0 xc U' s chis tb
     ==> conv_op l p1 (conv_op l p2 v) = conv_op l p2 (conv_op l p1 v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast (butlast cs)) THEN
    LABEL_TAC "dj" (el 7 cs) THEN ASSUME_TAC (el 8 cs)) THEN
  SUBGOAL_THEN
   `FINITE (sl:(B->bool)->bool) /\
    !q. q IN sl
        ==> prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l})`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `cbd_level (l:B ring) sl
        (Ul:(((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool)` THEN
    REWRITE_TAC[cbd_level] THEN SIMP_TAC[];
    ALL_TAC] THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(SPECL
     [v "l"; v "xc"; v "sl"; v "Ul"; v "p1"; v "p2"; v "s0"; v "U'";
      v "s"; v "chis"; v "tb"; v "v"] D1_CLASS_CONV_PRODUCT) THEN
    MP_TAC(SPECL
     [v "l"; v "xc"; v "sl"; v "Ul"; v "p2"; v "p1"; v "s0"; v "U'";
      v "s"; v "chis"; v "tb"; v "v"] D1_CLASS_CONV_PRODUCT)) THEN
  ASM_SIMP_TAC[STF_PURE_IMP_TEST_FN] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC D1_CONV_OP_EQ_ON THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC D1_TENSOR_CONVOLUTION_EQ THEN
  W(fun gl -> let v = d1_fv gl in
    MAP_EVERY EXISTS_TAC
     [v "sl"; v "pa"; v "pa"; v "n1"; v "n2"; v "n2"; v "n1";
      v "c1"; v "c2"; v "c2"; v "c1"]) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun n -> D1_X_GEN_TAC n) ["q"; "x"] THEN STRIP_TAC THEN
  W(fun gl -> USE_THEN "dj" (MP_TAC o SPEC (d1_fv gl "q"))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THENL
   [W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "q";
                     mk_comb(v "c2",v "q")] D1_LOCAL_CONV_UNIT));
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "q";
                     mk_comb(v "c1",v "q")] D1_LOCAL_CONV_UNIT))] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  W(fun gl -> DISCH_THEN(MP_TAC o SPEC (d1_fv gl "x"))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* A definition of this file (a shorthand for the hypothesis of              *)
(* STF_PURE_EXISTS): a function on GL2 of the completion at p is             *)
(* bi-invariant under the local group of the level U at p.                   *)
(* ========================================================================= *)

let cbd_local_bi_invariant = new_definition
 `cbd_local_bi_invariant (k:A ring) (p:A->bool)
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (fx:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) <=>
    !x y z.
       x IN group_carrier
             (general_linear_group
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) p))) /\
       y IN IMAGE (local_at k p) U /\ z IN IMAGE (local_at k p) U
       ==> fx(group_mul
               (general_linear_group
                 (fraction_ring
                   (adic_completion_ring (ring_of_integers k) p))) y
               (group_mul
                 (general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p)))
                 x z)) = fx x`;;

let D1_LEVEL_UNIT_BI = prove
 (`!(k:A ring) s U p.
     number_field k /\ cbd_level k s U /\ p IN s
     ==> is_local_test_fn k p
           (\x. if x IN IMAGE (local_at k p) U then Cx(&1) else Cx(&0)) /\
         cbd_local_bi_invariant k p U
           (\x. if x IN IMAGE (local_at k p) U then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP D1_LEVEL_UNIT_COMPONENT) THEN
  REWRITE_TAC[cbd_local_bi_invariant]);;

(* Composition of two pure tensors supported at a set tp of primes (unit     *)
(* components off tp, all components bi-invariant, the same archimedean      *)
(* factor) is a scalar times ONE such tensor on the class spaces.            *)

let D1_TENSOR_COMPOSE = prove
 (`!(l:B ring) xc sl Ul.
     number_field l /\ hecke_character l xc /\ cbd_level l sl Ul
     ==> ?c. &0 < c /\
             (!pa s0 ev chi chv v.
                pa IN cbd_arch_algebra l (cbd_ktypes l) /\
                v IN cbd_class_space l s0 xc Ul sl (cbd_ktypes l)
                       (ev,chi,chv)
                ==> conv_op l (cbd_level_unit l Ul pa) v =
                    (\gx. Cx c * chv pa * v gx)) /\
             !pa (tp:(B->bool)->bool) p1 p2 n1 n2 c1 c2.
                pa IN cbd_arch_algebra l (cbd_ktypes l) /\
                cbd_pure_test_fn l (cbd_ktypes l) Ul sl p1 /\
                is_unit_factorization l sl p1 pa n1 c1 /\
                cbd_pure_test_fn l (cbd_ktypes l) Ul sl p2 /\
                is_unit_factorization l sl p2 pa n2 c2 /\
                (!q. q IN sl
                     ==> cbd_local_bi_invariant l q Ul (c1 q) /\
                         cbd_local_bi_invariant l q Ul (c2 q)) /\
                (!q. q IN sl /\ ~(q IN tp)
                     ==> c1 q = (\x. if x IN IMAGE (local_at l q) Ul
                                     then Cx(&1) else Cx(&0)) /\
                         c2 q = (\x. if x IN IMAGE (local_at l q) Ul
                                     then Cx(&1) else Cx(&0)))
                ==> ?r nr cr.
                      cbd_pure_test_fn l (cbd_ktypes l) Ul sl r /\
                      is_unit_factorization l sl r pa nr cr /\
                      (!q. q IN sl
                           ==> cbd_local_bi_invariant l q Ul (cr q)) /\
                      (!q. q IN sl /\ ~(q IN tp)
                           ==> cr q = (\x. if x IN IMAGE (local_at l q) Ul
                                           then Cx(&1) else Cx(&0))) /\
                      !s0 ev chi chv v.
                         v IN cbd_class_space l s0 xc Ul sl (cbd_ktypes l)
                                (ev,chi,chv)
                         ==> conv_op l p1 (conv_op l p2 v) =
                             (\gx. Cx c * chv pa * conv_op l r v gx)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP D1_TENSOR_PRODUCT) THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "lu") (LABEL_TAC "pr"))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast (butlast cs)) THEN
    LABEL_TAC "bi" (el 5 cs) THEN LABEL_TAC "off" (el 6 cs)) THEN
  SUBGOAL_THEN
   `FINITE (sl:(B->bool)->bool) /\
    !q. q IN sl
        ==> prime_ideal (ring_of_integers (l:B ring)) q /\ ~(q = {ring_0 l})`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `cbd_level (l:B ring) sl
        (Ul:(((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool)` THEN
    REWRITE_TAC[cbd_level] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the local convolutions are local test functions *)
  SUBGOAL_THEN
   `!q. q IN sl
        ==> is_local_test_fn (l:B ring) q
              (cbd_local_convolution l q (c1 q) (c2 q))`
  (LABEL_TAC "ltf") THENL
   [MP_TAC(SPEC `l:B ring` D1_STF_CONV_PURE_B) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c':real` (MP_TAC o CONJUNCT2)) THEN
    W(fun gl -> let v = d1_fv gl in
      DISCH_THEN(MP_TAC o SPECL
       [v "sl"; v "p1"; v "pa"; v "n1"; v "c1";
        v "p2"; v "pa"; v "n2"; v "c2"])) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[is_unit_factorization] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `m1:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`
     (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `cr = \q. if q IN (tp:(B->bool)->bool)
             then (\x. Cx(inv(measure_value (local_haar (l:B ring) q)
                                (IMAGE (local_at l q) Ul))) *
                       cbd_local_convolution l q (c1 q) (c2 q) x)
             else (\x. if x IN IMAGE (local_at l q) Ul
                       then Cx(&1) else Cx(&0))` THEN
  SUBGOAL_THEN
   `!q. cr q =
        if q IN (tp:(B->bool)->bool)
        then (\x. Cx(inv(measure_value (local_haar (l:B ring) q)
                           (IMAGE (local_at l q) Ul))) *
                  cbd_local_convolution l q (c1 q) (c2 q) x)
        else (\x. if x IN IMAGE (local_at l q) Ul then Cx(&1) else Cx(&0))`
  (LABEL_TAC "crd") THENL
   [EXPAND_TAC "cr" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN sl
        ==> cbd_local_bi_invariant (l:B ring) q Ul
              (cbd_local_convolution l q (c1 q) (c2 q))`
  (LABEL_TAC "fbi") THENL
   [D1_X_GEN_TAC "q" THEN DISCH_TAC THEN
    REWRITE_TAC[cbd_local_bi_invariant] THEN
    W(fun gl -> let v = d1_fv gl in
      MATCH_MP_TAC(ISPECL
       [v "l"; v "sl"; v "Ul"; v "q"; mk_comb(v "c1",v "q");
        mk_comb(v "c2",v "q")] D1_LOCAL_CONV_BI_INVARIANT)) THEN
    ASM_REWRITE_TAC[] THEN
    W(fun gl -> USE_THEN "bi" (MP_TAC o SPEC (d1_fv gl "q"))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[cbd_local_bi_invariant];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN sl
        ==> is_local_test_fn (l:B ring) q (cr q) /\
            cbd_local_bi_invariant l q Ul (cr q)`
  (LABEL_TAC "crq") THENL
   [D1_X_GEN_TAC "q" THEN DISCH_TAC THEN
    USE_THEN "crd" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC IS_LOCAL_TEST_FN_CMUL THEN REWRITE_TAC[ETA_AX] THEN
        USE_THEN "ltf" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        W(fun gl -> USE_THEN "fbi" (MP_TAC o SPEC (d1_fv gl "q"))) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[cbd_local_bi_invariant] THEN DISCH_TAC THEN
        REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC D1_LEVEL_UNIT_BI THEN
      EXISTS_TAC `sl:(B->bool)->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "sl"; v "pa"; v "cr"]
      STF_PURE_EXISTS)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[SUBSET_REFL] THEN D1_X_GEN_TAC "q" THEN DISCH_TAC THEN
    W(fun gl -> USE_THEN "crq" (MP_TAC o SPEC (d1_fv gl "q"))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[cbd_local_bi_invariant];
    ALL_TAC] THEN
  DISCH_THEN(D1_CHOOSE ["r"; "nr"] STRIP_ASSUME_TAC) THEN
  W(fun gl -> let v = d1_fv gl in
    MAP_EVERY EXISTS_TAC [v "r"; v "nr"; v "cr"]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    D1_X_GEN_TAC "q" THEN DISCH_TAC THEN
    W(fun gl -> USE_THEN "crq" (MP_TAC o SPEC (d1_fv gl "q"))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    D1_X_GEN_TAC "q" THEN STRIP_TAC THEN
    USE_THEN "crd" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN USE_THEN "pr" MATCH_MP_TAC THEN
  W(fun gl -> let v = d1_fv gl in
    MAP_EVERY EXISTS_TAC
     [v "n1"; v "n2"; v "c1"; v "c2"; v "nr"; v "cr"; v "s0"; v "ev";
      v "chi"]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY D1_X_GEN_TAC ["q"; "x"] THEN STRIP_TAC THEN
  USE_THEN "crd" (fun th -> REWRITE_TAC[th]) THEN COND_CASES_TAC THENL
   [REWRITE_TAC[D1_LOCAL_CONV_LMUL; ETA_AX] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL
       [v "l"; v "sl"; v "Ul"; v "q";
        `cbd_local_convolution (l:B ring) q (c1 q) (c2 q)`]
       D1_LOCAL_CONV_UNIT)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      W(fun gl -> USE_THEN "fbi" (MP_TAC o SPEC (d1_fv gl "q"))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[cbd_local_bi_invariant];
      ALL_TAC] THEN
    W(fun gl -> DISCH_THEN(MP_TAC o SPEC (d1_fv gl "x"))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "q"]
        D1_LOCAL_VOLUME_NONZERO)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[REAL_MUL_LINV; COMPLEX_MUL_LID];
    W(fun gl -> USE_THEN "off" (MP_TAC o SPEC (d1_fv gl "q"))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC]);;

(* The splitting rule: for a family psl of bi-invariant components and two   *)
(* disjoint sets of primes, the tensor supported at the first times the      *)
(* tensor supported at the second is a scalar times the tensor supported at  *)
(* their union (all with the archimedean factor pa and the components of     *)
(* psl on their supports, units elsewhere).                                  *)

let D1_TENSOR_SPLIT = prove
 (`!(l:B ring) xc sl Ul.
     number_field l /\ hecke_character l xc /\ cbd_level l sl Ul
     ==> ?c. &0 < c /\
             !pa (tp1:(B->bool)->bool) (tp2:(B->bool)->bool) psl
              p1 p2 p3 n1 n2 n3 c1 c2 c3.
                pa IN cbd_arch_algebra l (cbd_ktypes l) /\
                cbd_pure_test_fn l (cbd_ktypes l) Ul sl p1 /\
                is_unit_factorization l sl p1 pa n1 c1 /\
                cbd_pure_test_fn l (cbd_ktypes l) Ul sl p2 /\
                is_unit_factorization l sl p2 pa n2 c2 /\
                cbd_pure_test_fn l (cbd_ktypes l) Ul sl p3 /\
                is_unit_factorization l sl p3 pa n3 c3 /\
                (!q. q IN sl ==> cbd_local_bi_invariant l q Ul (psl q)) /\
                (!q. q IN sl ==> ~(q IN tp1 /\ q IN tp2)) /\
                (!q. q IN sl
                     ==> c1 q = if q IN tp1 then psl q
                                else (\x. if x IN IMAGE (local_at l q) Ul
                                          then Cx(&1) else Cx(&0))) /\
                (!q. q IN sl
                     ==> c2 q = if q IN tp2 then psl q
                                else (\x. if x IN IMAGE (local_at l q) Ul
                                          then Cx(&1) else Cx(&0))) /\
                (!q. q IN sl
                     ==> c3 q = if q IN tp1 \/ q IN tp2 then psl q
                                else (\x. if x IN IMAGE (local_at l q) Ul
                                          then Cx(&1) else Cx(&0)))
                ==> !s0 ev chi chv v.
                       v IN cbd_class_space l s0 xc Ul sl (cbd_ktypes l)
                              (ev,chi,chv)
                       ==> conv_op l p1 (conv_op l p2 v) =
                           (\gx. Cx c * chv pa * conv_op l p3 v gx)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP D1_TENSOR_PRODUCT) THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pr" o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) [0;1;2;3;4;5;6]) THEN
    LABEL_TAC "bi" (el 7 cs) THEN LABEL_TAC "dj" (el 8 cs) THEN
    LABEL_TAC "e1" (el 9 cs) THEN LABEL_TAC "e2" (el 10 cs) THEN
    LABEL_TAC "e3" (el 11 cs)) THEN
  REPEAT STRIP_TAC THEN USE_THEN "pr" MATCH_MP_TAC THEN
  W(fun gl -> let v = d1_fv gl in
    MAP_EVERY EXISTS_TAC
     [v "n1"; v "n2"; v "c1"; v "c2"; v "n3"; v "c3"; v "s0"; v "ev";
      v "chi"]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY D1_X_GEN_TAC ["q"; "x"] THEN STRIP_TAC THEN
  MAP_EVERY (fun lab ->
    W(fun gl -> USE_THEN lab (MP_TAC o SPEC (d1_fv gl "q"))) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]))
   ["e1"; "e2"; "e3"] THEN
  ASM_CASES_TAC `(q:B->bool) IN tp1` THEN
  ASM_CASES_TAC `(q:B->bool) IN tp2` THEN ASM_REWRITE_TAC[] THENL
   [W(fun gl -> USE_THEN "dj" (MP_TAC o SPEC (d1_fv gl "q"))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
    W(fun gl -> let v = d1_fv gl in
      MP_TAC(ISPECL [v "l"; v "sl"; v "Ul"; v "q";
                     mk_comb(v "psl",v "q")] D1_LOCAL_CONV_UNIT)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      W(fun gl -> USE_THEN "bi" (MP_TAC o SPEC (d1_fv gl "q"))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[cbd_local_bi_invariant];
      ALL_TAC] THEN
    W(fun gl -> DISCH_THEN(MP_TAC o SPEC (d1_fv gl "x"))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ========================================================================= *)
(* The twist conjugates conv_op: the cut-off twist by the inverse of sg,     *)
(* after conv_op l f, after the cut-off twist by sg, is conv_op of f         *)
(* composed with the action of the inverse of sg (for every function v).     *)
(* ========================================================================= *)

let D1_TWIST_CONJ = prove
 (`!(k:A ring) (l:B ring) h sg f v.
     cbd_cyclic_extension (k,l) h sg
     ==> (\gx. if gx IN group_carrier(general_linear_group(adele_ring l))
               then conv_op l f
                      (\y. if y IN
                              group_carrier(general_linear_group(adele_ring l))
                           then v(sigma_adelic_act l sg y) else Cx(&0))
                      (sigma_adelic_act l
                         (group_inv (galois_group (k,l) h) sg) gx)
               else Cx(&0)) =
         conv_op l
           (\y. f(sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) y))
           v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[cbd_cyclic_extension]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN D1_X_GEN_TAC "gx" THEN
  ASM_CASES_TAC
   `(gx:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring)))` THEN
  ASM_REWRITE_TAC[] THENL [ALL_TAC; ASM_REWRITE_TAC[conv_op]] THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL [v "k"; v "l"; v "h"; v "sg"; v "gx"; v "gx";
                   `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1]; STRIP_TAC] THEN
  W(fun gl -> let v = d1_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "l"; v "h"; v "sg"; v "f"; v "v";
      `sigma_adelic_act (l:B ring)
         (group_inv (galois_group (k:A ring,l) h) sg) gx`]
     LS_TRANSPORT_CONV_OP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN MATCH_MP_TAC D1_CONV_OP_EQ_ON_ARG THEN ASM_SIMP_TAC[]);;

the_interface := cbd_descent_trace_saved_interface;;
type_invention_error := cbd_descent_trace_saved_tie;;
