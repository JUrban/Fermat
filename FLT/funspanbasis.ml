(* ========================================================================= *)
(* Finite spans of complex-valued functions on a type X:                     *)
(* complex_function_span s is the module span of s in the                    *)
(* function module product_module (:X) (\i. ring_module complex_ring); a     *)
(* set inside the span of a finite set has a finite linearly independent     *)
(* enumeration b 1..n with the same span, and coordinates along such an      *)
(* enumeration are unique. Generic layer for the archimedean bi-finite       *)
(* convolution theorem of FLT/archbiconv.ml (not done here).                 *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 8 theorems of this file are kept.    *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/complex_field.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/galois.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/infinite_places.ml";;
needs "Library/vectorspaces.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/eigensystem.ml";;
needs "FLT/cuspspectral.ml";;

(* ------------------------------------------------------------------------- *)
(* The function module FM = product_module (:X) (\i. ring_module             *)
(* complex_ring): carrier, zero, addition, negation and scalars pointwise.   *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_MODULE_CLAUSES = prove
 (`group_carrier(FST(product_module (:X) (\i. ring_module complex_ring))) =
   (:X->complex) /\
   group_id(FST(product_module (:X) (\i. ring_module complex_ring))) =
   (\x. Cx(&0)) /\
   (!f g. group_mul(FST(product_module (:X) (\i. ring_module complex_ring)))
            f g = (\x. f x + g x)) /\
   (!f. group_inv(FST(product_module (:X) (\i. ring_module complex_ring))) f =
        (\x. --(f x))) /\
   (!a f. SND(product_module (:X) (\i. ring_module complex_ring)) a f =
          (\x. a * f x))`,
  REWRITE_TAC[product_module; ring_module; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES; RESTRICTION_UNIV; cartesian_product;
              EXTENSIONAL_UNIV; IN_UNIV; EXTENSION; IN_ELIM_THM] THEN
  REWRITE_TAC[FUN_EQ_THM]);;

(* ------------------------------------------------------------------------- *)
(* A set lies in its own complex function span.                              *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_SUPERSET = prove
 (`!s:(X->complex)->bool. s SUBSET complex_function_span s`,
  REWRITE_TAC[SUBSET; complex_function_span; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:(X->complex)->bool`; `f:X->complex`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`1`; `(\i:num. Cx(&1))`; `(\i:num. (f:X->complex))`]
      THEN
  ASM_REWRITE_TAC[VSUM_SING_NUMSEG; COMPLEX_MUL_LID; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* complex_function_span s is the module span of s in FM.                    *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_MODULE_SPAN =
  let fsb_span_add = prove
   (`!(s:(X->complex)->bool) f g.
          f IN complex_function_span s /\ g IN complex_function_span s
          ==> (\x. f x + g x) IN complex_function_span s`,
    GEN_TAC THEN REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
       (X_CHOOSE_THEN `u:num->X->complex` STRIP_ASSUME_TAC)))
     (X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `d:num->complex`
       (X_CHOOSE_THEN `v:num->X->complex` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`(p:num) + (q:num)`;
      `(\i:num. if i <= (p:num) then (c:num->complex) i
                else (d:num->complex) (i - p))`;
      `(\i:num. if i <= (p:num) then (u:num->X->complex) i
                else (v:num->X->complex) (i - p))`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `i:num` o
          check (fun th -> free_in `u:num->X->complex` (concl th) &&
                           is_forall (concl th))) THEN
        REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
        FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `(i:num) - (p:num)` o
          check (fun th -> free_in `v:num->X->complex` (concl th) &&
                           is_forall (concl th))) THEN
        REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC];
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
      SIMP_TAC[VSUM_ADD_SPLIT; ARITH_RULE `1 <= (p:num) + 1`] THEN
      AP_TERM_TAC THEN
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o BINOP_CONV) [ADD_SYM] THEN
      REWRITE_TAC[VSUM_OFFSET] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
      SIMP_TAC[ARITH_RULE `1 <= (i:num) ==> ~(i + (p:num) <= p)`;
               ARITH_RULE `((i:num) + (p:num)) - p = i`]]) in
  let fsb_span_module_span_gen = prove
   (`!(s:(X->complex)->bool) G (e:complex->(X->complex)->X->complex).
          module complex_ring (G,e) /\
          group_carrier G = (:X->complex) /\
          group_id G = (\x. Cx(&0)) /\
          (!f g. group_mul G f g = (\x. f x + g x)) /\
          (!f. group_inv G f = (\x. --(f x))) /\
          (!a f. e a f = (\x. a * f x))
          ==> complex_function_span s = module_span complex_ring (G,e) s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `submodule complex_ring (G,e)
                    (complex_function_span (s:(X->complex)->bool))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[submodule; subgroup_of; SUBSET_UNIV; IN_UNIV;
                      COMPLEX_RING_CLAUSES] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC
         [`0`; `(\i:num. Cx(&0))`; `(\i:num. (\x:X. Cx(&0)))`] THEN
        SIMP_TAC[NUMSEG_CLAUSES; ARITH_EQ; NOT_IN_EMPTY; VSUM_CLAUSES;
                 COMPLEX_VEC_0; FUN_EQ_THM];
        X_GEN_TAC `f:X->complex` THEN
        REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
          (X_CHOOSE_THEN `g:num->X->complex` STRIP_ASSUME_TAC))) THEN
        MAP_EVERY EXISTS_TAC
         [`p:num`; `(\i:num. --((c:num->complex) i))`; `g:num->X->complex`] THEN
        ASM_SIMP_TAC[FUN_EQ_THM; COMPLEX_MUL_LNEG; VSUM_NEG];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC fsb_span_add THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`a:complex`; `f:X->complex`] THEN
        REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
          (X_CHOOSE_THEN `g:num->X->complex` STRIP_ASSUME_TAC))) THEN
        MAP_EVERY EXISTS_TAC
         [`p:num`; `(\i:num. (a:complex) * (c:num->complex) i)`;
          `g:num->X->complex`] THEN
        ASM_SIMP_TAC[FUN_EQ_THM; GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL;
                     FINITE_NUMSEG]];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`;
                     `(G,e):(X->complex)group#
                         (complex->(X->complex)->X->complex)`;
                     `s:(X->complex)->bool`] SUBMODULE_MODULE_SPAN) THEN
      ASM_REWRITE_TAC[submodule; subgroup_of; COMPLEX_RING_CLAUSES; IN_UNIV]
          THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `G:(X->complex)group`;
                     `e:complex->(X->complex)->X->complex`;
                     `s:(X->complex)->bool`] MODULE_SPAN_SUPERSET) THEN
      ASM_REWRITE_TAC[SUBSET_UNIV] THEN REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
      REWRITE_TAC[complex_function_span; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `f:X->complex` THEN
      MAP_EVERY X_GEN_TAC [`p:num`; `c:num->complex`; `g:num->X->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
      SPEC_TAC(`p:num`,`p:num`) THEN INDUCT_TAC THEN
      SIMP_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC p`; ARITH_EQ;
               COMPLEX_VEC_0] THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
        ASM_ARITH_TAC;
        DISCH_TAC] THEN
      SUBGOAL_THEN `(\x:X. (c:num->complex) (SUC p) * (g:num->X->complex) (SUC
          p) x)
                    IN module_span complex_ring (G,e) s`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL
         [`(c:num->complex) (SUC p)`; `(g:num->X->complex) (SUC p)`] o
         check (fun th -> is_forall (concl th) &&
          is_imp (snd (strip_forall (concl th))) &&
          can (find_term (fun t -> t = `( * ):complex->complex->complex`))
              (concl th))) THEN
        DISCH_THEN MATCH_MP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o BETA_RULE o SPECL
       [`\x:X. vsum (1..p) (\i. (c:num->complex) i * (g:num->X->complex) i x)`;
        `\x:X. (c:num->complex) (SUC p) * (g:num->X->complex) (SUC p) x`] o
        check (fun th -> is_forall (concl th) &&
          is_imp (snd (strip_forall (concl th))) &&
          can (find_term (fun t -> t = `(+):complex->complex->complex`))
              (concl th))) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`complex_ring`; `G:(X->complex)group`;
                     `e:complex->(X->complex)->X->complex`;
                     `s:(X->complex)->bool`;
                     `complex_function_span (s:(X->complex)->bool)`]
        MODULE_SPAN_MINIMAL_EQ) THEN
      ASM_REWRITE_TAC[INTER_UNIV; COMPLEX_FUNCTION_SPAN_SUPERSET]]) in
  prove
   (`!s:(X->complex)->bool.
          complex_function_span s =
          module_span complex_ring
                      (product_module (:X) (\i. ring_module complex_ring)) s`,
    GEN_TAC THEN
    MP_TAC(ISPECL [`s:(X->complex)->bool`;
                   `FST(product_module (:X) (\i:X. ring_module complex_ring))`;
                   `SND(product_module (:X) (\i:X. ring_module complex_ring))`]
      fsb_span_module_span_gen) THEN
    REWRITE_TAC[PAIR; COMPLEX_FUNCTION_MODULE_CLAUSES] THEN DISCH_THEN
        MATCH_MP_TAC THEN
    MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN SIMP_TAC[MODULE_RING_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* s lies in the span of t iff the span of s lies in the span of t.          *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_SUBSET_SPAN = prove
 (`!s t:(X->complex)->bool.
        s SUBSET complex_function_span t <=>
        complex_function_span s SUBSET complex_function_span t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_FUNCTION_SPAN_MODULE_SPAN] THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `FST(product_module (:X) (\i:X. ring_module complex_ring))`;
                 `SND(product_module (:X) (\i:X. ring_module complex_ring))`;
                 `s:(X->complex)->bool`;
                 `module_span complex_ring
                    (product_module (:X) (\i:X. ring_module complex_ring))
                    (t:(X->complex)->bool)`]
    MODULE_SPAN_MINIMAL_EQ) THEN
  REWRITE_TAC[PAIR; COMPLEX_FUNCTION_MODULE_CLAUSES; INTER_UNIV] THEN ANTS_TAC
      THENL
   [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN SIMP_TAC[MODULE_RING_MODULE];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* A finite linear combination of elements of a span lies in it.             *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_VSUM = prove
 (`!(s:(X->complex)->bool) n (c:num->complex) (g:num->X->complex).
        (!i. i IN 1..n ==> g i IN complex_function_span s)
        ==> (\x. vsum (1..n) (\i. c i * g i x)) IN complex_function_span s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `complex_function_span (IMAGE (g:num->X->complex) (1..n))
                SUBSET complex_function_span (s:(X->complex)->bool)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_FUNCTION_SPAN_SUBSET_SPAN] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `c:num->complex`; `g:num->X->complex`] THEN
  SIMP_TAC[FUN_IN_IMAGE]);;
