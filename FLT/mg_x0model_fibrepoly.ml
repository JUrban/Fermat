(* ========================================================================= *)
(* The reductions of the places over a place of X_0(N) along the second      *)
(* degeneracy map of X_0(N q): the norm at a fibre and its reduction.        *)
(*                                                                           *)
(* k0 is an algebraic closure of the rationals, v a valuation ring of k0     *)
(* with residue map red onto k of characteristic q, q not dividing N; LN, L  *)
(* are the function fields of X_0(N), X_0(N q) over k0 and FB that of        *)
(* X_0(N) over k; alpha is the inclusion of LN in L and beta the             *)
(* substitution of T^q; sp is a map of the places of LN to the places of FB  *)
(* that reduces divisors; r0 is the reduction map of the localized modular   *)
(* ring of level N, Fr the q-th power on the coefficients of a series.       *)
(*                                                                           *)
(* X0NQ_FIBRE_REDUCED_NORM: for a place u of LN and a function Y of the      *)
(* localized modular ring that lies in every place W of L over every place   *)
(* of LN with the specialization of u, with values in v at the places over   *)
(* u: the series Fr(r0 Y) * (r0 Y)(T^q) lies in sp u, and its value there    *)
(* is the product over the places W of L over u along beta of the            *)
(* reductions of the values of Y at W, to the ramification indices.          *)
(*                                                                           *)
(* The proof: the value at u of the norm along beta of alpha Y is the        *)
(* product of the values of Y at the places over u (the value of a norm at   *)
(* a place, FLT/curvetrace.ml: X0NQ_FIBRE_NORM_VALUE); that norm is the      *)
(* norm along alpha of beta Y, since the Atkin-Lehner automorphism           *)
(* exchanges alpha and beta (X0NQ_NORM_SWAP); the norm along alpha of beta   *)
(* Y lies in the localized ring and reduces to Fr(r0 Y) * (r0 Y)(T^q) (the   *)
(* congruence of the norm, X0NQ_NORM_HECKE_BETA_LOCALIZED); and the place    *)
(* map carries the divisor of a function of the localized ring to the        *)
(* divisor of its reduction, so the value at u reduces to the value of the   *)
(* reduction at sp u (X0NQ_VALUE_REDUCTION).                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

let mg_x0model_fibrepoly_saved_tie = !type_invention_error;;
(* Some of the needs lines below stand only for the order of the load: with  *)
(* the calls of prioritize_ in front of them they make every file be read    *)
(* under an order of the numeral priorities under which it has been read     *)
(* before.                                                                   *)
type_invention_error := false;;
needs "FLT/curvemultidegree.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_x0model_strict_lib.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sumlaw.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_order.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_galois_state.ml";;
type_invention_error := false;;
needs "FLT/curvetrace.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeswapgeom.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/twochartfibre.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/twochartinrplace_state.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/fibreproductcharts_state.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/igusalocalpoint_state.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/drlevelgeomautplace.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/curveprolong.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_fmbasics.ml";;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := true;;

let mg_x0model_fibrepoly_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The norm along beta of alpha y is the norm along alpha of beta y.         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NORM_SWAP = prove
 (`!(k0:B ring) (hq:real->B) N q y.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N) /\
        y IN ring_carrier(modular_function_field_bar k0 hq N)
        ==> algebra_norm (modular_function_field_bar k0 hq N,
                          modular_function_field_bar k0 hq (N * q))
              (hecke_beta_bar k0 N q) (hecke_alpha_bar k0 N q y) =
            algebra_norm (modular_function_field_bar k0 hq N,
                          modular_function_field_bar k0 hq (N * q))
              (hecke_alpha_bar k0 N q) (hecke_beta_bar k0 N q y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o
    MATCH_MP IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `atkin_lehner_involution_full N q`] GEOM_AUT_ATKIN_LEHNER_COMP_LEGS) THEN
  ASM_REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_FULL_GALOIS;
                  GSYM modular_function_field_bar; GSYM ATKIN_LEHNER_BAR] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    ATKIN_LEHNER_BAR_IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar; IN_GALOIS_GROUP] THEN
  REWRITE_TAC[ring_automorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT1) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `N:num`]
    FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `N:num`]
    FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (modular_function_field_bar (k0:B ring) hq N,
                       modular_function_field_bar k0 hq (N * q))
                      (hecke_alpha_bar k0 N q) /\
    ring_homomorphism (modular_function_field_bar (k0:B ring) hq N,
                       modular_function_field_bar k0 hq (N * q))
                      (hecke_beta_bar k0 N q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`hecke_alpha_bar (k0:B ring) N q`;
    `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`]
   FINITE_EXTENSION_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:num->((1->num)->B)#((1->num)->B)->bool`) THEN
  MP_TAC(ISPECL
   [`modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `hecke_alpha_bar (k0:B ring) N q`;
    `atkin_lehner_bar (k0:B ring) hq N q`;
    `extension_degree (modular_function_field_bar (k0:B ring) hq N,
                       modular_function_field_bar k0 hq (N * q))
                      (hecke_alpha_bar k0 N q)`;
    `g:num->((1->num)->B)#((1->num)->B)->bool`]
   FREE_BASIS_ISOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `hecke_beta_bar (k0:B ring) N q` o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] FREE_BASIS_STRUCTURE_MAP_CONG)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`hecke_alpha_bar (k0:B ring) N q`; `hecke_beta_bar (k0:B ring) N q`;
    `\x:((1->num)->B)#((1->num)->B)->bool. x`;
    `atkin_lehner_bar (k0:B ring) hq N q`;
    `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `extension_degree (modular_function_field_bar (k0:B ring) hq N,
                       modular_function_field_bar k0 hq (N * q))
                      (hecke_alpha_bar k0 N q)`;
    `g:num->((1->num)->B)#((1->num)->B)->bool`;
    `hecke_beta_bar (k0:B ring) N q y`]
   ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The residue map of the valuation ring: its kernel, the prime under it,    *)
(* and the residue field.                                                    *)
(* ------------------------------------------------------------------------- *)

let X0NQ_RESIDUE_FACTS = prove
 (`!(k:A ring) (k0:B ring) v q (red:B->A).
        field k0 /\ algebraically_closed_field k0 /\ valuation_subring k0 v /\
        prime q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k
        ==> (!a. a IN v
                 ==> (red a = ring_0 k <=>
                      a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
            valuation_lies_over k0
              (v,{x | x IN v /\ (x = ring_0 k0 \/ ~(ring_inv k0 x IN v))}) q /\
            algebraically_closed_field k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `m0 = {x:B | x IN v /\ (x = ring_0 k0 \/ ~(ring_inv k0 x IN v))}` THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k0 (v:B->bool)) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated k0 (v:B->bool)) m0`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated k0 (v:B->bool)) m0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN v /\ (red:B->A) a = ring_0 k ==> a IN m0`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN STRIP_TAC THEN EXPAND_TAC "m0" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `a:B = ring_0 k0` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`;
                   `red:B->A`] RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`;
                   `red:B->A`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPECL [`a:B`; `ring_inv k0 a:B`]) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    SUBGOAL_THEN `ring_mul k0 a (ring_inv k0 a):B = ring_1 k0` SUBST1_TAC
    THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[subring_of; SUBSET];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o
      REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]) THEN
    SUBGOAL_THEN `(red:B->A) (ring_inv k0 a) IN ring_carrier k` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN m0 ==> (red:B->A) a = ring_0 k` ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:B) IN v` ASSUME_TAC THENL
     [UNDISCH_TAC `(a:B) IN m0` THEN EXPAND_TAC "m0" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(red:B->A) a IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?b. b IN v /\ (red:B->A) b = ring_inv k (red a)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(red:B->A) a`] RING_INV) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `r = subring_generated k0 (v:B->bool)` THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r a b) (ring_1 r):B IN m0` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `ring_mul r a b:B IN v /\ ring_1 r:B IN v`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_MUL; RING_1]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_SUB]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:B ring`; `k:A ring`; `red:B->A`]
        RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`r:B ring`; `k:A ring`; `red:B->A`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`r:B ring`; `k:A ring`; `red:B->A`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[FIELD_MUL_RINV; RING_SUB_REFL; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 r:B IN m0` MP_TAC THENL
     [SUBGOAL_THEN
       `ring_1 r:B =
        ring_sub r (ring_mul r a b)
                   (ring_sub r (ring_mul r a b) (ring_1 r))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `(x:B) IN ring_carrier r ==> ring_1 r =
          ring_sub r x (ring_sub r x (ring_1 r))`) THEN
        ASM_SMT_TAC[RING_MUL];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "m0" THEN EXPAND_TAC "r" THEN
      REWRITE_TAC[IN_ELIM_THM; CONJUNCT2 SUBRING_GENERATED] THEN
      ASM_SIMP_TAC[RING_INV_1; FIELD_NONTRIVIAL; DE_MORGAN_THM] THEN
      ASM_SMT_TAC[IN_SUBRING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN v ==> ((red:B->A) a = ring_0 k <=> a IN m0)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "m0" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ASM_REWRITE_TAC[valuation_lies_over] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_int k0 (&q):B`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`;
                   `red:B->A`] RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
    ASM_MESON_TAC[RING_OF_NUM_CHAR];
    MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
      VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "m0" THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The function field of level N q over that of level N along the second     *)
(* map: finite and separable; the second map fixes the constants.            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_HECKE_BETA_BAR_SEPARABLE = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0)
        ==> finite_extension (modular_function_field_bar k0 hq N,
                              modular_function_field_bar k0 hq (N * q))
                             (hecke_beta_bar k0 N q) /\
            separable_extension (modular_function_field_bar k0 hq N,
                                 modular_function_field_bar k0 hq (N * q))
                                (hecke_beta_bar k0 N q) /\
            (!c. c IN ring_carrier k0
                 ==> (hecke_beta_bar k0 N q o laurent_const k0) c =
                     laurent_const k0 c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `N:num`]
    FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_char (k0:B ring) = 0` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
        RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
      REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                  REAL_OF_NUM_EQ];
      ASM_SMT_TAC[field_extension; RING_CHAR_MONOMORPHIC_IMAGE]];
    REWRITE_TAC[o_THM; hecke_beta_bar] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN ASM_REWRITE_TAC[]]);;

(* The value at a place depends on the structure map through its values on   *)
(* the constants.                                                            *)
let CURVE_EVAL_CONG_MAP = prove
 (`!k l (h1:A->B) h2 w x.
        (!c. c IN ring_carrier k ==> h1 c = h2 c)
        ==> curve_eval (k,l) h1 w x = curve_eval (k,l) h2 w x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_eval] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:A` THEN
  ASM_CASES_TAC `(c:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(?d. d IN ring_carrier k /\
         ((h1:A->B) d = x \/ ~(ring_inv l (ring_sub l (h1 d) x) IN w))) <=>
    (?d. d IN ring_carrier k /\
         ((h2:A->B) d = x \/ ~(ring_inv l (ring_sub l (h2 d) x) IN w)))`
  (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The value at a place u of LN of the norm along alpha of beta Y, for Y in  *)
(* every restriction along alpha of a place over u along beta: the product   *)
(* of the values of Y there, with the ramification indices.                  *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIBRE_NORM_VALUE = prove
 (`!(k0:B ring) (hq:real->B) N q u Y.
        field k0 /\ algebraically_closed_field k0 /\
        ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\ prime q /\
        ~(q divides N) /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) u /\
        Y IN ring_carrier(modular_function_field_bar k0 hq N) /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W /\
             {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_beta_bar k0 N q x IN W} = u
             ==> hecke_alpha_bar k0 N q Y IN W)
        ==> algebra_norm (modular_function_field_bar k0 hq N,
                          modular_function_field_bar k0 hq (N * q))
              (hecke_alpha_bar k0 N q) (hecke_beta_bar k0 N q Y) IN u /\
            curve_eval (k0,modular_function_field_bar k0 hq N)
              (laurent_const k0) u
              (algebra_norm (modular_function_field_bar k0 hq N,
                             modular_function_field_bar k0 hq (N * q))
                 (hecke_alpha_bar k0 N q) (hecke_beta_bar k0 N q Y)) =
            ring_product k0
             {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                              (laurent_const k0) W /\
                  {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                       hecke_beta_bar k0 N q x IN W} = u}
             (\W. ring_pow k0
                   (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W (hecke_alpha_bar k0 N q Y))
                   (ramification_index
                     (subring_generated (modular_function_field_bar k0 hq N) u,
                      subring_generated
                        (modular_function_field_bar k0 hq (N * q)) W)
                     (hecke_beta_bar k0 N q)
                     {x | x IN W /\
                          (x = ring_0(modular_function_field_bar k0 hq (N * q))
                           \/
                           ~(ring_inv
                              (modular_function_field_bar k0 hq (N * q))
                              x IN W))}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `Y:((1->num)->B)#((1->num)->B)->bool`] X0NQ_NORM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_HECKE_BETA_BAR_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `LN = modular_function_field_bar (k0:B ring) hq N` THEN
  ABBREV_TAC `L = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `hecke_beta_bar (k0:B ring) N q o laurent_const k0`;
    `laurent_const (k0:B ring)`] CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_eval (k0,L) (hecke_beta_bar (k0:B ring) N q o laurent_const k0) =
    curve_eval (k0,L) (laurent_const k0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC CURVE_EVAL_CONG_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `!W. (!z. z IN ring_carrier LN
             ==> (hecke_beta_bar (k0:B ring) N q z IN W <=> z IN u)) <=>
        {x | x IN ring_carrier LN /\ hecke_beta_bar k0 N q x IN W} = u`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `LN:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_const (k0:B ring)`; `hecke_beta_bar (k0:B ring) N q`;
    `u:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `hecke_alpha_bar (k0:B ring) N q Y`]
   CURVE_EVAL_TRACE_NORM_FIBRE_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; SIMP_TAC[]] THEN
  MAP_EVERY EXPAND_TAC ["LN"; "L"] THEN
  ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION;
               MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE; MULT_EQ_0;
               PRIME_IMP_NZ] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `Y:((1->num)->B)#((1->num)->B)->bool`] X0NQ_HECKE_BAR_IN) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; hecke_alpha_bar]);;

(* ------------------------------------------------------------------------- *)
(* From the reduction of a function to its values: a function z of the       *)
(* localized modular ring that lies in every place of LN with the            *)
(* specialization of u has its reduction in sp u, and the value of the       *)
(* reduction at sp u is the reduction of the value of z at u. (The place     *)
(* map carries the divisor of z - z(u) to the divisor of its reduction.)     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_VALUE_REDUCTION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp u z.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ ~(q divides N) /\
        ~(N = 0) /\ valuation_subring k0 v /\ prime q /\ field k /\
        ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        IMAGE red v = ring_carrier k /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) u /\
        z IN ring_carrier(modular_function_field_bar k0 hq N) /\
        z IN modular_localized (k0,k) v red N /\
        (!U. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) U /\
             sp U = sp u
             ==> z IN U) /\
        curve_eval (k0,modular_function_field_bar k0 hq N)
                   (laurent_const k0) u z IN v
        ==> modular_red_loc_hom (k0,k) v red N z IN sp u /\
            curve_eval (k,x0_function_field k N) (laurent_const k)
              (sp u) (modular_red_loc_hom (k0,k) v red N z) =
            red(curve_eval (k0,modular_function_field_bar k0 hq N)
                           (laurent_const k0) u z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "RD" o
    GEN_REWRITE_RULE I [PLACE_SPEC_REDUCES_DIVISORS]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `v:B->bool`; `q:num`; `red:B->A`]
    X0NQ_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `LN = modular_function_field_bar (k0:B ring) hq N` THEN
  ABBREV_TAC `FB = x0_function_field (k:A ring) N` THEN
  ABBREV_TAC `r0 = modular_red_loc_hom (k0:B ring,k:A ring) v red N` THEN
  ABBREV_TAC
   `c0:B = curve_eval (k0,LN) (laurent_const (k0:B ring)) u z` THEN
  SUBGOAL_THEN
   `field_extension (k0,LN) (laurent_const (k0:B ring)) /\
    curve_place_degree (k0,LN) (laurent_const (k0:B ring)) u = 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "LN" THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION;
                 MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,FB) (laurent_const (k:A ring))
      ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
           ((((1->num)->A)#((1->num)->A)->bool)->bool)) u)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,FB) (laurent_const (k:A ring)) /\
    curve_place_degree (k,FB) (laurent_const (k:A ring))
      ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
           ((((1->num)->A)#((1->num)->A)->bool)->bool)) u) = 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "FB" THEN CONJ_TAC THENL
     [MATCH_MP_TAC X0_FUNCTION_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `k:A ring`; `red:B->A`]
   MODULAR_RED_LOC_HOM_AFFINEBASE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "RH")
    (LABEL_TAC "RC" o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `k:A ring`; `red:B->A`]
   MODULAR_AFFINEBASE_SUBSET_MODULAR_LOCALIZED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_localized (k0:B ring,k:A ring) v red N subring_of
    laurent_field k0`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_LOCALIZED] THEN
    MATCH_MP_TAC LAURENT_LOCALIZED_AT_KER_SUBRING THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
      MATCH_MP_TAC MODULAR_RING_SUBSET_INTEGRAL_COEFFS THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c0:B) IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k0 (c0:B) IN modular_localized (k0,k:A ring) v red N /\
    laurent_const k0 c0 IN ring_carrier LN`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      REWRITE_TAC[MODULAR_RING] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[LAURENT_CONST; IN_UNION] THEN DISJ1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    SUBSET; FUN_IN_IMAGE]];
    ALL_TAC] THEN
  ABBREV_TAC
   `zz:((1->num)->B)#((1->num)->B)->bool =
    ring_sub LN z (laurent_const k0 c0)` THEN
  SUBGOAL_THEN
   `(zz:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier LN /\
    ring_sub (laurent_field k0) z (laurent_const k0 c0) = zz`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "zz" THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "zz" THEN EXPAND_TAC "LN" THEN
      REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                  RING_SUB_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(zz:((1->num)->B)#((1->num)->B)->bool) IN
    modular_localized (k0,k:A ring) v red N /\
    (r0:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) zz =
    ring_sub (laurent_field k) (r0 z) (laurent_const k (red c0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "zz" THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "RC" (MP_TAC o SPEC `c0:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "RH" (MP_TAC o SPECL
     [`z:((1->num)->B)#((1->num)->B)->bool`; `laurent_const (k0:B ring) c0`] o
     MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_SUB_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r0:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) z IN ring_carrier FB /\
    laurent_const k ((red:B->A) c0) IN ring_carrier FB /\
    red c0 IN ring_carrier k /\
    ring_sub (laurent_field k) (r0 z) (laurent_const k (red c0)) =
    ring_sub FB (r0 z) (laurent_const k (red c0))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(red:B->A) c0 IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["r0"; "FB"] THEN
      MATCH_MP_TAC MODULAR_RED_LOC_HOM_MEM THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    SUBSET; FUN_IN_IMAGE];
      EXPAND_TAC "FB" THEN
      REWRITE_TAC[x0_function_field; RING_SUB_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(r0:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) z =
    laurent_const k ((red:B->A) c0)`
  THENL
   [ASM_SIMP_TAC[CURVE_EVAL_CONST] THEN ASM_SMT_TAC[CURVE_PLACE_IMP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `FB:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `laurent_const (k:A ring)`;
    `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)) u`;
    `(r0:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)) z`; `(red:B->A) c0`]
   CURVE_EVAL_EQ_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `~(z:((1->num)->B)#((1->num)->B)->bool = laurent_const k0 c0)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~((r0:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->A)#((1->num)->A)->bool)) z =
        laurent_const k ((red:B->A) c0))` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "RC" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < curve_ord LN u (zz:((1->num)->B)#((1->num)->B)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "zz" THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `LN:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`;
      `u:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `z:((1->num)->B)#((1->num)->B)->bool`; `c0:B`]
     CURVE_EVAL_EQ_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(zz:((1->num)->B)#((1->num)->B)->bool = ring_0 LN)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `&0 < curve_ord LN u (zz:((1->num)->B)#((1->num)->B)->bool)` THEN
    ASM_REWRITE_TAC[curve_ord; INT_LT_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ASM_REWRITE_TAC[curve_has_principal_divisors] THEN
  DISCH_THEN(MP_TAC o SPEC `zz:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  REMOVE_THEN "RD" (MP_TAC o SPECL
   [`zz:((1->num)->B)#((1->num)->B)->bool`;
    `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)) u`]) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
  MATCH_MP_TAC INT_LTE_TRANS THEN
  EXISTS_TAC
   `isum {u:(((1->num)->B)#((1->num)->B)->bool)->bool} (dest_frag D)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[ISUM_SING]; ALL_TAC] THEN
  MATCH_MP_TAC ISUM_SUBSET_SIMPLE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `frag_support
       (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN SET_TAC[];
    REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; frag_support] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `&0 < curve_ord LN u (zz:((1->num)->B)#((1->num)->B)->bool)` THEN
    INT_ARITH_TAC;
    X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_place (k0,LN) (laurent_const (k0:B ring))
        (U:(((1->num)->B)#((1->num)->B)->bool)->bool)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) IN
        group_carrier(free_abelian_group
          {U | curve_place (k0,LN) (laurent_const (k0:B ring)) U})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `LN:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k0:B ring)`;
      `U:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `zz:((1->num)->B)#((1->num)->B)->bool`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th =
      `ring_sub LN (z:((1->num)->B)#((1->num)->B)->bool)
                (laurent_const k0 c0) = zz`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
      concl th =
      `curve_place (k0,LN) (laurent_const (k0:B ring))
        (U:(((1->num)->B)#((1->num)->B)->bool)->bool)`)) THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The places of L over a place u of LN along beta are finitely many: for x  *)
(* outside u they are poles of beta x.                                       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIBRE_FINITE = prove
 (`!(k0:B ring) (hq:real->B) N q u.
        field k0 /\ algebraically_closed_field k0 /\
        ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\ prime q /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) u
        ==> FINITE
             {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                              (laurent_const k0) W /\
                  {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                       hecke_beta_bar k0 N q x IN W} = u}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `?x. x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
        ~(x IN u)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `L = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC
   `f:((1->num)->B)#((1->num)->B)->bool = hecke_beta_bar k0 N q x` THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier L`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["f"; "L"] THEN REWRITE_TAC[hecke_beta_bar] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                   `x:((1->num)->B)#((1->num)->B)->bool`] X0NQ_HECKE_BAR_IN)
    THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!W. curve_place (k0,L) (laurent_const (k0:B ring)) W /\
        {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
             hecke_beta_bar k0 N q x IN W} = u
        ==> ~(curve_ord L W (f:((1->num)->B)#((1->num)->B)->bool) = &0) /\
            ~(f = ring_0 L)`
  (LABEL_TAC "WF") THENL
   [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~((f:((1->num)->B)#((1->num)->B)->bool) IN W)`
    ASSUME_TAC THENL
     [EXPAND_TAC "f" THEN ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k0:B ring`; `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `laurent_const (k0:B ring)`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `f:((1->num)->B)#((1->num)->B)->bool`]
       CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ASM_SMT_TAC[CURVE_PLACE_IMP]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `f:((1->num)->B)#((1->num)->B)->bool = ring_0 L` THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{}:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_THEN(fun th -> USE_THEN "WF" (MP_TAC o C MATCH_MP th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; curve_has_principal_divisors] THEN
  DISCH_THEN(MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `frag_support (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag)` THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
  X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  STRIP_TAC THEN
  USE_THEN "WF" (MP_TAC o SPEC
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The core of the fibre identity. For a function Y of the localized modular *)
(* ring that lies in every place W of L over every place U of LN with the    *)
(* specialization of u, and whose values at the places over u lie in v: the  *)
(* product Fr(r0 Y) * (r0 Y)(T^q) lies in sp u, and its value there is the   *)
(* product over the places W over u of the reductions of the values of Y at  *)
(* W, to the ramification indices.                                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIBRE_REDUCED_NORM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp u Y.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ ~(q divides N) /\
        ~(N = 0) /\ valuation_subring k0 v /\ prime q /\ field k /\
        ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        IMAGE red v = ring_carrier k /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) u /\
        Y IN ring_carrier(modular_function_field_bar k0 hq N) /\
        Y IN modular_localized (k0,k) v red N /\
        (!U W. curve_place (k0,modular_function_field_bar k0 hq N)
                           (laurent_const k0) U /\
               sp U = sp u /\
               curve_place (k0,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) W /\
               {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                    hecke_beta_bar k0 N q x IN W} =
               U
               ==> Y IN W) /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) W /\
             {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                  hecke_beta_bar k0 N q x IN W} = u
             ==> curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W Y IN v)
        ==> ring_mul (laurent_field k)
               (laurent_coeffmap (k,k) (\a. ring_pow k a q)
                  (modular_red_loc_hom (k0,k) v red N Y))
               (laurent_qexpand k q (modular_red_loc_hom (k0,k) v red N Y)) IN
            sp u /\
            curve_eval (k,x0_function_field k N) (laurent_const k) (sp u)
             (ring_mul (laurent_field k)
               (laurent_coeffmap (k,k) (\a. ring_pow k a q)
                  (modular_red_loc_hom (k0,k) v red N Y))
               (laurent_qexpand k q
                  (modular_red_loc_hom (k0,k) v red N Y))) =
            ring_product k
             {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                              (laurent_const k0) W /\
                  {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                       hecke_beta_bar k0 N q x IN W} = u}
             (\W. ring_pow k
                   (red (curve_eval
                          (k0,modular_function_field_bar k0 hq (N * q))
                          (laurent_const k0) W Y))
                   (ramification_index
                     (subring_generated (modular_function_field_bar k0 hq N) u,
                      subring_generated
                        (modular_function_field_bar k0 hq (N * q)) W)
                     (hecke_beta_bar k0 N q)
                     {x | x IN W /\
                          (x = ring_0(modular_function_field_bar k0 hq (N * q))
                           \/
                           ~(ring_inv
                              (modular_function_field_bar k0 hq (N * q))
                              x IN W))}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `v:B->bool`; `q:num`; `red:B->A`]
    X0NQ_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  ABBREV_TAC `LN = modular_function_field_bar (k0:B ring) hq N` THEN
  ABBREV_TAC `L = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC `r0 = modular_red_loc_hom (k0:B ring,k:A ring) v red N` THEN
  ABBREV_TAC
   `z = algebra_norm (LN,L) (hecke_alpha_bar (k0:B ring) N q)
          (hecke_beta_bar k0 N q Y)` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `{x:B | x IN v /\ (x = ring_0 k0 \/ ~(ring_inv k0 x IN v))}`;
    `red:B->A`; `Y:((1->num)->B)#((1->num)->B)->bool`]
   X0NQ_NORM_HECKE_BETA_LOCALIZED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!U. curve_place (k0,LN) (laurent_const (k0:B ring)) U /\
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->A)#((1->num)->A)->bool)->bool)) U = sp u
        ==> (z:((1->num)->B)#((1->num)->B)->bool) IN U`
  ASSUME_TAC THENL
   [X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `U:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `Y:((1->num)->B)#((1->num)->B)->bool`] X0NQ_FIBRE_NORM_VALUE) THEN
    ASM_REWRITE_TAC[hecke_alpha_bar] THEN ANTS_TAC THENL
     [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
      STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    is_var(rator(lhs(concl th))) &&
    fst(dest_var(rator(lhs(concl th)))) = "r0" &&
    rand(lhs(concl th)) = `z:((1->num)->B)#((1->num)->B)->bool`)) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `u:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `Y:((1->num)->B)#((1->num)->B)->bool`] X0NQ_FIBRE_NORM_VALUE) THEN
  ASM_REWRITE_TAC[hecke_alpha_bar] THEN ANTS_TAC THENL
   [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `u:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `u:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    X0NQ_FIBRE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `S = {W | curve_place (k0,L) (laurent_const (k0:B ring)) W /\
             {x | x IN ring_carrier LN /\ hecke_beta_bar k0 N q x IN W} =
             u}` THEN
  ABBREV_TAC
   `e = \W. ramification_index
             (subring_generated LN u,subring_generated L W)
             (hecke_beta_bar (k0:B ring) N q)
             {x | x IN W /\ (x = ring_0 L \/ ~(ring_inv L x IN W))}` THEN
  SUBGOAL_THEN
   `!W. W IN S
        ==> curve_eval (k0,L) (laurent_const (k0:B ring)) W Y IN v /\
            ring_pow k0 (curve_eval (k0,L) (laurent_const k0) W Y)
                     ((e:((((1->num)->B)#((1->num)->B)->bool)->bool)->num) W)
            IN v`
  (LABEL_TAC "VV") THENL
   [X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier LN /\
    curve_eval (k0,LN) (laurent_const (k0:B ring)) u z IN v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
        concl th =
        `curve_place (k0,LN) (laurent_const (k0:B ring))
          (u:(((1->num)->B)#((1->num)->B)->bool)->bool)`)) THEN
      ASM SET_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
      DISCH_TAC THEN
      USE_THEN "VV" (MP_TAC o SPEC
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXPAND_TAC "e" THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!W. ramification_index
          (subring_generated LN u,subring_generated L W)
          (hecke_beta_bar (k0:B ring) N q)
          {x | x IN W /\ (x = ring_0 L \/ ~(ring_inv L x IN W))} =
        (e:((((1->num)->B)#((1->num)->B)->bool)->bool)->num) W`
  ASSUME_TAC THENL [EXPAND_TAC "e" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `red:B->A`; `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `u:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `z:((1->num)->B)#((1->num)->B)->bool`] X0NQ_VALUE_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_PRODUCT THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `h = \W. ring_pow k0
             (curve_eval (k0,L) (laurent_const (k0:B ring)) W
                (Y:((1->num)->B)#((1->num)->B)->bool))
             ((e:((((1->num)->B)#((1->num)->B)->bool)->bool)->num) W)` THEN
  SUBGOAL_THEN
   `!W. (h:((((1->num)->B)#((1->num)->B)->bool)->bool)->B) W =
        ring_pow k0
          (curve_eval (k0,L) (laurent_const (k0:B ring)) W
             (Y:((1->num)->B)#((1->num)->B)->bool))
          ((e:((((1->num)->B)#((1->num)->B)->bool)->bool)->num) W)`
  ASSUME_TAC THENL [EXPAND_TAC "h" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!W. W IN S
        ==> (h:((((1->num)->B)#((1->num)->B)->bool)->bool)->B) W IN v`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product k0 S
      (h:((((1->num)->B)#((1->num)->B)->bool)->bool)->B) =
    ring_product (subring_generated k0 v) S h`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    EQ_TAC THEN SIMP_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(ISPECL
     [`h:((((1->num)->B)#((1->num)->B)->bool)->bool)->B`;
      `S:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`]
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT
       (check (fun th -> rand(concl th) = `red:B->A`) th)))) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `W1:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`subring_generated k0 (v:B->bool)`; `k:A ring`; `red:B->A`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`]
    CARRIER_SUBRING_GENERATED_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "VV" (MP_TAC o SPEC
    `W1:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

the_interface := mg_x0model_fibrepoly_saved_interface;;
type_invention_error := mg_x0model_fibrepoly_saved_tie;;
