(* ========================================================================= *)
(* THE FROBENIUS SUBSTITUTION ON THE RESIDUE CURVE OF X_0(N): PRINCIPAL      *)
(* DIVISORS PUSH FORWARD.                                                    *)
(*                                                                           *)
(* Over an algebraically closed field k of characteristic q the substitution *)
(* f(q) |-> f(q^q) (laurent_qexpand k q) is an endomorphism of the function  *)
(* field x0_function_field k N of X_0(N) that fixes the constants and whose  *)
(* image is the field of q-th powers: a purely inseparable map of degree q   *)
(* (it sends j to j^q). The theorems of the tree for separable maps          *)
(* (CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE, CURVE_PRINCIPAL_DIVISORS_          *)
(* PUSHFORWARD of FLT/curvenorm.ml) do not apply to it. Here, in the         *)
(* vocabulary of the covering theory (curve_fundamental_identity and         *)
(* curve_pushforward_principal of FLT/mg_cover_corr_defs.ml):                *)
(*                                                                           *)
(*  CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_INPUTS  (general) an endomorphism  *)
(*     fr of a function field l over an algebraically closed field k of      *)
(*     characteristic p that fixes the constants and has the p^r-th powers   *)
(*     as its image is finite of degree p^r, satisfies the fundamental       *)
(*     identity, and pushes principal divisors forward to principal          *)
(*     divisors (CURVE_FROBENIUS_TYPE_ENDO_INPUTS and CURVE_FROBENIUS_TYPE_  *)
(*     ENDO_PUSHFORWARD_PRINCIPAL of FLT/jzerofrobmodl.ml in one             *)
(*     statement).                                                           *)
(*  X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS  the instance: laurent_       *)
(*     qexpand k q on x0_function_field k N is finite of degree q, has the   *)
(*     fundamental identity and pushes principal divisors forward.           *)
(*  X0_FUNCTION_FIELD_QEXPAND_PUSHFORWARD_PRINCIPAL  the two clauses that    *)
(*     the push forward law of FLT/mg_cover_one_push.ml asks of the          *)
(*     residue map of a degeneracy map of X_0(N q) in characteristic q.      *)
(*                                                                           *)
(*  CURVE_COVER_INPUTS_CONG_IMAGE  (general) the two notions depend on the   *)
(*     base field and its map only through the image of the base field.      *)
(*  X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS_BASE  hence the instance      *)
(*     over any base with the image of the constants of k: the form over     *)
(*     the constants of the residue curve of a covering (a subfield, with    *)
(*     the identity) that the laws of FLT/mg_cover_one_push.ml and           *)
(*     FLT/mg_cover_one_pull.ml ask.                                         *)
(*                                                                           *)
(* The file needs FLT/mg_cover_corr.ml (first: the covering vocabulary       *)
(* must be read before the files of the modular curves) and                  *)
(* FLT/heckefibregeompic0.ml; its text is read with num on top, then         *)
(* real, then int, and the interface and type_invention_error are restored   *)
(* at the end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

let mg_x0res_frobenius_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
needs "Multivariate/realanalysis.ml";;
needs "FLT/mg_cover_corr.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_int();;
needs "Library/integer.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "ANT/hensel.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/ideal_euler.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/linear_forms.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/hermite_inequality.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/classgroup_group.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/fractional_ideals.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/dedekind_criteria.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/power_basis.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/different.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/power_basis_index.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/different_extension.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/different_exponent.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/eisenstein.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/quadratic.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/quadratic_split.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/decomposition_field.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/conjugate_ideals.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/quadratic_ideals.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "Library/primitive.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/split_primes.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "EC/misc.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/ideal_norm_extension.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "EC/weierstrass.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/discriminant_extension.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "ANT/ufd.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "ANT/class_group_maps.ml";;
type_invention_error := false;;
needs "FLT/heckefibregeompic0.ml";;
type_invention_error := true;;

let mg_x0res_frobenius_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL: AN ENDOMORPHISM OF FROBENIUS TYPE.                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An endomorphism fr of a function field over an algebraically closed       *)
(* field of characteristic p that fixes the constants and has the p^r-th     *)
(* powers as its image: finite of degree p^r, with the fundamental identity, *)
(* and principal divisors push forward to principal divisors.                *)
(* ------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_INPUTS = prove
 (`!k (l:B ring) (h:A->B) fr p r t.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\
        ring_homomorphism (l,l) fr /\
        (!c. c IN ring_carrier k ==> fr (h c) = h c) /\
        prime p /\ ring_char k = p /\
        transcendental_over (k,l) h t /\
        finite_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        IMAGE fr (ring_carrier l) =
        IMAGE (\x. ring_pow l x (p EXP r)) (ring_carrier l)
        ==> finite_extension (l,l) fr /\
            extension_degree (l,l) fr = p EXP r /\
            curve_fundamental_identity (k,l,l) h fr /\
            curve_pushforward_principal (k,l,l) h fr`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe ac co hom fix pp ch tr fin img" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `fr:B->B`; `p:num`;
                 `r:num`; `t:B`] CURVE_FROBENIUS_TYPE_ENDO_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ffr")
   (CONJUNCTS_THEN2 (LABEL_TAC "deg") (LABEL_TAC "fid"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(fr:B->B) o (h:A->B)`; `h:A->B`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; DISCH_THEN(LABEL_TAC "cong")] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ffr" ACCEPT_TAC;
    USE_THEN "deg" ACCEPT_TAC;
    REWRITE_TAC[curve_fundamental_identity] THEN
    USE_THEN "cong" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "fid" ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[curve_pushforward_principal] THEN
  USE_THEN "cong" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`; `t:B`; `r:num`]
    FUNCTION_FIELD_FROBENIUS_POW_DEGREE) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `fr:B->B`; `p EXP r`;
                 `d:(B->bool)frag`]
    CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_PRINCIPAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXP_EQ_0] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_NZ];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
       [IN_CURVE_PRINCIPAL_DIVISORS]) THEN
      SIMP_TAC[]];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental identity and "principal divisors push forward to          *)
(* principal divisors" depend on the base field and its map only through the *)
(* image of the base field (CURVE_PLACE_CONG_IMAGE of                        *)
(* FLT/mg_cover_corr.ml). So a statement over a field of constants k         *)
(* with its embedding passes to the constants of the curve as a subfield,    *)
(* with the identity.                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_INPUTS_CONG_IMAGE = prove
 (`!(k1:M ring) (k2:A ring) (l:B ring) (l':C ring) h1 h2 j.
        IMAGE h1 (ring_carrier k1) = IMAGE h2 (ring_carrier k2)
        ==> (curve_fundamental_identity (k1,l,l') h1 j <=>
             curve_fundamental_identity (k2,l,l') h2 j) /\
            (curve_pushforward_principal (k1,l,l') h1 j <=>
             curve_pushforward_principal (k2,l,l') h2 j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k1:M ring`; `k2:A ring`; `l:B ring`; `h1:M->B`; `h2:A->B`]
    CURVE_PLACE_CONG_IMAGE) THEN
  MP_TAC(ISPECL [`k1:M ring`; `k2:A ring`; `l':C ring`;
                 `(j:B->C) o (h1:M->B)`; `(j:B->C) o (h2:A->B)`]
    CURVE_PLACE_CONG_IMAGE) THEN
  ASM_REWRITE_TAC[IMAGE_o] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[curve_fundamental_identity; curve_pushforward_principal]);;

(* ========================================================================= *)
(* THE RESIDUE CURVE OF X_0(N) IN CHARACTERISTIC q.                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The substitution f(q) |-> f(q^q) on the function field of X_0(N) over an  *)
(* algebraically closed field of characteristic q: finite of degree q, with  *)
(* the fundamental identity, and principal divisors push forward to          *)
(* principal divisors (its image is the field of q-th powers: X0_FUNCTION_   *)
(* FIELD_LAURENT_QEXPAND_POW_MEM_RANGE, _MEM_RANGE_POW of FLT/               *)
(* heckefibregeompic0.ml).                                                   *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS = prove
 (`!(k:A ring) q N.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0)
        ==> finite_extension (x0_function_field k N,x0_function_field k N)
              (laurent_qexpand k q) /\
            extension_degree (x0_function_field k N,x0_function_field k N)
              (laurent_qexpand k q) = q /\
            curve_fundamental_identity
              (k,x0_function_field k N,x0_function_field k N)
              (laurent_const k) (laurent_qexpand k q) /\
            curve_pushforward_principal
              (k,x0_function_field k N,x0_function_field k N)
              (laurent_const k) (laurent_qexpand k q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ perfect_field k` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `field_extension (k,x0_function_field (k:A ring) N) (laurent_const k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (x0_function_field k N,x0_function_field (k:A ring) N)
                    (laurent_qexpand k q)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION_LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand (k:A ring) q)
          (ring_carrier(x0_function_field k N)) =
    IMAGE (\x. ring_pow (x0_function_field k N) x (q EXP 1))
          (ring_carrier(x0_function_field k N))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN
    REWRITE_TAC[IN_IMAGE; EXP_1] THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->A)#((1->num)->A)->bool`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THENL
     [MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
        `y:((1->num)->A)#((1->num)->A)->bool`]
        X0_FUNCTION_FIELD_LAURENT_QEXPAND_MEM_RANGE_POW) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
        `y:((1->num)->A)#((1->num)->A)->bool`]
        X0_FUNCTION_FIELD_LAURENT_QEXPAND_POW_MEM_RANGE) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
    `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) q`; `q:num`;
    `1`; `modular_jq (k:A ring)`]
    CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_INPUTS) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[EXP_1]] THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL;
               X0_FUNCTION_FIELD_FINITE_OVER_JQ;
               X0_FUNCTION_FIELD_CURVE_OVER_PERFECT;
               LAURENT_QEXPAND_CONST; FIELD_EXTENSION_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The same over any base field kb with a map hb whose image is the image    *)
(* of the constants of k: for a covering with the residue curve              *)
(* (x0_function_field k N,laurent_const k o red) take kb = the constants of  *)
(* the residue curve (subfield_generated .. (IMAGE s v)) and hb = I.         *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS_BASE = prove
 (`!(k:A ring) q N (kb:M ring) hb.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\
        IMAGE hb (ring_carrier kb) = IMAGE (laurent_const k) (ring_carrier k)
        ==> finite_extension (x0_function_field k N,x0_function_field k N)
              (laurent_qexpand k q) /\
            extension_degree (x0_function_field k N,x0_function_field k N)
              (laurent_qexpand k q) = q /\
            curve_fundamental_identity
              (kb,x0_function_field k N,x0_function_field k N)
              hb (laurent_qexpand k q) /\
            curve_pushforward_principal
              (kb,x0_function_field k N,x0_function_field k N)
              hb (laurent_qexpand k q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`kb:M ring`; `k:A ring`; `x0_function_field (k:A ring) N`;
    `x0_function_field (k:A ring) N`;
    `hb:M->((1->num)->A)#((1->num)->A)->bool`; `laurent_const (k:A ring)`;
    `laurent_qexpand (k:A ring) q`] CURVE_COVER_INPUTS_CONG_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

the_interface := mg_x0res_frobenius_saved_interface;;
type_invention_error := mg_x0res_frobenius_saved_tie;;
