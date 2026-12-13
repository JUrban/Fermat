(* ========================================================================= *)
(* Six general lemmas.                                                       *)
(*                                                                           *)
(* The q-expansion function field of a set of matrices of SL2(Z) over a      *)
(* field k is a field extension of k by the constants and contains j, which  *)
(* is transcendental over the constants. A number that is not 0 in a ring is *)
(* not 0 in a ring into which it embeds. The image of a transcendental       *)
(* element under a monomorphism of fields is neither 0 nor a number. A power *)
(* of x by an integer that is a unit modulo the order of x has the order of  *)
(* x; what a monomorphism of groups does to carriers, inverses, integer      *)
(* powers, equations and orders. The upper left entry of a matrix of         *)
(* Gamma_0(N) is a unit modulo N.                                            *)
(*                                                                           *)
(* Numeral priorities: complex, real, num, int from the top, pinned after    *)
(* the needs lines; the interface is restored at the end.                    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_dia_sep.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/jonefinite_alg.ml";;
type_invention_error := false;;
needs "FLT/jonefinite.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_joins.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_cusps.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jfibres.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0degree.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_ffk_deg.ml";;

let mg_mod_basics_saved_interface = !the_interface;;
let mg_mod_basics_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The q-expansion function field of a set of matrices of SL2(Z) as a field  *)
(* over the constants, with the transcendental element j.                    *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_CONSTANTS_BASICS = prove
 (`!(k:A ring) G.
        field k /\ G SUBSET group_carrier modular_group
        ==> field (qexp_function_field_c k G) /\
            ring_homomorphism (k,qexp_function_field_c k G)
                              (laurent_const k) /\
            field_extension (k,qexp_function_field_c k G) (laurent_const k) /\
            modular_jq k IN ring_carrier (qexp_function_field_c k G) /\
            transcendental_over (k,qexp_function_field_c k G)
                                (laurent_const k) (modular_jq k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`] QEXP_FIELD_LAURENT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_homomorphism (k:A ring,qexp_function_field_c k G) (laurent_const k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FFK_JQ_IN_QEXP_FUNCTION_FIELD_C;
               QEXP_FIELD_MODULAR_JQ_TRANSCENDENTAL] THEN
  ASM_REWRITE_TAC[field_extension] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* A number that is not 0 in a ring is not 0 in a ring into which it embeds. *)
(* The image of a transcendental element under a monomorphism is neither 0   *)
(* nor a number.                                                             *)
(* ------------------------------------------------------------------------- *)

let RING_OF_NUM_NONZERO_MONOMORPHIC_IMAGE = prove
 (`!(r:A ring) (r':B ring) f n.
        ring_monomorphism (r,r') f /\ ~(ring_of_num r n = ring_0 r)
        ==> ~(ring_of_num r' n = ring_0 r')`,
  MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM;
            RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let TRANSCENDENTAL_OVER_IMAGE_NOT_NUM = prove
 (`!(k:A ring) (l:B ring) (m:C ring) h f x.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        ring_monomorphism (l,m) f
        ==> ~(f x = ring_0 m) /\ !n. ~(f x = ring_of_num m n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (k:A ring,l:B ring) h /\
    ring_homomorphism (l,m:C ring) f /\ (x:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; transcendental_over;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k ==> ~((f:B->C) x = f ((h:A->B) a))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`]
      TRANSCENDENTAL_OVER_NE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ring_monomorphism; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 (k:A ring)`) THEN
    ASM_SMT_TAC[RING_0; RING_HOMOMORPHISM_0];
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num (k:A ring) n`) THEN
    ASM_SMT_TAC[RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* A power of x by a unit modulo the order of x has the order of x. The      *)
(* upper left entry of a matrix of Gamma_0(N) is a unit modulo N.            *)
(* ------------------------------------------------------------------------- *)

let GROUP_ELEMENT_ORDER_ZPOW_UNIT = prove
 (`!G (x:A) a d.
        x IN group_carrier G /\
        (a * d:int == &1) (mod &(group_element_order G x))
        ==> group_element_order G (group_zpow G x a) =
            group_element_order G x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_zpow G (x:A) a IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[GSYM GROUP_NPOW] THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN ASM_SIMP_TAC[GROUP_ZPOW_EQ_ID] THEN
  REWRITE_TAC[num_divides] THEN
  UNDISCH_TAC `(a * d:int == &1) (mod &(group_element_order G (x:A)))` THEN
  SPEC_TAC(`&(group_element_order G (x:A)):int`,`n:int`) THEN
  SPEC_TAC(`&k:int`,`m:int`) THEN CONV_TAC INTEGER_RULE);;

let GAMMA0_DIAGONAL_UNIT = prove
 (`!N gm. gm IN congruence_subgroup_0 N
  ==> ?d:int. (gm$1$1 * d == &1) (mod &N)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT]
  THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN EXISTS_TAC `d:int` THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  SPEC_TAC(`&N:int`,`n:int`) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* What a monomorphism of groups does, clause by clause.                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_MONOMORPHISM_CLAUSES = prove
 (`!(f:A->B) G H.
        group_monomorphism (G,H) f
        ==> (!x. x IN group_carrier G ==> f x IN group_carrier H) /\
            (!x. x IN group_carrier G
                 ==> f (group_inv G x) = group_inv H (f x)) /\
            (!x n. x IN group_carrier G
                   ==> f (group_zpow G x n) = group_zpow H (f x) n) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> (f x = f y <=> x = y)) /\
            (!x. x IN group_carrier G
                 ==> group_element_order H (f x) = group_element_order G x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_monomorphism]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ASM_MESON_TAC[GROUP_HOMOMORPHISM_INV];
    ASM_MESON_TAC[GROUP_HOMOMORPHISM_ZPOW];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_mod_basics_saved_interface;;
type_invention_error := mg_mod_basics_saved_tie;;
