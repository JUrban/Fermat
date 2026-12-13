(* ========================================================================= *)
(* The reduction of q-expansions is injective on the torsion prime to the    *)
(* residue characteristic.                                                   *)
(*                                                                           *)
(* k an algebraic closure of the rationals, v a valuation ring of k with     *)
(* maximal ideal m over a prime l not dividing M, H a subgroup of the units  *)
(* modulo M. Under the reduction inputs a degree-zero divisor class z of     *)
(* X_H(M) over k with n z = 0, l not dividing n, whose reduction is 0, is 0. *)
(*                                                                           *)
(* The proof, for n = q prime (QEXP_FIELD_GAUSS_COVERING_TORSION_INJECTIVE,  *)
(* for the q-expansion field of any G of finite index, given the equality    *)
(* of the genera and an integral series with transcendental reduction and    *)
(* equal degrees): the Gauss ring w with the place map of the reduction is   *)
(* a covering with one component of the q-expansion field, and on such a     *)
(* covering a divisor d with q d principal and with principal reduction is   *)
(* principal (QEXP_FIELD_GAUSS_COVERING_TORSION_INJECTIVE of                 *)
(* FLT/mg_qexp_cover_one.ml, by CURVE_CHART_TORSION_PRINCIPAL of             *)
(* FLT/mg_cover_one.ml).                                                     *)
(* The general n follows by induction on n.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

let mg_red_tors_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_good_end.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_red_galois.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/qexpresfield_int.ml";;
needs "FLT/modcurve_charpred.ml";;
needs "FLT/qexpresfield_gauss.ml";;
needs "FLT/mg_ffk_gaussrp.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_red_const.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_ops_exchange.ml";;
type_invention_error := false;;
needs "FLT/mg_g1_defs.ml";;
type_invention_error := false;;
needs "FLT/xhoperators.ml";;
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/curvekummergenus.ml";;
needs "FLT/binomialirred.ml";;
(* Priorities and flag as the file kummerpowroot.ml set them at this place. *)
type_invention_error := true;;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
needs "FLT/curveconstlspace.ml";;
needs "FLT/curveconstgenus.ml";;
needs "FLT/curveconstdescent.ml";;
needs "FLT/curvepic0finite.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_ffbar.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
needs "FLT/localfield_topology.ml";;
needs "FLT/localfield_absval.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_heckefinite.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_unitseries.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_eqfull.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
needs "FLT/jzerocusp.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_coeffsmul.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/valuation_dim.ml";;
(* The covering files. A load of this file alone reads them here for the     *)
(* first time: the files among them that pin no numeral priorities are read  *)
(* under the priorities of their other loads (the first line for the one     *)
(* file that is read with the complex numbers first), and the constant       *)
(* places is hidden meanwhile (one of them binds that name as a variable).   *)
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
let mg_red_tors_places_hidden = is_hidden "places";;
hide_constant "places";;
type_invention_error := false;;
needs "FLT/mg_qexp_cover_one.ml";;
if not mg_red_tors_places_hidden then unhide_constant "places";;
type_invention_error := true;;

let mg_red_tors_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The prime case, for the q-expansion field of G over k (which is the base  *)
(* change of the rational one), with the two inputs as hypotheses.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A homomorphism that is injective on the elements of prime order q,        *)
(* for every prime q other than l, is injective on the elements whose        *)
(* order is prime to l.                                                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_TORSION_INJECTIVE_OF_PRIMES = prove
 (`!(G:A group) (G':B group) f l.
        group_homomorphism (G,G') f /\
        (!q z. prime q /\ ~(q = l) /\ z IN group_carrier G /\
               group_pow G z q = group_id G /\ f z = group_id G'
               ==> z = group_id G)
        ==> !n z. ~(l divides n) /\ z IN group_carrier G /\
                  group_pow G z n = group_id G /\ f z = group_id G'
                  ==> z = group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pc")) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [UNDISCH_TAC `group_pow G (z:A) n = group_id G` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `z:A`] GROUP_POW_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `n':num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(l divides n') /\ ~(q:num = l) /\ ~(n' = 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[DIVIDES_LMUL];
      DISCH_THEN SUBST_ALL_TAC THEN
      ASM_MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(l divides q * 0)` THEN
      REWRITE_TAC[MULT_CLAUSES; DIVIDES_0]];
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPEC `n':num`) THEN
  ANTS_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n' = 1 * n'`] THEN
    REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `2 <= q ==> 1 < q`) THEN
    MATCH_MP_TAC PRIME_GE_2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "pc" MATCH_MP_TAC THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`G:A group`; `z:A`; `n':num`; `q:num`]
      GROUP_POW_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o SPECL [`z:A`; `n':num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[GROUP_POW_ID]]);;

let EQ_ZERO_OF_REDUCTION_QEXP_MOD_L_GAMMAH_EQ_ZERO_OF_NSMUL_EQ_ZERO =
  prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l v m t z.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
        prime l /\ ~(l divides M) /\ valuation_lies_over k (v,m) l /\
        reduction_inputs_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H}) /\
        ~(l divides t) /\
        z IN group_carrier (curve_pic0 (k,laurent_base_change
            (rational_field,k) h (xh_function_field M H)) (laurent_const k)) /\
        group_pow (curve_pic0 (k,laurent_base_change (rational_field,k) h
            (xh_function_field M H)) (laurent_const k)) z t =
        group_id (curve_pic0 (k,laurent_base_change (rational_field,k) h
            (xh_function_field M H)) (laurent_const k)) /\
        reduction_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H}) z =
        group_id (curve_pic0 (quotient_ring (subring_generated k v)
            m,xh_function_field_c (quotient_ring (subring_generated k v) m) M
            H) (laurent_const (quotient_ring (subring_generated k v) m)))
        ==> z = group_id (curve_pic0 (k,laurent_base_change (rational_field,k)
            h (xh_function_field M H)) (laurent_const k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `{n | &n IN (H:int->bool)}`]
    GAMMAH_FINITE_INDEX_T) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `G = gammaH M {n | &n IN (H:int->bool)}` THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let eq = el 3 (CONJUNCTS th) in
    RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN REWRITE_TAC[eq] THEN
    ASSUME_TAC eq THEN ASSUME_TAC(el 0 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `l:num`]
    VALUATION_LIES_OVER_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_QUOTIENT_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`curve_pic0 (k:B ring,qexp_function_field_c (k:B ring) G) (laurent_const
       k)`;
    `curve_pic0 (quotient_ring (subring_generated (k:B ring) v)
        m,qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
        m) G) (laurent_const (quotient_ring (subring_generated (k:B ring) v)
        m))`;
    `reduction_qexp_mod_l (k:B ring) h (v,m) G`; `l:num`]
   GROUP_HOMOMORPHISM_TORSION_INJECTIVE_OF_PRIMES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                     `G:mat2->bool`] REDUCTION_QEXP_MOD_L) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`q:num`;
          `z':(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`; `G:mat2->bool`;
        `l:num`; `q:num`] QEXP_FIELD_GAUSS_COVERING_TORSION_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
             `quotient_ring (subring_generated (k:B ring) v) m`]
         GENUS_XH_FUNCTION_FIELD_C_EQ_GENUS_XH_FUNCTION_FIELD_BAR) THEN
        ASM_REWRITE_TAC[xh_function_field; xh_function_field_c];
        MP_TAC(ISPECL
         [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
          `v:B->bool`; `m:B->bool`]
         EXISTS_TRANSCENDENTAL_FINRANK_ADJOIN_EQ_XH_FUNCTION_FIELD_C) THEN
        ASM_REWRITE_TAC[xh_function_field; xh_function_field_c]]];
    DISCH_THEN(MP_TAC o SPECL [`t:num`;
        `z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`]) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_red_tors_saved_interface;;
type_invention_error := mg_red_tors_saved_tie;;
