(* ========================================================================= *)
(* Periods of cusp forms of weight 2 on subgroups of SL2(Z): the period map  *)
(* as a class of H^1, its behaviour under restriction, conjugation and       *)
(* transfer, traces of forms, and the equivariance of the period map of the  *)
(* forms on Gamma_H(L) for the Hecke operators T_l, U_q and the diamond      *)
(* operators (modularity lifting, the automorphic side; Lemmas F5, F7 and    *)
(* F8, the last one for forms ON Gamma_H(L)).                                *)
(*                                                                           *)
(* One constant is defined:                                                  *)
(*                                                                           *)
(*   ml_period_hom G f  = RESTRICTION G (eperiod f), the period map "ES"     *)
(*                        of f on the set G of matrices (eperiod f x is the  *)
(*                        period cprim f (x i) - cprim f i of f along the    *)
(*                        integer matrix x: FLT/mf_periods.ml).              *)
(*                                                                           *)
(* The forms are the library's (Modular/: cusp_forms k G,                    *)
(* cusp_forms_character k n c, hecke_operator_level, diamond_operator), H^1  *)
(* is the carrier (cohcarrier_h1, cohcarrier_hecke_t, cohcarrier_diamond,    *)
(* period_parabolic_homs) with coefficients                                  *)
(* ring_module complex_ring. Main theorems:                                  *)
(*                                                                           *)
(*   MLCHP_PERIOD_HOM_PARABOLIC   (F5 P1) for a subgroup G of SL2(Z) and a   *)
(*     cusp form f of weight 2 on G, ml_period_hom G f is a parabolic        *)
(*     homomorphism of G (from PERIOD_MAP_OF_IN_PARABOLIC_HOMS).             *)
(*   MLCHP_PERIOD_HOM_RESTRICT    (F5 P2) restriction.                       *)
(*   MLCHP_PERIOD_SLASH_GEN, MLCHP_PERIOD_SLASH   (F5 P3) if h y = x h for   *)
(*     an integer matrix h of positive determinant, the period of            *)
(*     det(h) f|h along y is the period of f along x;                        *)
(*     MLCHP_PERIOD_HOM_SLASH is the same for the period maps.               *)
(*   MLCHP_PERIOD_HOM_TRANSFER    (F5 P4) the transfer from G' to G of the   *)
(*     period map of f is the period map of the trace of f (the sum of the   *)
(*     f|t over representatives t of the cosets G' t in G).                  *)
(*   MLCHP_TRACE_LEVEL_CUSP_FORMS_CHARACTER, MLCHP_PERIOD_HOM_TRACE_LEVEL    *)
(*     (F7) the trace from level L v to L (v dividing L) with the            *)
(*     representatives (1 0; L j 1), j < v.                                  *)
(*   MLCHP_PERIOD_HOM_HECKE_T, MLCHP_PERIOD_HOM_HECKE_U,                     *)
(*   MLCHP_PERIOD_HOM_DIAMOND     (F8) for a cusp form f of weight 2 on      *)
(*     Gamma_H(L): ES(T_l f) = T_l ES(f) for a prime l not dividing L,       *)
(*     ES(U_q f) = U_q ES(f) for every q dividing L, ES(<d> f) = <d> ES(f).  *)
(*     MLCHP_PERIOD_HOM_HECKE_GEN is the common form for an index m such     *)
(*     that the matrices of determinant m behind T_m are one double coset.   *)
(*     A cusp form on Gamma_H(L) is a cusp form on Gamma_1(L) that the       *)
(*     diamond operators <d>, d in H, fix (MLCHP_CUSP_FORMS_GAMMA_H).        *)
(*                                                                           *)
(* The proofs. One analytic lemma (MLCHP_EPERIOD_COSET_SUM): if the matrices *)
(* M k (k in a finite set) of positive determinant are permuted by right     *)
(* multiplication with a, M (q k) a = h k (M k) with h k fixing f, then the  *)
(* period along a of the sum of the det(M k) f|M k is the sum of the         *)
(* periods of f along the h k: the sum of the cprim f o M k is a primitive   *)
(* of that function, and two primitives differ by a constant. It gives P3    *)
(* (one matrix) and P4 (the inverses of the representatives of the left      *)
(* cosets that the transfer of Library/group_cohomology.ml uses). For F8,    *)
(* T_m on H^1 is by definition the transfer from Gamma_H(L) INTER Gamma^0(m) *)
(* of f o (conjugation by diag(1,m)); P3 and P4 turn T_m ES(f) into ES of    *)
(* m times the trace of f|diag(1,m), and that trace is T_m f by the          *)
(* library's HECKE_OPERATOR_LEVEL_REPRESENTATIVES with the representatives   *)
(* t^-1 diag(1,m) t (MLCHP_HECKE_OPERATOR_LEVEL_TRACE). The diamonds are P3  *)
(* with a matrix of Gamma_0(L). F7 is P4 and the library's                   *)
(* CUSP_FORMS_CHARACTER_TRACE.                                               *)
(*                                                                           *)
(* The needs lines, each with what the file takes from it:                   *)
(*                                                                           *)
(*   FLT/cohlevel.ml           the groups Gamma_H(L) and Gamma^0(m):         *)
(*                                  cohcarrier_gamma_h,                      *)
(*                                  cohcarrier_gamma0_upper,                 *)
(*                                  COHCARRIER_GAMMA_H_NORMAL,               *)
(*                                  COHCARRIER_CONJ_UPPER_IN_GAMMA_H         *)
(*   FLT/cohcarrier.ml         H^1 with T_m and the diamonds:                *)
(*                                  cohcarrier_h1, cohcarrier_hecke_t,       *)
(*                                  COHCARRIER_HECKE_T_APPLY,                *)
(*                                  COHCARRIER_DIAMOND_EQ_RAW                *)
(*   FLT/cohlowersym.ml        LEFT_COSETS_REPRESENTATIVE                    *)
(*   FLT/cohparabolic.ml       period_parabolic_homs,                        *)
(*                                  RING_MATRIX_TRACE_INTEGER_MAT2           *)
(*   FLT/mf_modular_bridge.ml  the bridge between FLT's forms and            *)
(*                                  the library's; it brings                 *)
(*                                  the library Modular/ and the             *)
(*                                  periods (FLT/mf_periods.ml)              *)
(*   FLT/cohperiodmap.ml       PERIOD_MAP_OF_IN_PARABOLIC_HOMS               *)
(*                                                                           *)
(* The lines stand in an order in which a fresh load reads every file under  *)
(* the numeral priorities under which a fresh load of the needs line that    *)
(* brings it reads it: first the four files of the carriers, which do not    *)
(* set their priorities, then the bridge, which pins its own, then           *)
(* FLT/cohperiodmap.ml. For this last line it takes one pin:                 *)
(* prioritize_num, _real, _complex, _int (int on top) before it; after it    *)
(* the order complex, real, num, int is set again.                           *)
(* type_invention_error is switched off before every needs line.             *)
(*                                                                           *)
(* The first section holds the general lemmas. The file pins the numeral     *)
(* priorities after its needs lines and restores the interface at its end.   *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 56 theorems of this file are kept.  *)

let ml_aut_chiperiod_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohlevel.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier.ml";;
type_invention_error := false;;
needs "FLT/cohlower.ml";;
needs "FLT/cohcarrier_calculus.ml";;
type_invention_error := false;;
needs "FLT/cohparabolic.ml";;
type_invention_error := false;;
needs "FLT/mf_modular_bridge.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/cohperiodmap.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

let ml_aut_chiperiod_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Left cosets and representatives of right cosets. The transfer of          *)
(* Library/group_cohomology.ml runs over the left cosets x h of a subgroup h *)
(* with the representatives @y. y IN c; their inverses are a set of          *)
(* representatives of the right cosets h t, in the form in which             *)
(* Library/grouptheory.ml (RIGHT_COSET_REPRESENTATIVES_EXIST) and            *)
(* Modular/subgroup_forms.ml state it. If the right cosets have a finite set *)
(* of representatives, the left cosets are finitely many.                    *)
(* ------------------------------------------------------------------------- *)

let MLCHP_LEFT_COSETS_INV_REPRESENTATIVES = prove
 (`!G (h:A->bool).
        h subgroup_of G
        ==> (!c c'. c IN {left_coset G x h |x| x IN group_carrier G} /\
                    c' IN {left_coset G x h |x| x IN group_carrier G} /\
                    group_inv G (@y. y IN c) = group_inv G (@y. y IN c')
                    ==> c = c') /\
            IMAGE (\c. group_inv G (@y. y IN c))
                  {left_coset G x h |x| x IN group_carrier G}
            SUBSET group_carrier G /\
            (!x. x IN group_carrier G
                 ==> ?!t. t IN IMAGE (\c. group_inv G (@y. y IN c))
                                {left_coset G x h |x| x IN group_carrier G} /\
                          x IN right_coset G h t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ABBREV_TAC
   `ks = {left_coset G x (h:A->bool) |x| x IN group_carrier G}` THEN
  SUBGOAL_THEN
   `!c. c IN ks
        ==> (@y:A. y IN c) IN c /\ (@y. y IN c) IN group_carrier G /\
            left_coset G (@y. y IN c) h = c`
  (LABEL_TAC "rep") THENL
   [X_GEN_TAC `c:A->bool` THEN EXPAND_TAC "ks" THEN DISCH_TAC THEN
    MATCH_MP_TAC LEFT_COSETS_REPRESENTATIVE THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x c. x IN group_carrier G /\ c IN ks
          ==> (x IN right_coset G h (group_inv G (@y:A. y IN c)) <=>
               left_coset G (group_inv G x) h = c)`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "rep" (MP_TAC o SPEC `c:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]))) THEN
    ASM_SIMP_TAC[IN_RIGHT_COSET_INV; LEFT_COSET_EQ; GROUP_INV;
                 GROUP_INV_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:A->bool`; `c':A->bool`] THEN STRIP_TAC THEN
    REMOVE_THEN "rep" (fun th ->
      MP_TAC(SPEC `c':A->bool` th) THEN MP_TAC(SPEC `c:A->bool` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1"))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2"))) THEN
    SUBGOAL_THEN `(@y:A. y IN c) = (@y. y IN c')` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `(@y:A. y IN c)`; `(@y:A. y IN c')`]
        GROUP_INV_EQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "e1" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "e2" (SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC GROUP_INV THEN
    USE_THEN "rep" (MP_TAC o SPEC `c:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `left_coset G (group_inv G x) (h:A->bool) IN ks`
  ASSUME_TAC THENL
   [EXPAND_TAC "ks" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `group_inv G (x:A)` THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC
     `group_inv G (@y:A. y IN left_coset G (group_inv G x) h)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `left_coset G (group_inv G x) (h:A->bool)` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "key" (MP_TAC o SPECL
       [`x:A`; `left_coset G (group_inv G x) (h:A->bool)`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC THEN REFL_TAC]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
    X_GEN_TAC `c':A->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `c:A->bool = c'` (fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "key" (fun th ->
      MP_TAC(SPECL [`x:A`; `c':A->bool`] th) THEN
      MP_TAC(SPECL [`x:A`; `c:A->bool`] th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let MLCHP_FINITE_LEFT_COSETS = prove
 (`!G (h:A->bool) r.
        h subgroup_of G /\ FINITE r /\ r SUBSET group_carrier G /\
        (!x. x IN group_carrier G
             ==> ?t. t IN r /\ x IN right_coset G h t)
        ==> FINITE {left_coset G x h |x| x IN group_carrier G}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\t:A. left_coset G (group_inv G t) h) r` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_inv G (x:A)`) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `group_inv G (x:A) IN right_coset G h t` THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET; LEFT_COSET_EQ; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Products of integer matrices with elements of the modular group: the      *)
(* inverse of the group is the inverse for ring_matrix_mul integer_ring, and *)
(* it cancels on the right of any integer matrix.                            *)
(* ------------------------------------------------------------------------- *)

let MLCHP_MODULAR_MATRIX_MUL_INV = prove
 (`!u. u IN group_carrier modular_group
       ==> ring_matrix_mul integer_ring u (group_inv modular_group u) =
           ring_matrix_1 integer_ring /\
           ring_matrix_mul integer_ring (group_inv modular_group u) u =
           ring_matrix_1 integer_ring`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM MODULAR_GROUP_MUL; GSYM MODULAR_GROUP_ID] THEN
  ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL_LINV]);;

let MLCHP_MODULAR_MATRIX_MUL_CANCEL = prove
 (`!(x:int^2^2) u.
        u IN group_carrier modular_group
        ==> ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring x u)
              (group_inv modular_group u) = x /\
            ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring x (group_inv modular_group u))
              u = x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC; MLCHP_MODULAR_MATRIX_MUL_INV;
               INTEGER_MATRIX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The period of a sum of slashes (eperiod of FLT/mf_periods.ml). Let        *)
(* the matrices m k, k in a finite set s, have positive determinants, let a  *)
(* be in SL2(Z), and let q be an injection of s into itself with m (q k) a = *)
(* h k (m k), where h k is in SL2(Z) and fixes f. Then for a function f'     *)
(* that is on the upper half-plane the sum of the det(m k) f|(m k), the      *)
(* period of f' along a is the sum of the periods of f along the h k. No     *)
(* invariance of f' is asked: the sum of the cprim f o (m k) is a primitive  *)
(* of f', and two primitives on the upper half-plane differ by a constant.   *)
(* This contains EPERIOD_HSUM (the case Gamma_0(N), s a set of Hecke         *)
(* matrices).                                                                *)
(* ------------------------------------------------------------------------- *)

let MLCHP_EPERIOD_COSET_SUM = prove
 (`!(s:A->bool) (m:A->mat2) (h:A->mat2) (q:A->A) f f' a.
        FINITE s /\ f holomorphic_on upper_halfplane /\
            a IN group_carrier modular_group /\
        (!k. k IN s ==> &0 < ring_matrix_det integer_ring(m k)) /\
        (!k. k IN s ==> q k IN s) /\
        (!k k'. k IN s /\ k' IN s /\ q k = q k' ==> k = k') /\
        (!k. k IN s
             ==> h k IN group_carrier modular_group /\
                 (!w. w IN upper_halfplane
                  ==> modular_slash (&2) (h k) f w = f w) /\
                 ring_matrix_mul integer_ring (m(q k)) a =
                     ring_matrix_mul integer_ring (h k) (m k)) /\
        (!z. z IN upper_halfplane
             ==> f' z =
                 vsum s
                     (\k. Cx(real_of_int(ring_matrix_det integer_ring(m k))) *
                                    modular_slash (&2) (m k) f z))
        ==> eperiod f' a = vsum s (\k. eperiod f (h k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pos")
   (CONJUNCTS_THEN2 (LABEL_TAC "qin") (CONJUNCTS_THEN2 (LABEL_TAC "qinj")
   (CONJUNCTS_THEN2 (LABEL_TAC "hk") (LABEL_TAC "fsum")))))))) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring(a:mat2) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\z. vsum s (\k:A. cprim f (fractional_linear (m k) z)))
             has_complex_derivative f' z) (at z)`
  (LABEL_TAC "prim") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `vsum s
         (\k:A. Cx(real_of_int(ring_matrix_det integer_ring(m k))) *
          modular_slash (&2) (m k) f z) =
      vsum s (\k. (f:complex->complex)(fractional_linear (m k) z) *
                  (Cx(real_of_int(ring_matrix_det integer_ring(m k))) /
                   automorphy_factor (m k) z pow 2))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN
      REWRITE_TAC[SLASH_APPLY; complex_div; COMPLEX_MUL_AC];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <
        ring_matrix_det integer_ring((m:A->mat2) k)` ASSUME_TAC THENL
     [USE_THEN "pos" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z. cprim f (fractional_linear ((m:A->mat2) k) z)) =
         cprim f o fractional_linear (m k)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR THEN
      MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CPRIM_AT THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f':complex->complex) holomorphic_on
      upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC
     `\z. vsum s (\k:A. Cx(real_of_int(ring_matrix_det integer_ring(m k))) *
                        modular_slash (&2) (m k) f z)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pos" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f':complex->complex`; `cprim f'`;
    `\z. vsum s (\k:A. cprim f (fractional_linear (m k) z))`]
   UHP_PRIMITIVE_UNIQUE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CPRIM_AT THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "c")) THEN
  SUBGOAL_THEN `fractional_linear a ii IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [eperiod] THEN
  REMOVE_THEN "c" (fun th ->
    MP_TAC(SPEC `fractional_linear a ii` th) THEN MP_TAC(SPEC `ii` th)) THEN
  ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!k:A. k IN s
          ==> cprim f (fractional_linear (m(q k)) (fractional_linear a ii)) =
              cprim f (fractional_linear (m k) ii) + eperiod f (h k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(q:A->A) k IN s` ASSUME_TAC THENL
     [USE_THEN "qin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 < ring_matrix_det integer_ring((m:A->mat2) k) /\
         &0 < ring_matrix_det integer_ring(m((q:A->A) k))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "pos" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "hk" (MP_TAC o SPEC `k:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `~(ring_matrix_det integer_ring(m((q:A->A) k):mat2) = &0) /\
      ~(ring_matrix_det integer_ring((h:A->mat2) k) = &0) /\
          &0 < ring_matrix_det integer_ring(a:mat2)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(h:A->mat2) k IN
        group_carrier modular_group`; `ring_matrix_det integer_ring(a:mat2) =
            &1`;
        `&0 < ring_matrix_det integer_ring(m((q:A->A) k):mat2)`] THEN
      REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear ((m:A->mat2) k) ii IN
        upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `fractional_linear (m((q:A->A) k)) (fractional_linear a ii) =
      fractional_linear ((h:A->mat2) k) (fractional_linear (m k) ii)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `fractional_linear
      (ring_matrix_mul integer_ring (m((q:A->A) k)) (a:mat2)) ii` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
        ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
        ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`f:complex->complex`; `cprim f`; `(h:A->mat2) k`;
                  `fractional_linear ((m:A->mat2) k) ii`] EPERIOD_PRIMITIVE)
                  THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CPRIM_AT THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\k:A. cprim f (fractional_linear (m k) (fractional_linear a ii))`;
    `q:A->A`; `s:A->bool`]
   VSUM_INJECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(COMPLEX_RING
   `x = v1 + v2 ==> (x + c) - (v1 + c):complex = v2`) THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD] THEN MATCH_MP_TAC VSUM_EQ THEN
  ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Two small facts: in a group, a t = x b gives a^-1 x = t b^-1 (the form in *)
(* which GROUP_TRANSFER_ELEMENT is used below); an integer with square 4 is  *)
(* 2 or -2.                                                                  *)
(* ------------------------------------------------------------------------- *)

let MLCHP_GROUP_MUL_SHIFT = prove
 (`!G a t x b:A.
        a IN group_carrier G /\ t IN group_carrier G /\
        x IN group_carrier G /\ b IN group_carrier G /\
        group_mul G a t = group_mul G x b
        ==> group_mul G (group_inv G a) x = group_mul G t (group_inv G b)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_inv G a)
      (group_mul G (group_mul G x b) (group_inv G b)):A` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                 GROUP_MUL_RINV; GROUP_MUL_RID];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_LID]]);;

let MLCHP_INT_POW_2_EQ_4 = prove
 (`!t:int. t pow 2 = &4 ==> t = &2 \/ t = -- &2`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t - &2) * (t + &2):int = &0` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    REWRITE_TAC[INT_ENTIRE] THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* The period of a function along an integer matrix (eperiod on the          *)
(* library's type of matrices), and the period map of a function on a set    *)
(* of matrices.                                                              *)
(* ========================================================================= *)

let ml_period_hom = new_definition
 `ml_period_hom (G:int^2^2->bool) (f:complex->complex) =
        RESTRICTION G (eperiod f)`;;

(* ------------------------------------------------------------------------- *)
(* The period of a sum of slashes, in the library's notions.                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Conjugation (Lemma F5 (P3)): if h y = x h for an integer matrix h of      *)
(* positive determinant and x fixes f, the period of det(h) f|h along y is   *)
(* the period of f along x (the slash operator has no determinant factor).   *)
(* ------------------------------------------------------------------------- *)

let MLCHP_PERIOD_SLASH_GEN = prove
 (`!f h x y.
        f holomorphic_on upper_halfplane /\
        &0 < ring_matrix_det integer_ring h /\
        x IN group_carrier modular_group /\
        y IN group_carrier modular_group /\
        (!w. w IN upper_halfplane ==> modular_slash (&2) x f w = f w) /\
        ring_matrix_mul integer_ring h y = ring_matrix_mul integer_ring x h
        ==> eperiod
             (\z. Cx(real_of_int(ring_matrix_det integer_ring h)) *
                  modular_slash (&2) h f z) y =
            eperiod f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{0}`; `\k:num. (h:int^2^2)`; `\k:num. (x:int^2^2)`; `\k:num. k`;
    `f:complex->complex`;
    `\z. Cx(real_of_int(ring_matrix_det integer_ring (h:int^2^2))) *
         modular_slash (&2) h f z`;
    `y:int^2^2`] MLCHP_EPERIOD_COSET_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING] THEN MESON_TAC[];
    REWRITE_TAC[VSUM_SING]]);;

let MLCHP_PERIOD_SLASH = prove
 (`!f h x y.
        f holomorphic_on upper_halfplane /\
        h IN group_carrier modular_group /\
        x IN group_carrier modular_group /\
        y IN group_carrier modular_group /\
        (!w. w IN upper_halfplane ==> modular_slash (&2) x f w = f w) /\
        group_mul modular_group h y = group_mul modular_group x h
        ==> eperiod (modular_slash (&2) h f) y = eperiod f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `h:int^2^2`; `x:int^2^2`;
                `y:int^2^2`] MLCHP_PERIOD_SLASH_GEN) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (h:int^2^2) = &1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_MODULAR_GROUP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM MODULAR_GROUP_MUL; INT_LT_01; int_of_num_th;
                  COMPLEX_MUL_LID; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Lemma F5 (P1): the period map of a cusp form of weight 2 on a subgroup G  *)
(* of SL2(Z) is a parabolic homomorphism of G (period_parabolic_homs of      *)
(* FLT/cohparabolic.ml). This is PERIOD_MAP_OF_IN_PARABOLIC_HOMS             *)
(* (FLT/cohperiodmap.ml) carried to the library's matrices and forms.        *)
(* (P2): restriction to a subset.                                            *)
(* ------------------------------------------------------------------------- *)

let MLCHP_PERIOD_HOM_PARABOLIC = prove
 (`!G f. G subgroup_of modular_group /\ f IN cusp_forms (&2) G
         ==> ml_period_hom G f IN
             period_parabolic_homs G (ring_module complex_ring)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`{u:mat2 | u IN G}`; `f:complex->complex`]
    PERIOD_MAP_OF_IN_PARABOLIC_HOMS) THEN
  SUBGOAL_THEN `IMAGE I {u:mat2 | u IN G} = G`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_I; IN_GSPEC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[cusp_form; IN_GSPEC; IMAGE_I] THEN
  REWRITE_TAC[sl2z_parabolic_hom; sl2z_parabolic; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(G:int^2^2->bool) subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM modular_group]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:int^2^2. x IN G ==> x IN group_carrier modular_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; ml_period_hom;
              RESTRICTION_IN_EXTENSIONAL; ring_module; FST] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RESTRICTION_SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED; RING_ADDITIVE_GROUP;
                 COMPLEX_RING_CLAUSES; SUBSET_UNIV] THEN
    REWRITE_TAC[GSYM modular_group;
                MODULAR_GROUP_MUL] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[period_parabolic_hom; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[] THEN X_GEN_TAC `u:mat2` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MLCHP_INT_POW_2_EQ_4 THEN
    UNDISCH_TAC
     `ring_matrix_trace integer_ring ((u:mat2)) pow 2 = &4` THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV)
     [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[RING_MATRIX_TRACE_INTEGER_MAT2]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma F5 (P4): the transfer of the period map is the period map of the    *)
(* trace. G' SUBSET G are subgroups of SL2(Z); the transfer runs over the    *)
(* left cosets c of G' in G with the transfer elements                       *)
(* group_transfer_element .. x c = r(x c)^-1 x r(c), r(c) = @y. y IN c       *)
(* (Library/group_cohomology.ml). First the facts on these elements in the   *)
(* form used here, then the transfer with the trace over the inverses of     *)
(* the r(c), then the trace over any set of representatives of the right     *)
(* cosets G' t in G (in the form of Modular/subgroup_forms.ml).              *)
(* ------------------------------------------------------------------------- *)

let MLCHP_TRANSFER_ELEMENT_FACTS = prove
 (`!G G' x c.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\ x IN G /\
        c IN {left_coset (subgroup_generated modular_group G) y G' |y|
              y IN G}
        ==> left_coset (subgroup_generated modular_group G) x c IN
            {left_coset (subgroup_generated modular_group G) y G' |y|
             y IN G} /\
            (@y. y IN c) IN G /\
            (@y. y IN left_coset (subgroup_generated modular_group G) x c)
            IN G /\
            group_transfer_element (subgroup_generated modular_group G) x c
            IN G' /\
            group_mul modular_group
              (@y. y IN left_coset (subgroup_generated modular_group G) x c)
              (group_transfer_element
                 (subgroup_generated modular_group G) x c) =
            group_mul modular_group x (@y. y IN c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated modular_group G) = (G:int^2^2->bool) /\
    G' subgroup_of subgroup_generated modular_group G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (G:int^2^2->bool)`;
    `G':int^2^2->bool`; `x:int^2^2`; `c:int^2^2->bool`]
   GROUP_TRANSFER_ELEMENT) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED]);;

let MLCHP_PERIOD_TRANSFER_LEFT_COSETS = prove
 (`!G G' f x.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\
        FINITE {left_coset (subgroup_generated modular_group G) y G' |y|
                y IN G} /\
        f holomorphic_on upper_halfplane /\
        (!y w. y IN G' /\ w IN upper_halfplane
               ==> modular_slash (&2) y f w = f w) /\
        x IN G
        ==> vsum {left_coset (subgroup_generated modular_group G) y G' |y|
                  y IN G}
                 (\c. eperiod f
                       (group_transfer_element
                         (subgroup_generated modular_group G) x c)) = eperiod
             (\z. vsum {left_coset (subgroup_generated modular_group G) y G'
                        |y| y IN G}
                       (\c. modular_slash (&2)
                              (group_inv modular_group (@y. y IN c)) f z)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!y:int^2^2. y IN G ==> y IN group_carrier modular_group) /\
    (!y:int^2^2. y IN G' ==> y IN group_carrier modular_group)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `ks = {left_coset (subgroup_generated modular_group G) y
            (G':int^2^2->bool) |y| y IN G}` THEN
  SUBGOAL_THEN
   `!c. c IN ks
        ==> left_coset (subgroup_generated modular_group G) x c IN ks /\
            (@y. y IN c) IN G /\
            (@y. y IN left_coset (subgroup_generated modular_group G) x c)
            IN G /\
            group_transfer_element (subgroup_generated modular_group G) x c
            IN G' /\
            group_mul modular_group
              (@y. y IN left_coset (subgroup_generated modular_group G) x c)
              (group_transfer_element
                 (subgroup_generated modular_group G) x c) =
            group_mul modular_group x (@y. y IN c)`
  (LABEL_TAC "te") THENL
   [X_GEN_TAC `c:int^2^2->bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`G:int^2^2->bool`; `G':int^2^2->bool`; `x:int^2^2`;
                  `c:int^2^2->bool`] MLCHP_TRANSFER_ELEMENT_FACTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ks
        ==> ring_matrix_det integer_ring
              (group_inv modular_group (@y:int^2^2. y IN c)) = &1`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `c:int^2^2->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(@y:int^2^2. y IN c) IN G` ASSUME_TAC THENL
     [USE_THEN "te" (MP_TAC o SPEC `c:int^2^2->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM IN_MODULAR_GROUP] THEN MATCH_MP_TAC GROUP_INV THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ks:(int^2^2->bool)->bool`;
    `\c:int^2^2->bool. group_inv modular_group (@y. y IN c)`;
    `\c:int^2^2->bool.
        group_transfer_element (subgroup_generated modular_group G) x c`;
    `\c:int^2^2->bool.
        left_coset (subgroup_generated modular_group G) x c`;
    `f:complex->complex`;
    `\z. vsum ks (\c:int^2^2->bool.
                    modular_slash (&2)
                      (group_inv modular_group (@y. y IN c)) f z)`;
    `x:int^2^2`] MLCHP_EPERIOD_COSET_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[INT_LT_01];
      X_GEN_TAC `c:int^2^2->bool` THEN DISCH_TAC THEN
      USE_THEN "te" (MP_TAC o SPEC `c:int^2^2->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL
       [`subgroup_generated modular_group (G:int^2^2->bool)`;
        `G':int^2^2->bool`; `x:int^2^2`] LEFT_COSETS_LEFT_MUL) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   SUBGROUP_OF_SUBGROUP_GENERATED] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
      X_GEN_TAC `c:int^2^2->bool` THEN DISCH_TAC THEN
      USE_THEN "te" (MP_TAC o SPEC `c:int^2^2->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
        MATCH_MP_TAC MLCHP_GROUP_MUL_SHIFT THEN ASM_SIMP_TAC[]];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:int^2^2->bool` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[int_of_num_th; COMPLEX_MUL_LID]];
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let MLCHP_LEFT_COSETS_TRACE = prove
 (`!k G G' r f z.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\ FINITE r /\ r SUBSET G /\
        (!x. x IN G
             ==> ?!t. t IN r /\ x IN right_coset modular_group G' t) /\
        (!y w. y IN G' /\ w IN upper_halfplane
               ==> modular_slash k y f w = f w) /\
        z IN upper_halfplane
        ==> vsum {left_coset (subgroup_generated modular_group G) y G' |y|
                  y IN G}
                 (\c. modular_slash k
                        (group_inv modular_group (@y. y IN c)) f z) =
            vsum r (\t. modular_slash k t f z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rep")
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated modular_group G) = (G:int^2^2->bool) /\
    G' subgroup_of subgroup_generated modular_group G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:int^2^2. x IN G
                ==> ?t. t IN r /\ x IN right_coset modular_group G' t`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `x:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (G:int^2^2->bool)`;
    `G':int^2^2->bool`] MLCHP_LEFT_COSETS_INV_REPRESENTATIVES) THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (G:int^2^2->bool)`;
    `G':int^2^2->bool`; `r:int^2^2->bool`] MLCHP_FINITE_LEFT_COSETS) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                  RIGHT_COSET_SUBGROUP_GENERATED] THEN
  ABBREV_TAC
   `ks = {left_coset (subgroup_generated modular_group G) y
            (G':int^2^2->bool) |y| y IN G}` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `G':int^2^2->bool`; `r:int^2^2->bool`;
    `IMAGE (\c:int^2^2->bool. group_inv modular_group (@y. y IN c)) ks`;
    `f:complex->complex`; `z:complex`] MODULAR_FORMS_TRACE_UNIQUE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`\c:int^2^2->bool. group_inv modular_group (@y. y IN c)`;
    `\x:int^2^2. modular_slash k x f z`; `ks:(int^2^2->bool)->bool`]
   VSUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]);;

(* ========================================================================= *)
(* The groups Gamma_H(L) (cohcarrier_gamma_h L H of FLT/cohlevel.ml)         *)
(* and the forms on them.                                                    *)
(* ========================================================================= *)

let MLCHP_GAMMA_H_SUBGROUP = prove
 (`!L H. H subgroup_of unit_group(integer_mod_ring L)
         ==> cohcarrier_gamma_h L H subgroup_of modular_group /\
             congruence_subgroup_1 L SUBSET cohcarrier_gamma_h L H /\
             cohcarrier_gamma_h L H SUBSET congruence_subgroup_0 L`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[modular_group; COHCARRIER_GAMMA_H_SUBGROUP];
    REWRITE_TAC[SUBSET; IN_CONGRUENCE_SUBGROUP_1_ALT; cohcarrier_gamma_h;
                IN_ELIM_THM] THEN
    X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
    SUBGOAL_THEN
     `(x:int^2^2)$2$2 rem &L = group_id(unit_group(integer_mod_ring L))`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING; INT_REM_EQ] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[IN_SUBGROUP_ID]];
    REWRITE_TAC[COHCARRIER_GAMMA_H_SUBSET_GAMMA0]]);;

(* Gamma_0(L) normalizes Gamma_H(L): for u in Gamma_0(L) and y in Gamma_H(L) *)
(* the conjugate u y u^-1 is in Gamma_H(L), and u y = (u y u^-1) u as        *)
(* integer matrices (the hypothesis of the general slash,                    *)
(* MODULAR_SLASH_CUSP_FORMS, and of the conjugation lemma above).            *)

let MLCHP_GAMMA_H_NORMALIZED = prove
 (`!L H u y.
        u IN congruence_subgroup_0 L /\ y IN cohcarrier_gamma_h L H
        ==> group_mul modular_group u
              (group_mul modular_group y (group_inv modular_group u)) IN
            cohcarrier_gamma_h L H /\
            ring_matrix_mul integer_ring u y =
            ring_matrix_mul integer_ring
              (group_mul modular_group u
                (group_mul modular_group y (group_inv modular_group u))) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[modular_group] THEN MATCH_MP_TAC COHCARRIER_GAMMA_H_NORMAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `u IN group_carrier modular_group /\ y IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`L:num`; `H:int->bool`]
      COHCARRIER_GAMMA_H_SUBSET_GAMMA0) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `y:int^2^2`) THEN
    UNDISCH_TAC `(u:int^2^2) IN congruence_subgroup_0 L` THEN
    ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
               GROUP_MUL_LINV; GROUP_MUL_RID]);;

let MLCHP_PERIOD_HOM_IN_H1 = prove
 (`!L H f.
        H subgroup_of unit_group(integer_mod_ring L) /\
        f IN cusp_forms (&2) (cohcarrier_gamma_h L H)
        ==> ml_period_hom (cohcarrier_gamma_h L H) f IN
            group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`cohcarrier_gamma_h L H`; `f:complex->complex`]
    MLCHP_PERIOD_HOM_PARABOLIC) THEN
  ASM_SIMP_TAC[MLCHP_GAMMA_H_SUBGROUP] THEN
  MP_TAC(ISPECL [`complex_ring`; `L:num`; `H:int->bool`;
                 `ring_module complex_ring`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A cusp form on Gamma_H(L) is a cusp form on Gamma_1(L) that the diamond   *)
(* operators <d>, d in H, fix (the corrected hypothesis of Lemma F8). Forms  *)
(* with a character that is trivial on H are forms on Gamma_H(L).            *)
(* ------------------------------------------------------------------------- *)

let MLCHP_CUSP_FORMS_CHARACTER_GAMMA_H = prove
 (`!L H k chi f.
        (!d. d IN H ==> chi(num_of_int d) = Cx(&1)) /\
        f IN cusp_forms_character k L chi
        ==> f IN cusp_forms k (cohcarrier_gamma_h L H)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_CUSP_FORMS_CHARACTER; IN_CUSP_FORMS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`x:int^2^2`; `z:complex`] THEN
  REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM; INTEGER_MOD_RING_OF_INT] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators T_m and the diamond operators of level L map the      *)
(* cusp forms on Gamma_H(L) to themselves.                                   *)
(* ------------------------------------------------------------------------- *)

let MLCHP_HECKE_OPERATOR_LEVEL_CUSP_FORMS_GAMMA_H = prove
 (`!L H m k f.
        ~(m = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        f IN cusp_forms k (cohcarrier_gamma_h L H)
        ==> hecke_operator_level L m k f IN
            cusp_forms k (cohcarrier_gamma_h L H)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `f IN cusp_forms k (congruence_subgroup_1 L)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:int`; `cohcarrier_gamma_h L H`;
                   `congruence_subgroup_1 L`] CUSP_FORMS_MONO) THEN
    ASM_SIMP_TAC[MLCHP_GAMMA_H_SUBGROUP] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y w. y IN congruence_subgroup_1 L /\ w IN upper_halfplane
           ==> modular_slash k y f w = f w) /\
    (!y w. y IN cohcarrier_gamma_h L H /\ w IN upper_halfplane
           ==> modular_slash k y f w = f w)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_CUSP_FORMS]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `m:num`; `k:int`; `f:complex->complex`]
    HECKE_OPERATOR_LEVEL_CUSP_FORMS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_CUSP_FORMS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`x:int^2^2`; `z:complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:int^2^2) IN congruence_subgroup_0 L` ASSUME_TAC THENL
   [MP_TAC(SPECL [`L:num`; `H:int->bool`]
      COHCARRIER_GAMMA_H_SUBSET_GAMMA0) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:num`; `m:num`; `k:int`; `f:complex->complex`;
                 `x:int^2^2`; `z:complex`]
    MODULAR_SLASH_HECKE_OPERATOR_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[]);;

let MLCHP_DIAMOND_OPERATOR_CUSP_FORMS_GAMMA_H = prove
 (`!L H d k f.
        H subgroup_of unit_group(integer_mod_ring L) /\
        f IN cusp_forms k (cohcarrier_gamma_h L H)
        ==> diamond_operator L k d f IN
            cusp_forms k (cohcarrier_gamma_h L H)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `coprime(d:num,L)` THEN
  ASM_SIMP_TAC[DIAMOND_OPERATOR_NOT_COPRIME; CUSP_FORMS_0] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `u:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
  EXISTS_TAC `cohcarrier_gamma_h L H` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ring_matrix_det integer_ring (u:int^2^2) = &1`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP];
      REWRITE_TAC[INT_LT_01]];
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_SIMP_TAC[MLCHP_GAMMA_H_SUBGROUP];
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    EXISTS_TAC
     `group_mul modular_group u
        (group_mul modular_group y (group_inv modular_group u))` THEN
    MATCH_MP_TAC MLCHP_GAMMA_H_NORMALIZED THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The Hecke operator T_m on the functions that are invariant under          *)
(* Gamma_H(L) as a trace: with dm = diag(1,m) and r a set of representatives *)
(* of the cosets (Gamma_H(L) INTER Gamma^0(m)) t in Gamma_H(L),              *)
(*   T_m f = m^(k-1) * (the sum over t in r of (f | dm) | t),                *)
(* provided every integer matrix x of determinant m with L dividing x$2$1    *)
(* and x$1$1 == 1 (mod L) lies in Gamma_H(L) dm Gamma_H(L). This is the      *)
(* library's HECKE_OPERATOR_LEVEL_REPRESENTATIVES for the representatives    *)
(* t^-1 dm t of these matrices under Gamma_1(L). First the matrix lemmas.    *)
(* ========================================================================= *)

let MLCHP_CONJ_UPPER_MATRIX = prove
 (`!m (x:int^2^2).
        ~(m = 0) /\ &m divides x$1$2
        ==> ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m)) x =
            ring_matrix_mul integer_ring (cohcarrier_conj_upper m x)
                            (ring_mat2 (&1) (&0) (&0) (&m))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `e:int` SUBST1_TAC)) THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_MAT2; INT_DIV_MUL; INT_OF_NUM_EQ;
               INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN CONV_TAC INT_RING);;

let MLCHP_CONJUGATE_DIAG_LEVEL = prove
 (`!L m (t:int^2^2).
        t IN congruence_subgroup_0 L
        ==> ring_matrix_det integer_ring
              (ring_matrix_mul integer_ring
                (ring_matrix_mul integer_ring (group_inv modular_group t)
                                 (ring_mat2 (&1) (&0) (&0) (&m))) t) = &m /\
            &L divides
            (ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring (group_inv modular_group t)
                               (ring_mat2 (&1) (&0) (&0) (&m))) t)$2$1 /\
            ((ring_matrix_mul integer_ring
               (ring_matrix_mul integer_ring (group_inv modular_group t)
                                (ring_mat2 (&1) (&0) (&0) (&m))) t)$1$1 ==
             &1) (mod &L)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_GROUP; INTEGER_MATRIX_MUL_MAT2;
               INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `(&L:int) divides c` THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`a * d - b * c:int = &1`; `(&L:int) divides c`] THEN
    CONV_TAC INTEGER_RULE]);;

let MLCHP_CONGRUENCE_SUBGROUP_1_OF_MUL = prove
 (`!L (h:int^2^2) (y:int^2^2).
        h IN congruence_subgroup_0 L /\ &L divides y$2$1 /\
        (y$1$1 == &1) (mod &L) /\
        ((ring_matrix_mul integer_ring h y)$1$1 == &1) (mod &L)
        ==> h IN congruence_subgroup_1 L`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_CONGRUENCE_SUBGROUP_1_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

let MLCHP_DIAG_COSET_UPPER = prove
 (`!m (t:int^2^2) (t':int^2^2) (u:int^2^2).
        t' IN group_carrier modular_group /\
        ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m)) t =
        ring_matrix_mul integer_ring u
          (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m)) t')
        ==> &m divides
            (ring_matrix_mul integer_ring t (group_inv modular_group t'))$1$2`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`;
    `a':int`; `b':int`; `c':int`; `d':int`;
    `p:int`; `q:int`; `r:int`; `s:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[MODULAR_GROUP; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT;
               RING_MAT2_EQ] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

(* Three identities between products of integer matrices (words in which an *)
(* element of the modular group meets its inverse).                          *)

let MLCHP_MATRIX_WORDS = prove
 (`(!(u:int^2^2) (c:int^2^2) (d:int^2^2) t.
        t IN group_carrier modular_group
        ==> ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring
                (ring_matrix_mul integer_ring u c) t)
              (ring_matrix_mul integer_ring
                (ring_matrix_mul integer_ring
                  (group_inv modular_group t) d) t) =
            ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring
                (ring_matrix_mul integer_ring u c) d) t) /\
   (!(u:int^2^2) (d:int^2^2) (v:int^2^2) t.
        t IN group_carrier modular_group
        ==> ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring u
                (ring_matrix_mul integer_ring d
                  (ring_matrix_mul integer_ring v
                    (group_inv modular_group t)))) t =
            ring_matrix_mul integer_ring u
              (ring_matrix_mul integer_ring d v)) /\
   (!(d:int^2^2) t h.
        t IN group_carrier modular_group /\
        h IN group_carrier modular_group
        ==> ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring t (group_inv modular_group h))
              (ring_matrix_mul integer_ring h
                (ring_matrix_mul integer_ring
                  (ring_matrix_mul integer_ring
                    (group_inv modular_group t) d) t)) =
            ring_matrix_mul integer_ring d t)`,
  SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MLCHP_MODULAR_MATRIX_MUL_CANCEL;
           MLCHP_MODULAR_MATRIX_MUL_INV; INTEGER_MATRIX_MUL_LID]);;

(* The slash by a conjugate t^-1 d t, for a function that the inverse of t   *)
(* fixes: (f | t^-1 d t) = (f | d) | t.                                      *)

let MLCHP_MODULAR_SLASH_CONJUGATE = prove
 (`!k G f (t:int^2^2) (d:int^2^2) z.
        (!x w. x IN G /\ w IN upper_halfplane
               ==> modular_slash k x f w = f w) /\
        t IN group_carrier modular_group /\
        group_inv modular_group t IN G /\
        &0 < ring_matrix_det integer_ring d /\ z IN upper_halfplane
        ==> modular_slash k
              (ring_matrix_mul integer_ring
                (ring_matrix_mul integer_ring (group_inv modular_group t) d)
                t) f z =
            modular_slash k t (modular_slash k d f) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (t:int^2^2) = &1 /\
    ring_matrix_det integer_ring (group_inv modular_group t) = &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_MODULAR_GROUP] THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `ring_matrix_mul integer_ring (group_inv modular_group t)
                (d:int^2^2)`;
    `t:int^2^2`; `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_LID; INT_LT_01] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `group_inv modular_group (t:int^2^2)`; `d:int^2^2`;
    `f:complex->complex`; `w:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INT_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC BINOP_CONV [MODULAR_SLASH] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

(* The conjugates t^-1 dm t, t in r, are pairwise inequivalent under         *)
(* Gamma_H(L) on the left.                                                   *)

let MLCHP_HECKE_COSET_UNIQUE = prove
 (`!L H m r (t:int^2^2) t' h h'.
        H subgroup_of unit_group(integer_mod_ring L) /\
        r SUBSET cohcarrier_gamma_h L H /\
        (!x. x IN cohcarrier_gamma_h L H
             ==> ?!t. t IN r /\
                      x IN right_coset modular_group
                            (cohcarrier_gamma_h L H INTER
                             cohcarrier_gamma0_upper m) t) /\
        t IN r /\ t' IN r /\
        h IN cohcarrier_gamma_h L H /\ h' IN cohcarrier_gamma_h L H /\
        ring_matrix_mul integer_ring h
          (ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring (group_inv modular_group t)
                             (ring_mat2 (&1) (&0) (&0) (&m))) t) =
        ring_matrix_mul integer_ring h'
          (ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring (group_inv modular_group t')
                             (ring_mat2 (&1) (&0) (&0) (&m))) t')
        ==> t = t'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rep") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e")))))))) THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN cohcarrier_gamma_h L H
                ==> y IN group_carrier modular_group`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:int^2^2) IN cohcarrier_gamma_h L H /\
    (t':int^2^2) IN cohcarrier_gamma_h L H`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(r:int^2^2->bool) SUBSET cohcarrier_gamma_h L H` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m) subgroup_of
    modular_group`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[modular_group; COHCARRIER_GAMMA0_UPPER_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m)) t =
    ring_matrix_mul integer_ring
      (ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring t (group_inv modular_group h)) h')
        (group_inv modular_group t'))
      (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m)) t')`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring t (group_inv modular_group h))
        (ring_matrix_mul integer_ring h
          (ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring (group_inv modular_group t)
                             (ring_mat2 (&1) (&0) (&0) (&m))) t))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 MLCHP_MATRIX_WORDS)) THEN
      ASM_SIMP_TAC[];
      REMOVE_THEN "e" SUBST1_TAC THEN
      REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `t:int^2^2`; `t':int^2^2`;
    `ring_matrix_mul integer_ring
      (ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring (t:int^2^2)
                         (group_inv modular_group h)) (h':int^2^2))
      (group_inv modular_group (t':int^2^2))`] MLCHP_DIAG_COSET_UPPER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul modular_group t (group_inv modular_group t') IN
    cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul modular_group t (group_inv modular_group t') IN
      cohcarrier_gamma_h L H`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM;
                GSYM modular_group] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "rep" (MP_TAC o SPEC `t:int^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET; GROUP_MUL_RINV;
               IN_SUBGROUP_ID]);;

(* Every matrix of the double coset Gamma_H(L) dm Gamma_H(L) with upper left *)
(* entry == 1 (mod L) is h (t^-1 dm t) with t in r and h in Gamma_1(L).      *)

let MLCHP_HECKE_COSET_EXISTS = prove
 (`!L H m r (x:int^2^2).
        ~(m = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        r SUBSET cohcarrier_gamma_h L H /\
        (!y. y IN cohcarrier_gamma_h L H
             ==> ?t. t IN r /\
                     y IN right_coset modular_group
                           (cohcarrier_gamma_h L H INTER
                            cohcarrier_gamma0_upper m) t) /\
        (x$1$1 == &1) (mod &L) /\
        (?u v. u IN cohcarrier_gamma_h L H /\ v IN cohcarrier_gamma_h L H /\
               x = ring_matrix_mul integer_ring u
                    (ring_matrix_mul integer_ring
                       (ring_mat2 (&1) (&0) (&0) (&m)) v))
        ==> ?t h. t IN r /\ h IN congruence_subgroup_1 L /\
                  x = ring_matrix_mul integer_ring h
                       (ring_matrix_mul integer_ring
                         (ring_matrix_mul integer_ring
                           (group_inv modular_group t)
                           (ring_mat2 (&1) (&0) (&0) (&m))) t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rep")
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int^2^2`; `v:int^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xeq"))) THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(!y:int^2^2. y IN cohcarrier_gamma_h L H
                 ==> y IN group_carrier modular_group) /\
    (!y:int^2^2. y IN cohcarrier_gamma_h L H
                 ==> y IN congruence_subgroup_0 L) /\
    (!y:int^2^2. y IN r ==> y IN cohcarrier_gamma_h L H)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  REMOVE_THEN "rep" (MP_TAC o SPEC `v:int^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:int^2^2) IN cohcarrier_gamma_h L H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring v (group_inv modular_group t) IN
    cohcarrier_gamma_h L H /\
    &m divides
    (ring_matrix_mul integer_ring v (group_inv modular_group t))$1$2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `v IN right_coset modular_group
            (cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m) t` THEN
    SUBGOAL_THEN
     `(cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m) SUBSET
      group_carrier modular_group`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INTER] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_RIGHT_COSET] THEN
    REWRITE_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM;
                MODULAR_GROUP_MUL] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_conj_upper m
      (ring_matrix_mul integer_ring v (group_inv modular_group t)) IN
    cohcarrier_gamma_h L H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN
    ASM_REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM;
                    GSYM modular_group] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x = ring_matrix_mul integer_ring
         (ring_matrix_mul integer_ring
           (ring_matrix_mul integer_ring (u:int^2^2)
             (cohcarrier_conj_upper m
               (ring_matrix_mul integer_ring v (group_inv modular_group t))))
           t)
         (ring_matrix_mul integer_ring
           (ring_matrix_mul integer_ring (group_inv modular_group t)
                            (ring_mat2 (&1) (&0) (&0) (&m))) t)`
  (LABEL_TAC "eq") THENL
   [USE_THEN "xeq" SUBST1_TAC THEN
    ASM_SIMP_TAC[CONJUNCT1 MLCHP_MATRIX_WORDS] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring (u:int^2^2)
          (cohcarrier_conj_upper m
            (ring_matrix_mul integer_ring v (group_inv modular_group t))))
        (ring_mat2 (&1) (&0) (&0) (&m)) =
      ring_matrix_mul integer_ring u
        (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m))
          (ring_matrix_mul integer_ring v (group_inv modular_group t)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLCHP_CONJ_UPPER_MATRIX THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 MLCHP_MATRIX_WORDS)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "xeq" (K ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`t:int^2^2`;
    `ring_matrix_mul integer_ring
      (ring_matrix_mul integer_ring (u:int^2^2)
        (cohcarrier_conj_upper m
          (ring_matrix_mul integer_ring v (group_inv modular_group t))))
      (t:int^2^2)`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC MLCHP_CONGRUENCE_SUBGROUP_1_OF_MUL THEN
  EXISTS_TAC
   `ring_matrix_mul integer_ring
      (ring_matrix_mul integer_ring (group_inv modular_group t)
                       (ring_mat2 (&1) (&0) (&0) (&m))) (t:int^2^2)` THEN
  REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`L:num`; `m:num`; `t:int^2^2`]
    MLCHP_CONJUGATE_DIAG_LEVEL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[MODULAR_GROUP_MUL]);;

let MLCHP_HECKE_OPERATOR_LEVEL_TRACE = prove
 (`!L H m k r f z.
        ~(L = 0) /\ ~(m = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        (!x. ring_matrix_det integer_ring x = &m /\ &L divides x$2$1 /\
             (x$1$1 == &1) (mod &L)
             ==> ?u v. u IN cohcarrier_gamma_h L H /\
                       v IN cohcarrier_gamma_h L H /\
                       x = ring_matrix_mul integer_ring u
                            (ring_matrix_mul integer_ring
                               (ring_mat2 (&1) (&0) (&0) (&m)) v)) /\
        FINITE r /\ r SUBSET cohcarrier_gamma_h L H /\
        (!x. x IN cohcarrier_gamma_h L H
             ==> ?!t. t IN r /\
                      x IN right_coset modular_group
                            (cohcarrier_gamma_h L H INTER
                             cohcarrier_gamma0_upper m) t) /\
        (!x w. x IN cohcarrier_gamma_h L H /\ w IN upper_halfplane
               ==> modular_slash k x f w = f w) /\
        z IN upper_halfplane
        ==> hecke_operator_level L m k f z =
            complex_zpow (Cx(&m)) (k - &1) *
            vsum r (\t. modular_slash k t
                         (modular_slash k (ring_mat2 (&1) (&0) (&0) (&m)) f)
                         z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dc")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rep") (CONJUNCTS_THEN2 (LABEL_TAC "inv")
    ASSUME_TAC)))))))) THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!y:int^2^2. y IN cohcarrier_gamma_h L H
                 ==> y IN group_carrier modular_group) /\
    (!y:int^2^2. y IN cohcarrier_gamma_h L H
                 ==> y IN congruence_subgroup_0 L) /\
    (!y:int^2^2. y IN congruence_subgroup_1 L
                 ==> y IN cohcarrier_gamma_h L H) /\
    (!y:int^2^2. y IN r ==> y IN cohcarrier_gamma_h L H)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:int^2^2.
        y IN cohcarrier_gamma_h L H
        ==> ?t. t IN r /\
                y IN right_coset modular_group
                      (cohcarrier_gamma_h L H INTER
                       cohcarrier_gamma0_upper m) t`
  (LABEL_TAC "rex") THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `m:num`; `k:int`;
    `IMAGE (\t:int^2^2.
              ring_matrix_mul integer_ring
                (ring_matrix_mul integer_ring (group_inv modular_group t)
                                 (ring_mat2 (&1) (&0) (&0) (&m))) t) r`;
    `f:complex->complex`; `z:complex`]
   HECKE_OPERATOR_LEVEL_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "inv" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `t:int^2^2` THEN
      DISCH_TAC THEN MATCH_MP_TAC MLCHP_CONJUGATE_DIAG_LEVEL THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`L:num`; `H:int->bool`; `m:num`; `r:int^2^2->bool`;
                    `x:int^2^2`] MLCHP_HECKE_COSET_EXISTS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "dc" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:int^2^2`
       (X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC
       `ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring (group_inv modular_group t)
                           (ring_mat2 (&1) (&0) (&0) (&m))) (t:int^2^2)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `t:int^2^2` THEN
        ASM_REWRITE_TAC[];
        EXISTS_TAC `h:int^2^2` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    X_GEN_TAC `t':int^2^2` THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `t:int^2^2 = t'` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MLCHP_HECKE_COSET_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`L:num`; `H:int->bool`; `m:num`; `r:int^2^2->bool`;
      `h:int^2^2`; `h':int^2^2`] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC] THEN
  MP_TAC(ISPECL
   [`\t:int^2^2.
        ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring (group_inv modular_group t)
                           (ring_mat2 (&1) (&0) (&0) (&m))) t`;
    `\x:int^2^2. modular_slash k x f z`; `r:int^2^2->bool`]
   VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`t:int^2^2`; `t':int^2^2`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MLCHP_HECKE_COSET_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`L:num`; `H:int->bool`; `m:num`; `r:int^2^2->bool`;
      `ring_matrix_1 integer_ring:int^2^2`;
      `ring_matrix_1 integer_ring:int^2^2`] THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_LID] THEN
    REWRITE_TAC[GSYM MODULAR_GROUP_ID] THEN ASM_SIMP_TAC[IN_SUBGROUP_ID];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MATCH_MP_TAC MLCHP_MODULAR_SLASH_CONJUGATE THEN
  EXISTS_TAC `cohcarrier_gamma_h L H` THEN
  ASM_SIMP_TAC[IN_SUBGROUP_INV; INTEGER_MATRIX_DET_MAT2; INT_MUL_LID;
               INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT; LT_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The matrices behind T_m are one double coset of diag(1,m), for m a prime  *)
(* not dividing L and for m dividing L: every integer matrix x of            *)
(* determinant m with L dividing x$2$1 and x$1$1 == 1 (mod L) is             *)
(* u diag(1,m) v with u, v in Gamma_1(L). (From the Hermite form x = h y of  *)
(* HECKE_MATRICES_LEVEL_EXISTS: y = (1 b; 0 m) = diag(1,m) (1 b; 0 1), or,   *)
(* for m = l prime, y = diag(l,1), and h diag(l,1) = u diag(1,l) v with      *)
(* v = (l e, j; L, 1), l e - j L = 1.)                                       *)
(* ------------------------------------------------------------------------- *)

let MLCHP_PRIME_FACTORIZATION = prove
 (`!l a d b. prime l /\ a * d = l /\ b < d
             ==> a = 1 /\ d = l \/ a = l /\ d = 1 /\ b = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `a = 1 \/ a = l` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [prime]) THEN
    UNDISCH_TAC `a * d:num = l` THEN CONV_TAC NUMBER_RULE;
    DISJ1_TAC THEN UNDISCH_TAC `a * d:num = l` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`a * d:num = l`; `~(l = 0)`] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING;
      UNDISCH_TAC `b < 1` THEN ARITH_TAC]]);;

let MLCHP_HECKE_MATRICES_LEVEL_UPPER = prove
 (`!L m b (h:int^2^2).
        h IN congruence_subgroup_0 L /\ (h$2$2 == &1) (mod &L)
        ==> ?u v. u IN congruence_subgroup_1 L /\
                  v IN congruence_subgroup_1 L /\
                  ring_matrix_mul integer_ring h
                    (ring_mat2 (&1) (&b) (&0) (&m)) =
                  ring_matrix_mul integer_ring u
                    (ring_matrix_mul integer_ring
                       (ring_mat2 (&1) (&0) (&0) (&m)) v)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`h:int^2^2`; `ring_mat2 (&1) (&b) (&0) (&1):int^2^2`] THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_ALT;
                  IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
                  INTEGER_MATRIX_MUL_MAT2] THEN
  CONJ_TAC THENL
   [CONV_TAC INTEGER_RULE;
    AP_TERM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN INT_ARITH_TAC]);;

let MLCHP_HECKE_MATRICES_LEVEL_LOWER = prove
 (`!L l (h:int^2^2).
        coprime(&l:int,&L) /\ h IN congruence_subgroup_0 L /\
        (h$2$2 == &l) (mod &L)
        ==> ?u v. u IN congruence_subgroup_1 L /\
                  v IN congruence_subgroup_1 L /\
                  ring_matrix_mul integer_ring h
                    (ring_mat2 (&l) (&0) (&0) (&1)) =
                  ring_matrix_mul integer_ring u
                    (ring_matrix_mul integer_ring
                       (ring_mat2 (&1) (&0) (&0) (&l)) v)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?e j:int. &l * e - j * &L = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(&l:int,&L)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  UNDISCH_THEN `coprime(&l:int,&L)` (K ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mat2 (p * &l - q * &L) (q * e - p * j)
               (r * &l - s * &L) (s * e - r * j):int^2^2`;
    `ring_mat2 (&l * e) j (&L) (&1):int^2^2`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
  CONV_TAC INTEGER_RULE);;

let MLCHP_HECKE_MATRICES_LEVEL_PRIME = prove
 (`!L l (x:int^2^2).
        prime l /\ ~(l divides L) /\
        ring_matrix_det integer_ring x = &l /\ &L divides x$2$1 /\
        (x$1$1 == &1) (mod &L)
        ==> ?u v. u IN congruence_subgroup_1 L /\
                  v IN congruence_subgroup_1 L /\
                  x = ring_matrix_mul integer_ring u
                       (ring_matrix_mul integer_ring
                          (ring_mat2 (&1) (&0) (&0) (&l)) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `l:num`; `x:int^2^2`]
    HECKE_MATRICES_LEVEL_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; IN_HECKE_MATRICES] THEN
  MAP_EVERY X_GEN_TAC [`h:int^2^2`; `y:int^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
     (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)))
   (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`l:num`; `a:num`; `d:num`; `b:num`]
    MLCHP_PRIME_FACTORIZATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [UNDISCH_THEN `a = 1` SUBST_ALL_TAC THEN
    UNDISCH_THEN `d:num = l` SUBST_ALL_TAC THEN
    MATCH_MP_TAC MLCHP_HECKE_MATRICES_LEVEL_UPPER THEN ASM_REWRITE_TAC[];
    UNDISCH_THEN `a:num = l` SUBST_ALL_TAC THEN
    UNDISCH_THEN `d = 1` SUBST_ALL_TAC THEN
    UNDISCH_THEN `b = 0` SUBST_ALL_TAC THEN
    MATCH_MP_TAC MLCHP_HECKE_MATRICES_LEVEL_LOWER THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ]]);;

let MLCHP_HECKE_MATRICES_LEVEL_DIVIDES = prove
 (`!L m (x:int^2^2).
        ~(L = 0) /\ m divides L /\
        ring_matrix_det integer_ring x = &m /\ &L divides x$2$1 /\
        (x$1$1 == &1) (mod &L)
        ==> ?u v. u IN congruence_subgroup_1 L /\
                  v IN congruence_subgroup_1 L /\
                  x = ring_matrix_mul integer_ring u
                       (ring_matrix_mul integer_ring
                          (ring_mat2 (&1) (&0) (&0) (&m)) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `m:num`; `x:int^2^2`]
    HECKE_MATRICES_LEVEL_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; IN_HECKE_MATRICES] THEN
  MAP_EVERY X_GEN_TAC [`h:int^2^2`; `y:int^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
     (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)))
   (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `coprime(a:num,L)` ASSUME_TAC THENL
   [REWRITE_TAC[num_coprime] THEN
    MP_TAC(SPECL [`L:num`; `h:int^2^2`] CONGRUENCE_SUBGROUP_0_COPRIME) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `((h:int^2^2)$2$2 == &a) (mod &L)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `a = 1` SUBST_ALL_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`coprime(a:num,L)`; `a * d:num = m`; `m divides L`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `d:num = m` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `1 * d = m` THEN REWRITE_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MATCH_MP_TAC MLCHP_HECKE_MATRICES_LEVEL_UPPER THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Lemma F8 (in the corrected form: forms ON Gamma_H(L)): the period map is  *)
(* equivariant for the Hecke operators and the diamond operators.            *)
(* ========================================================================= *)

let MLCHP_DET_DIAG = prove
 (`!m. ring_matrix_det integer_ring (ring_mat2 (&1) (&0) (&0) (&m):int^2^2) =
       &m`,
  GEN_TAC THEN REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN INT_ARITH_TAC);;

(* Gamma_H(L) INTER Gamma^0(m): a subgroup, of finite index in Gamma_H(L),   *)
(* with a finite set of representatives of its right cosets in Gamma_H(L).   *)

let MLCHP_GAMMA_H_UPPER_COSETS = prove
 (`!L H m.
        ~(m = 0) /\ H subgroup_of unit_group(integer_mod_ring L)
        ==> (cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m)
            subgroup_of modular_group /\
            FINITE {left_coset
                      (subgroup_generated modular_group
                         (cohcarrier_gamma_h L H)) y
                      (cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m)
                    |y| y IN cohcarrier_gamma_h L H} /\
            ?r. FINITE r /\ r SUBSET cohcarrier_gamma_h L H /\
                !x. x IN cohcarrier_gamma_h L H
                    ==> ?!t. t IN r /\
                             x IN right_coset modular_group
                                   (cohcarrier_gamma_h L H INTER
                                    cohcarrier_gamma0_upper m) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[modular_group; COHCARRIER_GAMMA0_UPPER_SUBGROUP];
    MP_TAC(SPECL [`L:num`; `H:int->bool`; `m:num`]
      COHCARRIER_HECKE_T_COSETS) THEN
    ASM_REWRITE_TAC[GSYM modular_group] THEN SIMP_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated modular_group (cohcarrier_gamma_h L H)`;
      `cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m`]
     MLCHP_LEFT_COSETS_INV_REPRESENTATIVES) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED;
                 RIGHT_COSET_SUBGROUP_GENERATED] THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `IMAGE (\c:int^2^2->bool. group_inv modular_group (@y. y IN c))
            {left_coset
               (subgroup_generated modular_group (cohcarrier_gamma_h L H)) y
               (cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m)
             |y| y IN cohcarrier_gamma_h L H}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE]]);;

let MLCHP_SLASH_DIAG_INVARIANT = prove
 (`!L H m k f.
        ~(m = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        (!x w. x IN cohcarrier_gamma_h L H /\ w IN upper_halfplane
               ==> modular_slash k x f w = f w)
        ==> !y w. y IN cohcarrier_gamma_h L H INTER
                       cohcarrier_gamma0_upper m /\
                  w IN upper_halfplane
                  ==> modular_slash k y
                        (modular_slash k (ring_mat2 (&1) (&0) (&0) (&m)) f)
                        w =
                      modular_slash k (ring_mat2 (&1) (&0) (&0) (&m)) f w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_SLASH_INVARIANT_SLASH THEN
  EXISTS_TAC `cohcarrier_gamma_h L H` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[MLCHP_DET_DIAG; INT_OF_NUM_LT; LT_NZ];
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `cohcarrier_gamma_h L H` THEN
    REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_SIMP_TAC[MLCHP_GAMMA_H_SUBGROUP];
    X_GEN_TAC `y:int^2^2` THEN
    REWRITE_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
    STRIP_TAC THEN EXISTS_TAC `cohcarrier_conj_upper m y` THEN CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN
      ASM_REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM];
      MATCH_MP_TAC MLCHP_CONJ_UPPER_MATRIX THEN ASM_REWRITE_TAC[]]]);;

(* T_m of the period map of f, at x in Gamma_H(L): the sum over the left     *)
(* cosets c of Gamma_H(L) INTER Gamma^0(m) of the periods of m (f | dm)      *)
(* along the transfer elements (the definition of cohcarrier_hecke_t and     *)
(* the conjugation lemma for dm = diag(1,m)).                                *)

let MLCHP_HECKE_T_PERIOD_APPLY = prove
 (`!L H m f x.
        ~(m = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        f holomorphic_on upper_halfplane /\
        (!y w. y IN cohcarrier_gamma_h L H /\ w IN upper_halfplane
               ==> modular_slash (&2) y f w = f w) /\
        x IN cohcarrier_gamma_h L H
        ==> cohcarrier_hecke_t L H m (ring_module complex_ring)
              (ml_period_hom (cohcarrier_gamma_h L H) f) x =
            vsum {left_coset
                    (subgroup_generated modular_group
                       (cohcarrier_gamma_h L H)) y
                    (cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m)
                  |y| y IN cohcarrier_gamma_h L H}
                 (\c. eperiod
                       (\z. Cx(&m) *
                            modular_slash (&2)
                              (ring_mat2 (&1) (&0) (&0) (&m)) f z)
                       (group_transfer_element
                         (subgroup_generated modular_group
                            (cohcarrier_gamma_h L H)) x c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
    ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `m:num`]
    MLCHP_GAMMA_H_UPPER_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN cohcarrier_gamma_h L H
                ==> y IN group_carrier modular_group`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY] THEN
  REWRITE_TAC[ring_module; FST; GSYM modular_group] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; COMPLEX_RING_SUM] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:int^2^2->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`cohcarrier_gamma_h L H`;
    `cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m`;
    `x:int^2^2`; `c:int^2^2->bool`] MLCHP_TRANSFER_ELEMENT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
  ABBREV_TAC
   `t = group_transfer_element
          (subgroup_generated modular_group (cohcarrier_gamma_h L H))
          x (c:int^2^2->bool)` THEN
  REWRITE_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `cohcarrier_conj_upper m t IN cohcarrier_gamma_h L H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN
    ASM_REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ml_period_hom; RESTRICTION] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(SPECL
   [`f:complex->complex`; `ring_mat2 (&1) (&0) (&0) (&m):int^2^2`;
    `cohcarrier_conj_upper m t`; `t:int^2^2`] MLCHP_PERIOD_SLASH_GEN) THEN
  REWRITE_TAC[MLCHP_DET_DIAG; int_of_num_th] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_LT; LT_NZ; MLCHP_CONJ_UPPER_MATRIX]);;

let MLCHP_PERIOD_HOM_HECKE_GEN = prove
 (`!L H m f.
        ~(L = 0) /\ ~(m = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        (!x. ring_matrix_det integer_ring x = &m /\ &L divides x$2$1 /\
             (x$1$1 == &1) (mod &L)
             ==> ?u v. u IN cohcarrier_gamma_h L H /\
                       v IN cohcarrier_gamma_h L H /\
                       x = ring_matrix_mul integer_ring u
                            (ring_matrix_mul integer_ring
                               (ring_mat2 (&1) (&0) (&0) (&m)) v)) /\
        f holomorphic_on upper_halfplane /\
        (!x w. x IN cohcarrier_gamma_h L H /\ w IN upper_halfplane
               ==> modular_slash (&2) x f w = f w)
        ==> ml_period_hom (cohcarrier_gamma_h L H)
              (hecke_operator_level L m (&2) f) =
            cohcarrier_hecke_t L H m (ring_module complex_ring)
              (ml_period_hom (cohcarrier_gamma_h L H) f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dc")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv")))))) THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `m:num`]
    MLCHP_GAMMA_H_UPPER_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `r:int^2^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")))))) THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN cohcarrier_gamma_h L H
                ==> y IN group_carrier modular_group`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y w. y IN cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m /\
          w IN upper_halfplane
          ==> modular_slash (&2) y
                (\z. Cx(&m) *
                     modular_slash (&2) (ring_mat2 (&1) (&0) (&0) (&m)) f z)
                w =
              Cx(&m) *
              modular_slash (&2) (ring_mat2 (&1) (&0) (&0) (&m)) f w`
  (LABEL_TAC "inva") THENL
   [REWRITE_TAC[MODULAR_SLASH_CMUL; ETA_AX] THEN REPEAT STRIP_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(SPECL [`L:num`; `H:int->bool`; `m:num`; `&2:int`;
                  `f:complex->complex`] MLCHP_SLASH_DIAG_INVARIANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:int^2^2` THEN
  ASM_CASES_TAC `(x:int^2^2) IN cohcarrier_gamma_h L H` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[ml_period_hom; cohcarrier_hecke_t; RESTRICTION]] THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `m:num`; `f:complex->complex`;
                `x:int^2^2`] MLCHP_HECKE_T_PERIOD_APPLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`cohcarrier_gamma_h L H`;
    `cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m`;
    `\z. Cx(&m) *
         modular_slash (&2) (ring_mat2 (&1) (&0) (&0) (&m)) f z`;
    `x:int^2^2`] MLCHP_PERIOD_TRANSFER_LEFT_COSETS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTER_SUBSET] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN
    ASM_REWRITE_TAC[MLCHP_DET_DIAG; INT_OF_NUM_LT; LT_NZ];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[ml_period_hom; RESTRICTION] THEN
  MATCH_MP_TAC EPERIOD_UHP_EQ THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_HECKE_OPERATOR_LEVEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC;
    ASM_SIMP_TAC[]] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`&2:int`; `cohcarrier_gamma_h L H`;
    `cohcarrier_gamma_h L H INTER cohcarrier_gamma0_upper m`;
    `r:int^2^2->bool`;
    `\z. Cx(&m) *
         modular_slash (&2) (ring_mat2 (&1) (&0) (&0) (&m)) f z`;
    `z:complex`] MLCHP_LEFT_COSETS_TRACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTER_SUBSET]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`L:num`; `H:int->bool`; `m:num`; `&2:int`; `r:int^2^2->bool`;
    `f:complex->complex`; `z:complex`] MLCHP_HECKE_OPERATOR_LEVEL_TRACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH_CMUL; ETA_AX] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[COMPLEX_ZPOW_1]);;

(* The Hecke operators T_l, l a prime that does not divide L.                *)

let MLCHP_PERIOD_HOM_HECKE_T = prove
 (`!L H l f.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        prime l /\ ~(l divides L) /\
        f IN cusp_forms (&2) (cohcarrier_gamma_h L H)
        ==> ml_period_hom (cohcarrier_gamma_h L H)
              (hecke_operator_level L l (&2) f) =
            cohcarrier_hecke_t L H l (ring_module complex_ring)
              (ml_period_hom (cohcarrier_gamma_h L H) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHP_PERIOD_HOM_HECKE_GEN THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_CUSP_FORMS]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `l:num`; `x:int^2^2`]
    MLCHP_HECKE_MATRICES_LEVEL_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:int^2^2` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:int^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> REWRITE_TAC[GSYM th]))) THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

(* The operators U_q (the library's T_q at level L), for every q that        *)
(* divides L.                                                                *)

let MLCHP_PERIOD_HOM_HECKE_U = prove
 (`!L H q f.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        q divides L /\
        f IN cusp_forms (&2) (cohcarrier_gamma_h L H)
        ==> ml_period_hom (cohcarrier_gamma_h L H)
              (hecke_operator_level L q (&2) f) =
            cohcarrier_hecke_t L H q (ring_module complex_ring)
              (ml_period_hom (cohcarrier_gamma_h L H) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHP_PERIOD_HOM_HECKE_GEN THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_CUSP_FORMS]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `q:num`; `x:int^2^2`]
    MLCHP_HECKE_MATRICES_LEVEL_DIVIDES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:int^2^2` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:int^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> REWRITE_TAC[GSYM th]))) THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

(* The diamond operators: <d> on the forms is the slash by a matrix u of     *)
(* Gamma_0(L) with lower right entry d (mod L); on the classes it is the     *)
(* conjugation by u.                                                         *)

let MLCHP_PERIOD_HOM_DIAMOND = prove
 (`!L H d f.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        coprime(d,L) /\
        f IN cusp_forms (&2) (cohcarrier_gamma_h L H)
        ==> ml_period_hom (cohcarrier_gamma_h L H)
              (diamond_operator L (&2) d f) =
            cohcarrier_diamond L H (&d rem &L)
              (ml_period_hom (cohcarrier_gamma_h L H) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `d:num`] DIAMOND_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `L:num`; `H:int->bool`;
    `ring_additive_group complex_ring`; `ring_mul complex_ring`;
    `&d rem &L:int`; `u:int^2^2`;
    `ml_period_hom (cohcarrier_gamma_h L H) f`]
   COHCARRIER_DIAMOND_EQ_RAW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                    INTEGER_MOD_RING_OF_INT; INT_REM_EQ] THEN
    MATCH_MP_TAC MLCHP_PERIOD_HOM_IN_H1 THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[cohcarrier_diamond_raw; ml_period_hom; FUN_EQ_THM;
              RESTRICTION; GSYM modular_group] THEN
  X_GEN_TAC `x:int^2^2` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `u:int^2^2`; `x:int^2^2`]
    MLCHP_GAMMA_H_NORMALIZED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN cohcarrier_gamma_h L H
                ==> y IN group_carrier modular_group`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_SIMP_TAC[MLCHP_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:int^2^2) IN congruence_subgroup_0 L` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_CUSP_FORMS]) THEN
  MATCH_MP_TAC MLCHP_PERIOD_SLASH THEN
  ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[MODULAR_GROUP_MUL]);;

(* The period map is linear on the cusp forms on Gamma_H(L), and on a form   *)
(* with character chi (trivial on H) the diamond operator of the classes     *)
(* acts by chi(d).                                                           *)

let MLCHP_PERIOD_HOM_LINEAR = prove
 (`!L H a b f f'.
        H subgroup_of unit_group(integer_mod_ring L) /\
        f IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
        f' IN cusp_forms (&2) (cohcarrier_gamma_h L H)
        ==> ml_period_hom (cohcarrier_gamma_h L H)
              (\z. a * f z + b * f' z) =
            RESTRICTION (cohcarrier_gamma_h L H)
              (\x. a * ml_period_hom (cohcarrier_gamma_h L H) f x +
                   b * ml_period_hom (cohcarrier_gamma_h L H) f' x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ml_period_hom; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:int^2^2` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EPERIOD_LINEAR THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_CUSP_FORMS])) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let MLCHP_PERIOD_HOM_DIAMOND_CHARACTER = prove
 (`!L H chi d f.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        dirichlet_character L chi /\
        (!e. e IN H ==> chi(num_of_int e) = Cx(&1)) /\
        coprime(d,L) /\ f IN cusp_forms_character (&2) L chi
        ==> cohcarrier_diamond L H (&d rem &L)
              (ml_period_hom (cohcarrier_gamma_h L H) f) =
            RESTRICTION (cohcarrier_gamma_h L H)
              (\x. chi d * ml_period_hom (cohcarrier_gamma_h L H) f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `f IN cusp_forms (&2) (cohcarrier_gamma_h L H)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLCHP_CUSP_FORMS_CHARACTER_GAMMA_H THEN
    EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `d:num`; `f:complex->complex`]
    MLCHP_PERIOD_HOM_DIAMOND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[ml_period_hom; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:int^2^2` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `d:num`; `&2:int`;
                `f:complex->complex`]
    MLCHP_DIAMOND_OPERATOR_CUSP_FORMS_GAMMA_H) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [IN_CUSP_FORMS]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_CUSP_FORMS]) THEN
  TRANS_TAC EQ_TRANS
   `eperiod (\z. (chi:num->complex) d * f z + Cx(&0) * f z) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EPERIOD_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    MATCH_MP_TAC DIAMOND_OPERATOR_CHARACTER THEN
    ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
    MP_TAC(SPECL
     [`f:complex->complex`; `f:complex->complex`;
      `(chi:num->complex) d`; `Cx(&0)`; `x:int^2^2`]
     EPERIOD_LINEAR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]]);;

(* ========================================================================= *)
(* Lemma F7: the trace of forms from level L v to level L, v dividing L.     *)
(* The matrices n_j = (1 0; L j 1), j < v, represent the right cosets of     *)
(* Gamma_0(L v) in Gamma_0(L), and those of G INTER Gamma_0(L v) in G for    *)
(* every group G between Gamma_1(L) and Gamma_0(L).                          *)
(* ========================================================================= *)

the_interface := ml_aut_chiperiod_saved_interface;;
type_invention_error := ml_aut_chiperiod_saved_tie;;
