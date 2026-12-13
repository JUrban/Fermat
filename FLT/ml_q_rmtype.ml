(* ========================================================================= *)
(* Modularity lifting: from the types of the theorem of Langlands and        *)
(* Tunnell to the residual modularity of squarefree level.                   *)
(*                                                                           *)
(* The theorem of Langlands and Tunnell gives, for a semistable elliptic     *)
(* curve w over Q whose representation modulo 3 is irreducible, a system of  *)
(* eigenvalues in the cohomology of Gamma_0(N0), N0 a power of 3, with       *)
(* coefficients in a subquotient of the functions with values in F_3 on a    *)
(* product of projective lines over finitely many primes other than 3 (the   *)
(* clause (Rm): the theorem MG_S_RM of FLT/mg_s_rmjoin.ml). This file        *)
(* turns the clause into a form:                                             *)
(*                                                                           *)
(*   ML_RM_OF_TYPES     the system occurs in the forms of weight 2 on        *)
(*                      Gamma_0(N0 m), m the product of the primes:          *)
(*                      ml_res_modular 3 (N0 * m) sp (ec_ap w)               *)
(*   ML_H_LT_SQF_JOIN   hence w is residually modular modulo 3 of a level    *)
(*                      that is squarefree away from 3 (ML_RM_EXC removes    *)
(*                      the exceptional primes)                              *)
(*                                                                           *)
(* How ML_RM_OF_TYPES goes. A system of eigenvalues in a subquotient sa/sb   *)
(* of a finite coefficient module occurs in sa (ML_COEFF_QUOT: the right     *)
(* exactness of H^1 at a system with an auxiliary prime; for p = 3 the       *)
(* auxiliary prime is a prime r = 2 mod 3 with a_r prime to 3,               *)
(* MLRMT_AUX_PRIME) and then in the module (ML_COEFF_SUB, for a system that  *)
(* is not Eisenstein: ML_AUT_NE): MLRMT_SUBQUOTIENT_EIGEN. The module is the *)
(* module of the functions on the product of the lines (MLRMT_LINES_FACTS),  *)
(* for which Shapiro's lemma (MLSHAP_COEFF_SHAPIRO_LINES_TOP) passes to the  *)
(* constant coefficients at the level N0 m, and ML_AUT_DICT_DOWN passes from *)
(* the cohomology to a form. There is no induction over the primes: the      *)
(* product of the lines is handled in one step.                              *)
(*                                                                           *)
(* The first two sections have general lemmas. No new constant; the file     *)
(* assumes nothing.                                                          *)
(*                                                                           *)
(* Loading. Six lines are used by the text; names that need them:            *)
(*   mg_s_rmjoin.ml          MG_S_RM (the first line)                        *)
(*   ml_aut_shapiro_prod.ml  MLSHAP_COEFF_SHAPIRO_LINES_TOP,                 *)
(*                           MLSHP_LINES_ARITH, MLSHP_LINES_ACTION,          *)
(*                           MLSHP_GSET_FACTS                                *)
(*   ml_frame_resrep.ml      ML_RM_EXC                                       *)
(*   ml_aut_dict.ml          ML_AUT_DICT_DOWN, ML_AUT_NE,                    *)
(*                           MLDICT_THETA_INT_INL, MLDICT_THETA_INT_CARRIER  *)
(*   ml_p_ecfrob.ml          EC_EXISTS_PRIME_TWO_MOD_THREE_TRACE_NONZERO     *)
(*   ml_aut_coeffquot.ml     ML_COEFF_QUOT                                   *)
(* The other files that the text cites are in the closure of these lines     *)
(* (FLT/mg_s_defs.ml: mgs_lines, mgs_lines_act, mgs_fun_act,                 *)
(* mgs_sq_module, mgs_sq_act; FLT/ml_aut_defs.ml: ml_coeff_eigen,            *)
(* ml_coeff_module, ml_theta_int, ml_aux_prime; FLT/ml_aut_coeff.ml:         *)
(* ML_COEFF_SUB; FLT/ml_aut_modular_defs.ml: ml_res_modular;                 *)
(* FLT/gl2_projective_line.ml: CUSPIDAL_PROJLINE_FINITE; Library/            *)
(* group_cohomology.ml, Library/representations.ml, Library/vectorspaces.ml, *)
(* Library/modules.ml).                                                      *)
(* THE ORDER. The files below do not all pin their numeral priorities: each  *)
(* is read under the priorities that the files loaded before it have left.   *)
(* The block is arranged so that every file is read under the priorities of  *)
(* a fresh load of the first of the five lines whose closure holds it:       *)
(* ml_aut_shapiro_prod.ml stands first; before ml_frame_resrep.ml and before *)
(* ml_aut_coeffquot.ml the priorities are set by one group of calls of the   *)
(* prioritize functions; eighteen needs lines of the chain of                *)
(* ml_aut_dict.ml are written out before it, for the order only (they add no *)
(* file to the closure), with two more such groups. (Library/agm.ml is read  *)
(* a second time by the loadt of Elliptic/ecdensity.ml, as in a fresh load   *)
(* of ml_aut_dict.ml.) type_invention_error is off before every needs line.  *)
(* For its own text the file calls prioritize_int, _complex, _real, _num     *)
(* (num on top) with type_invention_error on, and restores the interface and *)
(* the flag at the end.                                                      *)
(* ========================================================================= *)

let ml_q_rmtype_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_rmjoin.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro_prod.ml";;
prioritize_real();;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_frame_resrep.ml";;
(* The eighteen lines from 100/perfect.ml to FLT/ml_aut_lift.ml are          *)
(* for the ORDER only: they are needs lines of FLT/ml_aut_dict.ml and        *)
(* of its chain (mf_genuslb.ml, modcurve_jfibres.ml), written out, with two  *)
(* groups of calls of the prioritize functions, so that every file of that   *)
(* chain is read under the numeral priorities of a fresh load of             *)
(* ml_aut_dict.ml.                                                           *)
type_invention_error := false;;
needs "100/perfect.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_cusps.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jfibres.ml";;
type_invention_error := false;;
needs "FLT/modcurve_diffqexp.ml";;
type_invention_error := false;;
needs "FLT/modcurve_j1728places.ml";;
type_invention_error := false;;
needs "FLT/modcurve_regdiffint.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
type_invention_error := false;;
needs "FLT/mf_parlattice.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0genuslb.ml";;
type_invention_error := false;;
needs "FLT/mf_genuslb.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_point.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/heckedatapoly.ml";;
type_invention_error := false;;
needs "FLT/cohh1torsspan.ml";;
type_invention_error := false;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ecdensity.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_lift.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_dict.ml";;
type_invention_error := false;;
needs "FLT/ml_p_ecfrob.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_coeffquot.ml";;
type_invention_error := ml_q_rmtype_saved_tie;;

let ml_q_rmtype_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* The product of a finite set of primes.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A prime that divides the product of a finite set of primes is one of      *)
(* them, and no square of a prime divides the product.                       *)
(* ------------------------------------------------------------------------- *)

let MLRMT_PRIME_DIVIDES_NPRODUCT = prove
 (`!s. FINITE s
       ==> (!r. r IN s ==> prime r)
           ==> !q. prime q /\ q divides nproduct s (\r. r) ==> q IN s`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; NOT_IN_EMPTY; DIVIDES_ONE] THEN
    MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; IN_INSERT] THEN DISCH_TAC THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `x:num`; `nproduct s (\r. r)`] PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_MESON_TAC[DIVIDES_PRIME_PRIME];
    DISJ2_TAC THEN ASM_MESON_TAC[]]);;

let MLRMT_NPRODUCT_PRIMES_SQUAREFREE = prove
 (`!s. FINITE s
       ==> (!r. r IN s ==> prime r)
           ==> !q. prime q ==> ~(q EXP 2 divides nproduct s (\r. r))`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; DIVIDES_ONE; EXP_EQ_1; ARITH_EQ] THEN
    MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; IN_INSERT] THEN DISCH_TAC THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `q = x:num` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[EXP_2] THEN
    ASM_SIMP_TAC[DIVIDES_LMUL2_EQ; PRIME_IMP_NZ] THEN DISCH_TAC THEN
    MP_TAC(SPEC `s:num->bool` MLRMT_PRIME_DIVIDES_NPRODUCT) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `coprime(q EXP 2,x)` ASSUME_TAC THENL
     [REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
      ASM_MESON_TAC[DISTINCT_PRIME_COPRIME];
      ALL_TAC] THEN
    SUBGOAL_THEN `q EXP 2 divides nproduct s (\r. r)` MP_TAC THENL
     [ASM_MESON_TAC[COPRIME_DIVPROD]; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* A submodule and its quotient of a finite module of a group over a         *)
(* field, with finite bases.                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a G-module M over a field with finitely many elements and a           *)
(* G-submodule s: the submodule and the quotient are G-modules, the          *)
(* inclusion and the quotient map are G-maps, the sequence is exact          *)
(* (GROUP_MODULE_QUOTIENT_MODULE), and all three have finite bases           *)
(* (FINITE_MODULE_FINITE_BASIS). These are the hypotheses on the modules of  *)
(* ML_COEFF_QUOT and ML_COEFF_SUB.                                           *)
(* ------------------------------------------------------------------------- *)

let MLRMT_SUBQUOTIENT = prove
 (`!(r:A ring) (G:K group) (M:B group#(A->B->B)) (act:K->B->B) s.
        field r /\ group_module r G M act /\
        FINITE(group_carrier(FST M)) /\ group_submodule r G M act s
        ==> group_module r G (subgroup_generated (FST M) s,SND M) act /\
            group_module r G (quotient_module M s)
                             (group_quotient_module_action M s act) /\
            group_module_homomorphism r G
             ((subgroup_generated (FST M) s,SND M),M) (act,act) (\x. x) /\
            group_module_homomorphism r G (M,quotient_module M s)
             (act,group_quotient_module_action M s act)
             (right_coset (FST M) s) /\
            short_exact_module_sequence r
             ((subgroup_generated (FST M) s,SND M),M,quotient_module M s)
             ((\x. x),right_coset (FST M) s) /\
            FINITE(group_carrier(subgroup_generated (FST M) s)) /\
            (?b. FINITE b /\
                 module_basis r (subgroup_generated (FST M) s,SND M) b) /\
            (?b. FINITE b /\ module_basis r M b) /\
            (?b. FINITE b /\ module_basis r (quotient_module M s) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:B->bool`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(subgroup_generated (FST(M:B group#(A->B->B))) s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC FINITE_MODULE_FINITE_BASIS THEN
  (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  (CONJ_TAC THENL
    [FIRST_ASSUM(fun th ->
       ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_module] th)));
     ALL_TAC]) THEN
  ASM_REWRITE_TAC[FST] THEN ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE]);;

(* ========================================================================= *)
(* The auxiliary prime at p = 3.                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The auxiliary prime of the right exactness of H^1 (ml_aux_prime of        *)
(* FLT/ml_aut_defs.ml) for the system of a semistable curve whose            *)
(* 3-torsion is irreducible, over a field of characteristic 3 and outside a  *)
(* finite set: a prime r = 2 mod 3 with a_r prime to 3. (The case p = 3 of   *)
(* ML_SQ_AUX_PRIME of FLT/ml_q_sqstep.ml, with its proof.)                   *)
(* ------------------------------------------------------------------------- *)

let MLRMT_AUX_PRIME = prove
 (`!(kq:Q ring) w (k:K ring) (sp:num->bool).
     qbar_setting kq /\
     ~(ec_disc(integer_ring,w) = &0) /\ ec_semistable_model w /\
     ec_mod_rep_irreducible kq w 3 /\
     FINITE sp /\ field k /\ ring_char k = 3
     ==> ml_aux_prime 3 k sp (ml_theta_int k (ec_ap w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ml_aux_prime] THEN
  MP_TAC(ISPECL
   [`kq:Q ring`; `w:int#int#int#int#int`; `2 INSERT (sp:num->bool)`]
   EC_EXISTS_PRIME_TWO_MOD_THREE_TRACE_NONZERO) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT; DE_MORGAN_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MLDICT_THETA_INT_INL; RING_OF_INT_EQ_0] THEN
  UNDISCH_TAC `(r == 2) (mod 3)` THEN UNDISCH_TAC `~(r = 2)` THEN
  REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`r:num`; `3`] DIVISION) THEN
  ASM_CASES_TAC `r DIV 3 = 0` THEN POP_ASSUM MP_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A system of eigenvalues that occurs in a subquotient sa/sb of a finite    *)
(* coefficient module M over a field of characteristic p occurs in M: from   *)
(* sa/sb up to sa by ML_COEFF_QUOT (the system has an auxiliary prime), and  *)
(* from sa up to M by ML_COEFF_SUB (the system is not Eisenstein).           *)
(* ------------------------------------------------------------------------- *)

let MLRMT_SUBQUOTIENT_EIGEN = prove
 (`!N (H:int->bool) m p (k:A ring) (M:B group#(A->B->B))
    (act:int^2^2->B->B) sa sb (sp:num->bool) (th:num+int->A).
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        ~(m = 0) /\ coprime(N,m) /\ field k /\ ring_char k = p /\
        group_module k (general_linear_group (integer_mod_ring m)) M act /\
        FINITE(group_carrier(FST M)) /\
        group_submodule k (general_linear_group (integer_mod_ring m))
                        M act sa /\
        group_submodule k (general_linear_group (integer_mod_ring m))
                        M act sb /\
        sb SUBSET sa /\
        (!l. prime l ==> th(INL l) IN ring_carrier k) /\
        (!q. prime q /\ q divides N * m ==> q IN sp) /\
        ml_aux_prime p k sp th /\ ml_non_eisenstein k sp th /\
        ml_coeff_eigen N H m (mgs_sq_module M sa sb)
                       (mgs_sq_act M sa sb act) sp th
        ==> ml_coeff_eigen N H m M act sp th`,
  let gl_t = `general_linear_group (integer_mod_ring m):(int^2^2)group`
  and sa_t = `(subgroup_generated (FST(M:B group#(A->B->B))) sa,SND M)`
  and sb_t = `(subgroup_generated
                (subgroup_generated (FST(M:B group#(A->B->B))) sa) sb,
               SND(M:B group#(A->B->B)))`
  and act_t = `act:int^2^2->B->B` and id_t = `\x:B. x` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[mgs_sq_module; mgs_sq_act]) THEN
  MP_TAC(ISPECL [`k:A ring`; gl_t; `M:B group#(A->B->B)`; act_t;
                 `sa:B->bool`] MLRMT_SUBQUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; gl_t; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; act_t; `sa:B->bool`;
                 `sb:B->bool`] GROUP_SUBMODULE_OF_SUBMODULE) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; gl_t; sa_t; act_t; `sb:B->bool`]
    MLRMT_SUBQUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FST]; ALL_TAC] THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ml_coeff_eigen N H m
      (subgroup_generated (FST(M:B group#(A->B->B))) sa,SND M)
      (act:int^2^2->B->B) sp (th:num+int->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`N:num`; `H:int->bool`; `m:num`; `p:num`; `k:A ring`; sb_t; sa_t;
      `quotient_module
        (subgroup_generated (FST(M:B group#(A->B->B))) sa,SND M) sb`;
      act_t; act_t;
      `group_quotient_module_action
        (subgroup_generated (FST(M:B group#(A->B->B))) sa,SND M) sb
        (act:int^2^2->B->B)`;
      id_t;
      `right_coset (subgroup_generated (FST(M:B group#(A->B->B))) sa) sb`;
      `sp:num->bool`; `th:num+int->A`] ML_COEFF_QUOT) THEN
    ASM_REWRITE_TAC[ml_coeff_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `H:int->bool`; `m:num`; `k:A ring`; sa_t;
    `M:B group#(A->B->B)`; `quotient_module (M:B group#(A->B->B)) sa`;
    act_t; act_t;
    `group_quotient_module_action (M:B group#(A->B->B)) sa
      (act:int^2^2->B->B)`;
    id_t; `right_coset (FST(M:B group#(A->B->B))) sa`;
    `sp:num->bool`; `th:num+int->A`] ML_COEFF_SUB) THEN
  ASM_REWRITE_TAC[ml_coeff_module]);;

(* ------------------------------------------------------------------------- *)
(* The functions on the product of the projective lines modulo the primes    *)
(* of a finite set sq that do not divide N, with values in a finite ring k:  *)
(* a finite module of GL_2(Z/m), m the product of sq, which is not 0 and     *)
(* is prime to N.                                                            *)
(* ------------------------------------------------------------------------- *)

let MLRMT_LINES_FACTS = prove
 (`!N sq (k:A ring).
        FINITE sq /\ (!q. q IN sq ==> prime q /\ ~(q divides N)) /\
        FINITE(ring_carrier k)
        ==> ~(nproduct sq (\r. r) = 0) /\
            coprime(N,nproduct sq (\r. r)) /\
            group_module k
             (general_linear_group (integer_mod_ring (nproduct sq (\r. r))))
             (product_module (mgs_lines sq)
                             (\y:num->int^2->bool. ring_module k))
             (mgs_fun_act (nproduct sq (\r. r)) (mgs_lines_act sq)
                          (mgs_lines sq)) /\
            FINITE(group_carrier(FST(product_module (mgs_lines sq)
                             (\y:num->int^2->bool. ring_module k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC MLSHP_LINES_ARITH THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC MLSHP_LINES_ACTION THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
      `nproduct sq (\r:num. r)`; `mgs_lines sq`; `mgs_lines_act sq`;
      `k:A ring`] MLSHP_GSET_FACTS) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN SIMP_TAC[];
    REWRITE_TAC[product_module; FST; PRODUCT_GROUP] THEN
    MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
    ASM_REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP; mgs_lines] THEN
    MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[CUSPIDAL_PROJLINE_FINITE]]);;

(* ========================================================================= *)
(* The consumer of the clause (Rm).                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A system of eigenvalues of an elliptic curve w with irreducible           *)
(* representation modulo 3 that occurs in the cohomology of Gamma_0(N0)      *)
(* with coefficients in a subquotient sa/sb of the functions with values in  *)
(* F_3 on the product of the projective lines modulo the primes of sq (a     *)
(* type) is residually modular of level N0 times the product of sq: up to    *)
(* the functions (MLRMT_SUBQUOTIENT_EIGEN), Shapiro's lemma for the product  *)
(* of the lines (MLSHAP_COEFF_SHAPIRO_LINES_TOP), and the dictionary from    *)
(* the cohomology of Gamma_0(N0 m) to forms (ML_AUT_DICT_DOWN).              *)
(* ------------------------------------------------------------------------- *)

let ML_RM_OF_TYPES = prove
 (`!(k:A ring) w N0 sq sa sb sp.
     qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\ ec_semistable_model w
       /\ ec_mod_rep_irreducible k w 3 /\
     ~(N0 = 0) /\ FINITE sq /\
     (!q. q IN sq ==> prime q /\ ~(q divides N0)) /\
     FINITE sp /\
     (!l. prime l /\ l divides N0 * nproduct sq (\r. r) ==> l IN sp) /\
     group_submodule (integer_mod_ring 3) (general_linear_group
       (integer_mod_ring (nproduct sq (\r. r))))
       (product_module (mgs_lines sq) (\y:num->int^2->bool. ring_module
         (integer_mod_ring 3)))
       (mgs_fun_act (nproduct sq (\r. r)) (mgs_lines_act sq) (mgs_lines sq)) sa
         /\
     group_submodule (integer_mod_ring 3) (general_linear_group
       (integer_mod_ring (nproduct sq (\r. r))))
       (product_module (mgs_lines sq) (\y:num->int^2->bool. ring_module
         (integer_mod_ring 3)))
       (mgs_fun_act (nproduct sq (\r. r)) (mgs_lines_act sq) (mgs_lines sq)) sb
         /\
     sb SUBSET sa /\
     ml_coeff_eigen N0 (group_carrier(unit_group(integer_mod_ring (N0))))
       (nproduct sq (\r. r))
       (mgs_sq_module (product_module (mgs_lines sq) (\y:num->int^2->bool.
         ring_module (integer_mod_ring 3))) sa sb)
       (mgs_sq_act (product_module (mgs_lines sq) (\y:num->int^2->bool.
         ring_module (integer_mod_ring 3))) sa sb
          (mgs_fun_act (nproduct sq (\r. r)) (mgs_lines_act sq) (mgs_lines
            sq)))
       sp (ml_theta_int (integer_mod_ring 3) (ec_ap w))
     ==> ml_res_modular 3 (N0 * nproduct sq (\r. r)) sp (ec_ap w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N0:num`; `sq:num->bool`; `integer_mod_ring 3`]
    MLRMT_LINES_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING; ARITH_EQ]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `prime 3 /\ field(integer_mod_ring 3) /\
    ring_char(integer_mod_ring 3) = 3`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `3`; `integer_mod_ring 3`;
    `sp:num->bool`] ML_AUT_NE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `integer_mod_ring 3`;
    `sp:num->bool`] MLRMT_AUX_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`3`; `N0 * nproduct sq (\r. r)`; `sp:num->bool`;
    `ec_ap (w:int#int#int#int#int)`; `integer_mod_ring 3`]
   ML_AUT_DICT_DOWN) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`N0:num`; `sq:num->bool`; `integer_mod_ring 3`; `sp:num->bool`;
    `ml_theta_int (integer_mod_ring 3) (ec_ap (w:int#int#int#int#int))`]
   MLSHAP_COEFF_SHAPIRO_LINES_TOP) THEN
  ASM_REWRITE_TAC[MLDICT_THETA_INT_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MLRMT_SUBQUOTIENT_EIGEN THEN
  MAP_EVERY EXISTS_TAC
   [`3`; `integer_mod_ring 3`; `sa:((num->int^2->bool)->int)->bool`;
    `sb:((num->int^2->bool)->int)->bool`] THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MLDICT_THETA_INT_CARRIER]);;

(* ========================================================================= *)
(* The join: the residual modularity of squarefree level away from 3.        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The join. The clause (Rm) is the theorem MG_S_RM: for a semistable curve  *)
(* w with irreducible representation modulo 3 there are a level N0 which is  *)
(* a power of 3, a finite set sq of primes other than 3 and a subquotient    *)
(* sa/sb of the functions on the product of the lines modulo the primes of   *)
(* sq in which the system of eigenvalues of w occurs. With ML_RM_OF_TYPES    *)
(* such a curve is residually modular modulo 3 of a level M that is          *)
(* squarefree away from 3, and without inertia-fixed 3-torsion when 9        *)
(* divides M: the level is N0 times the product of sq, the form is the one   *)
(* of ML_RM_OF_TYPES, and the exceptional primes of the congruences are      *)
(* removed by ML_RM_EXC.                                                     *)
(* ------------------------------------------------------------------------- *)

let ML_H_LT_SQF_JOIN = prove
 (`!(k:A ring) w.
     qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\ ec_semistable_model w
       /\ ec_mod_rep_irreducible k w 3
     ==> ?M. 0 < M /\ ec_residually_modular_of_level w 3 M /\
             (!q. prime q /\ ~(q = 3) ==> ~(q EXP 2 divides M)) /\
             (3 EXP 2 divides M ==> ec_no_inertia_fixed_torsion k w 3)`,
  LABEL_TAC "rm" MG_S_RM THEN
  MP_TAC ML_RM_OF_TYPES THEN
  DISCH_THEN(LABEL_TAC "cons") THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "rm" (MP_TAC o SPECL
   [`k:A ring`; `(a1,a2,a3,a4,a6):int#int#int#int#int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!q. q IN sq ==> prime q` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ml_res_modular 3 (N0 * nproduct sq (\r. r)) sp (ec_ap (a1,a2,a3,a4,a6))`
  MP_TAC THENL
   [REMOVE_THEN "cons" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `sa:((num->int^2->bool)->int)->bool`;
      `sb:((num->int^2->bool)->int)->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ml_res_modular] THEN
  DISCH_THEN(X_CHOOSE_THEN `fm:complex->complex`
   (X_CHOOSE_THEN `mi:complex->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(nproduct sq (\r. r) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  EXISTS_TAC `N0 * nproduct sq (\r. r)` THEN
  ASM_REWRITE_TAC[LT_NZ; MULT_EQ_0] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `3`; `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`;
      `N0 * nproduct sq (\r. r)`; `fm:complex->complex`;
      `mi:complex->bool`; `sp:num->bool`] ML_RM_EXC) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `coprime(q EXP 2,N0)` ASSUME_TAC THENL
     [REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
      ASM_SMT_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    MP_TAC(SPEC `sq:num->bool` MLRMT_NPRODUCT_PRIMES_SQUAREFREE) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[COPRIME_DIVPROD];
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `coprime(3 EXP 2,nproduct sq (\r. r))` ASSUME_TAC THENL
     [REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
      SIMP_TAC[PRIME_COPRIME_EQ; PRIME_CONV `prime 3`] THEN DISCH_TAC THEN
      MP_TAC(SPEC `sq:num->bool` MLRMT_PRIME_DIVIDES_NPRODUCT) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[EQT_ELIM(PRIME_CONV `prime 3`)];
      ASM_SMT_TAC[COPRIME_DIVPROD; MULT_SYM]]]);;

the_interface := ml_q_rmtype_saved_interface;;
type_invention_error := ml_q_rmtype_saved_tie;;
