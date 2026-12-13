(* ========================================================================= *)
(* The quadratic equation of the Frobenius elements on the classes of        *)
(* p-power order of the Jacobian J_0(N).                                     *)
(*                                                                           *)
(* k an algebraic closure of the rationals, q a prime that does not divide   *)
(* N p, (v,m) a valuation ring of k with its maximal ideal over q and s a    *)
(* Frobenius element at (v,m). If the Hecke operators of J_0(N) commute,     *)
(* then s s x - T_q (s x) + q x = 0 for every class x of J_0(N) of p-power   *)
(* order, T_q the Hecke operator at q (FROBENIUS_QUADRATIC_JZERO: the        *)
(* statement torsion_frobenius_quadratic of FLT/modcurve_specialization.ml   *)
(* for jzero with the action mg_jzero_act of FLT/mg_ribet_jzero.ml).         *)
(*                                                                           *)
(* The proof: the reduction red of J_0(N) at (v,m)                           *)
(* (EXISTS_REDUCTION_MODL_JZERO_OF_NOT_DVD, FLT/mg_j0_reduction.ml)          *)
(* carries s to the pushforward F along the Frobenius endomorphism and T_q   *)
(* to the sum T of F and the pullback; on the Jacobian over the residue      *)
(* field F F - T F + q = 0                                                   *)
(* (FROBENIUS_FROBENIUS_SUB_HECKE_OPERATOR_MODL, FLT/jzerofrobmodl.ml); the  *)
(* left side of the equation is killed by the order of x, which is prime to  *)
(* q, and red is injective on such classes                                   *)
(* (FROBENIUS_QUADRATIC_JZERO_TORSION, for the classes of any order prime    *)
(* to q).                                                                    *)
(*                                                                           *)
(* General lemmas: GROUP_ENDO_QUADRATIC_OF_INJECTIVE_ON_TORSION (a           *)
(* quadratic relation of an endomorphism passes back along a homomorphism    *)
(* that is injective on the n-torsion).                                      *)
(* ========================================================================= *)

let mg_j0_frobquad_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_j0_reduction.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_rb_jzero.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_specialization.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/eiskernelkills.ml";;
prioritize_int();; prioritize_num();; prioritize_complex();;
prioritize_real();;

let mg_j0_frobquad_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* sp a homomorphism of abelian groups that is injective on the elements     *)
(* killed by n, act and tt endomorphisms that sp carries to fr and tb: if    *)
(* fr fr - tb fr + q = 0 then act act - tt act + q = 0 on the elements       *)
(* killed by n.                                                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_ENDO_QUADRATIC_OF_INJECTIVE_ON_TORSION = prove
 (`!(G:A group) (G':B group) (act:A->A) (tt:A->A) (sp:A->B)
    (fr:B->B) (tb:B->B) q x n.
        abelian_group G /\
        group_homomorphism (G,G) act /\ group_homomorphism (G,G) tt /\
        group_homomorphism (G,G') sp /\
        (!z. z IN group_carrier G ==> sp (act z) = fr (sp z)) /\
        (!z. z IN group_carrier G ==> sp (tt z) = tb (sp z)) /\
        (!y. y IN group_carrier G'
             ==> group_mul G'
                  (group_mul G' (fr (fr y)) (group_inv G' (tb (fr y))))
                  (group_pow G' y q) = group_id G') /\
        (!z. z IN group_carrier G /\ group_pow G z n = group_id G /\
             sp z = group_id G'
             ==> z = group_id G) /\
        x IN group_carrier G /\ group_pow G x n = group_id G
        ==> group_mul G
             (group_mul G (act (act x)) (group_inv G (tt (act x))))
             (group_pow G x q) = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:A->A. group_homomorphism (G,G) f
             ==> !z. z IN group_carrier G /\ group_pow G z n = group_id G
                     ==> f z IN group_carrier G /\
                         group_pow G (f z) n = group_id G`
  (LABEL_TAC "tors") THENL
   [GEN_TAC THEN DISCH_THEN(fun th ->
      ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th) THEN
      STRIP_ASSUME_TAC
       (REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] th)) THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`z:A`; `n:num`]) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:A->A) x IN group_carrier G /\
    group_pow G (act x) n = group_id G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:A->A) (act x) IN group_carrier G /\
    group_pow G (act (act x)) n = group_id G /\
    (tt:A->A) (act x) IN group_carrier G /\
    group_pow G (tt (act x)) n = group_id G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (group_pow G (x:A) q) n = group_id G /\
    group_pow G x q IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID];
      ASM_SIMP_TAC[GROUP_POW]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    try rand(snd(dest_imp(snd(strip_forall(concl th))))) = `group_id G:A`
    with Failure _ -> false)) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_MUL; GROUP_INV; GROUP_POW;
                 GSYM GROUP_INV_POW; GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `sp:A->B`]
    GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC
   (REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The equation on the classes of J_0(N) of an order prime to l, for the     *)
(* Galois group of k over the rationals.                                     *)
(* ------------------------------------------------------------------------- *)

let mg_j0_red =
  mk_var("red",
   `:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->bool)frag->
      bool)`);;

let mg_j0_setting_tac : tactic =
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (jzero (k:B ring) (h:real->B) N)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_HECKE_MODULE_BAR; MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC];;

let FROBENIUS_QUADRATIC_JZERO_TORSION = prove
 (`!(k:B ring) (h:real->B) (N:num) (l:num) v m sg z n.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(N = 0) /\ prime l /\ ~(l divides N) /\
    hecke_operators_commute_bar k h N /\
    valuation_lies_over k (v,m) l /\
    is_frobenius_at (rational_field,k) h (v,m) l sg /\
    z IN group_carrier(jzero k h N) /\ ~(l divides n) /\
    group_pow (jzero k h N) z n = group_id(jzero k h N)
    ==> group_mul (jzero k h N)
         (group_mul (jzero k h N)
           (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
             (IMAGE (frag_extend (frag_of o
                IMAGE (laurent_coeffmap (k,k) sg))) z))
           (group_inv (jzero k h N)
             (hecke_module_bar k h N (hecke_gen l)
               (IMAGE (frag_extend (frag_of o
                  IMAGE (laurent_coeffmap (k,k) sg))) z))))
         (group_pow (jzero k h N) z l) = group_id(jzero k h N)`,
  REPEAT STRIP_TAC THEN mg_j0_setting_tac THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `l:num`; `v:B->bool`;
                 `m:B->bool`] EXISTS_REDUCTION_MODL_JZERO_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN mg_j0_red STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `sg IN group_carrier(galois_group (rational_field,k) (h:real->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (rational_field,k) (h:real->B) (v,m) l sg` THEN
    REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN SPEC_TAC(`sg:B->B`,`sg:B->B`) THEN
    REWRITE_TAC[GSYM SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) (h:real->B) N`;
    `jzero_c (quotient_ring (subring_generated (k:B ring) v) m) N`;
    `IMAGE (frag_extend (frag_of o
       IMAGE (laurent_coeffmap (k:B ring,k) sg)))`;
    `hecke_module_bar (k:B ring) (h:real->B) N (hecke_gen l)`;
    mg_j0_red;
    `frobenius_pushforward_modl
      (quotient_ring (subring_generated (k:B ring) v) m) N l`;
    `hecke_operator_modl
      (quotient_ring (subring_generated (k:B ring) v) m) N l`;
    `l:num`;
    `z:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`; `n:num`]
   GROUP_ENDO_QUADRATIC_OF_INJECTIVE_ON_TORSION) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
      MODULE_HECKE_MODULE_BAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_SMUL_MUL th]);
    FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[];
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[HECKE_MODULE_BAR_HECKE_GEN];
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring (subring_generated (k:B ring) v) m`; `N:num`; `l:num`;
      `y:((((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->bool)frag
          ->bool`]
     FROBENIUS_FROBENIUS_SUB_HECKE_OPERATOR_MODL) THEN
    ASM_REWRITE_TAC[group_div] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED THEN
      ASM_SMT_TAC[valuation_lies_over];
      MATCH_MP_TAC VALUATION_LIES_OVER_RESIDUE_CHAR THEN ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The equation on the classes of p-power order, in the setting of           *)
(* FLT/qbarclosure.ml: the Galois group of k over its prime field is the     *)
(* Galois group over the rationals (QBAR_SETTING_RATIONAL_FACTS,             *)
(* FLT/mg_rb_jzero.ml).                                                      *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_QUADRATIC_JZERO = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num).
    qbar_setting k /\ ring_homomorphism (rational_field,k) h /\ ~(N = 0) /\
    hecke_operators_commute_bar k h N
    ==> torsion_frobenius_quadratic (subfield_generated k {},k) I N p
          (jzero k h N,hecke_module_bar k h N) (mg_jzero_act k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[torsion_frobenius_quadratic; mg_jzero_act] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `is_frobenius_at (rational_field,k:A ring) (h:real->A) (v,m) q s`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated (k:A ring) {},k) I (v,m) q s` THEN
    ASM_REWRITE_TAC[is_frobenius_at; decomposition_group];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((q:num) divides N) /\ ~(q divides p)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((q:num) divides N * p)` THEN
    MESON_TAC[DIVIDES_RMUL; DIVIDES_LMUL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `q:num`; `p:num`] PRIME_DIVEXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:A`,`:B`] FROBENIUS_QUADRATIC_JZERO_TORSION) THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `p EXP n`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_j0_frobquad_saved_interface;;
type_invention_error := mg_j0_frobquad_saved_tie;;
