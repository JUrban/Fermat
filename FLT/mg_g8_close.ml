(* ========================================================================= *)
(* Level lowering: Mazur's principle at a prime q other than p and the step  *)
(* at p for the Frey curve.                                                  *)
(*                                                                           *)
(*   MG_HECKE_COMM        the Hecke operators on J_0(n) commute              *)
(*   MG_TOR_HECKE_GALOIS  the action of the automorphisms of k on J_0(n)     *)
(*                        commutes with the Hecke action                     *)
(*   MG_TORIC             the toric part of J_0(N q) at a place over q       *)
(*   MG_G8_LEVEL          Mazur's principle at the level N q                 *)
(*   MG_G8                Mazur's principle at a level M with q || M         *)
(*   MG_NOT_RM_2P         a model that is semistable and peu ramifiee at an  *)
(*                        odd prime p, with irreducible p-torsion, is not    *)
(*                        residually modular of the level 2 p                *)
(*   MG_SPF               the step at p for the Frey model at the level 2 p  *)
(*                                                                           *)
(* Setting as in FLT/mg_ribet_jzero.ml: k an algebraically closed field      *)
(* of characteristic 0 that is Galois over its prime field (qbar_setting k), *)
(* h a ring homomorphism of the rational field into k, J_0(n) = jzero k h n  *)
(* with the actions of hecke_alg and of the automorphisms of k.              *)
(*                                                                           *)
(* MG_HECKE_COMM is the statement that the Hecke operators along primes      *)
(* commute on J_0(n) (CB1_J0_COMM, FLT/mg_bridge_hecke.ml) in this           *)
(* setting: a field k with qbar_setting k and a homomorphism h of the        *)
(* rational field is algebraically closed and algebraic over h               *)
(* (QBAR_SETTING_RATIONAL_FACTS). The theorems behind it are proved from the *)
(* statements on the Jacobians that the files of the needs lines prove: the  *)
(* realization and the two ways back (MG_RB_REAL, MG_RB_BACK,                *)
(* MG_RB_BACK_GOOD), the inputs of the Hecke correspondences                 *)
(* (MG_HECKE_INPUTS), the semistable specialization of J_0(N q) at q         *)
(* (X0NQ_SS_INST of FLT/mg_x0inst_ssfrob.ml: it asserts its two rings        *)
(* on a type made from the type of the field) and the second form of the     *)
(* Neron data at p (MG_IP_CORE2). The lemmas of the proofs are in            *)
(* FLT/mg_g8_join.ml and FLT/mg_ribet_stepp.ml; the files that               *)
(* they read reach this file through them.                                   *)
(* ========================================================================= *)

let mg_g8_close_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_core2.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_inputs.ml";;
type_invention_error := false;;
needs "FLT/mg_g8_join.ml";;
type_invention_error := false;;
needs "FLT/mg_rb_backgood.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_ribet_stepp.ml";;
type_invention_error := false;;
needs "FLT/mg_ribet_jzero.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_cover_swap_unit.ml";;
prioritize_num();;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_jzero_heckefg.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_ssfrob.ml";;
type_invention_error := mg_g8_close_saved_tie;;

let mg_g8_close_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators commute, in this setting.                             *)
(* ------------------------------------------------------------------------- *)

let MG_HECKE_COMM =
  let tv = hd(type_vars_in_term(concl CB1_J0_COMM)) in
  let comm = INST_TYPE [`:A`,tv] CB1_J0_COMM in
  let lemma = prove
   (mk_imp(concl comm,
     `!(k:A ring) (h:real->A) (n:num).
         qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
         ~(n = 0)
         ==> hecke_operators_commute_bar k h n`),
    DISCH_TAC THEN GEN_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  MP lemma comm;;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators commute with the automorphisms of k, since they       *)
(* commute with each other                                                   *)
(* (SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR of                  *)
(* FLT/jzerohecke.ml): the antecedent H_TOR_HECKE_GALOIS of                  *)
(* EXISTS_TORIC_DICHOTOMY_DATA_OF_JZERO_SEMISTABLE_SPECIALIZATION            *)
(* (FLT/toricdichotomy.ml) at the module J_0(n).                             *)
(* ------------------------------------------------------------------------- *)

let MG_TOR_HECKE_GALOIS = prove
 (`!(k:A ring) (h:real->A) (n:num) (sg:A->A) t x.
       qbar_setting k /\ ring_homomorphism (rational_field,k) h /\ ~(n = 0) /\
       sg IN group_carrier (galois_group (subfield_generated k {},k) I) /\
       t IN ring_carrier hecke_alg /\ x IN group_carrier (jzero k h n)
       ==> mg_jzero_act k sg (hecke_module_bar k h n t x) =
           hecke_module_bar k h n t (mg_jzero_act k sg x)`,
  GEN_TAC THEN MP_TAC(ISPEC `k:A ring` MG_HECKE_COMM) THEN
  REWRITE_TAC[mg_jzero_act] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `qbar_setting (k:A ring)` THEN
    SIMP_TAC[qbar_setting; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR THEN
  ASM_SIMP_TAC[GALOIS_GROUP_RATIONAL] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* MG_TORIC: THE TORIC PART AT q. For N <> 0 and a prime q that does not     *)
(* divide N: a place (v,mm) over q, a Frobenius element fb at it, a set Ig   *)
(* of inertia elements at it, a set Sp of primes of N q, and a Hecke         *)
(* submodule Tor of J_0(N q) with the three properties of FLT/               *)
(* toricdichotomy.ml: fb^2 is the power q^2 on Tor, fb is q T_q on Tor, and  *)
(* an element of the m-torsion fixed by Ig lies in Tor or J_0(N) has         *)
(* m-torsion of lower level away from Sp, for every maximal ideal m that is  *)
(* not Eisenstein and does not hold q.                                       *)
(* It comes from the semistable specialization of J_0(N q) at a place over   *)
(* q, with a Frobenius element at that place (EXISTS_TORIC_DICHOTOMY_DATA_   *)
(* OF_JZERO_SEMISTABLE_SPECIALIZATION of FLT/toricdichotomy.ml). The         *)
(* set of primes is the set of the prime divisors of N q, and the inertia    *)
(* set is the whole inertia group. X0NQ_SS_INST (FLT/                        *)
(* mg_x0inst_ssfrob.ml) has the residue field and the function field of      *)
(* the specialization on a type made from the type of k.                     *)
(* ------------------------------------------------------------------------- *)

let MG_TORIC = prove
 (`!(k:A ring) (h:real->A) (N:num) (q:num).
      qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
      ~(N = 0) /\ prime q /\ ~(q divides N)
      ==> ?(Sp:num->bool) Ig v mm fb Tor.
            (!l. l IN Sp ==> prime l /\ l divides N * q) /\
            valuation_lies_over k (v,mm) q /\
            is_frobenius_at (subfield_generated k {},k) I (v,mm) q
              fb /\
            Ig SUBSET
            group_carrier
             (inertia_group (subfield_generated k {},k) I
                (subring_generated k v) mm) /\
            submodule hecke_alg
             (jzero k h (N * q),hecke_module_bar k h (N * q)) Tor /\
            toric_frobenius_sq q (jzero k h (N * q)) (mg_jzero_act k)
              fb Tor /\
            is_toric_dichotomy_q_guarded q Sp Ig
             (jzero k h (N * q),hecke_module_bar k h (N * q))
             (mg_jzero_act k) Tor
             (jzero k h N,hecke_module_bar k h N) /\
            toric_frobenius_hecke q (hecke_module_bar k h (N * q))
              (mg_jzero_act k) fb Tor`,
  GEN_TAC THEN
  MP_TAC(ISPEC `k:A ring` X0NQ_SS_INST) THEN REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ss") THEN
  LABEL_TAC "htg" (ISPEC `k:A ring` MG_TOR_HECKE_GALOIS) THEN
  MAP_EVERY X_GEN_TAC [`h:real->A`; `N:num`; `q:num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] VALUATION_LIES_OVER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_TAC `mm:A->bool`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `mm:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `fb:A->A`) THEN
  USE_THEN "ss" (mg_asm_mp_then
    (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) o
    SPECL [`h:real->A`; `N:num`; `q:num`; `v:A->bool`; `mm:A->bool`]) THEN
  (* The action of the automorphisms of k on J_0(N q). *)
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * q`] MG_JZERO_ACT_ACTION) THEN
  ASM_REWRITE_TAC[group_action] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f x y.
       f IN group_carrier
             (galois_group (subfield_generated (k:A ring) {},k) I) /\
       x IN group_carrier (jzero k (h:real->A) (N * q)) /\
       y IN group_carrier (jzero k h (N * q))
       ==> mg_jzero_act k f (group_mul (jzero k h (N * q)) x y) =
           group_mul (jzero k h (N * q))
             (mg_jzero_act k f x) (mg_jzero_act k f y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * q`; `f:A->A`]
      MG_JZERO_ACT_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f t x.
       f IN group_carrier
             (galois_group (subfield_generated (k:A ring) {},k) I) /\
       t IN ring_carrier hecke_alg /\
       x IN group_carrier (jzero k (h:real->A) (N * q))
       ==> mg_jzero_act k f (hecke_module_bar k h (N * q) t x) =
           hecke_module_bar k h (N * q) t (mg_jzero_act k f x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "htg" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Inertia and the Frobenius elements at the place (v,mm). *)
  SUBGOAL_THEN
   `!f t.
       is_frobenius_at (subfield_generated (k:A ring) {},k) I (v,mm) q f /\
       t IN group_carrier
             (inertia_group (subfield_generated k {},k) I
                (subring_generated k v) mm)
       ==> group_mul (galois_group (subfield_generated k {},k) I)
             (group_inv (galois_group (subfield_generated k {},k) I) f)
             (group_mul (galois_group (subfield_generated k {},k) I) t f) IN
           group_carrier
             (inertia_group (subfield_generated k {},k) I
                (subring_generated k v) mm)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MG_FROBENIUS_NORMALIZES_INERTIA THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {l | prime l /\ l divides N * q}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{l | l divides N * q}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (inertia_group (subfield_generated (k:A ring) {},k) I
        (subring_generated k v) mm) SUBSET
    group_carrier (galois_group (subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. is_frobenius_at (subfield_generated (k:A ring) {},k) I (v,mm) q f
        ==> f IN group_carrier
                  (galois_group (subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* The dichotomy theorem at the data of the specialization (its type      *)
  (* variable A, the type of the residue field, is R here).                 *)
  FIRST_ASSUM(fun th ->
    let c = fst(strip_comb(concl th)) in
    if is_const c &&
       fst(dest_const c) = "jzero_semistable_specialization"
    then MP_TAC(PART_MATCH (fun t -> last(conjuncts(lhand t)))
     (ISPECL
       [`galois_group (subfield_generated (k:A ring) {},k) I`;
        `group_carrier
          (inertia_group (subfield_generated (k:A ring) {},k) I
             (subring_generated k v) mm)`;
        `is_frobenius_at (subfield_generated (k:A ring) {},k) I (v,mm) q`;
        `mg_jzero_act (k:A ring)`; `fb:A->A`; `N:num`; `q:num`;
        `{l | prime l /\ l divides N * q}`;
        `jzero (k:A ring) (h:real->A) (N * q)`;
        `hecke_module_bar (k:A ring) (h:real->A) (N * q)`;
        `jzero (k:A ring) (h:real->A) N`;
        `hecke_module_bar (k:A ring) (h:real->A) N`]
       (INST_TYPE [`:R`,`:A`]
         EXISTS_TORIC_DICHOTOMY_DATA_OF_JZERO_SEMISTABLE_SPECIALIZATION))
     (concl th))
    else failwith "") THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; MODULE_HECKE_MODULE_BAR]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Tor:mg_jzero_class->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`{l | prime l /\ l divides N * q}`;
    `group_carrier
      (inertia_group (subfield_generated (k:A ring) {},k) I
         (subring_generated k v) mm)`;
    `v:A->bool`; `mm:A->bool`; `fb:A->A`; `Tor:mg_jzero_class->bool`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL]);;

(* ========================================================================= *)
(* Mazur's principle at a prime q other than p, at the level N q.            *)
(*                                                                           *)
(* For N <> 0 prime to q, a model with irreducible p-torsion that is         *)
(* unramified at q and RM(N q): the model is RM(N), or q is 1 modulo p and   *)
(* a Frobenius element at q raises the points of the p-torsion to one power. *)
(* The realization embeds the p-torsion in the m-torsion of J_0(N q); its    *)
(* image is fixed by inertia at q. By the dichotomy of the toric part,       *)
(* either J_0(N) has m-torsion of lower level, and the way back gives RM(N)  *)
(* (at a good q by MG_RB_BACK_GOOD, at a bad q by MG_RB_BACK), or the        *)
(* image lies in the toric part, where Frobenius is q T_q and its square is  *)
(* q^2: then T_q^2 - 1 kills a nonzero element of the m-torsion, so q T_q is *)
(* q or -q modulo m, Frobenius raises the p-torsion to the power c = q or    *)
(* c = q (p - 1), its matrix is the scalar c (MG_EC_GALOIS_REP_POW_SCALAR)   *)
(* with determinant c^2 = q^2, and the determinant of Frobenius is q         *)
(* (EC_GALOIS_REP_DET_FROBENIUS_RATIONAL): q = 1 modulo p. (The case q = 1   *)
(* modulo p is not excluded here but kept as the second alternative, as in   *)
(* EC_RESIDUALLY_MODULAR_OF_LEVEL_DIV_MAZUR_PLUS of                          *)
(* FLT/ecmazurplus.ml.)                                                      *)
(* ========================================================================= *)

(* The terms of the proof are written with variables Ek (the curve over k),  *)
(* Jt, et (J_0(N q) with its Hecke action) and Jn, en (J_0(N));              *)
(* mgg_inst puts the terms in.                                               *)

let mgg_inst =
  let ek =
   `(k:A ring,ring_of_int k (a1:int),ring_of_int k (a2:int),
     ring_of_int k (a3:int),ring_of_int k (a4:int),ring_of_int k (a6:int))`
  and jt = `jzero (k:A ring) (h:real->A) (N * q)`
  and et = `hecke_module_bar (k:A ring) (h:real->A) (N * q)`
  and jn = `jzero (k:A ring) (h:real->A) N`
  and en = `hecke_module_bar (k:A ring) (h:real->A) N` in
  fun tm ->
    let fv = frees tm in
    let pick n t =
      try [t,find (fun v -> fst(dest_var v) = n &&
                            type_of v = type_of t) fv]
      with Failure _ -> [] in
    vsubst (pick "Ek" ek @ pick "Jt" jt @ pick "et" et @ pick "Jn" jn @
            pick "en" en) tm;;

let mgg_level_tm = mgg_inst
 `qbar_setting (k:A ring) /\
  ring_homomorphism (rational_field,k) (h:real->A) /\
  prime p /\ ~(p = 2) /\
  ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
  ec_mod_rep_irreducible k (a1,a2,a3,a4,a6) p /\
  prime q /\ ~(q = p) /\ ~(N = 0) /\ ~(q divides N) /\
  ec_galois_unramified_at (subfield_generated k {},k) I
    (Ek:(A)ring#A#A#A#A#A) p q /\
  ec_residually_modular_of_level (a1,a2,a3,a4,a6) p (N * q)
  ==> ec_residually_modular_of_level (a1,a2,a3,a4,a6) p N \/
      (q == 1) (mod p) /\
      ?v mm sg (c:num).
         valuation_lies_over k (v,mm) q /\
         is_frobenius_at (subfield_generated k {},k) I (v,mm) q sg /\
         !R. R IN ec_tors Ek p
             ==> ec_map sg R = group_pow (ec_group Ek) R c`;;

let MG_G8_LEVEL = prove
 (list_mk_forall
   ([`k:A ring`; `h:real->A`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
     `a6:int`; `p:num`; `q:num`; `N:num`],mgg_level_tm),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
                 `a6:int`] MG_EC_QBAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(q = 0) /\ coprime(p:num,q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    ASM_SMT_TAC[DISTINCT_PRIME_COPRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l. prime l ==> hecke_inputs_along (k:A ring) h N l) /\
    hecke_operators_commute_bar k h N`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` MG_HECKE_INPUTS) THEN
    MP_TAC(ISPEC `k:A ring` MG_HECKE_COMM) THEN
    REPEAT DISCH_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgg_inst `ec_tors (Ek:(A)ring#A#A#A#A#A) p subgroup_of ec_group Ek`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mgg_inst
     `group_carrier
       (subgroup_generated (ec_group (Ek:(A)ring#A#A#A#A#A))
                           (ec_tors Ek p)) = ec_tors Ek p`)
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * q`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* The realization at the level N q. *)
  MP_TAC(ISPEC `k:A ring` MG_RB_REAL) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`h:real->A`; `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`;
    `p:num`; `N * q`]) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:((num->num)->int)->bool`
    (X_CHOOSE_THEN `iota:(A#A)option->mg_jzero_class`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "cong") (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2
            (LABEL_TAC "eqv") (LABEL_TAC "mtor"))))))))) THEN
  (* The toric part at q. *)
  MP_TAC(ISPEC `k:A ring` MG_TORIC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:real->A`; `N:num`; `q:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`Sp:num->bool`; `Ig:(A->A)->bool`; `v:A->bool`; `mm:A->bool`;
    `fb:A->A`; `Tor:mg_jzero_class->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sp") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ig")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fsq")
        (CONJUNCTS_THEN2 (LABEL_TAC "dich") (LABEL_TAC "fhk")))))))) THEN
  SUBGOAL_THEN
   `(fb:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated (k:A ring) {},k) I (v,mm) q fb` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* m is not Eisenstein, and q is a unit modulo m. *)
  SUBGOAL_THEN `~is_eventually_eisenstein (m:((num->num)->int)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `p:num`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
      `a6:int`; `{l:num | l divides (N * q) * p}`; `0`]
     NOT_IS_EVENTUALLY_EISENSTEIN_OF_MOD_REP_IS_IRREDUCIBLE) THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; MULT_EQ_0; MULT_CLAUSES; DIVIDES_0;
                 MAXIMAL_IMP_RING_IDEAL; IN_ELIM_THM; INT_POW;
                 INT_MUL_LID] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal]) THEN
      REWRITE_TAC[proper_ideal; PSUBSET] THEN MESON_TAC[];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      USE_THEN "cong" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(l divides (N * q) * p)` THEN
      REWRITE_TAC[TAUT `~a ==> ~b /\ ~c <=> (b ==> a) /\ (c ==> a)`] THEN
      CONJ_TAC THENL
       [CONV_TAC NUMBER_RULE;
        DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `~(ring_of_num hecke_alg q IN m)` ASSUME_TAC THENL
   [MATCH_MP_TAC MG_COPRIME_NOT_IN_PROPER_IDEAL THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (quotient_ring hecke_alg m)
              (ring_of_num (quotient_ring hecke_alg m) q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`hecke_alg`; `m:((num->num)->int)->bool`]
      FIELD_QUOTIENT_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`hecke_alg`; `m:((num->num)->int)->bool`]
      RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_OF_NUM];
    ALL_TAC] THEN
  (* The image of iota is fixed by Ig. *)
  SUBGOAL_THEN
   (mgg_inst
     `!s R. s IN (Ig:(A->A)->bool) /\
            R IN ec_tors (Ek:(A)ring#A#A#A#A#A) p
            ==> mg_jzero_act k s ((iota:(A#A)option->mg_jzero_class) R) =
                iota R`)
  (LABEL_TAC "fix") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:A->A) IN group_carrier
        (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) mm)`
    ASSUME_TAC THENL
     [USE_THEN "ig" (MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN REWRITE_TAC[inertia_group] THEN
      MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    USE_THEN "eqv" (mg_asm_mp_then (SUBST1_TAC o SYM) o
      SPECL [`s:A->A`; `R:(A#A)option`]) THEN
    AP_TERM_TAC THEN
    UNDISCH_TAC
     (mgg_inst
       `ec_galois_unramified_at (subfield_generated (k:A ring) {},k) I
          (Ek:(A)ring#A#A#A#A#A) p q`) THEN
    REWRITE_TAC[ec_galois_unramified_at] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `mm:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The two cases of the dichotomy. *)
  ASM_CASES_TAC
   (mgg_inst
     `has_lower_level_torsion (Sp:num->bool) m
        ((Jn:(mg_jzero_class)group),
         (en:((num->num)->int)->mg_jzero_class->mg_jzero_class))`)
  THENL
   [DISJ1_TAC THEN
    ASM_CASES_TAC `ec_good_prime_for (a1,a2,a3,a4,a6) q` THENL
     [MP_TAC(ISPEC `k:A ring` MG_RB_BACK_GOOD) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`h:real->A`; `q:num`; `m:((num->num)->int)->bool`;
        `Sp:num->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [has_lower_level_torsion]) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:mg_jzero_class` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `k:A ring` MG_RB_BACK) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`h:real->A`; `y:mg_jzero_class`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_OF_NUM_SMUL (ASSUME
       (mgg_inst
         `module hecke_alg
           ((Jn:(mg_jzero_class)group),
            (en:((num->num)->int)->mg_jzero_class->mg_jzero_class))`)))];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      REWRITE_TAC[MG_HECKE_ALG_OF_INT] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(l divides N * q)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME] THEN
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~ec_good_prime_for (a1,a2,a3,a4,a6) q` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [DISCH_TAC THEN
        USE_THEN "sp" (mg_asm_mp_then MP_TAC o SPEC `l:num`) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM MG_HECKE_ALG_OF_INT] THEN
        USE_THEN "cong" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* The toric case: every iota R lies in Tor. *)
  DISJ2_TAC THEN
  SUBGOAL_THEN
   (mgg_inst
     `!R. R IN ec_tors (Ek:(A)ring#A#A#A#A#A) p
          ==> (iota:(A#A)option->mg_jzero_class) R IN Tor`)
  (LABEL_TAC "tor") THENL
   [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "dich" (MP_TAC o
      SPECL [`m:((num->num)->int)->bool`;
             `(iota:(A#A)option->mg_jzero_class) R`] o
      GEN_REWRITE_RULE I [is_toric_dichotomy_q_guarded]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "mtor" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "fix" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "fhk" (LABEL_TAC "fh" o
    REWRITE_RULE[toric_frobenius_hecke]) THEN
  USE_THEN "fsq" (LABEL_TAC "fs" o REWRITE_RULE[toric_frobenius_sq]) THEN
  ABBREV_TAC
   `tq = ring_mul hecke_alg (ring_of_num hecke_alg q) (hecke_gen q)` THEN
  SUBGOAL_THEN `tq IN ring_carrier hecke_alg` ASSUME_TAC THENL
   [EXPAND_TAC "tq" THEN MATCH_MP_TAC RING_MUL THEN
    REWRITE_TAC[RING_OF_NUM] THEN
    REWRITE_TAC[hecke_alg; hecke_gen; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule] o
    check (fun th -> can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "submodule")) (concl th))) THEN
  (* A point R1 other than the origin, and x1 = iota R1. *)
  SUBGOAL_THEN
   (mgg_inst
     `?R1. R1 IN ec_tors (Ek:(A)ring#A#A#A#A#A) p /\
           ~((iota:(A#A)option->mg_jzero_class) R1 =
             group_id (Jt:(mg_jzero_class)group))`)
  (X_CHOOSE_THEN `R1:(A#A)option` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ASSUME
     `ec_mod_rep_irreducible (k:A ring) (a1,a2,a3,a4,a6) p`) THEN
    REWRITE_TAC[ec_mod_rep_irreducible; ec_galois_irreducible] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_of_int k a1:A`; `ring_of_int k a2:A`;
      `ring_of_int k a3:A`; `ring_of_int k a4:A`; `ring_of_int k a6:A`]
     EC_GROUP_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (mgg_inst `(NONE:(A#A)option) IN ec_tors (Ek:(A)ring#A#A#A#A#A) p`)
    ASSUME_TAC THENL
     [MP_TAC(MATCH_MP IN_SUBGROUP_ID (ASSUME (mgg_inst
        `ec_tors (Ek:(A)ring#A#A#A#A#A) p subgroup_of ec_group Ek`))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN
       (mgg_inst
         `?R1:(A#A)option.
             R1 IN ec_tors (Ek:(A)ring#A#A#A#A#A) p /\ ~(R1 = NONE)`)
      MP_TAC THENL
       [MP_TAC th THEN
        UNDISCH_TAC
         (mgg_inst
           `(NONE:(A#A)option) IN ec_tors (Ek:(A)ring#A#A#A#A#A) p`) THEN
        SET_TAC[];
        ALL_TAC]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `R1:(A#A)option` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(R1:(A#A)option = NONE)` THEN REWRITE_TAC[] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism] o check (fun th ->
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
    ASM_REWRITE_TAC[SUBGROUP_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `x1 = (iota:(A#A)option->mg_jzero_class) R1` THEN
  SUBGOAL_THEN
   (mgg_inst
     `x1 IN group_carrier (Jt:(mg_jzero_class)group) /\
      (!u. u IN m
           ==> (et:((num->num)->int)->mg_jzero_class->mg_jzero_class) u x1 =
               group_id Jt) /\
      x1 IN (Tor:mg_jzero_class->bool)`)
  STRIP_ASSUME_TAC THENL
   [USE_THEN "mtor" (mg_asm_mp_then MP_TAC o SPEC `R1:(A#A)option`) THEN
    USE_THEN "tor" (mg_asm_mp_then MP_TAC o SPEC `R1:(A#A)option`) THEN
    ASM_REWRITE_TAC[hecke_torsion; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* tq^2 - q^2 kills x1, so it lies in m. *)
  SUBGOAL_THEN
   (mgg_inst
     `(et:((num->num)->int)->mg_jzero_class->mg_jzero_class) tq (et tq x1) =
      group_pow (Jt:(mg_jzero_class)group) x1 (q EXP 2)`)
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     (mgg_inst
       `mg_jzero_act (k:A ring) fb x1 =
        (et:((num->num)->int)->mg_jzero_class->mg_jzero_class) tq x1`)
    ASSUME_TAC THENL
     [USE_THEN "fh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "fs" (mg_asm_mp_then MP_TAC o SPEC `x1:mg_jzero_class`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN USE_THEN "fh" MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `q' = ring_of_num hecke_alg q` THEN
  SUBGOAL_THEN `q' IN ring_carrier hecke_alg` ASSUME_TAC THENL
   [EXPAND_TAC "q'" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul hecke_alg (ring_sub hecke_alg tq q')
                       (ring_add hecke_alg tq q') IN m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`hecke_alg`; `jzero (k:A ring) (h:real->A) (N * q)`;
      `hecke_module_bar (k:A ring) (h:real->A) (N * q)`;
      `m:((num->num)->int)->bool`]
     MG_MODULE_TORSION_ANNIHILATOR) THEN
    EXISTS_TAC `x1:mg_jzero_class` THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_ADD] THEN
    SUBGOAL_THEN
     `ring_mul hecke_alg (ring_sub hecke_alg tq q')
                         (ring_add hecke_alg tq q') =
      ring_sub hecke_alg (ring_mul hecke_alg tq tq)
                         (ring_of_num hecke_alg (q EXP 2))`
    SUBST1_TAC THENL
     [EXPAND_TAC "q'" THEN REWRITE_TAC[EXP_2; RING_OF_NUM_MUL] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `q' IN ring_carrier hecke_alg` THEN
      UNDISCH_TAC `tq IN ring_carrier hecke_alg` THEN
      SPEC_TAC(`q':(num->num)->int`,`s:(num->num)->int`) THEN
      SPEC_TAC(`tq:(num->num)->int`,`t:(num->num)->int`) THEN
      SPEC_TAC(`hecke_alg`,`r:((num->num)->int)ring`) THEN
      REPEAT GEN_TAC THEN RING_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "jzero")) (concl th) &&
         can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "module")) (concl th) &&
         can (find_term (fun t -> t = `N * q`)) (concl th)
      then ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th;
                        MATCH_MP MODULE_MUL_SMUL th;
                        MATCH_MP MODULE_OF_NUM_SMUL th;
                        MATCH_MP MODULE_SMUL th;
                        RING_MUL; RING_OF_NUM; GROUP_POW]
      else failwith "") THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN MATCH_MP_TAC GROUP_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* So tq is q or -q modulo m: a natural number c with tq - c in m and     *)
  (* c = q or c = q (p - 1) (the label cval).                                *)
  SUBGOAL_THEN
   `?c. ring_sub hecke_alg tq (ring_of_num hecke_alg c) IN m /\
        (c = q \/ c = q * (p - 1))`
  (X_CHOOSE_THEN `c:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cval"))) THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
    REWRITE_TAC[prime_ideal] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_sub hecke_alg tq q'`; `ring_add hecke_alg tq q'`] o
     CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN STRIP_TAC THENL
     [EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `q * (p - 1)` THEN REWRITE_TAC[] THEN
      mgg_minus_tac];
    ALL_TAC] THEN
  (* Frobenius raises the points of the p-torsion to the power c. *)
  SUBGOAL_THEN
   (mgg_inst
     `!R. R IN ec_tors (Ek:(A)ring#A#A#A#A#A) p
          ==> ec_map (fb:A->A) R = group_pow (ec_group Ek) R c`)
  (LABEL_TAC "pow") THENL
   [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
        `ring_of_int k a1:A`; `ring_of_int k a2:A`; `ring_of_int k a3:A`;
        `ring_of_int k a4:A`; `ring_of_int k a6:A`; `fb:A->A`]
       EC_GALOIS_GROUP_EC_MAP) THEN
      ASM_REWRITE_TAC[I_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "eqv" (mg_asm_mp_then SUBST1_TAC o
      SPECL [`fb:A->A`; `R:(A#A)option`]) THEN
    USE_THEN "mtor" (mg_asm_mp_then MP_TAC o SPEC `R:(A#A)option`) THEN
    USE_THEN "tor" (mg_asm_mp_then MP_TAC o SPEC `R:(A#A)option`) THEN
    ASM_REWRITE_TAC[hecke_torsion; IN_ELIM_THM] THEN
    ABBREV_TAC `x = (iota:(A#A)option->mg_jzero_class) R` THEN
    DISCH_TAC THEN STRIP_TAC THEN
    USE_THEN "fh" (mg_asm_mp_then SUBST1_TAC o
      SPEC `x:mg_jzero_class`) THEN
    MP_TAC(ISPECL
     [mgg_inst `subgroup_generated (ec_group (Ek:(A)ring#A#A#A#A#A))
                                   (ec_tors Ek p)`;
      `jzero (k:A ring) (h:real->A) (N * q)`;
      `iota:(A#A)option->mg_jzero_class`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPECL [`R:(A#A)option`; `c:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_sub hecke_alg tq (ring_of_num hecke_alg c)` o
     check (fun th -> is_forall(concl th) &&
       can (find_term (fun t -> t = `m:((num->num)->int)->bool`))
           (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "module")) (concl th) &&
         can (find_term (fun t -> t = `N * q`)) (concl th)
      then ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th;
                        MATCH_MP MODULE_OF_NUM_SMUL th;
                        MATCH_MP MODULE_SMUL th; RING_OF_NUM;
                        GROUP_DIV_EQ_ID; GROUP_POW]
      else failwith "");
    ALL_TAC] THEN
  (* The determinant: c^2 = q modulo p, and c^2 = q^2, so q = 1 modulo p. *)
  CONJ_TAC THENL
   [mgg_det_tac;
    MAP_EVERY EXISTS_TAC
     [`v:A->bool`; `mm:A->bool`; `fb:A->A`; `c:num`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "pow" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* MG_G8: Mazur's principle at a prime other than p, from MG_G8_LEVEL. The   *)
(* level M that q divides exactly once is q N; the curve is over k through   *)
(* h, and h (real_of_int a) = ring_of_int k a.                               *)
(* ------------------------------------------------------------------------- *)

let MG_G8 = prove
 (`!(k:A ring) (h:real->A) (a1:int) (a2:int) (a3:int) (a4:int) (a6:int)
   (p:num) (q:num) (M:num).
     qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
     prime p /\ ~(p = 2) /\
     ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
     ec_semistable_model (a1,a2,a3,a4,a6) /\
     ec_mod_rep_irreducible k (a1,a2,a3,a4,a6) p /\
     prime q /\ ~(q = p) /\ q divides M /\ ~(q EXP 2 divides M) /\
     (!l. prime l /\ ~(l = p) ==> ~(l EXP 2 divides M)) /\
     ec_galois_unramified_at (subfield_generated k {},k) I
       (k,h(real_of_int a1),h(real_of_int a2),h(real_of_int a3),
        h(real_of_int a4),h(real_of_int a6)) p q /\
     ec_residually_modular_of_level (a1,a2,a3,a4,a6) p M
     ==> ec_residually_modular_of_level (a1,a2,a3,a4,a6) p (M DIV q) \/
         (q == 1) (mod p) /\
         ?v m sg z.
           valuation_lies_over k (v,m) q /\
           is_frobenius_at (subfield_generated k {},k) I
             (v,m) q sg /\
           !R. R IN ec_tors (k,h(real_of_int a1),h(real_of_int a2),
                             h(real_of_int a3),h(real_of_int a4),
                             h(real_of_int a6)) p
               ==> ec_map sg R =
                   group_zpow (ec_group (k,h(real_of_int a1),
                                         h(real_of_int a2),
                                         h(real_of_int a3),
                                         h(real_of_int a4),
                                         h(real_of_int a6))) R z`,
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`h:real->A`; `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`;
    `p:num`; `q:num`; `M:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `qbar_setting (k:A ring)` THEN
    SIMP_TAC[qbar_setting; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(q:num) divides M` THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
    `a6:int`; `p:num`; `q:num`; `N:num`] MG_G8_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(q EXP 2 divides q * 0)` THEN
      REWRITE_TAC[MULT_CLAUSES; DIVIDES_0];
      UNDISCH_TAC `~(q EXP 2 divides q * N)` THEN
      REWRITE_TAC[EXP_2; CONTRAPOS_THM] THEN CONV_TAC NUMBER_RULE;
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th]) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `mm:A->bool`
     (X_CHOOSE_THEN `sg:A->A` (X_CHOOSE_THEN `c:num`
       STRIP_ASSUME_TAC))))) THEN
  DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `mm:A->bool`; `sg:A->A`; `&c:int`] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_POW]);;

(* ========================================================================= *)
(* The step at p.                                                            *)
(*                                                                           *)
(* How the proof goes is said in the header of FLT/mg_ribet_stepp.ml,        *)
(* which has the lemmas.                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The point of the engine: for N <> 0 with RM(N p), a                       *)
(* place (v,mm) over p and Neron data at the level N p, the realization at   *)
(* the level N p gives a maximal ideal m over p with the congruences of the  *)
(* curve and an element of fin p in the m-torsion that is not in toric p.    *)
(* ------------------------------------------------------------------------- *)

let MG_STEPP_POINT = prove
 (`!(k:A ring) (h:real->A) a1 a2 a3 a4 a6 p N v mm toric fin finpart.
      qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
      prime p /\ ~(p = 2) /\
      ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
      ((&p:int) divides ec_disc(integer_ring,a1,a2,a3,a4,a6)
       ==> ~((&p:int) divides ec_c4(integer_ring,a1,a2,a3,a4,a6))) /\
      ec_mod_rep_irreducible k (a1,a2,a3,a4,a6) p /\
      ((&p:int) divides ec_disc(integer_ring,a1,a2,a3,a4,a6)
       ==> ?e D. ec_disc(integer_ring,a1,a2,a3,a4,a6) =
                 (&p:int) pow (p * e) * D /\
                 ~((&p:int) divides D)) /\
      ~(N = 0) /\ valuation_lies_over k (v,mm) p /\
      ec_residually_modular_of_level (a1,a2,a3,a4,a6) p (N * p) /\
      mg_core_data k h N p (v,mm) (toric,fin,finpart)
      ==> ?m y. maximal_ideal hecke_alg m /\
                ring_of_num hecke_alg p IN m /\
                (!l. prime l /\ ec_good_prime_for (a1,a2,a3,a4,a6) l /\
                     ~(l divides N * p) /\ ~(l = p)
                     ==> ring_sub hecke_alg (hecke_gen l)
                           (ring_of_int hecke_alg
                             (ec_ap (a1,a2,a3,a4,a6) l)) IN m) /\
                y IN fin p /\
                y IN hecke_torsion
                      (jzero k h (N * p),hecke_module_bar k h (N * p)) m /\
                ~(y IN toric p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!l. prime l ==> hecke_inputs_along (k:A ring) h (N * p) l) /\
    hecke_operators_commute_bar k h (N * p)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` MG_HECKE_INPUTS) THEN
    MP_TAC(ISPEC `k:A ring` MG_HECKE_COMM) THEN
    REPEAT DISCH_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MG_RB_REAL) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`h:real->A`; `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a6:int`;
    `p:num`; `N * p`]) THEN
  ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:((num->num)->int)->bool`
    (X_CHOOSE_THEN `iota:(A#A)option->mg_jzero_class` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
    `a6:int`; `p:num`; `N:num`; `v:A->bool`; `mm:A->bool`;
    `toric:num->mg_jzero_class->bool`; `fin:num->mg_jzero_class->bool`;
    `finpart:num->mg_jzero_class->bool`; `m:((num->num)->int)->bool`;
    `iota:(A#A)option->mg_jzero_class`] MG_STEPP_ENGINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(A#A)option` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`m:((num->num)->int)->bool`;
    `(iota:(A#A)option->mg_jzero_class) R`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The step at the level 2 p alone. With Neron data at the level 2 p in      *)
(* which fin p lies in toric p (MG_IP_CORE2: J_0(2) is trivial), the point   *)
(* of MG_STEPP_POINT cannot exist: a model that is semistable and peu        *)
(* ramifiee at an odd prime p, with irreducible p-torsion, is not RM(2 p).   *)
(* So the step for the Frey model needs neither torsion of lower level nor   *)
(* the way back.                                                             *)
(* ------------------------------------------------------------------------- *)

let MG_NOT_RM_2P = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 p.
      qbar_setting k /\ prime p /\ ~(p = 2) /\
      ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
      ((&p:int) divides ec_disc(integer_ring,a1,a2,a3,a4,a6)
       ==> ~((&p:int) divides ec_c4(integer_ring,a1,a2,a3,a4,a6))) /\
      ec_mod_rep_irreducible k (a1,a2,a3,a4,a6) p /\
      ((&p:int) divides ec_disc(integer_ring,a1,a2,a3,a4,a6)
       ==> ?e D. ec_disc(integer_ring,a1,a2,a3,a4,a6) =
                 (&p:int) pow (p * e) * D /\
                 ~((&p:int) divides D))
      ==> ~ec_residually_modular_of_level (a1,a2,a3,a4,a6) p (2 * p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] MG_STEPP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` (X_CHOOSE_THEN `v:A->bool`
    (X_CHOOSE_THEN `mm:A->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPEC `k:A ring` MG_IP_CORE2) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`h:real->A`; `p:num`; `v:A->bool`; `mm:A->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `toric:num->mg_jzero_class->bool`
   (X_CHOOSE_THEN `fin:num->mg_jzero_class->bool`
     (X_CHOOSE_THEN `finpart:num->mg_jzero_class->bool`
       STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
    `a6:int`; `p:num`; `2`; `v:A->bool`; `mm:A->bool`;
    `toric:num->mg_jzero_class->bool`; `fin:num->mg_jzero_class->bool`;
    `finpart:num->mg_jzero_class->bool`] MG_STEPP_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:((num->num)->int)->bool`
    (X_CHOOSE_THEN `x:mg_jzero_class` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `~((x:mg_jzero_class) IN toric (p:num))` THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The step at p for the Frey curve.                                         *)
(* ------------------------------------------------------------------------- *)

let MG_SPF = prove
 (`!(k:A ring) (a:int) (b:int) (c:int) (p:num).
       qbar_setting k /\ frey_package (a,b,c,p) /\
       (&p:int) divides a * b * c /\
       ec_mod_rep_irreducible k (frey_curve_int (a,b,c,p)) p /\
       ec_residually_modular_of_level (frey_curve_int (a,b,c,p)) p (2 * p)
       ==> ec_residually_modular_of_level (frey_curve_int (a,b,c,p)) p 2`,
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `p:num`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL ([`a:int`; `b:int`; `c:int`; `p:num`] @ mgs_frey_coeffs)
    MG_FREY_AT_P) THEN
  ASM_REWRITE_TAC[frey_curve_int] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[frey_curve_int]) THEN
  MP_TAC(ISPECL ([`k:A ring`] @ mgs_frey_coeffs @ [`p:num`])
    MG_NOT_RM_2P) THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_g8_close_saved_interface;;
type_invention_error := mg_g8_close_saved_tie;;
