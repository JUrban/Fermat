(* ========================================================================= *)
(* The Hecke module of J1 and the commutation of Galois with Hecke on the    *)
(* Tate module                                                               *)
(*                                                                           *)
(* Conventions as in FLT/jonehecke.ml.                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/heckedata.ml";;
needs "FLT/curvetatepair.ml";;
needs "FLT/galrep.ml";;
needs "FLT/curvepushpull.ml";;
needs "FLT/modcurve_coeffaut.ml";;
needs "FLT/jonehecke.ml";;

(* ------------------------------------------------------------------------- *)
(* hecke_alg_one: the integer polynomial ring on the generator set {INL l |  *)
(* prime l} UNION IMAGE INR (:num) (Hecke generators at primes and diamond   *)
(* generators).                                                              *)
(* ------------------------------------------------------------------------- *)

let hecke_alg_one = new_definition
 `hecke_alg_one =
        poly_ring integer_ring ({INL l | prime l} UNION IMAGE INR (:num))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_gen_one: the Hecke generator at l.                                  *)
(* ------------------------------------------------------------------------- *)

let hecke_gen_one = new_definition
 `hecke_gen_one (l:num) = poly_var integer_ring (INL l:num+num)`;;

(* ------------------------------------------------------------------------- *)
(* diamond_gen: the diamond generator at d.                                  *)
(* ------------------------------------------------------------------------- *)

let diamond_gen = new_definition
 `diamond_gen (d:num) = poly_var integer_ring (INR d:num+num)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_operator_one_bar: the Hecke operator at l on jone, the one of       *)
(* FLT/jonehecke.ml.                                                         *)
(* ------------------------------------------------------------------------- *)

let hecke_operator_one_bar = new_definition
 `hecke_operator_one_bar (k:B ring) (h:real->B) (M:num) (l:num) =
        hecke_operator_one_along k h M l`;;

(* ------------------------------------------------------------------------- *)
(* hecke_diamond_gen_bar: the operator of a generator: Hecke at INL l,       *)
(* diamond at INR d.                                                         *)
(* ------------------------------------------------------------------------- *)

let hecke_diamond_gen_bar = new_definition
 `hecke_diamond_gen_bar (k:B ring) (h:real->B) (M:num) (i:num+num) =
        if ?l. i = INL l then hecke_operator_one_bar k h M (OUTL i)
        else diamond_one_bar k h M (OUTR i)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_diamond_commute_bar: the generator operators commute on jone.       *)
(* ------------------------------------------------------------------------- *)

let hecke_diamond_commute_bar = new_definition
 `hecke_diamond_commute_bar (k:B ring) (h:real->B) (M:num) <=>
        !i j c. i IN {INL l | prime l} UNION IMAGE INR (:num) /\
                j IN {INL l | prime l} UNION IMAGE INR (:num) /\
                c IN group_carrier(jone k h M)
                ==> hecke_diamond_gen_bar k h M i
                     (hecke_diamond_gen_bar k h M j c) =
                    hecke_diamond_gen_bar k h M j
                     (hecke_diamond_gen_bar k h M i c)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_diamond_inputs_all: all Hecke inputs and, for d coprime to M, a     *)
(* diamond automorphism with a base change.                                  *)
(* ------------------------------------------------------------------------- *)

let hecke_diamond_inputs_all = new_definition
 `hecke_diamond_inputs_all (k:B ring) (h:real->B) (M:num) <=>
        (!l. prime l ==> hecke_inputs_one_along k h M l) /\
        (!d. coprime(d,M)
             ==> (?s. s IN group_carrier
                           (galois_group
                             (rational_field,x1_function_field M)
                             (laurent_const rational_field)) /\
                      is_diamond_aut M d s) /\
                 (?s'. s' IN group_carrier
                              (galois_group (k,x1_function_field_bar k h M)
                                (laurent_const k)) /\
                       is_base_change_aut_of k h (x1_function_field M)
                        (diamond_aut M d) s'))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_eval_one_bar_aux: the evaluation of the Hecke algebra on jone given *)
(* by the generator operators.                                               *)
(* ------------------------------------------------------------------------- *)

let hecke_eval_one_bar_aux = new_definition
 `hecke_eval_one_bar_aux (k:B ring) (h:real->B) (M:num) =
        cohcarrier_heckedata_op_alg_hom integer_ring
         (jone k h M,\a c. group_zpow (jone k h M) c a)
         ({INL l | prime l} UNION IMAGE INR (:num))
         (hecke_diamond_gen_bar k h M)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_eval_one_bar: the same map.                                         *)
(* ------------------------------------------------------------------------- *)

let hecke_eval_one_bar = new_definition
 `hecke_eval_one_bar (k:B ring) (h:real->B) (M:num) =
        hecke_eval_one_bar_aux k h M`;;

(* ------------------------------------------------------------------------- *)
(* hecke_module_one_bar: the Hecke module structure of jone: the evaluation  *)
(* when the generators commute, else the trivial action.                     *)
(* ------------------------------------------------------------------------- *)

let hecke_module_one_bar = new_definition
 `hecke_module_one_bar (k:B ring) (h:real->B) (M:num) =
        if hecke_diamond_commute_bar k h M
        then hecke_eval_one_bar k h M
        else cohcarrier_heckedata_op_alg_hom integer_ring
              (jone k h M,\a c. group_zpow (jone k h M) c a)
              ({INL l | prime l} UNION IMAGE INR (:num))
              (\i c. group_id(jone k h M))`;;

(* ------------------------------------------------------------------------- *)
(* tate_hecke_rep_one: the componentwise action of the Hecke algebra on Tate *)
(* module sequences.                                                         *)
(* ------------------------------------------------------------------------- *)

let tate_hecke_rep_one = new_definition
 `tate_hecke_rep_one (e:(((num+num)->num)->int)->A->A)
                     (t:((num+num)->num)->int) =
        \(x:num->A) (n:num). e t (x n)`;;

(* ------------------------------------------------------------------------- *)
(* rational_hecke_rep_one: its base change to the rational Tate module,      *)
(* again componentwise.                                                      *)
(* ------------------------------------------------------------------------- *)

let rational_hecke_rep_one = new_definition
 `rational_hecke_rep_one (e:(((num+num)->num)->int)->A->A)
                         (t:((num+num)->num)->int) =
        \(y:num->A) (n:num). e t (y n)`;;

(* ------------------------------------------------------------------------- *)
(* rational_hecke_algebra_one: the subalgebra of endomorphisms of the        *)
(* rational Tate module adjoined by the range.                               *)
(* ------------------------------------------------------------------------- *)

let rational_hecke_algebra_one = new_definition
 `rational_hecke_algebra_one (g:A group) (p:num)
                             (e:(((num+num)->num)->int)->A->A) =
        cohcarrier_heckedata_op_subalgebra (padic_number_field p)
         (rational_tate_module g p) (ring_carrier hecke_alg_one)
         (rational_hecke_rep_one e)`;;

(* ------------------------------------------------------------------------- *)
(* rational_diamond_one: the diamond operator at d on the rational Tate      *)
(* module.                                                                   *)
(* ------------------------------------------------------------------------- *)

let rational_diamond_one = new_definition
 `rational_diamond_one (g:A group) (p:num)
                       (e:(((num+num)->num)->int)->A->A) (d:num) =
        RESTRICTION (group_carrier(FST(rational_tate_module g p)))
         (rational_hecke_rep_one e (diamond_gen d))`;;

(* ------------------------------------------------------------------------- *)
(* rational_hecke_one: the Hecke operator at l on the rational Tate module.  *)
(* ------------------------------------------------------------------------- *)

let rational_hecke_one = new_definition
 `rational_hecke_one (g:A group) (p:num)
                     (e:(((num+num)->num)->int)->A->A) (l:num) =
        RESTRICTION (group_carrier(FST(rational_tate_module g p)))
         (rational_hecke_rep_one e (hecke_gen_one l))`;;

(* ------------------------------------------------------------------------- *)
(* rational_rank_two_nebentypus_of: a basis {b0,b1} of the rational Tate     *)
(* module over the rational Hecke algebra in which every Frobenius at a      *)
(* prime q not dividing N * p has determinant q times the diamond at q.      *)
(* ------------------------------------------------------------------------- *)

let rational_rank_two_nebentypus_of = new_definition
 `rational_rank_two_nebentypus_of (k:K ring,l:L ring) (hk:K->L) (N:num)
    (p:num) (g:A group) (e:(((num+num)->num)->int)->A->A)
    (act:(L->L)->A->A) <=>
        ?b0 b1.
          ~(b0 = b1) /\
          module_basis (rational_hecke_algebra_one g p e)
           (FST(rational_tate_module g p),(\t (y:num->A). t y)) {b0,b1} /\
          !q. prime q /\ ~(q divides N * p)
              ==> !v m. valuation_lies_over l (v,m) q
                  ==> !s. s IN group_carrier(galois_group(k,l) hk) /\
                          is_frobenius_at (k,l) hk (v,m) q s
                          ==> !a b c d.
                               a IN ring_carrier
                                     (rational_hecke_algebra_one g p e) /\
                               b IN ring_carrier
                                     (rational_hecke_algebra_one g p e) /\
                               c IN ring_carrier
                                     (rational_hecke_algebra_one g p e) /\
                               d IN ring_carrier
                                     (rational_hecke_algebra_one g p e) /\
                               rational_galois_rep act s b0 =
                               group_mul (FST(rational_tate_module g p))
                                (a b0) (c b1) /\
                               rational_galois_rep act s b1 =
                               group_mul (FST(rational_tate_module g p))
                                (b b0) (d b1)
                               ==> ring_mul (rational_hecke_algebra_one g p e)
                                    (rational_diamond_one g p e q)
                                    (ring_sub
                                      (rational_hecke_algebra_one g p e)
                                      (ring_mul
                                        (rational_hecke_algebra_one g p e)
                                        a d)
                                      (ring_mul
                                        (rational_hecke_algebra_one g p e)
                                        b c)) =
                                   ring_of_num
                                    (rational_hecke_algebra_one g p e) q`;;

(* ------------------------------------------------------------------------- *)
(* rational_rank_two_nebentypus: the same for jone with the Galois action of *)
(* FLT/jonehecke.ml.                                                         *)
(* ------------------------------------------------------------------------- *)

let rational_rank_two_nebentypus = new_definition
 `rational_rank_two_nebentypus (k:B ring) (h:real->B) (M:num) (p:num) e =
        rational_rank_two_nebentypus_of (rational_field,k) h M p (jone k h M) e
         (\sg. IMAGE (frag_extend (frag_of o
                       IMAGE (laurent_coeffmap (k,k) sg))))`;;

(* ------------------------------------------------------------------------- *)
(* JONE_GALOIS_SMUL_HECKE_ALG_ONE_SMUL: a Galois automorphism commutes with  *)
(* the Hecke module action on jone (the diamond generators by the base       *)
(* change automorphisms).                                                    *)
(* ------------------------------------------------------------------------- *)

let JONE_GALOIS_SMUL_HECKE_ALG_ONE_SMUL =
  let laurent_base_change_x1_coeffmap_automorphism = prove
 (`!(l:B ring) (h:real->B) (M:num) (sg:B->B).
        field l /\ ring_homomorphism(rational_field,l) h /\
        ring_automorphism l sg
        ==> ring_automorphism (x1_function_field_bar l h M)
                              (laurent_coeffmap (l,l) sg)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x1_function_field_bar] THEN
  MATCH_MP_TAC LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM THEN
  ASM_REWRITE_TAC[x1_function_field; x1_function_field_c;
                  QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]) in
  let arithmetic_galois_smul_hecke_beta_one_bar = prove
 (`!(l:B ring) (h:real->B) M m sg x.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(m = 0) /\
        ring_automorphism l sg /\
        x IN ring_carrier(x1_function_field_bar l h M)
        ==> laurent_coeffmap (l,l) sg (hecke_beta_one_bar l M m x) =
            hecke_beta_one_bar l M m (laurent_coeffmap (l,l) sg x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_beta_one_bar; hecke_beta_one_bar_of;
              hecke_beta_one_bar_ring_hom_of; hecke_alpha_one_bar] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ring_automorphism (l:B ring) sg` THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    UNDISCH_TAC
     `x IN ring_carrier(x1_function_field_bar (l:B ring) (h:real->B) M)` THEN
    REWRITE_TAC[x1_function_field_bar; laurent_base_change] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]]) in
  let hecke_pic0_one_bar_smul = prove
 (`!(l:B ring) (h:real->B) M m (sg:B->B)
    (cl:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
        hecke_inputs_one_along l h M m /\ ring_automorphism l sg /\
        cl IN group_carrier(jone l h M)
        ==> hecke_pic0_one_bar l h M m
             (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (l,l) sg)))
                    cl) =
            IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (l,l) sg)))
             (hecke_pic0_one_bar l h M m cl)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_inputs_one_along; jone; x1_function_field_bar] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l:B ring,l) sg` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `laurent_base_change (rational_field,l) (h:real->B) (x1_function_field M)`;
    `laurent_base_change (rational_field,l) (h:real->B)
      (x1x0_function_field_c rational_field M (M * m))`;
    `laurent_const (l:B ring)`;
    `hecke_beta_one_bar (l:B ring) M m`; `hecke_alpha_one_bar (l:B ring) M m`;
    `hecke_beta_one_bar (l:B ring) M m`; `hecke_alpha_one_bar (l:B ring) M m`;
    `laurent_coeffmap (l:B ring,l) sg`; `sg:B->B`;
    `laurent_coeffmap (l:B ring,l) sg`;
    `cl:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   CURVE_PIC0_CORRESPONDENCE_IMAGE) THEN
  REWRITE_TAC[hecke_pic0_one_bar; hecke_div_one_bar] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
   [REWRITE_TAC[hecke_alpha_one_bar] THEN NO_TAC;
    MATCH_MP_TAC(REWRITE_RULE[x1_function_field_bar]
                  laurent_base_change_x1_coeffmap_automorphism) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[x1x0_function_field_c; QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
    SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD] THEN NO_TAC;
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN NO_TAC;
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[x1_function_field_bar]
                  arithmetic_galois_smul_hecke_beta_one_bar) THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[hecke_alpha_one_bar; hecke_beta_one_bar;
                hecke_beta_one_bar_of; hecke_beta_one_bar_ring_hom_of] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN NO_TAC]) in
  let hecke_alg_one_smul_comm_of_forall_gen = prove
 (`!G (e:(((num+num)->num)->int)->B->B)
     G' (e':(((num+num)->num)->int)->C->C) sp t x.
    module hecke_alg_one (G:B group,e) /\
    module hecke_alg_one (G':C group,e') /\
    group_homomorphism (G,G') sp /\
    (!i x. i IN {INL l | prime l} UNION IMAGE INR (:num) /\ x IN group_carrier G
           ==> sp (e (poly_var integer_ring i) x) =
               e' (poly_var integer_ring i) (sp x)) /\
    t IN ring_carrier hecke_alg_one /\ x IN group_carrier G
    ==> sp (e t x) = e' t (sp x)`,
  let pc = REWRITE_RULE[INTEGER_RING_OF_INT; I_THM; GSYM hecke_alg_one]
   (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ISPECL [`integer_ring`; `{INL l | prime l} UNION IMAGE INR (:num)`]
             RING_HOMOMORPHISM_POLY_CONST))
  and m1 = ASSUME
    `module hecke_alg_one (G:B group,e:(((num+num)->num)->int)->B->B)`
  and m2 = ASSUME
    `module hecke_alg_one (G':C group,e':(((num+num)->num)->int)->C->C)` in
  let mr r = [MATCH_MP r m1; MATCH_MP r m2] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!a:B. a IN group_carrier G ==> (sp:B->C) a IN group_carrier G') /\
    (!a b. a IN group_carrier G /\ b IN group_carrier G
           ==> sp (group_mul G a b) = group_mul G' (sp a) (sp b))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg_one
        ==> t IN ring_carrier hecke_alg_one /\
            !z:B. z IN group_carrier G ==> (sp:B->C) (e t z) = e' t (sp z)`
   (fun th -> ASM_MESON_TAC[th]) THEN
  REWRITE_TAC[hecke_alg_one] THEN MATCH_MP_TAC POLY_RING_INDUCT THEN
  REWRITE_TAC[GSYM hecke_alg_one] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC([pc; RING_OF_INT; GROUP_HOMOMORPHISM_ZPOW] @
                 mr MODULE_OF_INT_SMUL);
    X_GEN_TAC `i:num+num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[hecke_alg_one; POLY_VAR];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num+num`; `z:B`]) THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC
      [`u:((num+num)->num)->int`; `v:((num+num)->num)->int`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC([RING_ADD] @ mr MODULE_ADD_SMUL @
                                 mr MODULE_SMUL);
    MAP_EVERY X_GEN_TAC
      [`u:((num+num)->num)->int`; `v:((num+num)->num)->int`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC([RING_MUL] @ mr MODULE_MUL_SMUL @
                                 mr MODULE_SMUL)]) in
  let diamond_one_bar_group_homomorphism = prove
 (`!(k:B ring) (h:real->B) M d.
        field_extension (k,x1_function_field_bar k h M) (laurent_const k)
        ==> group_homomorphism (jone k h M,jone k h M)
                               (diamond_one_bar k h M d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jone; diamond_one_bar] THEN
  MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN EXISTS_TAC `I:B->B` THEN
  ASM_REWRITE_TAC[I_THM] THEN
  SUBGOAL_THEN
   `ring_automorphism (k:B ring) I /\
    ring_automorphism (x1_function_field_bar (k:B ring) (h:real->B) M) I`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM_I]; ALL_TAC] THEN
  ASM_REWRITE_TAC[diamond_aut_bar; base_change_aut;
                  GSYM x1_function_field_bar] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[I_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
  SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM]) in
  let x1_function_field_bar_field_extension = prove
 (`!(k:B ring) (h:real->B) M.
      field k
      ==> field_extension (k,x1_function_field_bar k h M)
                          (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  REWRITE_TAC[field_extension; x1_function_field_bar;
              laurent_base_change] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (k,laurent_field k) (laurent_const (k:B ring))` THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c:B. c IN ring_carrier k
            ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
     (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_SIMP_TAC[]]) in
  let hecke_operator_one_along_group_homomorphism = prove
 (`!(k:B ring) (h:real->B) M l.
        group_homomorphism (jone k h M,jone k h M)
                           (hecke_operator_one_along k h M l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_operator_one_along] THEN
  COND_CASES_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[hecke_inputs_one_along; x1_function_field_bar]) THEN
  SUBGOAL_THEN `field (k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `laurent_base_change (rational_field,k) (h:real->B) (x1_function_field M)`;
    `laurent_base_change (rational_field,k) (h:real->B)
      (x1x0_function_field_c rational_field M (M * l))`;
    `laurent_const (k:B ring)`;
    `hecke_beta_one_bar (k:B ring) M l`;
    `hecke_alpha_one_bar (k:B ring) M l`] CURVE_PIC0_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[hecke_alpha_one_bar; hecke_beta_one_bar;
                hecke_beta_one_bar_of; hecke_beta_one_bar_ring_hom_of] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[jone; x1_function_field_bar] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_pic0_one_bar; hecke_div_one_bar]) in
  let module_hecke_module_one_bar = prove
 (`!(k:B ring) (h:real->B) M.
        field k
        ==> module hecke_alg_one (jone k h M,hecke_module_one_bar k h M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(x1_function_field_bar (k:B ring) (h:real->B) M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x1_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
     (jone (k:B ring) (h:real->B) M,\a c. group_zpow (jone k h M) c a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    ASM_SIMP_TAC[jone; ABELIAN_CURVE_PIC0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. group_homomorphism (jone (k:B ring) (h:real->B) M,jone k h M) f
        ==> module_homomorphism integer_ring
             ((jone k h M,\a c. group_zpow (jone k h M) c a),
              (jone k h M,\a c. group_zpow (jone k h M) c a)) f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. group_homomorphism (jone (k:B ring) (h:real->B) M,jone k h M)
                           (hecke_diamond_gen_bar k h M i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[hecke_diamond_gen_bar; hecke_operator_one_bar] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[hecke_operator_one_along_group_homomorphism;
                 diamond_one_bar_group_homomorphism;
                 x1_function_field_bar_field_extension];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_module_one_bar; hecke_eval_one_bar;
              hecke_eval_one_bar_aux; hecke_alg_one] THEN
  COND_CASES_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[cohcarrier_heckedata_module]
   (ISPECL [`integer_ring`; `jone (k:B ring) (h:real->B) M`;
            `\a c. group_zpow (jone (k:B ring) (h:real->B) M) c a`;
            `{INL l | prime l} UNION IMAGE INR (:num)`]
           MODULE_COHCARRIER_HECKEDATA_MODULE)) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hecke_diamond_commute_bar]) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_TRIVIAL]) in
  let hecke_diamond_gen_bar_group_homomorphism = prove
 (`!(k:B ring) (h:real->B) M i.
        field k
        ==> group_homomorphism (jone k h M,jone k h M)
                               (hecke_diamond_gen_bar k h M i)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_diamond_gen_bar; hecke_operator_one_bar] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[hecke_operator_one_along_group_homomorphism;
               diamond_one_bar_group_homomorphism;
               x1_function_field_bar_field_extension]) in
  let hecke_module_one_bar_gen = prove
 (`!(k:B ring) (h:real->B) M i x.
        field k /\ i IN {INL l | prime l} UNION IMAGE INR (:num) /\
        x IN group_carrier(jone k h M)
        ==> hecke_module_one_bar k h M (poly_var integer_ring i) x =
            if hecke_diamond_commute_bar k h M
            then hecke_diamond_gen_bar k h M i x else group_id(jone k h M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(x1_function_field_bar (k:B ring) (h:real->B) M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x1_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
     (jone (k:B ring) (h:real->B) M,\a c. group_zpow (jone k h M) c a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    ASM_SIMP_TAC[jone; ABELIAN_CURVE_PIC0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. group_homomorphism (jone (k:B ring) (h:real->B) M,jone k h M) f
        ==> module_homomorphism integer_ring
             ((jone k h M,\a c. group_zpow (jone k h M) c a),
              (jone k h M,\a c. group_zpow (jone k h M) c a)) f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_module_one_bar; hecke_eval_one_bar;
              hecke_eval_one_bar_aux] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL
      [`integer_ring`; `jone (k:B ring) (h:real->B) M`;
       `\a c. group_zpow (jone (k:B ring) (h:real->B) M) c a`;
       `{INL l | prime l} UNION IMAGE INR (:num)`;
       `hecke_diamond_gen_bar (k:B ring) (h:real->B) M`]
      COHCARRIER_HECKEDATA_OP_ALG_HOM);
    MP_TAC(ISPECL
      [`integer_ring`; `jone (k:B ring) (h:real->B) M`;
       `\a c. group_zpow (jone (k:B ring) (h:real->B) M) c a`;
       `{INL l | prime l} UNION IMAGE INR (:num)`;
       `\(i:num+num)
         (c:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
         group_id(jone (k:B ring) (h:real->B) M)`]
      COHCARRIER_HECKEDATA_OP_ALG_HOM)] THEN
  (ANTS_TAC THENL
   [ASM_SIMP_TAC[hecke_diamond_gen_bar_group_homomorphism;
                 GROUP_HOMOMORPHISM_TRIVIAL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[hecke_diamond_commute_bar]) THEN
    ASM_MESON_TAC[];
    DISCH_THEN(MP_TAC o SPEC `i:num+num` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION]])) in
  let diamond_aut_in_carrier = prove
 (`!M d y. y IN ring_carrier(x1_function_field M)
           ==> diamond_aut M d y IN ring_carrier(x1_function_field M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diamond_aut] THEN
  COND_CASES_TAC THEN REWRITE_TAC[I_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
  SMT_TAC[PERMUTES_IN_IMAGE]) in
  let base_change_aut_coeffmap_comm0 = prove
 (`!(l:B ring) (h:real->B) f0 s0 (sg:B->B) s x.
     field l /\ ring_homomorphism(rational_field,l) h /\
     ring_carrier f0 subfield_of laurent_field rational_field /\
     (!y. y IN ring_carrier f0 ==> s0 y IN ring_carrier f0) /\
     ring_automorphism l sg /\
     s IN group_carrier
           (galois_group (l,laurent_base_change (rational_field,l) h f0)
                         (laurent_const l)) /\
     is_base_change_aut_of l h f0 s0 s /\
     x IN ring_carrier(laurent_base_change (rational_field,l) h f0)
     ==> s (laurent_coeffmap (l,l) sg x) = laurent_coeffmap (l,l) sg (s x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; is_base_change_aut_of] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
                 `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
                 `sg:B->B`] LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l:B ring,l) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[laurent_base_change]) THEN
  MP_TAC(ISPECL
   [`(s:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) o
     laurent_coeffmap (l:B ring,l) sg`;
    `laurent_coeffmap (l:B ring,l) sg o
     (s:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))`;
    `subfield_generated (laurent_field (l:B ring))
      (IMAGE (laurent_const l) (ring_carrier l) UNION
         IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
               (ring_carrier f0))`;
    `subfield_generated (laurent_field (l:B ring))
      (IMAGE (laurent_const l) (ring_carrier l) UNION
         IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
               (ring_carrier f0))`;
    `(IMAGE (laurent_const l) (ring_carrier l) UNION
         IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
               (ring_carrier f0))`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT; o_THM] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier l ==> (sg:B->B) c IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
    MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
                   `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
                   `sg:B->B`] LAURENT_ARITHMETIC_GALOIS_COEFFEMB) THEN
    ASM_SIMP_TAC[]]) in
  let base_change_aut_coeffmap_comm = prove
 (`!(l:B ring) (h:real->B) f0 s0 (sg:B->B) x.
     field l /\ ring_homomorphism(rational_field,l) h /\
     ring_carrier f0 subfield_of laurent_field rational_field /\
     (!y. y IN ring_carrier f0 ==> s0 y IN ring_carrier f0) /\
     ring_automorphism l sg /\
     x IN ring_carrier(laurent_base_change (rational_field,l) h f0)
     ==> base_change_aut l h f0 s0 (laurent_coeffmap (l,l) sg x) =
         laurent_coeffmap (l,l) sg (base_change_aut l h f0 s0 x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[base_change_aut] THEN
  COND_CASES_TAC THEN REWRITE_TAC[I_THM] THEN
  MATCH_MP_TAC base_change_aut_coeffmap_comm0 THEN
  MAP_EVERY EXISTS_TAC
   [`h:real->B`; `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
    `s0:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
  SIMP_TAC[]) in
  let diamond_aut_bar_coeffmap_comm = prove
 (`!(k:B ring) (h:real->B) M d (sg:B->B) x.
     field k /\ ring_homomorphism(rational_field,k) h /\
     ring_automorphism k sg /\
     x IN ring_carrier(x1_function_field_bar k h M)
     ==> diamond_aut_bar k h M d (laurent_coeffmap (k,k) sg x) =
         laurent_coeffmap (k,k) sg (diamond_aut_bar k h M d x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diamond_aut_bar; x1_function_field_bar] THEN
  STRIP_TAC THEN MATCH_MP_TAC base_change_aut_coeffmap_comm THEN
  ASM_SIMP_TAC[diamond_aut_in_carrier] THEN
  REWRITE_TAC[x1_function_field; x1_function_field_c;
              QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]) in
  let jone_divisor_places = prove
 (`!(k:B ring) (h:real->B) M x e p.
     field k /\ x IN group_carrier(jone k h M) /\ e IN x /\
     p IN frag_support e
     ==> p SUBSET ring_carrier(x1_function_field_bar k h M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(x1_function_field_bar (k:B ring) h M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[x1_function_field_bar_field_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `e IN group_carrier(free_abelian_group
          {w | curve_place (k,x1_function_field_bar (k:B ring) h M)
                           (laurent_const k) w})`
  MP_TAC THENL
   [UNDISCH_TAC `x IN group_carrier(jone (k:B ring) h M)` THEN
    ASM_SIMP_TAC[jone; CURVE_PIC0; IN_ELIM_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC `(e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) IN x` THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`,
             `e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`) THEN
    REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RIGHT_COSET THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `curve_principal_divisors (k,x1_function_field_bar (k:B ring) h M)
        (laurent_const k)` THEN
    REWRITE_TAC[INTER_SUBSET] THEN
    MP_TAC(ISPECL [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
                   `laurent_const (k:B ring)`]
           CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
    ASM_SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `p:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
  ASM_REWRITE_TAC[curve_place; valuation_subring; subring_of; SUBSET] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT1 o CONJUNCT1)) in
  let diamond_one_bar_coeffmap_comm = prove
 (`!(k:B ring) (h:real->B) M d (sg:B->B) x.
     field k /\ ring_homomorphism(rational_field,k) h /\
     ring_automorphism k sg /\ x IN group_carrier(jone k h M)
     ==> diamond_one_bar k h M d
          (IMAGE (frag_extend
            (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x) =
         IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
          (diamond_one_bar k h M d x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[diamond_one_bar; GSYM IMAGE_o;
              GSYM FRAG_EXTEND_IMAGE_COMPOSE] THEN
  MATCH_MP_TAC(SET_RULE
   `(!y. y IN s ==> (f:A->B) y = g y) ==> IMAGE f s = IMAGE g s`) THEN
  X_GEN_TAC `e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
  DISCH_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `p:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(!y. y IN s ==> (f:A->B) y = g y) ==> IMAGE f s = IMAGE g s`) THEN
  X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN MATCH_MP_TAC diamond_aut_bar_coeffmap_comm THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`;
                 `x:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`;
                 `e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
                 `p:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    jone_divisor_places) THEN
  ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]) in
  prove
 (`!(k:B ring) (h:real->B) (M:num) sg t x.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        sg IN group_carrier(galois_group (rational_field,k) h) /\
        t IN ring_carrier hecke_alg_one /\ x IN group_carrier(jone k h M)
        ==> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                  (hecke_module_one_bar k h M t x) =
            hecke_module_one_bar k h M t
             (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                    x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism (k:B ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC
     `sg IN group_carrier(galois_group (rational_field,k) (h:real->B))` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (jone (k:B ring) (h:real->B) M,jone k h M)
     (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[jone] THEN MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN
    EXISTS_TAC `sg:B->B` THEN
    ASM_SIMP_TAC[x1_function_field_bar_field_extension] THEN CONJ_TAC THENL
     [MATCH_MP_TAC laurent_base_change_x1_coeffmap_automorphism THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) (h:real->B) M`;
    `hecke_module_one_bar (k:B ring) (h:real->B) M`;
    `jone (k:B ring) (h:real->B) M`;
    `hecke_module_one_bar (k:B ring) (h:real->B) M`;
    `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))`;
    `t:((num+num)->num)->int`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   hecke_alg_one_smul_comm_of_forall_gen) THEN
  ASM_SIMP_TAC[module_hecke_module_one_bar] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`i:num+num`; `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[hecke_module_one_bar_gen] THEN
  COND_CASES_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[hecke_diamond_gen_bar] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[hecke_operator_one_bar; hecke_operator_one_along] THEN
    COND_CASES_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC hecke_pic0_one_bar_smul THEN
    ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC diamond_one_bar_coeffmap_comm THEN
    ASM_REWRITE_TAC[]]);;
