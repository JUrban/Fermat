(* ========================================================================= *)
(* Modularity lifting: THE INSERT RUNG ON CORNER REALIZATIONS at a prime q   *)
(* that does not divide the level N (level N to N q^2, no condition at q).   *)
(*                                                                           *)
(* A corner realization of a level is the localized module Mo of the level   *)
(* (cohcarrier_ml_at) with its action eT of the local Hecke algebra          *)
(* (hecke_local_algebra), an idempotent splitting of the operator algebra    *)
(* of H^1 of the level with a character pik of the corner of es i0, an       *)
(* O-linear isomorphism e of Mo onto that corner (inside the parabolic       *)
(* classes) that carries the Hecke operators, and the pairing bT cut out of  *)
(* cusp_form_bfam0 (in the letters of the corner theorem of the automorphic  *)
(* side).                                                                    *)
(*                                                                           *)
(* MAIN STATEMENTS                                                           *)
(*  MLRSQ_RUNG_MAPS: for ANY two corner realizations, of the levels          *)
(*    N and N q^2 (with U_q = 0 in the system of the level N q^2), there are *)
(*    O-linear maps im : Mo -> Mo' and jm : Mo' -> Mo with: jm adjoint to im *)
(*    for the pairings; im commutes with the T_l, l outside sp; e (jm (im    *)
(*    x)) = (q - 1) ((q + 1)^2 e x - T_q T_q e x); jm o im = eT dl with dl   *)
(*    = hT (q - 1) (hT ((q + 1)^2) - tq tq) for every tq of the local        *)
(*    algebra that acts as T_q; im x in w Mo' only for x in w Mo (w a        *)
(*    generator of the maximal ideal of O: Ihara's lemma); im injective;     *)
(*    and im maps the eigenspace of a point piT onto the eigenspace of a     *)
(*    compatible point piT' when the rank of the latter is not larger.       *)
(*  MLRSQ_MODULAR_LEVEL_SQ: the localized module of the level N q^2 is not   *)
(*    zero (ia_modular_level), from a corner realization of the level N.     *)
(*                                                                           *)
(* HOW THE PROOFS GO. On H^1: im is e'^-1 o up o e with up = q i_1 - i_q o   *)
(* T_q + i_(q^2) (mlrsq_up), jm is e^-1 o es i0 o down o e' with down = q    *)
(* j_(q^2) - T_q o j_q + j_1 (mlrsq_down); the two statements of the raising *)
(* combination (FLT/ml_aut_raisecomb.ml) give: up maps the corner into       *)
(* the corner, down is adjoint to up on parabolic classes, down o up =       *)
(* (q - 1)((q + 1)^2 - T_q T_q), up commutes with the T_l, the operator      *)
(* algebra is self-adjoint. IHARA'S LEMMA enters through MLRSQ_UP_KERNEL_    *)
(* EIS: a class killed by up is killed by (T_l0 - (l0 + 1))^2 (a three-step  *)
(* chase through the levels N, N q, N q^2 with ML_IHARA_KERNEL_PAIR and      *)
(* ML_IHARA_STEP_SQUARE_GEN of FLT/ml_a0_ihara.ml, ml_a0_step.ml, for        *)
(* modules without elements of order 2); reduced modulo w (cohcarrier_coeff_ *)
(* map) and divided on the non-Eisenstein corner, where (T_l0 - (l0 + 1))^2  *)
(* lies outside the maximal ideal, it gives saturation and injectivity of    *)
(* up on the corner.                                                         *)
(* The eigenspace clause is TORSION_IMAGE_OF_                                *)
(* SATURATED_RANK_LE (FLT/rungalg.ml) with the generation of the local       *)
(* algebra by O and the T_l. The module of the level N q^2 is not zero       *)
(* because up is injective on the (nonzero) corner of the level N and the    *)
(* level N q^2 has a splitting with the raised character (COHCARRIER_        *)
(* IDEMPOTENT_SPLITTING_CORNER_LEVEL_MUL_SQ_PRIME).                          *)
(*                                                                           *)
(* The file defines three constants (mlrsq_up, mlrsq_down, mlrsq_eis), pins  *)
(* the numeral priorities after its needs lines and restores the interface   *)
(* at its end; two type abbreviations (mlrsq_xt, mlrsq_th) are used inside   *)
(* the file only.                                                            *)
(* ========================================================================= *)

(* Loading. These files do not pin their numeral priorities. The
   needs lines below stand in an order, and with calls of prioritize_<type>
   between them, such that a fresh load of this file reads every file of its
   closure under the priorities of a fresh load of the needs line that
   brings it (where that load has not yet met the complex numbers: the same
   order with complex last). Six lines are for theorems or constants cited
   in the text (named at the line); four lines are for the order only. *)

let ml_aut_rungsq_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ia_modular_level; with it the notions of the cohomology of the levels and
   COHCARRIER_HECKE_T_COMM_OF_PRIME (FLT/heckecomm.ml) *)
needs "FLT/iaavoid.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* TORSION_IMAGE_OF_SATURATED_RANK_LE *)
needs "FLT/rungalg.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* order *)
needs "Multivariate/gamma.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order *)
needs "Library/agm.ml";;
(* priorities for the next line: real, num, complex, int *)
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order *)
needs "FLT/mf_eishecke.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order *)
needs "FLT/mf_jexpansion.ml";;
(* priorities for the next line: int, complex, real, num *)
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
(* GAMMA0_HECKE_ALGEBRA_INTEGER_BASIS; with it
   HECKE_LOCAL_ALGEBRA_ADJOIN_RANGE_PI (FLT/heckelocaluniv.ml) *)
needs "FLT/mf_heckelocalcoeff.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* COHCARRIER_I_DEG_COMP *)
needs "FLT/cohcarrier_commute.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* ML_IHARA_KERNEL_PAIR, ML_A0_MODULE_NO_TWO_TORSION; with it
   ML_IHARA_STEP_SQUARE_GEN (FLT/ml_a0_step.ml) *)
needs "FLT/ml_a0_ihara.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* MLRCOMB_LEVEL_RAISING_COMB_PARABOLIC_ADJOINT_COMP_OF_PRIME,
   MLRCOMB_LEVEL_RAISING_COMB_MEM_CORNER_SUBMODULE_OF_PRIME; with it
   cusp_form_bfam0 (FLT/mf_bfam.ml) *)
needs "FLT/ml_aut_raisecomb.ml";;
type_invention_error := true;;

let ml_aut_rungsq_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* Two type abbreviations for the quotations of the last proofs: the type    *)
(* of the elements of the localized modules and of the local Hecke algebras. *)

new_type_abbrev("mlrsq_xt",
  hd(snd(dest_type(type_of
   `FST(cohcarrier_ml_at (O:R ring) N
         (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
         thetabar)`))));;
new_type_abbrev("mlrsq_th",
  hd(snd(dest_type(type_of
   `hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring)
      pl theta`))));;


(* ------------------------------------------------------------------------- *)
(* Two lemmas on abelian groups: a swap of factors, and the three-step chase *)
(* behind Ihara's lemma for q^2. Three groups A1, A2, A3 (the classes of the *)
(* levels N, N q, N q^2), level maps i1, iq : A1 -> A2 and j1, jq : A2 ->    *)
(* A3, endomorphisms t1, t2 (the Eisenstein defect T_l - (l + 1)) that       *)
(* commute with i1, iq. If the kernel pairs of (i1,iq) are killed by t1 and  *)
(* every kernel pair (x,z) of (j1,jq) has a w with z -                       *)
(* i1 w killed by t2, then the third component c of a kernel triple          *)
(* j1 (i1 a) + jq (i1 b) + jq (iq c) = 0 is killed by t1 o t1.               *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_ABELIAN_GROUP_MUL_SWAP = prove
 (`!G x y z:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G
        ==> group_mul G (group_mul G x y) z = group_mul G (group_mul G x z) y`,
  REWRITE_TAC[abelian_group] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MLRSQ_THREE_STEP_CORE = prove
 (`!(A1:X group) (A2:Y group) (A3:Z group) i1 iq j1 jq t1 t2.
     abelian_group A2 /\
     group_homomorphism (A1,A2) i1 /\ group_homomorphism (A1,A2) iq /\
     group_homomorphism (A2,A3) j1 /\ group_homomorphism (A2,A3) jq /\
     group_homomorphism (A1,A1) t1 /\ group_homomorphism (A2,A2) t2 /\
     (!u. u IN group_carrier A1
          ==> t2 (i1 u) = i1 (t1 u) /\ t2 (iq u) = iq (t1 u)) /\
     (!u h. u IN group_carrier A1 /\ h IN group_carrier A1 /\
            group_mul A2 (i1 u) (iq h) = group_id A2
            ==> t1 u = group_id A1 /\ t1 h = group_id A1) /\
     (!x z. x IN group_carrier A2 /\ z IN group_carrier A2 /\
            group_mul A3 (j1 x) (jq z) = group_id A3
            ==> ?w. w IN group_carrier A1 /\
                    t2 (group_div A2 z (i1 w)) = group_id A2)
     ==> !a b c. a IN group_carrier A1 /\ b IN group_carrier A1 /\
                 c IN group_carrier A1 /\
                 group_mul A3 (j1 (i1 a))
                   (group_mul A3 (jq (i1 b)) (jq (iq c))) = group_id A3
                 ==> t1 (t1 c) = group_id A1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    STRIP_ASSUME_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]
      (end_itlist CONJ (fst(chop_list 8 l)))) THEN
    LABEL_TAC "h1" (el 8 l) THEN LABEL_TAC "h2" (el 9 l)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "h2" (MP_TAC o SPECL
   [`(i1:X->Y) a`; `group_mul A2 ((i1:X->Y) b) ((iq:X->Y) c)`]) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:X` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "h1" (MP_TAC o SPECL
   [`(t1:X->X) (group_div A1 b w)`; `(t1:X->X) c`]) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[GROUP_DIV] THEN
  UNDISCH_TAC
   `(t2:Y->Y) (group_div A2 (group_mul A2 ((i1:X->Y) b) ((iq:X->Y) c))
                 (i1 w)) = group_id A2` THEN
  REWRITE_TAC[group_div] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MLRSQ_ABELIAN_GROUP_MUL_SWAP THEN
  ASM_SIMP_TAC[GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The three maps of the rung at a prime q that does not divide N, on the    *)
(* classes with coefficients in any module am:                               *)
(*   mlrsq_up r N q am   = q i_1 - i_q o T_q + i_(q^2)  from N to N q^2,     *)
(*   mlrsq_down r N q am = q j_(q^2) - T_q o j_q + j_1  from N q^2 to N,     *)
(*   mlrsq_eis r M l am  = T_l - (l + 1)                at the level M       *)
(* (the Eisenstein defect: it vanishes exactly on the classes that are       *)
(* Eisenstein at l in the sense of cohcarrier_is_eis).                       *)
(* ------------------------------------------------------------------------- *)

let mlrsq_up = new_definition
 `mlrsq_up (r:R ring) N q (am:B group#(R->B->B)) (f:int^2^2->B) =
    group_mul (FST(cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) am))
     (group_div (FST(cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) am))
       ((SND(cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) am))
         (ring_of_num r q) ((cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1) f))
       ((cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q)
         ((cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
         N))) q am) f)))
     ((cohcarrier_i_deg (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2))
       f)`;;

let mlrsq_down = new_definition
 `mlrsq_down (r:R ring) N q (am:B group#(R->B->B)) (y:int^2^2->B) =
    group_mul (FST(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
      N))) am))
     (group_div (FST(cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) am))
       ((SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
         am)) (ring_of_num r q)
         (cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
           (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
           2)))) (q EXP 2) am y))
       ((cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N)))
         q am)
         (cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
           (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
           2)))) q am y)))
     (cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N))) (N *
       q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1
       am y)`;;

let mlrsq_eis = new_definition
 `mlrsq_eis (r:R ring) M l (am:B group#(R->B->B)) (u:int^2^2->B) =
    group_div (FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring
      M))) am)) ((cohcarrier_hecke_t M
      (group_carrier(unit_group(integer_mod_ring M))) l am) u)
     ((SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
       am)) (ring_of_num r (l + 1)) u)`;;

(* The module of the classes of a level, and the defect as a homomorphism.   *)

let MLRSQ_H1_MODULE = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) M.
        module r (W,e)
        ==> module r (cohcarrier_h1 M
          (group_carrier(unit_group(integer_mod_ring M))) (W,e)) /\
            module r ((FST(cohcarrier_h1 M
              (group_carrier(unit_group(integer_mod_ring M)))
              (W,e))),(SND(cohcarrier_h1 M
              (group_carrier(unit_group(integer_mod_ring M))) (W,e)))) /\
            abelian_group (FST(cohcarrier_h1 M
              (group_carrier(unit_group(integer_mod_ring M))) (W,e)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`;
    `(group_carrier(unit_group(integer_mod_ring M)))`; `(W:B group,e:R->B->B)`]
    MODULE_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE RAND_CONV [GSYM PAIR]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]);;

let MLRSQ_EIS_HOMOMORPHISM = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) M l.
        ~(l = 0) /\ module r (W,e)
        ==> module_homomorphism r ((cohcarrier_h1 M
          (group_carrier(unit_group(integer_mod_ring M)))
          (W,e)),(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring
          M))) (W,e)))
              (mlrsq_eis r M l (W,e))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `mlrsq_eis (r:R ring) M l (W:B group,e:R->B->B) =
    (\u. group_div (FST(cohcarrier_h1 M
      (group_carrier(unit_group(integer_mod_ring M))) (W,e)))
      ((cohcarrier_hecke_t M (group_carrier(unit_group(integer_mod_ring M))) l
      (W,e)) u)
           ((SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring
             M))) (W,e))) (ring_of_num r (l + 1)) u))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; mlrsq_eis]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `M:num`]
    MLRSQ_H1_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV_GEN THEN
  ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_HECKE_T_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN
    ASM_REWRITE_TAC[RING_OF_NUM]]);;

let MLRSQ_EIS_EQ_ID = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) M l u.
        ~(l = 0) /\ module r (W,e) /\ u IN (group_carrier(FST(cohcarrier_h1 M
          (group_carrier(unit_group(integer_mod_ring M))) (W,e))))
        ==> (mlrsq_eis r M l (W,e) u = group_id (FST(cohcarrier_h1 M
          (group_carrier(unit_group(integer_mod_ring M))) (W,e))) <=>
             cohcarrier_is_eis r M (group_carrier(unit_group(integer_mod_ring
               M))) (W,e) l u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mlrsq_eis; cohcarrier_is_eis] THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `M:num`]
    MLRSQ_H1_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_DIV_EQ_ID THEN CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL o
      GEN_REWRITE_RULE RAND_CONV [GSYM PAIR]) THEN
    ASM_REWRITE_TAC[RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* Values of homomorphisms lie in the target (two forms used below), and the *)
(* three-step chase for modules in the shape of the raising combination:     *)
(* if c j1 (i1 f) - jq (i1 (tq f)) + jq (iq f) = 0 then t1 (t1 f) = 0.       *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_GROUP_HOMOMORPHISM_IN = prove
 (`!G G' (f:A->B) x.
        group_homomorphism (G,G') f /\ x IN group_carrier G
        ==> f x IN group_carrier G'`,
  SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let MLRSQ_MODULE_HOMOMORPHISM_IN = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f x.
        module_homomorphism r ((G,e),(G',e')) f /\ x IN group_carrier G
        ==> f x IN group_carrier G'`,
  SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
           FORALL_IN_IMAGE]);;

let MLRSQ_THREE_STEP_MODULE = prove
 (`!(r:R ring) (A1:X group) s1 (A2:Y group) s2 (A3:Z group) s3
    i1 iq j1 jq t1 t2 tq c f.
     module r (A1,s1) /\ module r (A2,s2) /\ module r (A3,s3) /\
     module_homomorphism r ((A1,s1),(A2,s2)) i1 /\
     module_homomorphism r ((A1,s1),(A2,s2)) iq /\
     module_homomorphism r ((A2,s2),(A3,s3)) j1 /\
     module_homomorphism r ((A2,s2),(A3,s3)) jq /\
     group_homomorphism (A1,A1) t1 /\ group_homomorphism (A2,A2) t2 /\
     (!u. u IN group_carrier A1
          ==> t2 (i1 u) = i1 (t1 u) /\ t2 (iq u) = iq (t1 u)) /\
     (!u h. u IN group_carrier A1 /\ h IN group_carrier A1 /\
            group_mul A2 (i1 u) (iq h) = group_id A2
            ==> t1 u = group_id A1 /\ t1 h = group_id A1) /\
     (!x z. x IN group_carrier A2 /\ z IN group_carrier A2 /\
            group_mul A3 (j1 x) (jq z) = group_id A3
            ==> ?w. w IN group_carrier A1 /\
                    t2 (group_div A2 z (i1 w)) = group_id A2) /\
     c IN ring_carrier r /\ f IN group_carrier A1 /\
     tq f IN group_carrier A1 /\
     group_mul A3 (group_div A3 (s3 c (j1 (i1 f))) (jq (i1 (tq f))))
                  (jq (iq f)) = group_id A3
     ==> t1 (t1 f) = group_id A1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`A1:X group`; `A2:Y group`; `A3:Z group`; `i1:X->Y`; `iq:X->Y`;
    `j1:Y->Z`; `jq:Y->Z`; `t1:X->X`; `t2:Y->Y`] MLRSQ_THREE_STEP_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP;
                  MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(s1:R->X->X) c f`; `group_inv A1 ((tq:X->X) f)`; `f:X`]) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `(i1:X->Y) f IN group_carrier A2 /\ i1 ((tq:X->X) f) IN group_carrier A2 /\
    (iq:X->Y) f IN group_carrier A2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MLRSQ_MODULE_HOMOMORPHISM_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(j1:Y->Z) ((i1:X->Y) f) IN group_carrier A3 /\
    (jq:Y->Z) (i1 ((tq:X->X) f)) IN group_carrier A3 /\
    jq ((iq:X->Y) f) IN group_carrier A3`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MLRSQ_MODULE_HOMOMORPHISM_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `(s3:R->Z->Z) c ((j1:Y->Z) ((i1:X->Y) f)) IN group_carrier A3`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_SMUL];
    ASM_SIMP_TAC[GROUP_INV];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j1:Y->Z) ((i1:X->Y) ((s1:R->X->X) c f)) = (s3:R->Z->Z) c (j1 (i1 f))`
  SUBST1_TAC THENL [ASM_SMT_TAC[MODULE_HOMOMORPHISM_SMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(jq:Y->Z) ((i1:X->Y) (group_inv A1 ((tq:X->X) f))) =
    group_inv A3 (jq (i1 (tq f)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM;
                  GROUP_HOMOMORPHISM_INV];
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_mul A3 (group_div A3 ((s3:R->Z->Z) c ((j1:Y->Z) ((i1:X->Y) f)))
                   ((jq:Y->Z) (i1 ((tq:X->X) f))))
                 (jq ((iq:X->Y) f)) = group_id A3` THEN
  REWRITE_TAC[group_div] THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* IHARA'S LEMMA FOR THE RAISING COMBINATION. A class f of the level N with  *)
(* coefficients in a module without elements of order 2 whose image under    *)
(* q i_1 - i_q o T_q + i_(q^2) vanishes at the level N q^2 is killed by the  *)
(* square of the Eisenstein defect T_l0 - (l0 + 1), for every prime l0 not   *)
(* dividing N q (MLRSQ_UP_KERNEL_EIS). The level maps of the two steps N,    *)
(* N q, N q^2 compose to those of N, N q^2 (COHCARRIER_I_DEG_COMP); the two  *)
(* hypotheses of the chase are ML_IHARA_KERNEL_PAIR and ML_IHARA_STEP_SQUARE *)
(* _GEN; the defect commutes with the level maps (COHCARRIER_I_DEG_HECKE_T_  *)
(* COMM_OF_COPRIME).                                                         *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_DEFECT_COMM = prove
 (`!(r:R ring) (A1:X group) s1 (A2:Y group) s2 i (T1:X->X) (T2:Y->Y) c u.
        module_homomorphism r ((A1,s1),(A2,s2)) i /\ module r (A1,s1) /\
        c IN ring_carrier r /\ u IN group_carrier A1 /\
        T1 u IN group_carrier A1 /\ i (T1 u) = T2 (i u)
        ==> group_div A2 (T2 (i u)) (s2 c (i u)) =
            i (group_div A1 (T1 u) (s1 c u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)
    THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  DISCH_THEN(MP_TAC o SPECL [`(T1:X->X) u`; `(s1:R->X->X) c u`]) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_SMT_TAC[MODULE_HOMOMORPHISM_SMUL]);;

let MLRSQ_UP_KERNEL_EIS = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) N q l0 f.
     prime q /\ ~(q divides N) /\ prime l0 /\ ~(l0 divides N * q) /\
     module r (W,e) /\
     (!a. a IN group_carrier W /\ group_pow W a 2 = group_id W
          ==> a = group_id W) /\
     f IN (group_carrier(FST(cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (W,e)))) /\
     mlrsq_up r N q (W,e) f = group_id (FST(cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W,e)))
     ==> mlrsq_eis r N l0 (W,e) (mlrsq_eis r N l0 (W,e) f) =
         group_id (FST(cohcarrier_h1 N
           (group_carrier(unit_group(integer_mod_ring N))) (W,e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(N = 0) /\ ~(q = 0) /\ ~(l0 = 0) /\ ~(N * q = 0) /\ coprime(l0,q) /\
    ~(l0 divides N)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[DIVIDES_0]; ASM_MESON_TAC[PRIME_0];
      ASM_MESON_TAC[PRIME_0]; ASM_MESON_TAC[MULT_EQ_0; DIVIDES_0; PRIME_0];
      ASM_MESON_TAC[PRIME_COPRIME_EQ; DIVIDES_LMUL];
      ASM_MESON_TAC[DIVIDES_RMUL]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `1`] MLRCOMB_LEVEL_LE_TOP_DIVIDES) THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `q:num`] MLRCOMB_LEVEL_LE_TOP_DIVIDES) THEN
  MP_TAC(SPECL [`N * q`; `q:num`; `1`] MLRCOMB_LEVEL_LE_TOP_DIVIDES) THEN
  MP_TAC(SPECL [`N * q`; `q:num`; `q:num`] MLRCOMB_LEVEL_LE_TOP_DIVIDES) THEN
  ASM_REWRITE_TAC[DIVIDES_1; DIVIDES_REFL; GSYM MULT_ASSOC] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N:num`]
    MLRSQ_H1_MODULE) THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N * q`]
    MLRSQ_H1_MODULE) THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N * q * q`]
    MLRSQ_H1_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun (m,m',d) ->
    MP_TAC(ISPECL [`r:R ring`; m; m';
      mk_comb(`\n. group_carrier(unit_group(integer_mod_ring n))`,m);
      mk_comb(`\n. group_carrier(unit_group(integer_mod_ring n))`,m');
      d; `W:B group`; `e:R->B->B`] COHCARRIER_I_DEG_HOMOMORPHISM) THEN
    BETA_TAC THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th)))
   [`N:num`,`N * q`,`1`; `N:num`,`N * q`,`q:num`;
    `N * q`,`N * q * q`,`1`; `N * q`,`N * q * q`,`q:num`] THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N:num`; `l0:num`]
    MLRSQ_EIS_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N * q`; `l0:num`]
    MLRSQ_EIS_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN

  SUBGOAL_THEN
   `!u. u IN (group_carrier(FST(cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B))))
        ==> mlrsq_eis (r:R ring) (N * q) l0 (W:B group,e:R->B->B)
          ((cohcarrier_i_deg (N * q)
          (group_carrier(unit_group(integer_mod_ring (N * q)))) 1) u) =
            (cohcarrier_i_deg (N * q)
              (group_carrier(unit_group(integer_mod_ring (N * q)))) 1)
              (mlrsq_eis r N l0 (W:B group,e:R->B->B) u) /\
            mlrsq_eis r (N * q) l0 (W:B group,e:R->B->B) ((cohcarrier_i_deg (N
              * q) (group_carrier(unit_group(integer_mod_ring (N * q)))) q) u)
              =
            (cohcarrier_i_deg (N * q)
              (group_carrier(unit_group(integer_mod_ring (N * q)))) q)
              (mlrsq_eis r N l0 (W:B group,e:R->B->B) u)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:int^2^2->B` THEN DISCH_TAC THEN REWRITE_TAC[mlrsq_eis] THEN
    SUBGOAL_THEN `(cohcarrier_hecke_t N
      (group_carrier(unit_group(integer_mod_ring N))) l0 (W:B
      group,e:R->B->B)) u IN (group_carrier(FST(cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (W:B
      group,e:R->B->B))))` ASSUME_TAC THENL
     [MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN EXISTS_TAC `r:R ring` THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:R ring`; `(FST(cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (W:B
         group,e:R->B->B)))`; `(SND(cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (W:B
         group,e:R->B->B)))`; `(FST(cohcarrier_h1 (N * q)
         (group_carrier(unit_group(integer_mod_ring (N * q)))) (W:B
         group,e:R->B->B)))`; `(SND(cohcarrier_h1 (N * q)
         (group_carrier(unit_group(integer_mod_ring (N * q)))) (W:B
         group,e:R->B->B)))`;
        `(cohcarrier_i_deg (N * q) (group_carrier(unit_group(integer_mod_ring
          (N * q)))) 1:(int^2^2->B)->int^2^2->B)`; `(cohcarrier_hecke_t N
          (group_carrier(unit_group(integer_mod_ring N))) l0 (W:B
          group,e:R->B->B))`; `(cohcarrier_hecke_t (N * q)
          (group_carrier(unit_group(integer_mod_ring (N * q)))) l0 (W:B
          group,e:R->B->B))`;
        `ring_of_num (r:R ring) (l0 + 1)`; `u:int^2^2->B`]
       MLRSQ_DEFECT_COMM) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN
      MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME THEN
      EXISTS_TAC `r:R ring` THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ; COPRIME_1];
      MP_TAC(ISPECL
       [`r:R ring`; `(FST(cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (W:B
         group,e:R->B->B)))`; `(SND(cohcarrier_h1 N
         (group_carrier(unit_group(integer_mod_ring N))) (W:B
         group,e:R->B->B)))`; `(FST(cohcarrier_h1 (N * q)
         (group_carrier(unit_group(integer_mod_ring (N * q)))) (W:B
         group,e:R->B->B)))`; `(SND(cohcarrier_h1 (N * q)
         (group_carrier(unit_group(integer_mod_ring (N * q)))) (W:B
         group,e:R->B->B)))`;
        `(cohcarrier_i_deg (N * q) (group_carrier(unit_group(integer_mod_ring
          (N * q)))) q:(int^2^2->B)->int^2^2->B)`; `(cohcarrier_hecke_t N
          (group_carrier(unit_group(integer_mod_ring N))) l0 (W:B
          group,e:R->B->B))`; `(cohcarrier_hecke_t (N * q)
          (group_carrier(unit_group(integer_mod_ring (N * q)))) l0 (W:B
          group,e:R->B->B))`;
        `ring_of_num (r:R ring) (l0 + 1)`; `u:int^2^2->B`]
       MLRSQ_DEFECT_COMM) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN
      MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME THEN
      EXISTS_TAC `r:R ring` THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u h. u IN (group_carrier(FST(cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B))))
     /\ h IN (group_carrier(FST(cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B))))
     /\
          group_mul (FST(cohcarrier_h1 (N * q)
            (group_carrier(unit_group(integer_mod_ring (N * q)))) (W:B
            group,e:R->B->B))) ((cohcarrier_i_deg (N * q)
            (group_carrier(unit_group(integer_mod_ring (N * q)))) 1) u)
            ((cohcarrier_i_deg (N * q)
            (group_carrier(unit_group(integer_mod_ring (N * q)))) q) h) =
          group_id (FST(cohcarrier_h1 (N * q)
            (group_carrier(unit_group(integer_mod_ring (N * q)))) (W:B
            group,e:R->B->B)))
          ==> mlrsq_eis (r:R ring) N l0 (W:B group,e:R->B->B) u = group_id
            (FST(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
            N))) (W:B group,e:R->B->B))) /\
              mlrsq_eis r N l0 (W:B group,e:R->B->B) h = group_id
                (FST(cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (W:B
                group,e:R->B->B)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[MLRSQ_EIS_EQ_ID] THEN
    MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `l0:num`; `N:num`;
                   `q:num`] ML_IHARA_KERNEL_PAIR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z. x IN (group_carrier(FST(cohcarrier_h1 (N * q)
     (group_carrier(unit_group(integer_mod_ring (N * q)))) (W:B
     group,e:R->B->B)))) /\ z IN (group_carrier(FST(cohcarrier_h1 (N * q)
     (group_carrier(unit_group(integer_mod_ring (N * q)))) (W:B
     group,e:R->B->B)))) /\
          group_mul (FST(cohcarrier_h1 (N * q * q)
            (group_carrier(unit_group(integer_mod_ring (N * q * q)))) (W:B
            group,e:R->B->B))) ((cohcarrier_i_deg (N * q * q)
            (group_carrier(unit_group(integer_mod_ring (N * q * q)))) 1) x)
            ((cohcarrier_i_deg (N * q * q)
            (group_carrier(unit_group(integer_mod_ring (N * q * q)))) q) z) =
          group_id (FST(cohcarrier_h1 (N * q * q)
            (group_carrier(unit_group(integer_mod_ring (N * q * q)))) (W:B
            group,e:R->B->B)))
          ==> ?w. w IN (group_carrier(FST(cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (W:B
            group,e:R->B->B)))) /\
                  mlrsq_eis (r:R ring) (N * q) l0 (W:B group,e:R->B->B)
                    (group_div (FST(cohcarrier_h1 (N * q)
                      (group_carrier(unit_group(integer_mod_ring (N * q))))
                      (W:B group,e:R->B->B))) z ((cohcarrier_i_deg (N * q)
                      (group_carrier(unit_group(integer_mod_ring (N * q)))) 1)
                      w)) =
                  group_id (FST(cohcarrier_h1 (N * q)
                    (group_carrier(unit_group(integer_mod_ring (N * q)))) (W:B
                    group,e:R->B->B)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `l0:num`; `N:num`;
                   `q:num`; `x:int^2^2->B`; `z:int^2^2->B`]
      ML_IHARA_STEP_SQUARE_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w:int^2^2->B` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N * q`; `l0:num`;
                   `group_div (FST(cohcarrier_h1 (N * q)
                     (group_carrier(unit_group(integer_mod_ring (N * q))))
                     (W:B group,e:R->B->B))) z ((cohcarrier_i_deg (N * q)
                     (group_carrier(unit_group(integer_mod_ring (N * q)))) 1)
                     w)`]
      MLRSQ_EIS_EQ_ID) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_DIV THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[MLRSQ_GROUP_HOMOMORPHISM_IN];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN

  SUBGOAL_THEN `(cohcarrier_hecke_t N
    (group_carrier(unit_group(integer_mod_ring N))) q (W:B group,e:R->B->B)) f
    IN (group_carrier(FST(cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B))))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST(cohcarrier_h1 (N * q * q)
     (group_carrier(unit_group(integer_mod_ring (N * q * q)))) (W:B
     group,e:R->B->B)))
     (group_div (FST(cohcarrier_h1 (N * q * q)
       (group_carrier(unit_group(integer_mod_ring (N * q * q)))) (W:B
       group,e:R->B->B)))
       ((SND(cohcarrier_h1 (N * q * q)
         (group_carrier(unit_group(integer_mod_ring (N * q * q)))) (W:B
         group,e:R->B->B))) (ring_of_num (r:R ring) q)
         ((cohcarrier_i_deg (N * q * q)
           (group_carrier(unit_group(integer_mod_ring (N * q * q)))) 1)
           ((cohcarrier_i_deg (N * q)
           (group_carrier(unit_group(integer_mod_ring (N * q)))) 1) f)))
       ((cohcarrier_i_deg (N * q * q)
         (group_carrier(unit_group(integer_mod_ring (N * q * q)))) q)
         ((cohcarrier_i_deg (N * q) (group_carrier(unit_group(integer_mod_ring
         (N * q)))) 1) ((cohcarrier_hecke_t N
         (group_carrier(unit_group(integer_mod_ring N))) q (W:B
         group,e:R->B->B)) f))))
     ((cohcarrier_i_deg (N * q * q) (group_carrier(unit_group(integer_mod_ring
       (N * q * q)))) q) ((cohcarrier_i_deg (N * q)
       (group_carrier(unit_group(integer_mod_ring (N * q)))) q) f)) =
    group_id (FST(cohcarrier_h1 (N * q * q)
      (group_carrier(unit_group(integer_mod_ring (N * q * q)))) (W:B
      group,e:R->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `mlrsq_up (r:R ring) N q (W:B group,e:R->B->B) f = group_id
       (FST(cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
       group,e:R->B->B)))` THEN
    REWRITE_TAC[mlrsq_up; EXP_2] THEN
    MP_TAC(ISPECL [`N * q`; `N * q * q`;
      `(group_carrier(unit_group(integer_mod_ring (N * q))))`;
      `(group_carrier(unit_group(integer_mod_ring (N * q * q))))`; `1`; `1`;
                   `f:int^2^2->B`] COHCARRIER_I_DEG_COMP) THEN
    MP_TAC(ISPECL [`N * q`; `N * q * q`;
      `(group_carrier(unit_group(integer_mod_ring (N * q))))`;
      `(group_carrier(unit_group(integer_mod_ring (N * q * q))))`; `1`;
                   `q:num`; `(cohcarrier_hecke_t N
                     (group_carrier(unit_group(integer_mod_ring N))) q (W:B
                     group,e:R->B->B)) f`] COHCARRIER_I_DEG_COMP) THEN
    MP_TAC(ISPECL [`N * q`; `N * q * q`;
      `(group_carrier(unit_group(integer_mod_ring (N * q))))`;
      `(group_carrier(unit_group(integer_mod_ring (N * q * q))))`; `q:num`;
                   `q:num`; `f:int^2^2->B`] COHCARRIER_I_DEG_COMP) THEN
    ASM_REWRITE_TAC[ARITH_EQ; MULT_CLAUSES] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `(FST(cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B)))`;
     `(SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (W:B group,e:R->B->B)))`; `(FST(cohcarrier_h1 (N * q)
     (group_carrier(unit_group(integer_mod_ring (N * q)))) (W:B
     group,e:R->B->B)))`; `(SND(cohcarrier_h1 (N * q)
     (group_carrier(unit_group(integer_mod_ring (N * q)))) (W:B
     group,e:R->B->B)))`;
    `(FST(cohcarrier_h1 (N * q * q) (group_carrier(unit_group(integer_mod_ring
      (N * q * q)))) (W:B group,e:R->B->B)))`; `(SND(cohcarrier_h1 (N * q * q)
      (group_carrier(unit_group(integer_mod_ring (N * q * q)))) (W:B
      group,e:R->B->B)))`;
    `(cohcarrier_i_deg (N * q) (group_carrier(unit_group(integer_mod_ring (N *
      q)))) 1:(int^2^2->B)->int^2^2->B)`; `(cohcarrier_i_deg (N * q)
      (group_carrier(unit_group(integer_mod_ring (N * q))))
      q:(int^2^2->B)->int^2^2->B)`; `(cohcarrier_i_deg (N * q * q)
      (group_carrier(unit_group(integer_mod_ring (N * q * q))))
      1:(int^2^2->B)->int^2^2->B)`; `(cohcarrier_i_deg (N * q * q)
      (group_carrier(unit_group(integer_mod_ring (N * q * q))))
      q:(int^2^2->B)->int^2^2->B)`;
    `mlrsq_eis (r:R ring) N l0 (W:B group,e:R->B->B)`;
    `mlrsq_eis (r:R ring) (N * q) l0 (W:B group,e:R->B->B)`;
    `(cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) q
      (W:B group,e:R->B->B))`; `ring_of_num (r:R ring) q`; `f:int^2^2->B`]
   MLRSQ_THREE_STEP_MODULE) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* REDUCTION OF THE COEFFICIENTS. For a module map rho the coefficient       *)
(* change cohcarrier_coeff_map commutes with the Eisenstein defect and with  *)
(* the raising combination (MLRSQ_COEFF_MAP_EIS, MLRSQ_COEFF_MAP_UP), since  *)
(* it commutes with the level maps and the Hecke operators (COHCARRIER_      *)
(* COEFF_MAP_I_DEG, COHCARRIER_HECKE_T_COMP_COEFF). MLRSQ_UNIFORMIZER_FACTS: *)
(* for a discrete valuation ring O with residue map pl and ANY generator w   *)
(* of its maximal ideal, pl is a module map of O onto its residue field      *)
(* whose kernel is w O, and w is injective on O (the facts that              *)
(* DVR_RESIDUE_MAP_UNIFORMIZER_DATA of cohrungp.ml gives for one w).         *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_UNIFORMIZER_FACTS = prove
 (`!(O:R ring) (k:K ring) (pl:R->K) w.
     DVR O /\ residue_map (O,k) pl /\ w IN ring_carrier O /\
     maximal_ideal O (ideal_generated O {w})
     ==> module O (algebra_module (O,k) pl) /\
         module_homomorphism O (ring_module O,algebra_module (O,k) pl) pl /\
         (!x. x IN group_carrier (FST (ring_module O))
              ==> (pl x = group_id (FST (algebra_module (O,k) pl)) <=>
                   (?y. y IN group_carrier (FST (ring_module O)) /\
                        x = SND (ring_module O) w y))) /\
         (!x y. x IN group_carrier (FST (ring_module O)) /\
                y IN group_carrier (FST (ring_module O)) /\
                SND (ring_module O) w x = SND (ring_module O) w y
                ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (O:R ring,k:K ring) pl` ASSUME_TAC THENL
   [ASM_MESON_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_kernel (O:R ring,k:K ring) pl = ideal_generated O {w}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; DVR; LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w:R = ring_0 O)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `maximal_ideal O (ideal_generated O {ring_0 (O:R ring)})` THEN
    REWRITE_TAC[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0] THEN
    ASM_MESON_TAC[DVR];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE];
    REWRITE_TAC[module_homomorphism; ring_module; algebra_module] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
                 RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    REWRITE_TAC[ring_module; algebra_module; RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `x:R` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x:R IN ring_kernel (O,k:K ring) pl <=> pl x = ring_0 k`
    (SUBST1_TAC o SYM) THENL
     [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING_ALT; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
    ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL; DVR; PID]]);;

let MLRSQ_COMB_MAP = prove
 (`!(r:R ring) (A1:X group) s1 (A2:Y group) s2 cm c a b d.
        module_homomorphism r ((A1,s1),(A2,s2)) cm /\ module r (A1,s1) /\
        c IN ring_carrier r /\ a IN group_carrier A1 /\
        b IN group_carrier A1 /\ d IN group_carrier A1
        ==> cm (group_mul A1 (group_div A1 (s1 c a) b) d) =
            group_mul A2 (group_div A2 (s2 c (cm a)) (cm b)) (cm d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(s1:R->X->X) c a IN group_carrier A1` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SMUL]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_DIV th; GROUP_DIV]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[MODULE_HOMOMORPHISM_SMUL]);;

let MLRSQ_LEVEL_LE_SQ = prove
 (`!N q. ~(N = 0)
         ==> cohcarrier_level_le N (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring N)))
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
             cohcarrier_level_le N (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring N)))
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
             cohcarrier_level_le N (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring N)))
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q
               EXP 2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLRCOMB_LEVEL_LE_TOP_DIVIDES THEN
  ASM_REWRITE_TAC[DIVIDES_1; DIVIDES_REFL; EXP_2] THEN
  MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]);;

let MLRSQ_COEFF_MAP_HECKE = prove
 (`!(r:R ring) (W:B group) e (W':C group) (e':R->C->C) rho M l f.
        ~(l = 0) /\ module r (W,e) /\ module r (W',e') /\
        module_homomorphism r ((W,e),(W',e')) rho /\
        f IN (group_carrier(FST(cohcarrier_h1 M
          (group_carrier(unit_group(integer_mod_ring M))) (W,e))))
        ==> cohcarrier_coeff_map M (group_carrier(unit_group(integer_mod_ring
          M))) rho ((cohcarrier_hecke_t M
          (group_carrier(unit_group(integer_mod_ring M))) l (W,e)) f) =
            (cohcarrier_hecke_t M (group_carrier(unit_group(integer_mod_ring
              M))) l (W',e')) (cohcarrier_coeff_map M
              (group_carrier(unit_group(integer_mod_ring M))) rho f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_coeff_map] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC COHCARRIER_HECKE_T_COMP_COEFF THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; FST] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_H1_VALUES THEN
    MAP_EVERY EXISTS_TAC
     [`r:R ring`; `M:num`; `(group_carrier(unit_group(integer_mod_ring M)))`;
       `e:R->B->B`] THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]]);;

let MLRSQ_COEFF_MAP_EIS = prove
 (`!(r:R ring) (W:B group) e (W':C group) (e':R->C->C) rho M l u.
        ~(l = 0) /\ module r (W,e) /\ module r (W',e') /\
        module_homomorphism r ((W,e),(W',e')) rho /\
        u IN (group_carrier(FST(cohcarrier_h1 M
          (group_carrier(unit_group(integer_mod_ring M))) (W,e))))
        ==> cohcarrier_coeff_map M (group_carrier(unit_group(integer_mod_ring
          M))) rho (mlrsq_eis r M l (W,e) u) =
            mlrsq_eis r M l (W',e') (cohcarrier_coeff_map M
              (group_carrier(unit_group(integer_mod_ring M))) rho u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mlrsq_eis] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`r:R ring`; `(FST(cohcarrier_h1 M
     (group_carrier(unit_group(integer_mod_ring M))) (W:B group,e:R->B->B)))`;
    `(SND(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M))) (W:B
      group,e:R->B->B)))`;
    `(FST(cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
      (W':C group,e':R->C->C)))`; `(SND(cohcarrier_h1 M
      (group_carrier(unit_group(integer_mod_ring M))) (W':C
      group,e':R->C->C)))`;
    `cohcarrier_coeff_map M (group_carrier(unit_group(integer_mod_ring M)))
      (rho:B->C)`;
    `(cohcarrier_hecke_t M (group_carrier(unit_group(integer_mod_ring M))) l
      (W:B group,e:R->B->B))`; `(cohcarrier_hecke_t M
      (group_carrier(unit_group(integer_mod_ring M))) l (W':C
      group,e':R->C->C))`;
    `ring_of_num (r:R ring) (l + 1)`; `u:int^2^2->B`]
   MLRSQ_DEFECT_COMM) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_COEFF_MAP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC MLRSQ_COEFF_MAP_HECKE THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`] THEN ASM_REWRITE_TAC[]]);;

let MLRSQ_COEFF_MAP_UP = prove
 (`!(r:R ring) (W:B group) e (W':C group) (e':R->C->C) rho N q f.
        ~(N = 0) /\ ~(q = 0) /\ module r (W,e) /\ module r (W',e') /\
        module_homomorphism r ((W,e),(W',e')) rho /\
        f IN (group_carrier(FST(cohcarrier_h1 N
          (group_carrier(unit_group(integer_mod_ring N))) (W,e))))
        ==> cohcarrier_coeff_map (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) rho
              (mlrsq_up r N q (W,e) f) =
            mlrsq_up r N q (W',e') (cohcarrier_coeff_map N
              (group_carrier(unit_group(integer_mod_ring N))) rho f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mlrsq_up] THEN
  MP_TAC(SPECL [`N:num`; `q:num`] MLRSQ_LEVEL_LE_SQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(cohcarrier_hecke_t N
    (group_carrier(unit_group(integer_mod_ring N))) q (W:B group,e:R->B->B)) f
    IN (group_carrier(FST(cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B))))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d u. cohcarrier_level_le N (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring N)))
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d /\
          ~(d = 0) /\ u IN (group_carrier(FST(cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (W:B
            group,e:R->B->B))))
          ==> cohcarrier_i_deg (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) d u IN
            (group_carrier(FST(cohcarrier_h1 (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
            group,e:R->B->B))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `N * q EXP 2`;
      `(group_carrier(unit_group(integer_mod_ring N)))`;
                   `(group_carrier(unit_group(integer_mod_ring (N * q EXP
                     2))))`; `d:num`; `W:B group`; `e:R->B->B`]
      COHCARRIER_I_DEG_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_SMT_TAC[MLRSQ_GROUP_HOMOMORPHISM_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `(FST(cohcarrier_h1 (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
     group,e:R->B->B)))`; `(SND(cohcarrier_h1 (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W:B
     group,e:R->B->B)))`; `(FST(cohcarrier_h1 (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W':C
     group,e':R->C->C)))`; `(SND(cohcarrier_h1 (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W':C
     group,e':R->C->C)))`;
    `cohcarrier_coeff_map (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (rho:B->C)`;
    `ring_of_num (r:R ring) q`;
    `(cohcarrier_i_deg (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1)
      (f:int^2^2->B)`;
    `(cohcarrier_i_deg (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q)
      ((cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) q
      (W:B group,e:R->B->B)) f)`;
    `(cohcarrier_i_deg (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP 2))
      (f:int^2^2->B)`] MLRSQ_COMB_MAP) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; ARITH_EQ; EXP_EQ_0] THEN CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_COEFF_MAP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
      MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `N * q EXP 2`;
    `(group_carrier(unit_group(integer_mod_ring N)))`;
    `(group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))`; `1`;
                 `rho:B->C`; `f:int^2^2->B`] COHCARRIER_COEFF_MAP_I_DEG) THEN
  MP_TAC(ISPECL [`N:num`; `N * q EXP 2`;
    `(group_carrier(unit_group(integer_mod_ring N)))`;
    `(group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))`; `q:num`;
                 `rho:B->C`; `(cohcarrier_hecke_t N
                   (group_carrier(unit_group(integer_mod_ring N))) q (W:B
                   group,e:R->B->B)) f`] COHCARRIER_COEFF_MAP_I_DEG) THEN
  MP_TAC(ISPECL [`N:num`; `N * q EXP 2`;
    `(group_carrier(unit_group(integer_mod_ring N)))`;
    `(group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))`; `q EXP 2`;
                 `rho:B->C`; `f:int^2^2->B`] COHCARRIER_COEFF_MAP_I_DEG) THEN
  ASM_REWRITE_TAC[ARITH_EQ; EXP_EQ_0] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `W':C group`;
                 `e':R->C->C`; `rho:B->C`; `N:num`; `q:num`; `f:int^2^2->B`]
    MLRSQ_COEFF_MAP_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* IHARA'S LEMMA MODULO w. If rho : (W,e) -> (W',e') is a module map with    *)
(* kernel w W, w injective on W, and W' has no element of order 2, then a    *)
(* class f of the level N whose raising combination is divisible by w has    *)
(* (T_l0 - (l0 + 1))^2 f divisible by w (MLRSQ_UP_DIVISIBLE_EIS: reduce by   *)
(* rho, apply MLRSQ_UP_KERNEL_EIS over W', lift by COHCARRIER_COEFF_MAP_     *)
(* KERNEL).                                                                  *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_UP_DIVISIBLE_EIS = prove
 (`!(r:R ring) (W:B group) e (W':C group) (e':R->C->C) rho w N q l0 f z.
     prime q /\ ~(q divides N) /\ prime l0 /\ ~(l0 divides N * q) /\
     module r (W,e) /\ module r (W',e') /\
     module_homomorphism r ((W,e),(W',e')) rho /\ w IN ring_carrier r /\
     (!x. x IN group_carrier W
          ==> (rho x = group_id W' <=>
               ?y. y IN group_carrier W /\ x = e w y)) /\
     (!x y. x IN group_carrier W /\ y IN group_carrier W /\ e w x = e w y
            ==> x = y) /\
     (!a. a IN group_carrier W' /\ group_pow W' a 2 = group_id W'
          ==> a = group_id W') /\
     f IN (group_carrier(FST(cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (W,e)))) /\ z IN
       (group_carrier(FST(cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W,e)))) /\
     mlrsq_up r N q (W,e) f = (SND(cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (W,e))) w z
     ==> ?y. y IN (group_carrier(FST(cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (W,e)))) /\
             mlrsq_eis r N l0 (W,e) (mlrsq_eis r N l0 (W,e) f) =
             (SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
               N))) (W,e))) w y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0) /\ ~(q = 0) /\ ~(l0 = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_0; PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN (group_carrier(FST(cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B))))
     ==> mlrsq_eis (r:R ring) N l0 (W:B group,e:R->B->B) u IN
     (group_carrier(FST(cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (W:B group,e:R->B->B))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N:num`; `l0:num`]
      MLRSQ_EIS_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    MESON_TAC[MLRSQ_GROUP_HOMOMORPHISM_IN];
    ALL_TAC] THEN
  MATCH_MP_TAC COHCARRIER_COEFF_MAP_KERNEL THEN
  MAP_EVERY EXISTS_TAC
   [`r:R ring`; `W':C group`; `e':R->C->C`; `rho:B->C`] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; MLRSQ_COEFF_MAP_EIS] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MLRSQ_UP_KERNEL_EIS THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `N:num`;
     `(group_carrier(unit_group(integer_mod_ring N)))`; `W:B group`;
                   `e:R->B->B`; `W':C group`; `e':R->C->C`; `rho:B->C`]
      COHCARRIER_COEFF_MAP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_SMT_TAC[MLRSQ_GROUP_HOMOMORPHISM_IN];
    MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `W':C group`;
                   `e':R->C->C`; `rho:B->C`; `N:num`; `q:num`;
                   `f:int^2^2->B`] MLRSQ_COEFF_MAP_UP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC COHCARRIER_COEFF_MAP_SMUL_KERNEL THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]]);;

(* ------------------------------------------------------------------------- *)
(* Division in a corner.                                                     *)
(* In an idempotent splitting of the operator algebra of a commuting         *)
(* family, an element b outside the maximal ideal ms i0 acts invertibly on   *)
(* the corner of es i0: if b x = w y with x in the corner, then x = w x1     *)
(* with x1 in the corner (w = 0: b is injective there).                      *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_CORNER_DIVIDES = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) (gens:G->bool) (op:G->B->B)
    n es ms i0 b w x y.
     module r (W,e) /\
     (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
     (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                 ==> op gn (op gn' x) = op gn' (op gn x)) /\
     ihara_idempotent_splitting
       (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) n es ms /\
     i0 < n /\
     b IN ring_carrier (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
     ~(b IN ms i0) /\ w IN ring_carrier r /\
     x IN IMAGE (es i0) (group_carrier W) /\ y IN group_carrier W /\
     b x = e w y
     ==> ?x1. x1 IN IMAGE (es i0) (group_carrier W) /\ x = e w x1`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `tb = cohcarrier_heckedata_op_subalgebra (r:R ring)
           (W:B group,e:R->B->B) (gens:G->bool) (op:G->B->B)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `gens:G->bool`;
                 `op:G->B->B`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ihara_idempotent_splitting]) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `i0:num` (el 0 (CONJUNCTS th))) THEN
    MP_TAC(SPEC `i0:num` (el 3 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tb:(B->B)ring`; `(es:num->B->B) i0`;
                 `(ms:num->(B->B)->bool) i0`; `b:B->B`]
    IHARA_EXISTS_MUL_MUL_EQ_OF_NOT_IN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IHARA_IDEMPOTENT_SPLITTING_OTHER_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC
     [`tb:(B->B)ring`; `n:num`; `ms:num->(B->B)->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:B->B` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(x:B) IN group_carrier W /\ (es:num->B->B) i0 x = x`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:B) IN IMAGE ((es:num->B->B) i0) (group_carrier W)` THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:B`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ASSUME `ring_mul tb ((es:num->B->B) i0) (es i0) = es i0`) THEN
    DISCH_THEN(MP_TAC o C AP_THM `x0:B`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B->B) ((b:B->B) x) = x` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    GEN_REWRITE_TAC LAND_CONV [SYM(ASSUME `(es:num->B->B) i0 x = x`)] THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV)
     [SYM(ASSUME `ring_mul tb (ring_mul tb (t:B->B) b)
                    ((es:num->B->B) i0) = es i0`)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B->B) y IN group_carrier W` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(es:num->B->B) i0 ((t:B->B) y)` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(t:B->B) y` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [SYM(ASSUME `(es:num->B->B) i0 x = x`)] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [SYM(ASSUME `(t:B->B) ((b:B->B) x) = x`)] THEN
  REWRITE_TAC[ASSUME `(b:B->B) x = (e:R->B->B) w y`] THEN
  SUBGOAL_THEN `(t:B->B) ((e:R->B->B) w y) = e w (t y)` SUBST1_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_SMUL]; ALL_TAC] THEN
  ASM_SMT_TAC[MODULE_HOMOMORPHISM_SMUL]);;

(* ------------------------------------------------------------------------- *)
(* THE OPERATOR ALGEBRA OF A LEVEL with coefficients O: the module, the      *)
(* commuting family of the generators and the pointwise rules of the         *)
(* operator algebra, collected for the level M (MLRSQ_LEVEL_FACTS; from      *)
(* MLRCOMB_OP_FAMILY_LEVEL_FACTS and MLRCOMB_OP_SUBALGEBRA_APPLY). An        *)
(* endomorphism that commutes with the generators commutes with the whole    *)
(* operator algebra (MLRSQ_OP_SUBALGEBRA_COMMUTES).                          *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_LEVEL_FACTS = prove
 (`!(O:R ring) M (sp:num->bool).
     ~(M = 0)
     ==> module O (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring
       M))) (ring_module O)) /\
         (!gn. gn IN (cohcarrier_gens M sp)
               ==> module_homomorphism O ((cohcarrier_h1 M
                 (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                 O)),(cohcarrier_h1 M
                 (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                 O)))
                     ((cohcarrier_op_family M
                       (group_carrier(unit_group(integer_mod_ring M)))
                       (ring_module O)) gn)) /\
         (!gn gn' x. gn IN (cohcarrier_gens M sp) /\ gn' IN (cohcarrier_gens M
           sp) /\ x IN (group_carrier(FST(cohcarrier_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O))))
                     ==> (cohcarrier_op_family M
                       (group_carrier(unit_group(integer_mod_ring M)))
                       (ring_module O)) gn ((cohcarrier_op_family M
                       (group_carrier(unit_group(integer_mod_ring M)))
                       (ring_module O)) gn' x) =
                         (cohcarrier_op_family M
                           (group_carrier(unit_group(integer_mod_ring M)))
                           (ring_module O)) gn' ((cohcarrier_op_family M
                           (group_carrier(unit_group(integer_mod_ring M)))
                           (ring_module O)) gn x)) /\
         (!d x. INR d IN (cohcarrier_gens M sp) /\ x IN
           (group_carrier(FST(cohcarrier_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O))))
                ==> (cohcarrier_op_family M
                  (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                  O)) (INR d) x = x) /\
         (!x. x IN (group_carrier(FST(cohcarrier_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O))))
              ==> ring_0 (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
                M (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                O)) (cohcarrier_gens M sp) (cohcarrier_op_family M
                (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                O))) x = group_id (FST(cohcarrier_h1 M
                (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                O)))) /\
         (!x. x IN (group_carrier(FST(cohcarrier_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O))))
           ==> ring_1 (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O))
           (cohcarrier_gens M sp) (cohcarrier_op_family M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O))) x
           = x) /\
         (!a x. x IN (group_carrier(FST(cohcarrier_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O))))
                ==> ring_neg (cohcarrier_heckedata_op_subalgebra O
                  (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring
                  M))) (ring_module O)) (cohcarrier_gens M sp)
                  (cohcarrier_op_family M
                  (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                  O))) a x = group_inv (FST(cohcarrier_h1 M
                  (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                  O))) (a x)) /\
         (!a b x. x IN (group_carrier(FST(cohcarrier_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O))))
                  ==> ring_add (cohcarrier_heckedata_op_subalgebra O
                    (cohcarrier_h1 M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module O)) (cohcarrier_gens M sp)
                    (cohcarrier_op_family M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module O))) a b x =
                      group_mul (FST(cohcarrier_h1 M
                        (group_carrier(unit_group(integer_mod_ring M)))
                        (ring_module O))) (a x) (b x)) /\
         (!a b x. x IN (group_carrier(FST(cohcarrier_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O))))
                  ==> ring_sub (cohcarrier_heckedata_op_subalgebra O
                    (cohcarrier_h1 M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module O)) (cohcarrier_gens M sp)
                    (cohcarrier_op_family M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module O))) a b x =
                      group_div (FST(cohcarrier_h1 M
                        (group_carrier(unit_group(integer_mod_ring M)))
                        (ring_module O))) (a x) (b x)) /\
         (!a b x. x IN (group_carrier(FST(cohcarrier_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O))))
                  ==> ring_mul (cohcarrier_heckedata_op_subalgebra O
                    (cohcarrier_h1 M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module O)) (cohcarrier_gens M sp)
                    (cohcarrier_op_family M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module O))) a b x = a (b x)) /\
         (!a x. a IN ring_carrier (cohcarrier_heckedata_op_subalgebra O
           (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
           (ring_module O)) (cohcarrier_gens M sp) (cohcarrier_op_family M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O)))
           /\ x IN (group_carrier(FST(cohcarrier_h1 M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O))))
                ==> a x IN (group_carrier(FST(cohcarrier_h1 M
                  (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                  O))))) /\
         (!a. a IN ring_carrier (cohcarrier_heckedata_op_subalgebra O
           (cohcarrier_h1 M (group_carrier(unit_group(integer_mod_ring M)))
           (ring_module O)) (cohcarrier_gens M sp) (cohcarrier_op_family M
           (group_carrier(unit_group(integer_mod_ring M))) (ring_module O)))
              ==> module_homomorphism O ((cohcarrier_h1 M
                (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                O)),(cohcarrier_h1 M
                (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                O))) a) /\
         (!c. c IN ring_carrier O
              ==> RESTRICTION (group_carrier(FST(cohcarrier_h1 M
                (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                O)))) ((SND(cohcarrier_h1 M
                (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                O))) c) IN
                  ring_carrier (cohcarrier_heckedata_op_subalgebra O
                    (cohcarrier_h1 M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module O)) (cohcarrier_gens M sp)
                    (cohcarrier_op_family M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module O)))) /\
         (!gn. gn IN (cohcarrier_gens M sp)
               ==> RESTRICTION (group_carrier(FST(cohcarrier_h1 M
                 (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                 O)))) ((cohcarrier_op_family M
                 (group_carrier(unit_group(integer_mod_ring M))) (ring_module
                 O)) gn) IN
                   ring_carrier (cohcarrier_heckedata_op_subalgebra O
                     (cohcarrier_h1 M
                     (group_carrier(unit_group(integer_mod_ring M)))
                     (ring_module O)) (cohcarrier_gens M sp)
                     (cohcarrier_op_family M
                     (group_carrier(unit_group(integer_mod_ring M)))
                     (ring_module O))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `FST(ring_module (O:R ring))`;
                 `SND(ring_module (O:R ring))`; `M:num`; `sp:num->bool`]
    MLRCOMB_OP_FAMILY_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:R ring`; `(FST(cohcarrier_h1 M
    (group_carrier(unit_group(integer_mod_ring M))) (ring_module(O:R
    ring))))`; `(SND(cohcarrier_h1 M
    (group_carrier(unit_group(integer_mod_ring M))) (ring_module(O:R
    ring))))`; `(cohcarrier_gens M (sp:num->bool))`;
                 `(cohcarrier_op_family M
                   (group_carrier(unit_group(integer_mod_ring M)))
                   (ring_module(O:R ring)))`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  ASM_REWRITE_TAC[PAIR]);;

let MLRSQ_OP_SUBALGEBRA_COMMUTES = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) (gens:G->bool) (op:G->B->B) t.
     module r (W,e) /\
     (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
     (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                 ==> op gn (op gn' x) = op gn' (op gn x)) /\
     module_homomorphism r ((W,e),(W,e)) t /\
     (!gn x. gn IN gens /\ x IN group_carrier W
             ==> t (op gn x) = op gn (t x))
     ==> !b. b IN ring_carrier
                   (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
             ==> !x. x IN group_carrier W ==> t (b x) = b (t x)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `tb = cohcarrier_heckedata_op_subalgebra (r:R ring)
           (W:B group,e:R->B->B) (gens:G->bool) (op:G->B->B)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `gens:G->bool`;
                 `op:G->B->B`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE
   [module_homomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE]
   (ASSUME `module_homomorphism r ((W:B group,e:R->B->B),(W,e))
              (t:B->B)`)) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `W:B group`; `e:R->B->B`; `gens:G->bool`; `op:G->B->B`;
    `\b:B->B. !x:B. x IN group_carrier W ==> (t:B->B) (b x) = b (t x)`]
   MLRCOMB_OP_SUBALGEBRA_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_ID; GROUP_INV; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* THE DEFECT ON A NON-EISENSTEIN CORNER. For a splitting of the operator    *)
(* algebra of the level N with a character pik of the corner of es i0 that   *)
(* takes the value thetabar gn at the generators and pl c at the scalars,    *)
(* and a prime l0 outside sp, not dividing N, with thetabar (INL l0) <>      *)
(* l0 + 1: the square of T_l0 - (l0 + 1) is an element of the operator       *)
(* algebra outside the maximal ideal ms i0 (MLRSQ_CORNER_DEFECT; ms i0 is    *)
(* the kernel of b |-> pik (es i0 b): MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL).  *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_CORNER_DEFECT = prove
 (`!(O:R ring) (k:K ring) (pl:R->K) N (sp:num->bool) (thetabar:num+int->K)
    n es ms i0 pik l0.
     ~(N = 0) /\ residue_map (O,k) pl /\
     (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
     ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es
       ms /\ i0 < n /\
     ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra
       O (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
       i0),k) pik /\
     (!c. c IN ring_carrier O
          ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O
            (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
            (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
            (es i0)
                    (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module O)))) (SND (cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module O)) c))) = pl c) /\
     (!gn. gn IN cohcarrier_gens N sp
           ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O
             (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
             (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
             (es i0)
                     (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module O)))) ((cohcarrier_op_family N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module O)) gn))) = thetabar gn) /\
     prime l0 /\ ~(l0 IN sp) /\ ~(l0 divides N) /\
     ~(thetabar (INL l0) = ring_of_num k (l0 + 1))
     ==> ?b. b IN ring_carrier (cohcarrier_heckedata_op_subalgebra O
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) /\
       ~(b IN ms i0) /\
             (!x. x IN (group_carrier(FST (cohcarrier_h1 N
               (group_carrier(unit_group(integer_mod_ring N))) (ring_module
               O))))
                  ==> b x = mlrsq_eis O N l0 (ring_module O)
                              (mlrsq_eis O N l0 (ring_module O) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    STRIP_ASSUME_TAC th THEN
    LABEL_TAC "pc" (el 6 cj) THEN LABEL_TAC "pg" (el 7 cj)) THEN
  SUBGOAL_THEN
   `field (k:K ring) /\ ring_homomorphism (O:R ring,k) pl /\
    (!y. y IN ring_carrier k ==> ?c. c IN ring_carrier O /\ (pl:R->K) c = y)`
  (fun th -> STRIP_ASSUME_TAC th THEN
             LABEL_TAC "sur" (CONJUNCT2(CONJUNCT2 th))) THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[RESIDUE_MAP_FIELD]; ALL_TAC] THEN
    UNDISCH_TAC `residue_map (O:R ring,k:K ring) pl` THEN
    REWRITE_TAC[residue_map; ring_epimorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `INL l0 IN cohcarrier_gens N (sp:num->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[MLRCOMB_GENS_CASES] THEN DISJ1_TAC THEN
    EXISTS_TAC `l0:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN (group_carrier(FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))))
        ==> group_div (FST (cohcarrier_h1 N
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
          ring))))
              (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                (O:R ring))))) ((cohcarrier_op_family N
                (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                (O:R ring))) (INL l0)) y)
              (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                (O:R ring)))))
                (SND (cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                  (O:R ring))) (ring_of_num (O:R ring) (l0 + 1))) y) =
            mlrsq_eis O N l0 (ring_module O) y`
  ASSUME_TAC THENL
   [SIMP_TAC[RESTRICTION; COHCARRIER_OP_FAMILY; mlrsq_eis]; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:R ring`; `N:num`; `sp:num->bool`] MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    STRIP_ASSUME_TAC th THEN
    MP_TAC(MATCH_MP (el 13 cj)
      (ASSUME `INL l0 IN cohcarrier_gens N (sp:num->bool)`)) THEN
    MP_TAC(MATCH_MP (el 12 cj)
      (ISPECL [`O:R ring`; `l0 + 1`] RING_OF_NUM))) THEN
  USE_THEN "pg" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `INL l0 IN cohcarrier_gens N (sp:num->bool)`))) THEN
  USE_THEN "pc" (fun th -> MP_TAC(MATCH_MP th
    (ISPECL [`O:R ring`; `l0 + 1`] RING_OF_NUM))) THEN
  ABBREV_TAC `tb = (cohcarrier_heckedata_op_subalgebra (O:R ring)
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module (O:R ring))) (cohcarrier_gens N sp) (cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring))))` THEN
  ABBREV_TAC `ea = RESTRICTION (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring))))) ((cohcarrier_op_family N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
    (INL l0))` THEN
  ABBREV_TAC
   `eb = RESTRICTION (group_carrier(FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))))
           (SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
             N))) (ring_module (O:R ring))) (ring_of_num (O:R ring) (l0 +
             1)))` THEN
  REPEAT DISCH_TAC THEN

  MP_TAC(ISPECL
   [`tb:((int^2^2->R)->int^2^2->R)ring`;
    `(es:num->(int^2^2->R)->int^2^2->R) i0`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_CHARACTER) THEN
  MP_TAC(ISPECL
   [`tb:((int^2^2->R)->int^2^2->R)ring`; `n:num`;
    `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "chi") THEN
  MP_TAC(ISPECL
   [`tb:((int^2^2->R)->int^2^2->R)ring`; `n:num`;
    `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`]
   MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    USE_THEN "sur" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(y:K) IN ring_carrier k`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:R` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring))))) (SND (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring))) (c:R))` THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_sub tb (ea:(int^2^2->R)->int^2^2->R) eb IN ring_carrier tb`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul tb (ring_sub tb (ea:(int^2^2->R)->int^2^2->R) eb)
                (ring_sub tb ea eb)` THEN
  ASM_SIMP_TAC[RING_MUL] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "chi" (fun th ->
      SUBST1_TAC(MATCH_MP
       (SPECL [`ring_sub tb (ea:(int^2^2->R)->int^2^2->R) eb`;
               `ring_sub tb (ea:(int^2^2->R)->int^2^2->R) eb`]
         (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)))
       (CONJ (ASSUME `ring_sub tb (ea:(int^2^2->R)->int^2^2->R) eb IN
                      ring_carrier tb`)
             (ASSUME `ring_sub tb (ea:(int^2^2->R)->int^2^2->R) eb IN
                      ring_carrier tb`))) THEN
      SUBST1_TAC(MATCH_MP
       (SPECL [`ea:(int^2^2->R)->int^2^2->R`;
               `eb:(int^2^2->R)->int^2^2->R`]
         (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th)))
       (CONJ (ASSUME `(ea:(int^2^2->R)->int^2^2->R) IN ring_carrier tb`)
             (ASSUME `(eb:(int^2^2->R)->int^2^2->R) IN ring_carrier tb`))))
    THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism (O:R ring,k:K ring) pl`)] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_OF_NUM; RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* THE RAISING COMBINATION ON A NON-EISENSTEIN CORNER (the tree has only     *)
(* the twin for q dividing the level). On the corner of es i0 of the level   *)
(* N: if the squared defect of v is w y then v = w v1 with v1 in the corner  *)
(* (MLRSQ_CORNER_EIS_DIVIDES); so the raising combination is saturated at a  *)
(* generator w of the maximal ideal of O (MLRSQ_UP_SATURATED_CORNER) and     *)
(* injective (MLRSQ_UP_INJECTIVE_CORNER) on the corner.                      *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_CORNER_EIS_DIVIDES = prove
 (`!(O:R ring) (k:K ring) (pl:R->K) N (sp:num->bool) (thetabar:num+int->K)
    n es ms i0 pik l0 w v y.
     ~(N = 0) /\ residue_map (O,k) pl /\
     (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
     ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es
       ms /\ i0 < n /\
     ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra
       O (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
       i0),k) pik /\
     (!c. c IN ring_carrier O
          ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O
            (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
            (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
            (es i0)
                    (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module O)))) (SND (cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module O)) c))) = pl c) /\
     (!gn. gn IN cohcarrier_gens N sp
           ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O
             (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
             (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
             (es i0)
                     (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module O)))) ((cohcarrier_op_family N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module O)) gn))) = thetabar gn) /\
     prime l0 /\ ~(l0 IN sp) /\ ~(l0 divides N) /\
     ~(thetabar (INL l0) = ring_of_num k (l0 + 1)) /\
     w IN ring_carrier O /\ v IN IMAGE (es i0) (group_carrier(FST
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)))) /\ y IN (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) /\
     mlrsq_eis O N l0 (ring_module O) (mlrsq_eis O N l0 (ring_module O) v) =
     SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) w y
     ==> ?v1. v1 IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) /\ v
       = SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) w v1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
                 `thetabar:num+int->K`; `n:num`;
                 `es:num->(int^2^2->R)->int^2^2->R`;
                 `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
                 `pik:((int^2^2->R)->int^2^2->R)->K`; `l0:num`]
    MLRSQ_CORNER_DEFECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(int^2^2->R)->int^2^2->R`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`O:R ring`; `N:num`; `sp:num->bool`] MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       LABEL_TAC "app" (el 10 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
     (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:int^2^2->R) IN (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring)))))` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(v:int^2^2->R) IN
      IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
        (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
        (ring_module (O:R ring)))))` THEN
    REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "app" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:R ring`; `FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `SND (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `cohcarrier_gens N (sp:num->bool)`;
    `(cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring)))`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
    `b:(int^2^2->R)->int^2^2->R`; `w:R`; `v:int^2^2->R`; `y:int^2^2->R`]
   MLRSQ_CORNER_DIVIDES) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

let MLRSQ_UP_SATURATED_CORNER = prove
 (`!(O:R ring) (k:K ring) (pl:R->K) N (sp:num->bool) (thetabar:num+int->K)
    n es ms i0 pik l0 q w v z.
     DVR O /\ residue_map (O,k) pl /\ ring_unit O (ring_of_num O 2) /\
     (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
     ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es
       ms /\ i0 < n /\
     ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra
       O (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
       i0),k) pik /\
     (!c. c IN ring_carrier O
          ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O
            (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
            (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
            (es i0)
                    (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module O)))) (SND (cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module O)) c))) = pl c) /\
     (!gn. gn IN cohcarrier_gens N sp
           ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O
             (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
             (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
             (es i0)
                     (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module O)))) ((cohcarrier_op_family N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module O)) gn))) = thetabar gn) /\
     prime l0 /\ ~(l0 IN sp) /\ ~(l0 divides N * q) /\
     ~(thetabar (INL l0) = ring_of_num k (l0 + 1)) /\
     prime q /\ ~(q divides N) /\
     w IN ring_carrier O /\ maximal_ideal O (ideal_generated O {w}) /\
     v IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) /\ z
       IN (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (ring_module O)))) /\
     mlrsq_up O N q (ring_module O) v = SND (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (ring_module O)) w z
     ==> ?v1. v1 IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) /\ v
       = SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) w v1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0) /\ ~(l0 divides N)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_0; DIVIDES_RMUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:R ring`; `N:num`; `sp:num->bool`] MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "app" o el 10 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
     (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(v:int^2^2->R) IN (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
    ring)))))` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(v:int^2^2->R) IN
      IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
        (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
        (ring_module (O:R ring)))))` THEN
    REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "app" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `w:R`]
    MLRSQ_UNIFORMIZER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`O:R ring`; `FST(ring_module (O:R ring))`; `SND(ring_module (O:R ring))`;
    `FST(algebra_module (O:R ring,k:K ring) pl)`;
    `SND(algebra_module (O:R ring,k:K ring) pl)`; `pl:R->K`; `w:R`;
    `N:num`; `q:num`; `l0:num`; `v:int^2^2->R`; `z:int^2^2->R`]
   MLRSQ_UP_DIVISIBLE_EIS) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`O:R ring`; `FST(algebra_module (O:R ring,k:K ring) pl)`;
      `SND(algebra_module (O:R ring,k:K ring) pl)`]
     ML_A0_MODULE_NO_TWO_TORSION) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `y:int^2^2->R` STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC MLRSQ_CORNER_EIS_DIVIDES THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `pl:R->K`; `sp:num->bool`; `thetabar:num+int->K`; `n:num`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`;
    `pik:((int^2^2->R)->int^2^2->R)->K`; `l0:num`; `y:int^2^2->R`] THEN
  ASM_REWRITE_TAC[]);;

let MLRSQ_UP_INJECTIVE_CORNER = prove
 (`!(O:R ring) (k:K ring) (pl:R->K) N (sp:num->bool) (thetabar:num+int->K)
    n es ms i0 pik l0 q v.
     residue_map (O,k) pl /\ ring_unit O (ring_of_num O 2) /\
     (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
     ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
       (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es
       ms /\ i0 < n /\
     ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra
       O (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
       i0),k) pik /\
     (!c. c IN ring_carrier O
          ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O
            (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
            (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
            (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
            (es i0)
                    (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module O)))) (SND (cohcarrier_h1 N
                      (group_carrier(unit_group(integer_mod_ring N)))
                      (ring_module O)) c))) = pl c) /\
     (!gn. gn IN cohcarrier_gens N sp
           ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O
             (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
             (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
             (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
             (es i0)
                     (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module O)))) ((cohcarrier_op_family N
                       (group_carrier(unit_group(integer_mod_ring N)))
                       (ring_module O)) gn))) = thetabar gn) /\
     prime l0 /\ ~(l0 IN sp) /\ ~(l0 divides N * q) /\
     ~(thetabar (INL l0) = ring_of_num k (l0 + 1)) /\
     prime q /\ ~(q divides N) /\
     v IN IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) /\
     mlrsq_up O N q (ring_module O) v = group_id (FST (cohcarrier_h1 (N * q
       EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (ring_module O)))
     ==> v = group_id (FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0) /\ ~(l0 divides N)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_0; DIVIDES_RMUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:R ring`; `N:num`; `sp:num->bool`] MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP MODULE_0_SMUL
      (GEN_REWRITE_RULE RAND_CONV [GSYM PAIR] (el 0 (CONJUNCTS th)))) THEN
    LABEL_TAC "app" (el 10 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
     (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!x. x IN IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (O:R ring)))))
        ==> x IN (group_carrier(FST (cohcarrier_h1 N
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
          ring)))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    USE_THEN "app" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:R ring`; `FST(ring_module (O:R ring))`; `SND(ring_module (O:R ring))`;
    `N:num`; `q:num`; `l0:num`; `v:int^2^2->R`] MLRSQ_UP_KERNEL_EIS) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_RING_MODULE] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`O:R ring`; `FST(ring_module (O:R ring))`;
      `SND(ring_module (O:R ring))`] ML_A0_MODULE_NO_TWO_TORSION) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[MODULE_RING_MODULE];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
                 `thetabar:num+int->K`; `n:num`;
                 `es:num->(int^2^2->R)->int^2^2->R`;
                 `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
                 `pik:((int^2^2->R)->int^2^2->R)->K`; `l0:num`;
                 `ring_0 (O:R ring)`; `v:int^2^2->R`; `v:int^2^2->R`]
    MLRSQ_CORNER_EIS_DIVIDES) THEN
  ASM_SIMP_TAC[RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:int^2^2->R`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The image of a module endomorphism is a submodule; values of module       *)
(* homomorphisms (general pairs); maps between two modules P, P' are carried *)
(* to maps between modules M, M' that are isomorphic to them                 *)
(* (MLRSQ_ISO_TRANSPORT).                                                    *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_IMAGE_SUBMODULE = prove
 (`!(r:R ring) (G:B group) s a.
        module r (G,s) /\ module_homomorphism r ((G,s),(G,s)) a
        ==> submodule r (G,s) (IMAGE a (group_carrier G))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `G:B group`; `a:B->B`]
      SUBGROUP_GROUP_IMAGE) THEN
    REWRITE_TAC[group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:R` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(s:R->B->B) c x` THEN
    ASM_SMT_TAC[MODULE_HOMOMORPHISM_SMUL; MODULE_SMUL]]);;

let MLRSQ_MODULE_HOMOMORPHISM_IN_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f x.
        module_homomorphism r (M,N) f /\ x IN group_carrier (FST M)
        ==> f x IN group_carrier (FST N)`,
  SIMP_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
           FORALL_IN_IMAGE]);;

let MLRSQ_ISO_TRANSPORT = prove
 (`!(r:R ring) (M:X group#(R->X->X)) (M':Y group#(R->Y->Y))
    (P:B group#(R->B->B)) (P':C group#(R->C->C)) e e' u d.
     module r M /\ module r M' /\ module r P /\ module r P' /\
     module_isomorphism r (M,P) e /\ module_isomorphism r (M',P') e' /\
     module_homomorphism r (P,P') u /\ module_homomorphism r (P',P) d
     ==> ?im jm. module_homomorphism r (M,M') im /\
                 module_homomorphism r (M',M) jm /\
                 (!x. x IN group_carrier (FST M) ==> e' (im x) = u (e x)) /\
                 (!y. y IN group_carrier (FST M') ==> e (jm y) = d (e' y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:X group#(R->X->X)`; `P:B group#(R->B->B)`;
                 `e:X->B`] MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  MP_TAC(ISPECL [`r:R ring`; `M':Y group#(R->Y->Y)`;
                 `P':C group#(R->C->C)`; `e':Y->C`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':C->Y` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:B->X` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_homomorphism r (M:X group#(R->X->X),P:B group#(R->B->B)) e /\
    module_homomorphism r (M':Y group#(R->Y->Y),P':C group#(R->C->C)) e' /\
    module_homomorphism r (P',M') (g':C->Y) /\
    module_homomorphism r (P,M) (g0:B->X)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(g':C->Y) o (u:B->C) o (e:X->B)`;
    `(g0:B->X) o (d:C->B) o (e':Y->C)`] THEN
  REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `P':C group#(R->C->C)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `P:B group#(R->B->B)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `P:B group#(R->B->B)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `P':C group#(R->C->C)` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[MLRSQ_MODULE_HOMOMORPHISM_IN_GEN];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[MLRSQ_MODULE_HOMOMORPHISM_IN_GEN]]);;

(* ------------------------------------------------------------------------- *)
(* A ring t generated by the image of ht : l -> t and a set gs, with a       *)
(* retraction ev : t -> l of ht: if a - ht (ev a) lies in an ideal J for the *)
(* a in gs, then for all a of the generated subring (the polynomial form of  *)
(* this is the local lemma MCR_MODCONG of FLT/cohcornerresidual.ml).         *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_SUBRING_CONGRUENCE = prove
 (`!(l:L ring) (t:U ring) ht ev J gs.
     ring_homomorphism (l,t) ht /\ ring_homomorphism (t,l) ev /\
     (!c. c IN ring_carrier l ==> ev (ht c) = c) /\
     ring_ideal t J /\
     (!a. a IN gs ==> a IN ring_carrier t /\ ring_sub t a (ht (ev a)) IN J)
     ==> !a. a IN ring_carrier
                   (subring_generated t (IMAGE ht (ring_carrier l) UNION gs))
             ==> ring_sub t a (ht (ev a)) IN J`,
  let idneg = RING_RULE
   `!r a c:A. a IN ring_carrier r /\ c IN ring_carrier r
              ==> ring_sub r (ring_neg r a) (ring_neg r c) =
                  ring_neg r (ring_sub r a c)`
  and idadd = RING_RULE
   `!r a b c d:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r /\ d IN ring_carrier r
                  ==> ring_sub r (ring_add r a b) (ring_add r c d) =
                      ring_add r (ring_sub r a c) (ring_sub r b d)`
  and idmul = RING_RULE
   `!r a b c d:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r /\ d IN ring_carrier r
                  ==> ring_sub r (ring_mul r a b) (ring_mul r c d) =
                      ring_add r (ring_mul r a (ring_sub r b d))
                        (ring_mul r d (ring_sub r a c))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier l ==> (ht:L->U) c IN ring_carrier t) /\
    (!a. a IN ring_carrier t ==> (ev:U->L) a IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (l:L ring,t:U ring) ht` THEN
    UNDISCH_TAC `ring_homomorphism (t:U ring,l:L ring) ev` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier
              (subring_generated t
                 (IMAGE (ht:L->U) (ring_carrier l) UNION gs))
        ==> a IN ring_carrier t /\ ring_sub t a (ht ((ev:U->L) a)) IN J`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:U` THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; IN_RING_IDEAL_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_SUB_REFL; IN_RING_IDEAL_0;
      MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism (l:L ring,t:U ring) ht`);
      MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism (t:U ring,l:L ring) ev`)];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_1; RING_SUB_REFL; IN_RING_IDEAL_0;
      MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism (l:L ring,t:U ring) ht`);
      MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism (t:U ring,l:L ring) ev`)];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:U` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_NEG; idneg; IN_RING_IDEAL_NEG;
      MATCH_MP RING_HOMOMORPHISM_NEG
        (ASSUME `ring_homomorphism (l:L ring,t:U ring) ht`);
      MATCH_MP RING_HOMOMORPHISM_NEG
        (ASSUME `ring_homomorphism (t:U ring,l:L ring) ev`)];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:U`; `y:U`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; idadd; IN_RING_IDEAL_ADD;
      MATCH_MP RING_HOMOMORPHISM_ADD
        (ASSUME `ring_homomorphism (l:L ring,t:U ring) ht`);
      MATCH_MP RING_HOMOMORPHISM_ADD
        (ASSUME `ring_homomorphism (t:U ring,l:L ring) ev`)];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:U`; `y:U`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; idmul; RING_SUB;
      MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism (l:L ring,t:U ring) ht`);
      MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism (t:U ring,l:L ring) ev`)] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The annihilator of a vector is an ideal; on the eigenspace of a point ev  *)
(* every b acts as the scalar ev b; and the eigenspace clause of a rung: a   *)
(* saturated O-linear map i that commutes with generators of the upper ring  *)
(* (through partners with equal values at the points) maps the eigenspace of *)
(* ev onto that of ev' when the rank of the latter is not larger             *)
(* (MLRSQ_EIGENSPACE_IMAGE, from TORSION_IMAGE_OF_SATURATED_RANK_LE).        *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_RING_HOMOMORPHISM_IN = prove
 (`!r r' (f:A->B) x.
        ring_homomorphism (r,r') f /\ x IN ring_carrier r
        ==> f x IN ring_carrier r'`,
  SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let MLRSQ_ANNIHILATOR_IDEAL = prove
 (`!(r:A ring) (G:B group) s y.
        module r (G,s) /\ y IN group_carrier G
        ==> ring_ideal r {a | a IN ring_carrier r /\ s a y = group_id G}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL;
      MATCH_MP MODULE_0_SMUL th; MATCH_MP MODULE_NEG_SMUL th;
      MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_MUL_SMUL th;
      MATCH_MP MODULE_SMUL_ID th; GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID]));;

let MLRSQ_EIGEN_SMUL = prove
 (`!(l:L ring) (t:T ring) ht ev (G:M group) s x.
        ring_homomorphism (l,t) ht /\ ring_homomorphism (t,l) ev /\
        (!c. c IN ring_carrier l ==> ev (ht c) = c) /\
        module t (G,s) /\ x IN group_carrier G /\
        (!a. a IN ring_kernel (t,l) ev ==> s a x = group_id G)
        ==> !b. b IN ring_carrier t ==> s (ht (ev b)) x = s b x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(ev:T->L) b IN ring_carrier l /\ (ht:L->T) (ev b) IN ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MLRSQ_RING_HOMOMORPHISM_IN]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub t b ((ht:L->T) ((ev:T->L) b))`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_REFL;
      MATCH_MP RING_HOMOMORPHISM_SUB
        (ASSUME `ring_homomorphism (t:T ring,l:L ring) ev`)];
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th; MATCH_MP MODULE_SMUL th;
                   GROUP_DIV_EQ_ID]) THEN
    TRY(MESON_TAC[])]);;

let MLRSQ_EIGENSPACE_IMAGE = prove
 (`!(l:L ring) (t:T ring) (ht:L->T) (G:M group) s (t':U ring) (ht':L->U)
    (G':N group) s' (i:M->N) (ev:T->L) (ev':U->L) w gs ptn.
     DVR l /\ maximal_ideal l (ideal_generated l {w}) /\
     w IN ring_carrier l /\
     ring_homomorphism(l,t) ht /\ module t (G,s) /\
     (?b. FINITE b /\ module_basis l (G,\c. s (ht c)) b) /\
     ring_homomorphism(l,t') ht' /\ module t' (G',s') /\
     (?b. FINITE b /\ module_basis l (G',\c. s' (ht' c)) b) /\
     module_homomorphism l ((G,\c. s (ht c)),(G',\c. s' (ht' c))) i /\
     ring_homomorphism(t,l) ev /\ ring_homomorphism(t',l) ev' /\
     (!c. c IN ring_carrier l ==> ev (ht c) = c) /\
     (!c. c IN ring_carrier l ==> ev' (ht' c) = c) /\
     (!v x. v IN group_carrier G /\ x IN group_carrier G' /\
            i v = s' (ht' w) x
            ==> ?v1. v1 IN group_carrier G /\ v = s (ht w) v1) /\
     ring_carrier
      (subring_generated t' (IMAGE ht' (ring_carrier l) UNION gs)) =
     ring_carrier t' /\
     (!a. a IN gs
          ==> a IN ring_carrier t' /\ ptn a IN ring_carrier t /\
              ev (ptn a) = ev' a /\
              (!x. x IN group_carrier G ==> i (s (ptn a) x) = s' a (i x))) /\
     module_dimension l
       (subgroup_generated G'
          {x | x IN group_carrier G' /\
               !a. a IN ring_kernel(t',l) ev' ==> s' a x = group_id G'},
        \c. s' (ht' c)) <=
     module_dimension l
       (subgroup_generated G
          {x | x IN group_carrier G /\
               !a. a IN ring_kernel(t,l) ev ==> s a x = group_id G},
        \c. s (ht c))
     ==> IMAGE i {x | x IN group_carrier G /\
                      !a. a IN ring_kernel(t,l) ev ==> s a x = group_id G} =
         {x | x IN group_carrier G' /\
              !a. a IN ring_kernel(t',l) ev' ==> s' a x = group_id G'}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC cj THEN LABEL_TAC "gs" (el 16 cj)) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `t:T ring`; `ht:L->T`; `G:M group`; `s:T->M->M`;
    `t':U ring`; `ht':L->U`; `G':N group`; `s':U->N->N`; `i:M->N`;
    `ev:T->L`; `ev':U->L`; `w:L`] TORSION_IMAGE_OF_SATURATED_RANK_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:M` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `ev:T->L`; `G:M group`;
                 `s:T->M->M`; `x:M`] MLRSQ_EIGEN_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "eig") THEN
  SUBGOAL_THEN `(i:M->N) x IN group_carrier G'` ASSUME_TAC THENL
   [ASM_SMT_TAC[MLRSQ_MODULE_HOMOMORPHISM_IN]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`t':U ring`; `G':N group`; `s':U->N->N`; `(i:M->N) x`]
    MLRSQ_ANNIHILATOR_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

  SUBGOAL_THEN
   `!a. a IN gs
        ==> a IN ring_carrier t' /\
            ring_sub t' a ((ht':L->U) ((ev':U->L) a)) IN
            {a | a IN ring_carrier t' /\
                 (s':U->N->N) a ((i:M->N) x) = group_id G'}`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:U` THEN DISCH_TAC THEN
    USE_THEN "gs" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(a:U) IN gs`))) THEN
    SUBGOAL_THEN
     `(ev':U->L) a IN ring_carrier l /\ (ht':L->U) (ev' a) IN ring_carrier t'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MLRSQ_RING_HOMOMORPHISM_IN]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB] THEN
    MP_TAC(SPECL [`a:U`; `(ht':L->U) ((ev':U->L) a)`; `(i:M->N) x`]
      (MATCH_MP MODULE_SUB_SMUL
        (ASSUME `module t' (G':N group,s':U->N->N)`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(s':U->N->N) a ((i:M->N) x) = s' ((ht':L->U) ((ev':U->L) a)) (i x)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
       [GSYM(MATCH_MP th (ASSUME `(x:M) IN group_carrier G`))]) THEN
      USE_THEN "eig" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [GSYM(MATCH_MP th (ASSUME `(ptn:U->T) a IN ring_carrier t`))]) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`(ev':U->L) a`; `x:M`]
       (BETA_RULE(MATCH_MP MODULE_HOMOMORPHISM_SMUL
         (ASSUME `module_homomorphism l
                   ((G:M group,\c. (s:T->M->M) ((ht:L->T) c)),
                    (G':N group,\c. (s':U->N->N) ((ht':L->U) c)))
                   (i:M->N)`)))) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SMT_TAC[MODULE_SMUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `t':U ring`; `ht':L->U`; `ev':U->L`;
    `{a | a IN ring_carrier t' /\
          (s':U->N->N) a ((i:M->N) x) = group_id G'}`;
    `gs:U->bool`] MLRSQ_SUBRING_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cong") THEN
  X_GEN_TAC `a:U` THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  USE_THEN "cong" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(a:U) IN ring_carrier t'`))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO;
    MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism (l:L ring,t':U ring) ht'`)]);;

(* ------------------------------------------------------------------------- *)
(* THE TWO CARDS OF THE RAISING COMBINATION in the constants of this file    *)
(* (the statements of FLT/ml_aut_raisecomb.ml with mlrsq_up and              *)
(* mlrsq_down folded), and the facts on O, k, the primes and the levels      *)
(* that the antecedent of the rung gives (MLRSQ_BASIC_FACTS).                *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_CARD_ONE = REWRITE_RULE[GSYM mlrsq_up; GSYM mlrsq_down]
  MLRCOMB_LEVEL_RAISING_COMB_PARABOLIC_ADJOINT_COMP_OF_PRIME;;

let MLRSQ_CARD_TWO = REWRITE_RULE[GSYM mlrsq_up]
  MLRCOMB_LEVEL_RAISING_COMB_MEM_CORNER_SUBMODULE_OF_PRIME;;

let MLRSQ_UP_HOMOMORPHISM = REWRITE_RULE[GSYM mlrsq_up; ETA_AX]
  MLRCOMB_COMB_HOMOMORPHISM;;

let MLRSQ_DOWN_HOMOMORPHISM = REWRITE_RULE[GSYM mlrsq_down; ETA_AX]
  MLRCOMB_COMB_ADJ_HOMOMORPHISM;;

let MLRSQ_BASIC_FACTS = prove
 (`!(O:R ring) (k:K ring) (pl:R->K) N (sp:num->bool) l0 p q.
     ~(N = 0) /\ (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\
     DVR O /\ residue_map (O,k) pl /\ prime l0 /\ ~(l0 IN sp) /\
     prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
     prime q /\ ~(q divides N) /\ q IN sp
     ==> ~(N * q EXP 2 = 0) /\
         (!r1. prime r1 /\ r1 divides N * q EXP 2 ==> r1 IN sp) /\
         ~(l0 divides N * q) /\ ~(l0 divides N) /\ ~(l0 = q) /\
         ~(q = 0) /\ ~(l0 = 0) /\
         ring_unit O (ring_of_num O 2) /\ local_ring O /\
         integral_domain O /\ noetherian_ring O /\ field k /\
         ring_homomorphism (O,k) pl /\
         IMAGE pl (ring_carrier O) = ring_carrier k /\
         maximal_ideal O (ring_kernel (O,k) pl) /\
         cohcarrier_level_le N (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring N)))
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) 1 /\
         cohcarrier_level_le N (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring N)))
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) q /\
         cohcarrier_level_le N (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring N)))
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (q EXP
           2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:K ring) /\ ring_homomorphism (O:R ring,k) pl /\
                IMAGE (pl:R->K) (ring_carrier O) = ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[RESIDUE_MAP_FIELD]; ALL_TAC] THEN
    UNDISCH_TAC `residue_map (O:R ring,k:K ring) pl` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MLRSQ_LEVEL_LE_SQ] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    ASM_MESON_TAC[PRIME_0];
    ASM_SMT_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
    ASM_SMT_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[PRIME_0];
    ASM_MESON_TAC[PRIME_0];
    MATCH_MP_TAC ML_A0_RESIDUE_MAP_TWO_UNIT THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `pl:R->K`; `p:num`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`;
                   `ring_of_num (O:R ring) p`] RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN MESON_TAC[];
    ASM_MESON_TAC[RESIDUE_MAP_IMP_LOCAL_RING];
    ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ASM_MESON_TAC[DVR; PID_IMP_NOETHERIAN_RING];
    ASM_MESON_TAC[RESIDUE_MAP_MAXIMAL_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* THE LOCAL HECKE ALGEBRA OF A LEVEL. The anemic algebra is generated by    *)
(* its T_l (MLRSQ_HECKE_ALGEBRA_GENERATED: the proof of GAMMA0_HECKE_        *)
(* ALGEBRA_GENERATED_ANEMIC of FLT/ml_p_refine_trace.ml, repeated here       *)
(* so that this file does not wait for that one); hence the local algebra    *)
(* is generated by the image of O and the images of the T_l                  *)
(* (MLRSQ_HECKE_LOCAL_FACTS, from HECKE_LOCAL_ALGEBRA_STRUCTURE and          *)
(* HECKE_LOCAL_ALGEBRA_ADJOIN_RANGE_PI).                                     *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_HECKE_ALGEBRA_GENERATED = prove
 (`!L (sp:num->bool).
        (!r1. prime r1 /\ r1 divides L ==> r1 IN sp)
        ==> ring_carrier
             (subring_generated (gamma0_hecke_algebra L sp)
               {heckerest L (hecke l 2) | l | prime l /\ ~(l IN sp)}) =
            ring_carrier(gamma0_hecke_algebra L sp)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{heckerest L (hecke l 2) | l | prime l /\ ~(l IN sp)} =
    {heckerest L (hecke l 2) | l | prime l /\ ~(l divides L) /\
                                   ~(l IN sp)} UNION
    {heckerest L (uop r1 2) | r1 | prime r1 /\ r1 divides L /\ ~(r1 IN sp)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_GENERATED] THEN
    SIMP_TAC[SUBRING_GENERATED_IDEMPOT; SUBSET_REFL]]);;

let MLRSQ_HECKE_LOCAL_FACTS = prove
 (`!(O:R ring) (k:K ring) (pl:R->K) L (sp:num->bool) theta.
     ~(L = 0) /\ (!r1. prime r1 /\ r1 divides L ==> r1 IN sp) /\
     DVR O /\ residue_map (O,k) pl /\
     adically_complete O (ring_kernel (O,k) pl) /\
     ring_homomorphism (gamma0_hecke_algebra L sp,k) theta
     ==> ring_homomorphism
          (O,hecke_local_algebra O (gamma0_hecke_algebra L sp) k pl theta)
          (hecke_local_structure O (gamma0_hecke_algebra L sp) k pl theta) /\
         ring_homomorphism
          (gamma0_hecke_algebra L sp,
           hecke_local_algebra O (gamma0_hecke_algebra L sp) k pl theta)
          (hecke_local_projection O (gamma0_hecke_algebra L sp) k pl
             theta) /\
         ring_carrier
          (subring_generated
            (hecke_local_algebra O (gamma0_hecke_algebra L sp) k pl theta)
            (IMAGE (hecke_local_structure O (gamma0_hecke_algebra L sp) k pl
                      theta) (ring_carrier O) UNION
             IMAGE (hecke_local_projection O (gamma0_hecke_algebra L sp) k
                      pl theta)
                   {heckerest L (hecke l 2) | l | prime l /\ ~(l IN sp)})) =
         ring_carrier
          (hecke_local_algebra O (gamma0_hecke_algebra L sp) k pl theta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring (O:R ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_NOETHERIAN_RING]; ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `sp:num->bool`]
    GAMMA0_HECKE_ALGEBRA_INTEGER_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `gamma0_hecke_algebra L sp`; `k:K ring`;
                 `pl:R->K`;
                 `theta:((complex->complex)->complex->complex)->K`]
    HECKE_LOCAL_ALGEBRA_ADJOIN_RANGE_PI) THEN
  MP_TAC(ISPECL [`O:R ring`; `gamma0_hecke_algebra L sp`; `k:K ring`;
                 `pl:R->K`;
                 `theta:((complex->complex)->complex->complex)->K`]
    HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{heckerest L (hecke l 2) | l | prime l /\ ~(l IN sp)} SUBSET
    ring_carrier (gamma0_hecke_algebra L sp)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `sp:num->bool`] MLRSQ_HECKE_ALGEBRA_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC
    (RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
  MP_TAC(ISPECL
   [`gamma0_hecke_algebra L sp`;
    `hecke_local_algebra (O:R ring) (gamma0_hecke_algebra L sp) (k:K ring)
       pl theta`;
    `hecke_local_projection (O:R ring) (gamma0_hecke_algebra L sp)
       (k:K ring) pl theta`;
    `{heckerest L (hecke l 2) | l | prime l /\ ~(l IN sp)}`]
   SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SUBRING_GENERATED_UNION_RIGHT]);;

(* ------------------------------------------------------------------------- *)
(* THE MAPS OF THE RUNG. For corner realizations (eT,bT,n,es,ms,i0,pik,e)    *)
(* of the level N and (eT',..,e') of the level N q^2: the raising            *)
(* combination maps the corner of es i0 into the corner of es' i0'           *)
(* (MLRSQ_CARD_TWO), and es i0 o mlrsq_down maps back; carried to the        *)
(* modules Mo, Mo' along e, e' (MLRSQ_ISO_TRANSPORT) they are im and jm      *)
(* (MLRSQ_CORNER_TRANSPORT). MLRSQ_RUNG_MAPS then reads the nine clauses of  *)
(* the rung off the two equations e' (im x) = up (e x) and                   *)
(* e (jm y) = es i0 (down (e' y)).                                           *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_CORNER_TRANSPORT = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
 (theta:((complex->complex)->complex->complex)->K)
 (thetabar:num+int->K) l0 p q
 (theta':((complex->complex)->complex->complex)->K)
 (thetabar':num+int->K) eT bT n es ms i0 pik e
   eT' bT' n' es' ms' i0' pik' e'.
~(N = 0) /\ (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\
DVR O /\ ring_char O = 0 /\ residue_map (O,k) pl /\
adically_complete O (ring_kernel (O,k) pl) /\
ring_homomorphism ((gamma0_hecke_algebra N sp),k) theta /\
(!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
(!l. prime l /\ ~(l IN sp)
     ==> theta(heckerest N (hecke l 2)) = thetabar(INL l)) /\
prime l0 /\ ~(l0 IN sp) /\
(!t. (t * t) divides N ==> (l0 == 1) (mod t)) /\
~(thetabar(INL l0) = ring_of_num k (l0 + 1)) /\
ia_modular_level O N sp k pl thetabar /\
prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
prime q /\ ~(q divides N) /\ q IN sp /\ ~(q = p) /\
(!i. i IN cohcarrier_gens (N * q EXP 2) sp
     ==> thetabar' i IN ring_carrier k) /\
(!l. prime l /\ ~(l IN sp) ==> thetabar'(INL l) = thetabar(INL l)) /\
(!l. prime l /\ l divides N ==> thetabar'(INL l) = thetabar(INL l)) /\
thetabar'(INL q) = ring_0 k /\
(!d. d IN (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) ==>
  thetabar'(INR d) = ring_1 k) /\
(!t. (t * t) divides N * q EXP 2 ==> (l0 == 1) (mod t)) /\
ring_homomorphism ((gamma0_hecke_algebra (N * q EXP 2) sp),k) theta' /\
(!l. prime l /\ ~(l IN sp)
     ==> theta'(heckerest (N * q EXP 2) (hecke l 2)) = thetabar'(INL l)) /\
    module (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta) (FST
      (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp
      k pl thetabar),eT) /\
(?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
  (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) x)) s) /\
(!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> eT ((hecke_local_structure O (gamma0_hecke_algebra N sp) k pl
         theta) c) x = SND (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
         ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_const O c)) x) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
         theta) (heckerest N (hecke l 2))) x =
           SND (cohcarrier_ml_at O N
             (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
             ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O (INL
             l))) x) /\
ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
  (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es ms /\
i0 < n /\
ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
  (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es i0),k)
  pik /\
(!c. c IN ring_carrier O
     ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
       (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
       i0)
               (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                 O)))) (SND (cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                 O)) c))) = pl c) /\
(!gn. gn IN cohcarrier_gens N sp
      ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
        (cohcarrier_gens N sp) (cohcarrier_op_family N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
        i0)
                (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                  O)))) ((cohcarrier_op_family N
                  (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                  O)) gn))) = thetabar gn) /\
IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) SUBSET
  (period_parabolic_homs (cohcarrier_gamma_h N
  (group_carrier(unit_group(integer_mod_ring N)))) (ring_module O)) /\
module_isomorphism O
 ((FST (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N)))
   sp k pl thetabar),(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra
   N sp) k pl theta c) x)),
  (subgroup_generated (FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (IMAGE
    (es i0) (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))),SND
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)))) e /\
(!gn x. gn IN cohcarrier_gens N sp /\ x IN (group_carrier(FST
  (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
  pl thetabar)))
        ==> e (SND (cohcarrier_ml_at O N
          (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
          ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O gn)) x) =
          (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring
          N))) (ring_module O)) gn (e x)) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> e (eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
         theta) (heckerest N (hecke l 2))) x) =
           cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
             N))) l (ring_module O) (e x)) /\
(!x y. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
  (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> bT x y = cusp_form_bfam0 O N (e x) (e y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
       x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
       c) x)),ring_module O) (bT x)) /\
(!y. y IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
       x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
       c) x)),ring_module O) (\x. bT x y)) /\
(!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp)
  k pl theta) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
  (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT (eT a x) y = bT x (eT a y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ (!y.
  y IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==> bT x
  y = ring_0 O)
     ==> x = group_id (FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
(!h. module_homomorphism O ((FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
  (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c)
  x)),ring_module O) h
     ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
       !y. y IN (group_carrier(FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==>
       bT x y = h y) /\
    module (hecke_local_algebra O (gamma0_hecke_algebra (N * q EXP 2) sp) k pl
      theta') (FST (cohcarrier_ml_at O (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
      thetabar'),eT') /\
(?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
  EXP 2) sp) k pl theta' c) x)) s) /\
(!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N *
  q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
       ==> eT' ((hecke_local_structure O (gamma0_hecke_algebra (N * q EXP 2)
         sp) k pl theta') c) x = SND (cohcarrier_ml_at O (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
         thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl thetabar')
         (poly_const O c)) x) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N
  * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
  pl thetabar')))
       ==> eT' ((hecke_local_projection O (gamma0_hecke_algebra (N * q EXP 2)
         sp) k pl theta') (heckerest (N * q EXP 2) (hecke l 2))) x =
           SND (cohcarrier_ml_at O (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
             pl thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl
             thetabar') (poly_var O (INL l))) x) /\
ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N *
  q EXP 2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
  (cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
  O))) n' es' ms' /\
i0' < n' /\
ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N *
  q EXP 2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
  (cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
  O))) (es' i0'),k) pik' /\
(!c. c IN ring_carrier O
     ==> pik' (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
       (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
       2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
       (cohcarrier_op_family (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (ring_module O))) (es' i0')
               (RESTRICTION (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                 (ring_module O)))) (SND (cohcarrier_h1 (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                 (ring_module O)) c))) = pl c) /\
(!gn. gn IN cohcarrier_gens (N * q EXP 2) sp
      ==> pik' (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
        (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
        2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
        (cohcarrier_op_family (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (ring_module O))) (es' i0')
                (RESTRICTION (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                  (ring_module O)))) ((cohcarrier_op_family (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                  (ring_module O)) gn))) = thetabar' gn) /\
IMAGE (es' i0') (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
  O)))) SUBSET (period_parabolic_homs (cohcarrier_gamma_h (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))) (ring_module
  O)) /\
module_isomorphism O
 ((FST (cohcarrier_ml_at O (N * q EXP 2)
   (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
   thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
   EXP 2) sp) k pl theta' c) x)),
  (subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O))) (IMAGE (es' i0') (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O))))),SND (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O)))) e' /\
(!gn x. gn IN cohcarrier_gens (N * q EXP 2) sp /\ x IN (group_carrier(FST
  (cohcarrier_ml_at O (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
  (N * q EXP 2)))) sp k pl thetabar')))
        ==> e' (SND (cohcarrier_ml_at O (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
          thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl
          thetabar') (poly_var O gn)) x) = (cohcarrier_op_family (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (ring_module O)) gn (e' x)) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N
  * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
  pl thetabar')))
       ==> e' (eT' ((hecke_local_projection O (gamma0_hecke_algebra (N * q EXP
         2) sp) k pl theta') (heckerest (N * q EXP 2) (hecke l 2))) x) =
           cohcarrier_hecke_t (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) l
             (ring_module O) (e' x)) /\
(!x y. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) /\ y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
       ==> bT' x y = cusp_form_bfam0 O (N * q EXP 2) (e' x) (e' y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N
       * q EXP 2) sp) k pl theta' c) x)),ring_module O) (bT' x)) /\
(!y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N
       * q EXP 2) sp) k pl theta' c) x)),ring_module O) (\x. bT' x y)) /\
(!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra (N * q
  EXP 2) sp) k pl theta') /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N *
  q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) /\ y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
         ==> bT' (eT' a x) y = bT' x (eT' a y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) /\ (!y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP
  2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) ==> bT' x y = ring_0 O)
     ==> x = group_id (FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'))) /\
(!h. module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
  EXP 2) sp) k pl theta' c) x)),ring_module O) h
     ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'))) /\ !y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q
       EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
       pl thetabar'))) ==> bT' x y = h y)
    ==> group_carrier (subgroup_generated (FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
          (IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (ring_module
            O)))))) = IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))
            /\
        group_carrier (subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (ring_module O)))
          (IMAGE (es' i0') (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
            (ring_module O)))))) = IMAGE (es' i0') (group_carrier(FST
            (cohcarrier_h1 (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
            (ring_module O)))) /\
        ?im jm.
          module_homomorphism O ((FST (cohcarrier_ml_at O N
            (group_carrier(unit_group(integer_mod_ring N))) sp k pl
            thetabar),(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra
            N sp) k pl theta c) x)),(FST (cohcarrier_ml_at O (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
            pl thetabar'),(\c x. eT' (hecke_local_structure O
            (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta' c) x))) im /\
          module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
            pl thetabar'),(\c x. eT' (hecke_local_structure O
            (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta' c) x)),(FST
            (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring
            N))) sp k pl thetabar),(\c x. eT (hecke_local_structure O
            (gamma0_hecke_algebra N sp) k pl theta c) x))) jm /\
          (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
            (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
               ==> e' (im x) = mlrsq_up O N q (ring_module O) (e x)) /\
          (!y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
            pl thetabar')))
               ==> e (jm y) =
                   es i0 (mlrsq_down O N q (ring_module O) (e' y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
                 `l0:num`; `p:num`; `q:num`] MLRSQ_BASIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `N:num`; `sp:num->bool`] MLRSQ_LEVEL_FACTS) THEN
  MP_TAC(ISPECL [`O:R ring`; `N * q EXP 2`; `sp:num->bool`]
    MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
                 `theta:((complex->complex)->complex->complex)->K`]
    MLRSQ_HECKE_LOCAL_FACTS) THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N * q EXP 2`;
                 `sp:num->bool`;
                 `theta':((complex->complex)->complex->complex)->K`]
    MLRSQ_HECKE_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `module O (FST (cohcarrier_ml_at (O:R ring) N
    (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
    thetabar),(\c x. (eT:mlrsq_th->mlrsq_xt->mlrsq_xt) (hecke_local_structure
    (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring) pl theta c) x)) /\
    module O (FST (cohcarrier_ml_at (O:R ring) (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp (k:K ring)
    pl thetabar'),(\c x. (eT':mlrsq_th->mlrsq_xt->mlrsq_xt)
    (hecke_local_structure (O:R ring) (gamma0_hecke_algebra (N * q EXP 2) sp)
    (k:K ring) pl theta' c) x))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ETA_AX] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_RESTRICT_SCALARS THENL
     [EXISTS_TAC `(hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp)
       (k:K ring) pl theta)`; EXISTS_TAC `(hecke_local_algebra (O:R ring)
       (gamma0_hecke_algebra (N * q EXP 2) sp) (k:K ring) pl theta')`] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
     (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 (N * q EXP
     2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
     (ring_module (O:R ring))) (cohcarrier_gens (N * q EXP 2) sp)
     (cohcarrier_op_family (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
     (O:R ring))))`; `n':num`; `es':num->(int^2^2->R)->int^2^2->R`;
    `ms':num->((int^2^2->R)->int^2^2->R)->bool`; `i0':num`; `k:K ring`;
    `pik':((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN

  SUBGOAL_THEN
   `submodule O (FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))),SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
     N))) (ring_module (O:R ring))))
      (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
        (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
        (ring_module (O:R ring)))))) /\
    submodule O (FST (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
      (O:R ring))),SND (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
      (O:R ring))))
      (IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0') (group_carrier(FST
        (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (ring_module (O:R ring))))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MLRSQ_IMAGE_SUBMODULE THEN
    ASM_SIMP_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module O (subgroup_generated (FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring))))
               (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0)
                 (group_carrier(FST (cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                 (O:R ring)))))),
              SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
                N))) (ring_module (O:R ring)))) /\
    module O (subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
      (O:R ring))))
               (IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0')
                 (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                 (ring_module (O:R ring)))))),
              SND (cohcarrier_h1 (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (ring_module (O:R ring))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring))))
      (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
        (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
        (ring_module (O:R ring))))))) =
    IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring))))) /\
    group_carrier (subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
      (O:R ring))))
      (IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0') (group_carrier(FST
        (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (ring_module (O:R ring))))))) =
    IMAGE (es' i0') (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
      (O:R ring)))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:R ring`; `FST(ring_module (O:R ring))`;
                 `SND(ring_module (O:R ring))`; `N:num`; `q:num`]
    MLRSQ_UP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`O:R ring`; `FST(ring_module (O:R ring))`;
                 `SND(ring_module (O:R ring))`; `N:num`; `q:num`]
    MLRSQ_DOWN_HOMOMORPHISM) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (O:R ring)))))
        ==> mlrsq_up O N q (ring_module O) x IN
            IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0') (group_carrier(FST
              (cohcarrier_h1 (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
              (ring_module (O:R ring)))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLRSQ_CARD_TWO THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `pl:R->K`; `sp:num->bool`; `thetabar:num+int->K`;
      `thetabar':num+int->K`; `n:num`;
      `es:num->(int^2^2->R)->int^2^2->R`;
      `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
      `pik:((int^2^2->R)->int^2^2->R)->K`; `n':num`;
      `ms':num->((int^2^2->R)->int^2^2->R)->bool`;
      `pik':((int^2^2->R)->int^2^2->R)->K`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN

  SUBGOAL_THEN
   `module_homomorphism O
     ((subgroup_generated (FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))))
         (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
           (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
           (ring_module (O:R ring)))))),
       SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
         (ring_module (O:R ring)))),
      (subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (ring_module (O:R ring))))
         (IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0') (group_carrier(FST
           (cohcarrier_h1 (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
           (ring_module (O:R ring)))))),
       SND (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         (ring_module (O:R ring)))))
     (mlrsq_up O N q (ring_module O))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[FST; SND]
     (ISPECL [`O:R ring`;
              `(subgroup_generated (FST (cohcarrier_h1 N
                (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                (O:R ring))))
                 (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0)
                        (group_carrier(FST (cohcarrier_h1 N
                          (group_carrier(unit_group(integer_mod_ring N)))
                          (ring_module (O:R ring)))))),
                SND (cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                  (O:R ring))))`; `(cohcarrier_h1 (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                  (ring_module (O:R ring)))`]
       MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism O
     ((subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (ring_module (O:R ring))))
         (IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0') (group_carrier(FST
           (cohcarrier_h1 (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
           (ring_module (O:R ring)))))),
       SND (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         (ring_module (O:R ring)))),
      (subgroup_generated (FST (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
        ring))))
         (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
           (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
           (ring_module (O:R ring)))))),
       SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
         (ring_module (O:R ring)))))
     ((es:num->(int^2^2->R)->int^2^2->R) i0 o
      mlrsq_down O N q (ring_module O))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[FST; SND]
     (ISPECL [`O:R ring`;
              `(subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                (ring_module (O:R ring))))
                 (IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0')
                        (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                          (group_carrier(unit_group(integer_mod_ring (N * q
                          EXP 2)))) (ring_module (O:R ring)))))),
                SND (cohcarrier_h1 (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                  (ring_module (O:R ring))))`; `(cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                  (O:R ring)))`]
       MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
        N))) (ring_module (O:R ring)))` THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `mlrsq_down (O:R ring) N q (ring_module O)
                    ((es':num->(int^2^2->R)->int^2^2->R) i0' y)` THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC MLRSQ_MODULE_HOMOMORPHISM_IN_GEN THEN
      MAP_EVERY EXISTS_TAC [`O:R ring`; `(cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (ring_module (O:R ring)))`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:R ring`; `(FST (cohcarrier_ml_at (O:R ring) N
     (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
     thetabar),(\c x. (eT:mlrsq_th->mlrsq_xt->mlrsq_xt) (hecke_local_structure
     (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring) pl theta c) x))`; `(FST
     (cohcarrier_ml_at (O:R ring) (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp (k:K ring)
     pl thetabar'),(\c x. (eT':mlrsq_th->mlrsq_xt->mlrsq_xt)
     (hecke_local_structure (O:R ring) (gamma0_hecke_algebra (N * q EXP 2) sp)
     (k:K ring) pl theta' c) x))`;
    `(subgroup_generated (FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring))))
       (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
         (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
         (ring_module (O:R ring)))))),
      SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
        (ring_module (O:R ring))))`;
    `(subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
      (O:R ring))))
       (IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0') (group_carrier(FST
         (cohcarrier_h1 (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         (ring_module (O:R ring)))))),
      SND (cohcarrier_h1 (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (ring_module (O:R ring))))`;
    `e:mlrsq_xt->int^2^2->R`; `e':mlrsq_xt->int^2^2->R`;
    `mlrsq_up (O:R ring) N q (ring_module O)`;
    `(es:num->(int^2^2->R)->int^2^2->R) i0 o
     mlrsq_down (O:R ring) N q (ring_module O)`] MLRSQ_ISO_TRANSPORT) THEN
  ASM_REWRITE_TAC[FST; o_THM]);;

(* The facts of an isomorphism onto a corner.                                *)

let MLRSQ_ISO_FACTS = prove
 (`!(r:R ring) (M:X group) s (H:B group) t c e.
     module_isomorphism r ((M,s),(subgroup_generated H c,t)) e /\
     group_carrier (subgroup_generated H c) = c
     ==> (!x. x IN group_carrier M ==> e x IN c) /\
         (!x y. x IN group_carrier M /\ y IN group_carrier M /\ e x = e y
                ==> x = y) /\
         (!y. y IN c ==> ?x. x IN group_carrier M /\ e x = y) /\
         (!a x. a IN ring_carrier r /\ x IN group_carrier M
                ==> e (s a x) = t a (e x)) /\
         e (group_id M) = group_id H /\
         (!x y. x IN group_carrier M /\ y IN group_carrier M
                ==> e (group_div M x y) = group_div H (e x) (e y))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_isomorphism; module_homomorphism; GROUP_ISOMORPHISM;
              group_homomorphism] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; group_div] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN ASM SET_TAC[]);;

(* T_q at the level N (q in sp, not dividing N: not a generator) commutes    *)
(* with the operator algebra of the level N.                                 *)

let MLRSQ_HECKE_T_COMMUTES = prove
 (`!(O:R ring) N (sp:num->bool) q b.
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ q IN sp /\
     b IN ring_carrier (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
       (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
     ==> !x. x IN (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) ==>
       (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N))) q
       (ring_module O)) (b x) = b ((cohcarrier_hecke_t N
       (group_carrier(unit_group(integer_mod_ring N))) q (ring_module O)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `N:num`; `sp:num->bool`] MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cj; el 1 cj; el 2 cj] THEN
    LABEL_TAC "dia" (el 3 cj)) THEN
  SUBGOAL_THEN
   `module_homomorphism O ((cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))),(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (O:R ring)))) (cohcarrier_hecke_t N
     (group_carrier(unit_group(integer_mod_ring N))) q (ring_module(O:R
     ring))) /\
    (!x. x IN (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring))))) ==> (cohcarrier_hecke_t N
      (group_carrier(unit_group(integer_mod_ring N))) q (ring_module(O:R
      ring))) x IN (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring))))))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:R ring`; `N:num`;
     `(group_carrier(unit_group(integer_mod_ring N)))`; `q:num`;
                   `FST(ring_module (O:R ring))`;
                   `SND(ring_module (O:R ring))`]
      COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
    REWRITE_TAC[PAIR; CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[MLRSQ_MODULE_HOMOMORPHISM_IN_GEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:R ring`; `FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `SND (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring)))`; `cohcarrier_gens N (sp:num->bool)`;
    `(cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring)))`; `(cohcarrier_hecke_t N
      (group_carrier(unit_group(integer_mod_ring N))) q (ring_module(O:R
      ring)))`] MLRSQ_OP_SUBALGEBRA_COMMUTES) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`gn:num+int`; `x:int^2^2->R`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[MLRCOMB_GENS_CASES] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY];
    ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "dia" (fun th -> ASM_SIMP_TAC[th])] THEN
  MP_TAC(ISPECL [`O:R ring`; `N:num`;
    `(group_carrier(unit_group(integer_mod_ring N)))`; `q:num`; `l:num`;
                 `FST(ring_module (O:R ring))`; `SND(ring_module (O:R ring))`;
                 `x:int^2^2->R`] COHCARRIER_HECKE_T_COMM_OF_PRIME) THEN
  REWRITE_TAC[PAIR; CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[PRIME_0; PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME]);;

let MLRSQ_RUNG_MAPS = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
 (theta:((complex->complex)->complex->complex)->K)
 (thetabar:num+int->K) l0 p q
 (theta':((complex->complex)->complex->complex)->K)
 (thetabar':num+int->K) eT bT n es ms i0 pik e
   eT' bT' n' es' ms' i0' pik' e'.
~(N = 0) /\ (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\
DVR O /\ ring_char O = 0 /\ residue_map (O,k) pl /\
adically_complete O (ring_kernel (O,k) pl) /\
ring_homomorphism ((gamma0_hecke_algebra N sp),k) theta /\
(!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
(!l. prime l /\ ~(l IN sp)
     ==> theta(heckerest N (hecke l 2)) = thetabar(INL l)) /\
prime l0 /\ ~(l0 IN sp) /\
(!t. (t * t) divides N ==> (l0 == 1) (mod t)) /\
~(thetabar(INL l0) = ring_of_num k (l0 + 1)) /\
ia_modular_level O N sp k pl thetabar /\
prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
prime q /\ ~(q divides N) /\ q IN sp /\ ~(q = p) /\
(!i. i IN cohcarrier_gens (N * q EXP 2) sp
     ==> thetabar' i IN ring_carrier k) /\
(!l. prime l /\ ~(l IN sp) ==> thetabar'(INL l) = thetabar(INL l)) /\
(!l. prime l /\ l divides N ==> thetabar'(INL l) = thetabar(INL l)) /\
thetabar'(INL q) = ring_0 k /\
(!d. d IN (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) ==>
  thetabar'(INR d) = ring_1 k) /\
(!t. (t * t) divides N * q EXP 2 ==> (l0 == 1) (mod t)) /\
ring_homomorphism ((gamma0_hecke_algebra (N * q EXP 2) sp),k) theta' /\
(!l. prime l /\ ~(l IN sp)
     ==> theta'(heckerest (N * q EXP 2) (hecke l 2)) = thetabar'(INL l)) /\
    module (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta) (FST
      (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp
      k pl thetabar),eT) /\
(?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
  (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) x)) s) /\
(!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> eT ((hecke_local_structure O (gamma0_hecke_algebra N sp) k pl
         theta) c) x = SND (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
         ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_const O c)) x) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
         theta) (heckerest N (hecke l 2))) x =
           SND (cohcarrier_ml_at O N
             (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
             ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O (INL
             l))) x) /\
ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
  (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es ms /\
i0 < n /\
ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
  (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es i0),k)
  pik /\
(!c. c IN ring_carrier O
     ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
       (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
       i0)
               (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                 O)))) (SND (cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                 O)) c))) = pl c) /\
(!gn. gn IN cohcarrier_gens N sp
      ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
        (cohcarrier_gens N sp) (cohcarrier_op_family N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
        i0)
                (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                  O)))) ((cohcarrier_op_family N
                  (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                  O)) gn))) = thetabar gn) /\
IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) SUBSET
  (period_parabolic_homs (cohcarrier_gamma_h N
  (group_carrier(unit_group(integer_mod_ring N)))) (ring_module O)) /\
module_isomorphism O
 ((FST (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N)))
   sp k pl thetabar),(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra
   N sp) k pl theta c) x)),
  (subgroup_generated (FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (IMAGE
    (es i0) (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))),SND
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)))) e /\
(!gn x. gn IN cohcarrier_gens N sp /\ x IN (group_carrier(FST
  (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
  pl thetabar)))
        ==> e (SND (cohcarrier_ml_at O N
          (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
          ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O gn)) x) =
          (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring
          N))) (ring_module O)) gn (e x)) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> e (eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
         theta) (heckerest N (hecke l 2))) x) =
           cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
             N))) l (ring_module O) (e x)) /\
(!x y. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
  (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> bT x y = cusp_form_bfam0 O N (e x) (e y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
       x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
       c) x)),ring_module O) (bT x)) /\
(!y. y IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
       x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
       c) x)),ring_module O) (\x. bT x y)) /\
(!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp)
  k pl theta) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
  (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT (eT a x) y = bT x (eT a y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ (!y.
  y IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==> bT x
  y = ring_0 O)
     ==> x = group_id (FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
(!h. module_homomorphism O ((FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
  (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c)
  x)),ring_module O) h
     ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
       !y. y IN (group_carrier(FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==>
       bT x y = h y) /\
    module (hecke_local_algebra O (gamma0_hecke_algebra (N * q EXP 2) sp) k pl
      theta') (FST (cohcarrier_ml_at O (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
      thetabar'),eT') /\
(?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
  EXP 2) sp) k pl theta' c) x)) s) /\
(!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N *
  q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
       ==> eT' ((hecke_local_structure O (gamma0_hecke_algebra (N * q EXP 2)
         sp) k pl theta') c) x = SND (cohcarrier_ml_at O (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
         thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl thetabar')
         (poly_const O c)) x) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N
  * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
  pl thetabar')))
       ==> eT' ((hecke_local_projection O (gamma0_hecke_algebra (N * q EXP 2)
         sp) k pl theta') (heckerest (N * q EXP 2) (hecke l 2))) x =
           SND (cohcarrier_ml_at O (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
             pl thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl
             thetabar') (poly_var O (INL l))) x) /\
ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N *
  q EXP 2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
  (cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
  O))) n' es' ms' /\
i0' < n' /\
ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N *
  q EXP 2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
  (cohcarrier_op_family (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
  O))) (es' i0'),k) pik' /\
(!c. c IN ring_carrier O
     ==> pik' (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
       (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
       2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
       (cohcarrier_op_family (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (ring_module O))) (es' i0')
               (RESTRICTION (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                 (ring_module O)))) (SND (cohcarrier_h1 (N * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                 (ring_module O)) c))) = pl c) /\
(!gn. gn IN cohcarrier_gens (N * q EXP 2) sp
      ==> pik' (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1
        (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP
        2)))) (ring_module O)) (cohcarrier_gens (N * q EXP 2) sp)
        (cohcarrier_op_family (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (ring_module O))) (es' i0')
                (RESTRICTION (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                  (ring_module O)))) ((cohcarrier_op_family (N * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
                  (ring_module O)) gn))) = thetabar' gn) /\
IMAGE (es' i0') (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
  O)))) SUBSET (period_parabolic_homs (cohcarrier_gamma_h (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))) (ring_module
  O)) /\
module_isomorphism O
 ((FST (cohcarrier_ml_at O (N * q EXP 2)
   (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
   thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
   EXP 2) sp) k pl theta' c) x)),
  (subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O))) (IMAGE (es' i0') (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O))))),SND (cohcarrier_h1 (N * q EXP 2)
    (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
    O)))) e' /\
(!gn x. gn IN cohcarrier_gens (N * q EXP 2) sp /\ x IN (group_carrier(FST
  (cohcarrier_ml_at O (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
  (N * q EXP 2)))) sp k pl thetabar')))
        ==> e' (SND (cohcarrier_ml_at O (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
          thetabar') ((cohcarrier_ml_at_frac O (N * q EXP 2) sp k pl
          thetabar') (poly_var O gn)) x) = (cohcarrier_op_family (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (ring_module O)) gn (e' x)) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N
  * q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
  pl thetabar')))
       ==> e' (eT' ((hecke_local_projection O (gamma0_hecke_algebra (N * q EXP
         2) sp) k pl theta') (heckerest (N * q EXP 2) (hecke l 2))) x) =
           cohcarrier_hecke_t (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) l
             (ring_module O) (e' x)) /\
(!x y. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) /\ y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
       ==> bT' x y = cusp_form_bfam0 O (N * q EXP 2) (e' x) (e' y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N
       * q EXP 2) sp) k pl theta' c) x)),ring_module O) (bT' x)) /\
(!y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N
       * q EXP 2) sp) k pl theta' c) x)),ring_module O) (\x. bT' x y)) /\
(!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra (N * q
  EXP 2) sp) k pl theta') /\ x IN (group_carrier(FST (cohcarrier_ml_at O (N *
  q EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) /\ y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar')))
         ==> bT' (eT' a x) y = bT' x (eT' a y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) /\ (!y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP
  2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) ==> bT' x y = ring_0 O)
     ==> x = group_id (FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'))) /\
(!h. module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
  EXP 2) sp) k pl theta' c) x)),ring_module O) h
     ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'))) /\ !y. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q
       EXP 2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
       pl thetabar'))) ==> bT' x y = h y)
    ==> ?im jm.
          module_homomorphism O ((FST (cohcarrier_ml_at O N
            (group_carrier(unit_group(integer_mod_ring N))) sp k pl
            thetabar),(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra
            N sp) k pl theta c) x)),(FST (cohcarrier_ml_at O (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k
            pl thetabar'),(\c x. eT' (hecke_local_structure O
            (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta' c) x))) im /\
module_homomorphism O ((FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'),(\c x. eT' (hecke_local_structure O (gamma0_hecke_algebra (N * q
  EXP 2) sp) k pl theta' c) x)),(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
  (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) x))) jm /\
(!y x. y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==> bT
  (jm y) x = bT' y (im x)) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> im (eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
         theta) (heckerest N (hecke l 2))) x) = eT' ((hecke_local_projection O
         (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta') (heckerest (N *
         q EXP 2) (hecke l 2))) (im x)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
     ==> e (jm (im x)) =
         SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
           (ring_module O)) (ring_sub O (ring_of_num O q) (ring_1 O))
          (group_div (FST (cohcarrier_h1 N
            (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))
            (SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
              N))) (ring_module O)) (ring_pow O (ring_add O (ring_of_num O q)
              (ring_1 O))
                        2) (e x))
            (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
              N))) q (ring_module O)
              (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                N))) q (ring_module O) (e x))))) /\
(!tq. tq IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp) k
  pl theta) /\
      (!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
           ==> e (eT tq x) =
               cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
                 N))) q (ring_module O) (e x))
      ==> !x. x IN (group_carrier(FST (cohcarrier_ml_at O N
        (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
              ==> jm (im x) =
                  eT (ring_mul (hecke_local_algebra O (gamma0_hecke_algebra N
                    sp) k pl theta)
                       ((hecke_local_structure O (gamma0_hecke_algebra N sp) k
                         pl theta) (ring_sub O (ring_of_num O q) (ring_1 O)))
                       (ring_sub (hecke_local_algebra O (gamma0_hecke_algebra
                         N sp) k pl theta)
                         ((hecke_local_structure O (gamma0_hecke_algebra N sp)
                           k pl theta) (ring_pow O
                                 (ring_add O (ring_of_num O q) (ring_1 O))
                                 2))
                         (ring_mul (hecke_local_algebra O
                           (gamma0_hecke_algebra N sp) k pl theta) tq tq))) x)
                           /\
(!w x y. w IN ring_carrier O /\ maximal_ideal O (ideal_generated O {w}) /\
         x IN (group_carrier(FST (cohcarrier_ml_at O N
           (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
           /\ y IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
           thetabar'))) /\ im x = eT' ((hecke_local_structure O
           (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta') w) y
         ==> ?x1. x1 IN (group_carrier(FST (cohcarrier_ml_at O N
           (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
           /\ x = eT ((hecke_local_structure O (gamma0_hecke_algebra N sp) k
           pl theta) w) x1) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ im x
  = group_id (FST (cohcarrier_ml_at O (N * q EXP 2)
  (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
  thetabar'))
     ==> x = group_id (FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
(!piT piT'.
    ring_homomorphism ((hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
      theta),O) piT /\ ring_homomorphism ((hecke_local_algebra O
      (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta'),O) piT' /\
    (!c. c IN ring_carrier O ==> piT ((hecke_local_structure O
      (gamma0_hecke_algebra N sp) k pl theta) c) = c) /\
    (!c. c IN ring_carrier O ==> piT' ((hecke_local_structure O
      (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta') c) = c) /\
    (!l. prime l /\ ~(l IN sp)
         ==> piT' ((hecke_local_projection O (gamma0_hecke_algebra (N * q EXP
           2) sp) k pl theta') (heckerest (N * q EXP 2) (hecke l 2))) = piT
           ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl theta)
           (heckerest N (hecke l 2)))) /\
    module_dimension O
     (subgroup_generated (FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar')) {x | x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP
       2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar'))) /\ (!a. a IN ring_kernel ((hecke_local_algebra O
       (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta'),O) piT' ==> eT' a
       x = group_id (FST (cohcarrier_ml_at O (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
       thetabar')))},(\c x. eT' ((hecke_local_structure O
       (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta') c) x)) <=
    module_dimension O
     (subgroup_generated (FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)) {x |
       x IN (group_carrier(FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
       (!a. a IN ring_kernel ((hecke_local_algebra O (gamma0_hecke_algebra N
       sp) k pl theta),O) piT ==> eT a x = group_id (FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl
       thetabar)))},(\c x. eT ((hecke_local_structure O (gamma0_hecke_algebra
       N sp) k pl theta) c) x))
    ==> IMAGE im {x | x IN (group_carrier(FST (cohcarrier_ml_at O N
      (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
      (!a. a IN ring_kernel ((hecke_local_algebra O (gamma0_hecke_algebra N
      sp) k pl theta),O) piT ==> eT a x = group_id (FST (cohcarrier_ml_at O N
      (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))} =
      {x | x IN (group_carrier(FST (cohcarrier_ml_at O (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
      thetabar'))) /\ (!a. a IN ring_kernel ((hecke_local_algebra O
      (gamma0_hecke_algebra (N * q EXP 2) sp) k pl theta'),O) piT' ==> eT' a x
      = group_id (FST (cohcarrier_ml_at O (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp k pl
      thetabar')))})`,
  let homfacts = REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; FST; SND;
    group_homomorphism; SUBSET; FORALL_IN_IMAGE] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    MP_TAC(MATCH_MP MLRSQ_CORNER_TRANSPORT th) THEN
    MAP_EVERY ASSUME_TAC cj THEN
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cj))
     ["par0",38; "iso0",39; "t0",41; "b0",42;
      "par1",57; "iso1",58; "t1",60; "b1",61]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cj; el 1 cj] THEN
    LABEL_TAC "eq1" (el 2 cj) THEN LABEL_TAC "eq2" (el 3 cj) THEN
    STRIP_ASSUME_TAC(homfacts (el 0 cj)) THEN
    STRIP_ASSUME_TAC(homfacts (el 1 cj))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
                 `l0:num`; `p:num`; `q:num`] MLRSQ_BASIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `N:num`; `sp:num->bool`] MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
                 `theta:((complex->complex)->complex->complex)->K`]
    MLRSQ_HECKE_LOCAL_FACTS) THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N * q EXP 2`;
                 `sp:num->bool`;
                 `theta':((complex->complex)->complex->complex)->K`]
    MLRSQ_HECKE_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
     (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    [CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN

  MP_TAC(ISPECL [`O:R ring`; `N * q EXP 2`; `sp:num->bool`]
    MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "app1" o el 10 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 (N * q EXP
     2) (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
     (ring_module (O:R ring))) (cohcarrier_gens (N * q EXP 2) sp)
     (cohcarrier_op_family (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
     (O:R ring))))`; `n':num`; `es':num->(int^2^2->R)->int^2^2->R`;
    `ms':num->((int^2^2->R)->int^2^2->R)->bool`; `i0':num`; `k:K ring`;
    `pik':((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!v. v IN IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0')
     (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
     (O:R ring))))) ==> v IN (group_carrier(FST (cohcarrier_h1 (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
     (O:R ring)))))`
  (LABEL_TAC "sub1") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    USE_THEN "app1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (O:R ring)))))
        ==> v IN (group_carrier(FST (cohcarrier_h1 N
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
          ring))))) /\ es i0 v = v`
  (LABEL_TAC "fix") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `v:int^2^2->R` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ASSUME `ring_mul (cohcarrier_heckedata_op_subalgebra (O:R ring)
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring))) (cohcarrier_gens N sp) (cohcarrier_op_family N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring)))) ((es:num->(int^2^2->R)->int^2^2->R) i0) (es i0) = es i0`) THEN
    DISCH_THEN(MP_TAC o C AP_THM `v:int^2^2->R`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "iso0" (fun th -> MP_TAC(BETA_RULE(MATCH_MP MLRSQ_ISO_FACTS
   (CONJ th (ASSUME
     `group_carrier (subgroup_generated (FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))))
        (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
          (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (ring_module (O:R ring))))))) = IMAGE (es i0) (group_carrier(FST
          (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (ring_module (O:R ring)))))`))))) THEN
  USE_THEN "iso1" (fun th -> MP_TAC(BETA_RULE(MATCH_MP MLRSQ_ISO_FACTS
   (CONJ th (ASSUME
     `group_carrier (subgroup_generated (FST (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (ring_module (O:R ring))))
        (IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0') (group_carrier(FST
          (cohcarrier_h1 (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (ring_module (O:R ring))))))) = IMAGE (es' i0') (group_carrier(FST
          (cohcarrier_h1 (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (ring_module (O:R ring)))))`))))) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,i) ->
    LABEL_TAC s (el i (CONJUNCTS th)))
    ["e1in",0; "e1inj",1; "e1sur",2; "e1lin",3; "e1id",4; "e1div",5]) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,i) ->
    LABEL_TAC s (el i (CONJUNCTS th)))
    ["e0in",0; "e0inj",1; "e0sur",2; "e0lin",3; "e0id",4; "e0div",5]) THEN
  MP_TAC(ISPECL [`O:R ring`; `p:num`; `N:num`; `q:num`] MLRSQ_CARD_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cj))
      ["c2",1; "c3",2; "c4",3; "c5",4] THEN
    LABEL_TAC "c6" (ISPEC `sp:num->bool` (el 5 cj))) THEN
  SUBGOAL_THEN
   `submodule O (FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))),SND (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring
     N))) (ring_module (O:R ring)))) (IMAGE
     ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST (cohcarrier_h1
     N (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))))`
  (LABEL_TAC "crsub") THENL
   [MATCH_MP_TAC MLRSQ_IMAGE_SUBMODULE THEN ASM_SIMP_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
     (ring_module (O:R ring)))))
        ==> (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
          N))) q (ring_module(O:R ring))) v IN IMAGE (es i0)
          (group_carrier(FST (cohcarrier_h1 N
          (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
          ring)))))`
  (LABEL_TAC "tqcr") THENL
   [X_GEN_TAC `v:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "fix" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
     `(v:int^2^2->R) IN IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0)
       (group_carrier(FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring)))))`))) THEN
    SUBGOAL_THEN `(cohcarrier_hecke_t N
      (group_carrier(unit_group(integer_mod_ring N))) q (ring_module(O:R
      ring))) (v:int^2^2->R) IN (group_carrier(FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring)))))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`O:R ring`; `N:num`;
       `(group_carrier(unit_group(integer_mod_ring N)))`; `q:num`;
                     `FST(ring_module (O:R ring))`;
                     `SND(ring_module (O:R ring))`; `v:int^2^2->R`]
        COHCARRIER_HECKE_T_IN_H1) THEN
      REWRITE_TAC[PAIR; CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(cohcarrier_hecke_t N
      (group_carrier(unit_group(integer_mod_ring N))) q (ring_module(O:R
      ring))) (v:int^2^2->R)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`O:R ring`; `N:num`; `sp:num->bool`; `q:num`;
                   `(es:num->(int^2^2->R)->int^2^2->R) i0`]
                     MLRSQ_HECKE_T_COMMUTES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `v:int^2^2->R`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier O ==> (hecke_local_structure (O:R ring)
     (gamma0_hecke_algebra N sp) (k:K ring) pl theta) c IN ring_carrier
     (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring) pl
     theta)) /\
    (!c. c IN ring_carrier O ==> (hecke_local_structure (O:R ring)
      (gamma0_hecke_algebra (N * q EXP 2) sp) (k:K ring) pl theta') c IN
      ring_carrier (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra (N *
      q EXP 2) sp) (k:K ring) pl theta'))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MLRSQ_RING_HOMOMORPHISM_IN THEN EXISTS_TAC `O:R ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp)
        ==> (hecke_local_projection (O:R ring) (gamma0_hecke_algebra N sp)
          (k:K ring) pl theta) (heckerest N (hecke l 2)) IN ring_carrier
          (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K
          ring) pl theta) /\
            (hecke_local_projection (O:R ring) (gamma0_hecke_algebra (N * q
              EXP 2) sp) (k:K ring) pl theta') (heckerest (N * q EXP 2) (hecke
              l 2)) IN
            ring_carrier (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra
              (N * q EXP 2) sp) (k:K ring) pl theta')`
  (LABEL_TAC "prin") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC MLRSQ_RING_HOMOMORPHISM_IN THENL
     [EXISTS_TAC `gamma0_hecke_algebra N sp`;
      EXISTS_TAC `gamma0_hecke_algebra (N * q EXP 2) sp`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [UNDISCH_TAC `!r1. prime r1 /\ r1 divides N ==> r1 IN (sp:num->bool)`;
      UNDISCH_TAC
       `!r1. prime r1 /\ r1 divides N * q EXP 2 ==> r1 IN (sp:num->bool)`]
    THEN DISCH_THEN(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`tb = (cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
     (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))`;
    `cr = IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
      (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring)))))`;
    `cr' = IMAGE ((es':num->(int^2^2->R)->int^2^2->R) i0') (group_carrier(FST
      (cohcarrier_h1 (N * q EXP 2) (group_carrier(unit_group(integer_mod_ring
      (N * q EXP 2)))) (ring_module (O:R ring)))))`;
    `P1 = (period_parabolic_homs (cohcarrier_gamma_h N
      (group_carrier(unit_group(integer_mod_ring N)))) (ring_module (O:R
      ring)))`; `P2 = (period_parabolic_homs (cohcarrier_gamma_h (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))))
      (ring_module (O:R ring)))`;
    `ur = mlrsq_up (O:R ring) N q (ring_module O)`;
    `dn = mlrsq_down (O:R ring) N q (ring_module O)`;
    `Tq = (cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
      N))) q (ring_module(O:R ring)))`;
    `th = (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K
      ring) pl theta)`; `th' = (hecke_local_algebra (O:R ring)
      (gamma0_hecke_algebra (N * q EXP 2) sp) (k:K ring) pl theta')`; `hT =
      (hecke_local_structure (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring)
      pl theta)`; `hT' = (hecke_local_structure (O:R ring)
      (gamma0_hecke_algebra (N * q EXP 2) sp) (k:K ring) pl theta')`;
    `pr = (hecke_local_projection (O:R ring) (gamma0_hecke_algebra N sp) (k:K
      ring) pl theta)`; `pr' = (hecke_local_projection (O:R ring)
      (gamma0_hecke_algebra (N * q EXP 2) sp) (k:K ring) pl theta')`;
    `Mo = FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar)`; `Mo' = FST (cohcarrier_ml_at (O:R ring) (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) sp (k:K
      ring) pl thetabar')`;
    `h1 = (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (ring_module (O:R ring)))`; `h2 = (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) (ring_module
      (O:R ring)))`] THEN

  (* ---- clause 3: jm is adjoint to im ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:mlrsq_xt`; `x:mlrsq_xt`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(jm:mlrsq_xt->mlrsq_xt) y IN group_carrier Mo /\ (im:mlrsq_xt->mlrsq_xt)
       x IN group_carrier Mo'`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:mlrsq_xt->int^2^2->R) x IN cr /\
      (e':mlrsq_xt->int^2^2->R) y IN cr'` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "e0in" MATCH_MP_TAC; USE_THEN "e1in" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:mlrsq_xt->int^2^2->R) x IN P1 /\
      (e':mlrsq_xt->int^2^2->R) y IN P2` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "par0" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]);
        USE_THEN "par1" (MATCH_MP_TAC o REWRITE_RULE[SUBSET])] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(dn:(int^2^2->R)->int^2^2->R) ((e':mlrsq_xt->int^2^2->R) y)
      IN P1` ASSUME_TAC THENL
     [USE_THEN "c2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "b0" (fun th -> SUBST1_TAC(MATCH_MP th (CONJ
      (ASSUME `(jm:mlrsq_xt->mlrsq_xt) y IN group_carrier Mo`)
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`)))) THEN
    USE_THEN "b1" (fun th -> SUBST1_TAC(MATCH_MP th (CONJ
      (ASSUME `(y:mlrsq_xt) IN group_carrier Mo'`)
      (ASSUME `(im:mlrsq_xt->mlrsq_xt) x IN group_carrier Mo'`)))) THEN
    USE_THEN "eq2" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(y:mlrsq_xt) IN group_carrier Mo'`))) THEN
    USE_THEN "eq1" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`))) THEN
    USE_THEN "c3" (fun th -> SUBST1_TAC(SYM(MATCH_MP th (CONJ
      (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN P1`) (ASSUME
        `(e':mlrsq_xt->int^2^2->R) y IN P2`))))) THEN
    USE_THEN "c6" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th
      (ASSUME `(es:num->(int^2^2->R)->int^2^2->R) i0 IN ring_carrier tb`))))
        THEN
    DISCH_THEN(fun th -> SUBST1_TAC(MATCH_MP th (CONJ
      (ASSUME `(dn:(int^2^2->R)->int^2^2->R) ((e':mlrsq_xt->int^2^2->R) y) IN
        P1`) (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN P1`)))) THEN
    USE_THEN "fix" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN cr`)]);
    DISCH_THEN(LABEL_TAC "r3")] THEN
  (* ---- clause 4: im commutes with the T_l ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `x:mlrsq_xt`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l:num = q)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(l IN (sp:num->bool))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "prin" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (CONJ
      (ASSUME `prime l`) (ASSUME `~(l IN (sp:num->bool))`)))) THEN
    SUBGOAL_THEN
     `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt)
       ((pr:((complex->complex)->complex->complex)->mlrsq_th) (heckerest N
       (hecke l 2))) x IN group_carrier Mo /\
      (im:mlrsq_xt->mlrsq_xt) x IN group_carrier Mo' /\
      (eT':mlrsq_th->mlrsq_xt->mlrsq_xt)
        ((pr':((complex->complex)->complex->complex)->mlrsq_th) (heckerest (N
        * q EXP 2) (hecke l 2))) (im x) IN
      group_carrier Mo' /\ (e:mlrsq_xt->int^2^2->R) x IN cr`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[
        MATCH_MP MODULE_SMUL (ASSUME `module th ((Mo:mlrsq_xt
          group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`);
        MATCH_MP MODULE_SMUL (ASSUME `module th' ((Mo':mlrsq_xt
          group),(eT':mlrsq_th->mlrsq_xt->mlrsq_xt))`)];
      ALL_TAC] THEN
    USE_THEN "e1inj" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "eq1" (fun th -> SUBST1_TAC(MATCH_MP th (ASSUME
     `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt)
       ((pr:((complex->complex)->complex->complex)->mlrsq_th) (heckerest N
       (hecke l 2))) x IN group_carrier Mo`))) THEN
    USE_THEN "t0" (fun th -> SUBST1_TAC(MATCH_MP th (CONJ
      (ASSUME `prime l`) (CONJ (ASSUME `~(l IN (sp:num->bool))`)
        (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`))))) THEN
    USE_THEN "t1" (fun th -> SUBST1_TAC(MATCH_MP th (CONJ
      (ASSUME `prime l`) (CONJ (ASSUME `~(l IN (sp:num->bool))`)
        (ASSUME `(im:mlrsq_xt->mlrsq_xt) x IN group_carrier Mo'`))))) THEN
    USE_THEN "eq1" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`))) THEN
    USE_THEN "c5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "fix" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN cr`)]);
    DISCH_THEN(LABEL_TAC "r4")] THEN

  (* ---- clause 5: jm o im on the corner ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:mlrsq_xt` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(im:mlrsq_xt->mlrsq_xt) x IN group_carrier Mo' /\
      (e:mlrsq_xt->int^2^2->R) x IN cr`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "fix" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN cr`))) THEN
    USE_THEN "eq2" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(im:mlrsq_xt->mlrsq_xt) x IN group_carrier Mo'`))) THEN
    USE_THEN "eq1" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`))) THEN
    USE_THEN "c4" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(e:mlrsq_xt->int^2^2->R) x IN group_carrier (FST
        (h1:(int^2^2->R)group#(R->(int^2^2->R)->int^2^2->R)))`))) THEN
    USE_THEN "fix" (fun th -> MATCH_MP_TAC(MATCH_MP (MESON[]
     `(!v:A. v IN s ==> P v /\ f v = v) ==> !z. z IN s ==> f z = z`)
     th)) THEN
    USE_THEN "crsub" (fun th ->
      STRIP_ASSUME_TAC(REWRITE_RULE[submodule] th)) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    SIMP_TAC[RING_SUB; RING_OF_NUM; RING_1] THEN
    MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_POW; RING_ADD; RING_OF_NUM; RING_1];
      USE_THEN "tqcr" MATCH_MP_TAC THEN USE_THEN "tqcr" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "r5")] THEN
  (* ---- clause 6: jm o im = eT dl for an element tq acting as T_q ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `tq:mlrsq_th` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tqe")) THEN
    X_GEN_TAC `x:mlrsq_xt` THEN DISCH_TAC THEN
    ABBREV_TAC `ca = ring_sub (O:R ring) (ring_of_num O q) (ring_1 O)` THEN
    ABBREV_TAC
     `cb = ring_pow (O:R ring) (ring_add O (ring_of_num O q) (ring_1 O))
                    2` THEN
    SUBGOAL_THEN `(ca:R) IN ring_carrier O /\ (cb:R) IN ring_carrier O`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["ca"; "cb"] THEN
      SIMP_TAC[RING_SUB; RING_POW; RING_ADD; RING_OF_NUM; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `(hT:R->mlrsq_th) ca IN ring_carrier th /\ hT cb IN
      ring_carrier th`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(ASSUME
       `!c. c IN ring_carrier O ==> (hT:R->mlrsq_th) c IN ring_carrier th`)
         THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt) tq x IN group_carrier Mo /\
      eT tq (eT tq x) IN group_carrier Mo /\
      eT ((hT:R->mlrsq_th) cb) x IN group_carrier Mo /\
      (jm:mlrsq_xt->mlrsq_xt) ((im:mlrsq_xt->mlrsq_xt) x) IN group_carrier Mo`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[
        MATCH_MP MODULE_SMUL (ASSUME `module th ((Mo:mlrsq_xt
          group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div Mo ((eT:mlrsq_th->mlrsq_xt->mlrsq_xt) ((hT:R->mlrsq_th) cb) x)
       (eT tq (eT tq x)) IN
      group_carrier Mo`
    ASSUME_TAC THENL [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
    SUBGOAL_THEN
     `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt) (ring_mul th ((hT:R->mlrsq_th) ca)
               (ring_sub th (hT cb) (ring_mul th tq tq))) x =
      eT (hT ca) (group_div Mo (eT (hT cb) x) (eT tq (eT tq x)))`
    SUBST1_TAC THENL
     [SIMP_TAC[RING_MUL; RING_SUB; ASSUME `(tq:mlrsq_th) IN ring_carrier th`;
        ASSUME `(hT:R->mlrsq_th) ca IN ring_carrier th`;
        ASSUME `(hT:R->mlrsq_th) cb IN ring_carrier th`;
        ASSUME `(x:mlrsq_xt) IN group_carrier Mo`;
        MATCH_MP MODULE_MUL_SMUL (ASSUME `module th ((Mo:mlrsq_xt
          group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`);
        MATCH_MP MODULE_SUB_SMUL (ASSUME `module th ((Mo:mlrsq_xt
          group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`)];
      ALL_TAC] THEN
    USE_THEN "e0inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL
        (ASSUME `module th ((Mo:mlrsq_xt
          group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "r5" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`))) THEN
    USE_THEN "e0lin" (fun lin -> USE_THEN "e0div" (fun dv ->
     USE_THEN "tqe" (fun tqe -> REWRITE_TAC[
      MATCH_MP lin (CONJ (ASSUME `(ca:R) IN ring_carrier O`) (ASSUME
       `group_div Mo ((eT:mlrsq_th->mlrsq_xt->mlrsq_xt) ((hT:R->mlrsq_th) cb)
         x) (eT tq (eT tq x)) IN
        group_carrier Mo`));
      MATCH_MP lin (CONJ (ASSUME `(cb:R) IN ring_carrier O`)
        (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`));
      MATCH_MP dv (CONJ
        (ASSUME `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt) ((hT:R->mlrsq_th) cb) x IN
          group_carrier Mo`)
        (ASSUME `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt) tq (eT tq x) IN
          group_carrier Mo`));
      MATCH_MP tqe (ASSUME `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt) tq x IN
        group_carrier Mo`);
      MATCH_MP tqe (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`)])));
    DISCH_THEN(LABEL_TAC "r6")] THEN

  (* ---- clause 7: im is saturated at a generator of the maximal ideal ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w:R`; `x:mlrsq_xt`; `y:mlrsq_xt`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(e:mlrsq_xt->int^2^2->R) x IN cr /\
      (e':mlrsq_xt->int^2^2->R) y IN cr'` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "sub1" (fun th -> ASSUME_TAC(MATCH_MP th
      (ASSUME `(e':mlrsq_xt->int^2^2->R) y IN cr'`))) THEN
    SUBGOAL_THEN `(ur:(int^2^2->R)->int^2^2->R) ((e:mlrsq_xt->int^2^2->R) x) =
      SND (h2:(int^2^2->R)group#(R->(int^2^2->R)->int^2^2->R)) w
      ((e':mlrsq_xt->int^2^2->R) y)`
    ASSUME_TAC THENL
     [USE_THEN "eq1" (fun th -> SUBST1_TAC(SYM(MATCH_MP th
        (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`)))) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "e1lin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
      `thetabar:num+int->K`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
      `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
      `pik:((int^2^2->R)->int^2^2->R)->K`; `l0:num`; `q:num`; `w:R`;
      `(e:mlrsq_xt->int^2^2->R) x`; `(e':mlrsq_xt->int^2^2->R) y`]
        MLRSQ_UP_SATURATED_CORNER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v1:int^2^2->R` STRIP_ASSUME_TAC) THEN
    USE_THEN "e0sur" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(v1:int^2^2->R) IN cr`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:mlrsq_xt` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x1:mlrsq_xt` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "e0inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME `module th ((Mo:mlrsq_xt
      group),(eT:mlrsq_th->mlrsq_xt->mlrsq_xt))`)];
    DISCH_THEN(LABEL_TAC "r7")] THEN
  (* ---- clause 8: im is injective ---- *)
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:mlrsq_xt` THEN STRIP_TAC THEN
    USE_THEN "e0inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
    USE_THEN "e0id" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
      `thetabar:num+int->K`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
      `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
      `pik:((int^2^2->R)->int^2^2->R)->K`; `l0:num`; `q:num`;
        `(e:mlrsq_xt->int^2^2->R) x`]
     MLRSQ_UP_INJECTIVE_CORNER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "e0in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "eq1" (fun th -> SUBST1_TAC(SYM(MATCH_MP th
      (ASSUME `(x:mlrsq_xt) IN group_carrier Mo`)))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "r8")] THEN

  (* ---- clause 9: the eigenspaces of two compatible points ---- *)
  MAP_EVERY X_GEN_TAC [`piT:mlrsq_th->R`; `piT':mlrsq_th->R`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS th) THEN
    LABEL_TAC "pts" (el 4 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`]
    DVR_RESIDUE_MAP_UNIFORMIZER_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:R` (fun th ->
    MAP_EVERY ASSUME_TAC [el 0 (CONJUNCTS th); el 3 (CONJUNCTS th)])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
  MP_TAC(ISPECL
   [`O:R ring`; `(th:mlrsq_th ring)`; `(hT:R->mlrsq_th)`; `(Mo:mlrsq_xt
     group)`; `(eT:mlrsq_th->mlrsq_xt->mlrsq_xt)`; `(th':mlrsq_th ring)`;
    `(hT':R->mlrsq_th)`; `(Mo':mlrsq_xt group)`;
      `(eT':mlrsq_th->mlrsq_xt->mlrsq_xt)`; `(im:mlrsq_xt->mlrsq_xt)`;
      `piT:mlrsq_th->R`;
    `piT':mlrsq_th->R`; `w:R`;
    `IMAGE (pr':((complex->complex)->complex->complex)->mlrsq_th)
       {heckerest (N * q EXP 2) (hecke l 2) | l |
        prime l /\ ~(l IN (sp:num->bool))}`;
    `\a:mlrsq_th.
        (pr:((complex->complex)->complex->complex)->mlrsq_th) (heckerest N
          (hecke
          (@l. prime l /\ ~(l IN (sp:num->bool)) /\
               a = (pr':((complex->complex)->complex->complex)->mlrsq_th)
                 (heckerest (N * q EXP 2) (hecke l 2))) 2))`]
   MLRSQ_EIGENSPACE_IMAGE) THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:mlrsq_xt`; `x:mlrsq_xt`] THEN STRIP_TAC THEN
    USE_THEN "r7" MATCH_MP_TAC THEN EXISTS_TAC `x:mlrsq_xt` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ABBREV_TAC
   `m = @l'. prime l' /\ ~(l' IN (sp:num->bool)) /\
             (pr':((complex->complex)->complex->complex)->mlrsq_th) (heckerest
               (N * q EXP 2) (hecke l 2)) =
             pr' (heckerest (N * q EXP 2) (hecke l' 2))` THEN
  SUBGOAL_THEN
   `prime m /\ ~(m IN (sp:num->bool)) /\
    (pr':((complex->complex)->complex->complex)->mlrsq_th) (heckerest (N * q
      EXP 2) (hecke l 2)) =
    pr' (heckerest (N * q EXP 2) (hecke m 2))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "prin" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (CONJ
    (ASSUME `prime m`) (ASSUME `~(m IN (sp:num->bool))`)))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "pts" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "r4" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A character chi of the operator algebra that takes the value alg c at     *)
(* the scalars and th g at the generators takes the value poly_extend        *)
(* (r,k) alg th p at the operator of the polynomial p.                       *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_OP_ALG_HOM_CHARACTER = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) (gens:G->bool) (op:G->B->B)
    (k:K ring) alg th chi.
     module r (W,e) /\
     (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
     (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                 ==> op gn (op gn' x) = op gn' (op gn x)) /\
     ring_homomorphism (r,k) alg /\
     (!gn. gn IN gens ==> th gn IN ring_carrier k) /\
     ring_homomorphism
       (cohcarrier_heckedata_op_subalgebra r (W,e) gens op,k) chi /\
     (!c. c IN ring_carrier r
          ==> chi (RESTRICTION (group_carrier W) (e c)) = alg c) /\
     (!gn. gn IN gens
           ==> chi (RESTRICTION (group_carrier W) (op gn)) = th gn)
     ==> !p. p IN ring_carrier (poly_ring r gens)
             ==> cohcarrier_heckedata_op_alg_hom r (W,e) gens op p IN
                 ring_carrier
                  (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
                 chi (cohcarrier_heckedata_op_alg_hom r (W,e) gens op p) =
                 poly_extend (r,k) alg th p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `gens:G->bool`;
                 `op:G->B->B`] COHCARRIER_HECKEDATA_OP_SUBALGEBRA) THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `gens:G->bool`;
                 `op:G->B->B`] COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `oa = cohcarrier_heckedata_op_alg_hom (r:R ring)
                    (W:B group,e:R->B->B) (gens:G->bool) (op:G->B->B)` THEN
  ABBREV_TAC `tb = cohcarrier_heckedata_op_subalgebra (r:R ring)
                    (W:B group,e:R->B->B) (gens:G->bool) (op:G->B->B)` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier (poly_ring r gens)
        ==> (oa:((G->num)->R)->B->B) p IN ring_carrier tb`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (r:R ring) (gens:G->bool),k:K ring)
      (poly_extend (r,k) alg th)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (module_bicommutant_family r (W,e) (IMAGE (op:G->B->B) gens)) =
    ring_add (tb:(B->B)ring) /\
    ring_mul (module_bicommutant_family (r:R ring) (W:B group,e:R->B->B)
               (IMAGE op (gens:G->bool))) =
    ring_mul tb`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tb" THEN
    REWRITE_TAC[cohcarrier_heckedata_op_subalgebra; SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier (poly_ring r gens)
        ==> (chi:(B->B)->K) ((oa:((G->num)->R)->B->B) p) =
            poly_extend (r,k) alg th p`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`x:(G->num)->R`; `y:(G->num)->R`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC(map (fun (l,t) -> MATCH_MP l (ASSUME t))
   (allpairs (fun l t -> l,t)
     [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL]
     [`ring_homomorphism
        (poly_ring (r:R ring) (gens:G->bool),
         module_bicommutant_family r (W:B group,e:R->B->B) (IMAGE op gens))
        (oa:((G->num)->R)->B->B)`;
      `ring_homomorphism (tb:(B->B)ring,k:K ring) chi`;
      `ring_homomorphism (poly_ring (r:R ring) (gens:G->bool),k:K ring)
         (poly_extend (r,k) alg th)`])));;

(* ------------------------------------------------------------------------- *)
(* THE LOCALIZED MODULE OF THE LEVEL N q^2 IS NOT ZERO (MLRSQ_MODULAR_LEVEL_ *)
(* SQ). The raising combination is injective on the corner of the level N    *)
(* (not zero, as Mo is not zero), so the level N q^2 has a splitting with a  *)
(* corner of character thetabar' (COHCARRIER_IDEMPOTENT_SPLITTING_CORNER_    *)
(* LEVEL_MUL_SQ_PRIME) that contains a nonzero class; a polynomial outside   *)
(* the kernel of thetabar' acts on that corner as an operator outside the    *)
(* maximal ideal (POLY_EXTEND_UNIQUE), hence injectively (MLRSQ_CORNER_      *)
(* DIVIDES at w = 0); so the class is not zero in the localization           *)
(* (MODULE_FRACTIONATE_EQ_0).                                                *)
(* ------------------------------------------------------------------------- *)

let MLRSQ_CORNER_FRACTIONATE = prove
 (`!(O:R ring) (k:K ring) (pl:R->K) L (sp:num->bool) (thetabar:num+int->K)
    n es ms i0 pik x.
     ~(L = 0) /\ residue_map (O,k) pl /\
     (!i. i IN cohcarrier_gens L sp ==> thetabar i IN ring_carrier k) /\
     ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
       (cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
       (ring_module O)) (cohcarrier_gens L sp) (cohcarrier_op_family L
       (group_carrier(unit_group(integer_mod_ring L))) (ring_module O))) n es
       ms /\ i0 < n /\
     ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra
       O (cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
       (ring_module O)) (cohcarrier_gens L sp) (cohcarrier_op_family L
       (group_carrier(unit_group(integer_mod_ring L))) (ring_module O))) (es
       i0),k) pik /\
     (!c. c IN ring_carrier O
          ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O
            (cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
            (ring_module O)) (cohcarrier_gens L sp) (cohcarrier_op_family L
            (group_carrier(unit_group(integer_mod_ring L))) (ring_module O)))
            (es i0)
                    (RESTRICTION (group_carrier(FST(cohcarrier_h1 L
                      (group_carrier(unit_group(integer_mod_ring L)))
                      (ring_module O)))) ((SND(cohcarrier_h1 L
                      (group_carrier(unit_group(integer_mod_ring L)))
                      (ring_module O))) c))) = pl c) /\
     (!gn. gn IN cohcarrier_gens L sp
           ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O
             (cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
             (ring_module O)) (cohcarrier_gens L sp) (cohcarrier_op_family L
             (group_carrier(unit_group(integer_mod_ring L))) (ring_module O)))
             (es i0)
                     (RESTRICTION (group_carrier(FST(cohcarrier_h1 L
                       (group_carrier(unit_group(integer_mod_ring L)))
                       (ring_module O)))) ((cohcarrier_op_family L
                       (group_carrier(unit_group(integer_mod_ring L)))
                       (ring_module O)) gn))) = thetabar gn) /\
     x IN IMAGE (es i0) (group_carrier(FST(cohcarrier_h1 L
       (group_carrier(unit_group(integer_mod_ring L))) (ring_module O)))) /\
       ~(x = group_id (FST(cohcarrier_h1 L
       (group_carrier(unit_group(integer_mod_ring L))) (ring_module O))))
     ==> ia_modular_level O L sp k pl thetabar`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    STRIP_ASSUME_TAC th THEN
    LABEL_TAC "pc" (el 6 cj) THEN LABEL_TAC "pg" (el 7 cj)) THEN
  SUBGOAL_THEN
   `field (k:K ring) /\ ring_homomorphism (O:R ring,k) pl /\
    (!y. y IN ring_carrier k ==> ?c. c IN ring_carrier O /\ (pl:R->K) c = y)`
  (fun th -> STRIP_ASSUME_TAC th THEN
             LABEL_TAC "sur" (CONJUNCT2(CONJUNCT2 th))) THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[RESIDUE_MAP_FIELD]; ALL_TAC] THEN
    UNDISCH_TAC `residue_map (O:R ring,k:K ring) pl` THEN
    REWRITE_TAC[residue_map; ring_epimorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:R ring`; `L:num`; `sp:num->bool`] MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    STRIP_ASSUME_TAC th THEN LABEL_TAC "app" (el 10 cj) THEN
    ASSUME_TAC(MATCH_MP MODULE_0_SMUL
      (GEN_REWRITE_RULE RAND_CONV [GSYM PAIR] (el 0 cj)))) THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R ring)))
     (cohcarrier_gens L sp) (cohcarrier_op_family L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
     ring))))`; `(es:num->(int^2^2->R)->int^2^2->R) i0`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_CHARACTER) THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R ring)))
     (cohcarrier_gens L sp) (cohcarrier_op_family L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
     ring))))`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R ring)))
     (cohcarrier_gens L sp) (cohcarrier_op_family L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
     ring))))`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`]
   MLRCOMB_SPLITTING_MAXIMAL_EQ_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    USE_THEN "sur" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(y:K) IN ring_carrier k`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:R` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION (group_carrier(FST(cohcarrier_h1 L
      (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
      ring))))) ((SND(cohcarrier_h1 L
      (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
      ring)))) (c:R))` THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0)
     (group_carrier(FST(cohcarrier_h1 L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R ring)))))
        ==> v IN (group_carrier(FST(cohcarrier_h1 L
          (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
          ring)))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    USE_THEN "app" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`O:R ring`; `(FST(cohcarrier_h1 L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
     ring))))`; `(SND(cohcarrier_h1 L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
     ring))))`;
    `cohcarrier_gens L (sp:num->bool)`; `(cohcarrier_op_family L
      (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
      ring)))`; `k:K ring`;
    `pl:R->K`; `thetabar:num+int->K`;
    `\b. (pik:((int^2^2->R)->int^2^2->R)->K)
         (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 L
           (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
           ring))) (cohcarrier_gens L sp) (cohcarrier_op_family L
           (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
           ring))))
            ((es:num->(int^2^2->R)->int^2^2->R) i0) b)`]
   MLRSQ_OP_ALG_HOM_CHARACTER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "oach") THEN
  MP_TAC(REWRITE_RULE[cohcarrier_heckedata_module; PAIR] (ISPECL
   [`O:R ring`; `(FST(cohcarrier_h1 L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
     ring))))`; `(SND(cohcarrier_h1 L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
     ring))))`;
    `cohcarrier_gens L (sp:num->bool)`; `(cohcarrier_op_family L
      (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
      ring)))`]
   MODULE_COHCARRIER_HECKEDATA_MODULE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

  SUBGOAL_THEN
   `ring_multsys (poly_ring (O:R ring) (cohcarrier_gens L (sp:num->bool)))
     (ring_carrier (poly_ring O (cohcarrier_gens L sp)) DIFF
      cohcarrier_heckedata_mtheta O (cohcarrier_gens L sp) (k:K ring) pl
        thetabar)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ia_modular_level; cohcarrier_ml_at; cohcarrier_heckedata_ml;
              cohcarrier_heckedata_module] THEN
  REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (O:R ring) (cohcarrier_gens L (sp:num->bool))`;
    `ring_carrier (poly_ring (O:R ring) (cohcarrier_gens L (sp:num->bool)))
     DIFF cohcarrier_heckedata_mtheta O (cohcarrier_gens L sp) (k:K ring) pl
            thetabar`;
    `((FST(cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
      (ring_module(O:R ring)))),
      cohcarrier_heckedata_op_alg_hom (O:R ring) (cohcarrier_h1 L
        (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
        ring)))
        (cohcarrier_gens L (sp:num->bool)) (cohcarrier_op_family L
          (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
          ring))))`;
    `x:int^2^2->R`] MODULE_FRACTIONATE_EQ_0) THEN
  MP_TAC(ISPECL
   [`poly_ring (O:R ring) (cohcarrier_gens L (sp:num->bool))`;
    `ring_carrier (poly_ring (O:R ring) (cohcarrier_gens L (sp:num->bool)))
     DIFF cohcarrier_heckedata_mtheta O (cohcarrier_gens L sp) (k:K ring) pl
            thetabar`;
    `((FST(cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
      (ring_module(O:R ring)))),
      cohcarrier_heckedata_op_alg_hom (O:R ring) (cohcarrier_h1 L
        (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
        ring)))
        (cohcarrier_gens L (sp:num->bool)) (cohcarrier_op_family L
          (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
          ring))))`;
    `x:int^2^2->R`] MODULE_FRACTIONATE_IN_CARRIER) THEN
  ASM_SIMP_TAC[FST; SND; IN_SING] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(num+int->num)->R` MP_TAC) THEN
  REWRITE_TAC[IN_DIFF; cohcarrier_heckedata_mtheta; ring_kernel;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  USE_THEN "oach" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
   `(t:(num+int->num)->R) IN
    ring_carrier (poly_ring (O:R ring) (cohcarrier_gens L sp))`))) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`O:R ring`; `(FST(cohcarrier_h1 L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
     ring))))`; `(SND(cohcarrier_h1 L
     (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
     ring))))`;
    `cohcarrier_gens L (sp:num->bool)`; `(cohcarrier_op_family L
      (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
      ring)))`; `n:num`;
    `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
    `cohcarrier_heckedata_op_alg_hom (O:R ring) (cohcarrier_h1 L
      (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R ring)))
       (cohcarrier_gens L (sp:num->bool)) (cohcarrier_op_family L
         (group_carrier(unit_group(integer_mod_ring L))) (ring_module(O:R
         ring)))
       (t:(num+int->num)->R)`;
    `ring_0 (O:R ring)`; `x:int^2^2->R`; `x:int^2^2->R`]
   MLRSQ_CORNER_DIVIDES)) THEN
  ASM_SIMP_TAC[RING_0] THEN REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `~((t:(num+int->num)->R) IN
        ring_carrier (poly_ring (O:R ring) (cohcarrier_gens L sp)) /\
        poly_extend (O,k:K ring) pl thetabar t = ring_0 k)` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `x1:int^2^2->R`
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[]]);;

let MLRSQ_MODULAR_LEVEL_SQ = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
    (theta:((complex->complex)->complex->complex)->K)
    (thetabar:num+int->K) l0 p q
    (thetabar':num+int->K) eT bT n es ms i0 pik e.
~(N = 0) /\ (!r1. prime r1 /\ r1 divides N ==> r1 IN sp) /\
DVR O /\ ring_char O = 0 /\ residue_map (O,k) pl /\
adically_complete O (ring_kernel (O,k) pl) /\
ring_homomorphism ((gamma0_hecke_algebra N sp),k) theta /\
(!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
(!l. prime l /\ ~(l IN sp)
     ==> theta(heckerest N (hecke l 2)) = thetabar(INL l)) /\
prime l0 /\ ~(l0 IN sp) /\
(!t. (t * t) divides N ==> (l0 == 1) (mod t)) /\
~(thetabar(INL l0) = ring_of_num k (l0 + 1)) /\
ia_modular_level O N sp k pl thetabar /\
prime p /\ ~(p = 2) /\ ~ring_unit O (ring_of_num O p) /\
prime q /\ ~(q divides N) /\ q IN sp /\ ~(q = p) /\
(!i. i IN cohcarrier_gens (N * q EXP 2) sp
     ==> thetabar' i IN ring_carrier k) /\
(!l. prime l /\ ~(l IN sp) ==> thetabar'(INL l) = thetabar(INL l)) /\
(!l. prime l /\ l divides N ==> thetabar'(INL l) = thetabar(INL l)) /\
thetabar'(INL q) = ring_0 k /\
(!d. d IN (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))) ==>
  thetabar'(INR d) = ring_1 k) /\
(!t. (t * t) divides N * q EXP 2 ==> (l0 == 1) (mod t)) /\
    module (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta) (FST
      (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp
      k pl thetabar),eT) /\
(?s. FINITE s /\ module_basis O (FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
  (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) x)) s) /\
(!c x. c IN ring_carrier O /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> eT ((hecke_local_structure O (gamma0_hecke_algebra N sp) k pl
         theta) c) x = SND (cohcarrier_ml_at O N
         (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
         ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_const O c)) x) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
         theta) (heckerest N (hecke l 2))) x =
           SND (cohcarrier_ml_at O N
             (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
             ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O (INL
             l))) x) /\
ihara_idempotent_splitting (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
  (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) n es ms /\
i0 < n /\
ring_homomorphism (ihara_corner_ring (cohcarrier_heckedata_op_subalgebra O
  (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
  (ring_module O)) (cohcarrier_gens N sp) (cohcarrier_op_family N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es i0),k)
  pik /\
(!c. c IN ring_carrier O
     ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
       (cohcarrier_gens N sp) (cohcarrier_op_family N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
       i0)
               (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                 O)))) (SND (cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                 O)) c))) = pl c) /\
(!gn. gn IN cohcarrier_gens N sp
      ==> pik (ring_mul (cohcarrier_heckedata_op_subalgebra O (cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))
        (cohcarrier_gens N sp) (cohcarrier_op_family N
        (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (es
        i0)
                (RESTRICTION (group_carrier(FST (cohcarrier_h1 N
                  (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                  O)))) ((cohcarrier_op_family N
                  (group_carrier(unit_group(integer_mod_ring N))) (ring_module
                  O)) gn))) = thetabar gn) /\
IMAGE (es i0) (group_carrier(FST (cohcarrier_h1 N
  (group_carrier(unit_group(integer_mod_ring N))) (ring_module O)))) SUBSET
  (period_parabolic_homs (cohcarrier_gamma_h N
  (group_carrier(unit_group(integer_mod_ring N)))) (ring_module O)) /\
module_isomorphism O
 ((FST (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N)))
   sp k pl thetabar),(\c x. eT (hecke_local_structure O (gamma0_hecke_algebra
   N sp) k pl theta c) x)),
  (subgroup_generated (FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))) (IMAGE
    (es i0) (group_carrier(FST (cohcarrier_h1 N
    (group_carrier(unit_group(integer_mod_ring N))) (ring_module O))))),SND
    (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
    (ring_module O)))) e /\
(!gn x. gn IN cohcarrier_gens N sp /\ x IN (group_carrier(FST
  (cohcarrier_ml_at O N (group_carrier(unit_group(integer_mod_ring N))) sp k
  pl thetabar)))
        ==> e (SND (cohcarrier_ml_at O N
          (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)
          ((cohcarrier_ml_at_frac O N sp k pl thetabar) (poly_var O gn)) x) =
          (cohcarrier_op_family N (group_carrier(unit_group(integer_mod_ring
          N))) (ring_module O)) gn (e x)) /\
(!l x. prime l /\ ~(l IN sp) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> e (eT ((hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
         theta) (heckerest N (hecke l 2))) x) =
           cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring
             N))) l (ring_module O) (e x)) /\
(!x y. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
  (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
       ==> bT x y = cusp_form_bfam0 O N (e x) (e y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
       x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
       c) x)),ring_module O) (bT x)) /\
(!y. y IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
     ==> module_homomorphism O ((FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c
       x. eT (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta
       c) x)),ring_module O) (\x. bT x y)) /\
(!a x y. a IN ring_carrier (hecke_local_algebra O (gamma0_hecke_algebra N sp)
  k pl theta) /\ x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ y IN
  (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)))
         ==> bT (eT a x) y = bT x (eT a y)) /\
(!x. x IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\ (!y.
  y IN (group_carrier(FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==> bT x
  y = ring_0 O)
     ==> x = group_id (FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
(!h. module_homomorphism O ((FST (cohcarrier_ml_at O N
  (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar),(\c x. eT
  (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c)
  x)),ring_module O) h
     ==> ?x. x IN (group_carrier(FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) /\
       !y. y IN (group_carrier(FST (cohcarrier_ml_at O N
       (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar))) ==>
       bT x y = h y)
    ==> ia_modular_level O (N * q EXP 2) sp k pl thetabar'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC cj THEN LABEL_TAC "iso0" (el 37 cj)) THEN
  MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
                 `l0:num`; `p:num`; `q:num`] MLRSQ_BASIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:R ring`; `N:num`; `sp:num->bool`] MLRSQ_LEVEL_FACTS) THEN
  MP_TAC(ISPECL [`O:R ring`; `N * q EXP 2`; `sp:num->bool`]
    MLRSQ_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(cohcarrier_heckedata_op_subalgebra (O:R ring) (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring)))
     (cohcarrier_gens N sp) (cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->R)->int^2^2->R)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R ring))))
      (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
        (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
        (ring_module (O:R ring))))))) = IMAGE (es i0) (group_carrier(FST
        (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
        (ring_module (O:R ring)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC(ISPEC `O:R ring` SUBMODULE_IMP_SUBGROUP) THEN
    EXISTS_TAC `SND (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring)))` THEN
    MATCH_MP_TAC MLRSQ_IMAGE_SUBMODULE THEN ASM_SIMP_TAC[PAIR];
    ALL_TAC] THEN
  USE_THEN "iso0" (fun th -> MP_TAC(BETA_RULE(MATCH_MP MLRSQ_ISO_FACTS
   (CONJ th (ASSUME
     `group_carrier (subgroup_generated (FST (cohcarrier_h1 N
       (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
       ring))))
        (IMAGE ((es:num->(int^2^2->R)->int^2^2->R) i0) (group_carrier(FST
          (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (ring_module (O:R ring))))))) = IMAGE (es i0) (group_carrier(FST
          (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
          (ring_module (O:R ring)))))`))))) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,i) ->
    LABEL_TAC s (el i (CONJUNCTS th))) ["e0in",0; "e0inj",1; "e0id",4]) THEN
  SUBGOAL_THEN
   `?x. x IN (group_carrier(FST (cohcarrier_ml_at (O:R ring) N
     (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
     thetabar))) /\ ~(x = group_id (FST (cohcarrier_ml_at (O:R ring) N
     (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
     thetabar)))`
  (X_CHOOSE_THEN `x:mlrsq_xt` STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC `ia_modular_level (O:R ring) N sp (k:K ring) pl thetabar` THEN
    REWRITE_TAC[ia_modular_level] THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
    DISCH_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_SING] THEN X_GEN_TAC `y:mlrsq_xt` THEN EQ_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:mlrsq_xt->int^2^2->R) x IN IMAGE ((es:num->(int^2^2->R)->int^2^2->R)
     i0) (group_carrier(FST (cohcarrier_h1 N
     (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
     ring))))) /\
    ~(e x = group_id (FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring)))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "e0in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "e0id" (SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((x:mlrsq_xt) = group_id (FST (cohcarrier_ml_at (O:R ring) N
      (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
      thetabar)))` THEN REWRITE_TAC[] THEN
    USE_THEN "e0inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN

  MP_TAC(ISPECL
   [`O:R ring`; `ring_kernel (O:R ring,k:K ring) pl`; `k:K ring`; `pl:R->K`;
    `N:num`; `q:num`; `sp:num->bool`; `thetabar:num+int->K`;
    `thetabar':num+int->K`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
    `pik:((int^2^2->R)->int^2^2->R)->K`]
   COHCARRIER_IDEMPOTENT_SPLITTING_CORNER_LEVEL_MUL_SQ_PRIME) THEN
  REWRITE_TAC[GSYM mlrsq_up] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `v:int^2^2->R` THEN STRIP_TAC THEN
    MATCH_MP_TAC MLRSQ_UP_INJECTIVE_CORNER THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `pl:R->K`; `sp:num->bool`; `thetabar:num+int->K`; `n:num`;
      `es:num->(int^2^2->R)->int^2^2->R`;
      `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
      `pik:((int^2^2->R)->int^2^2->R)->K`; `l0:num`; `q:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n':num` (X_CHOOSE_THEN
    `es':num->(int^2^2->R)->int^2^2->R` (X_CHOOSE_THEN
    `ms':num->((int^2^2->R)->int^2^2->R)->bool` (X_CHOOSE_THEN `i0':num`
    (X_CHOOSE_THEN `pik':((int^2^2->R)->int^2^2->R)->K`
      STRIP_ASSUME_TAC))))) THEN
  MATCH_MP_TAC MLRSQ_CORNER_FRACTIONATE THEN
  MAP_EVERY EXISTS_TAC
   [`n':num`; `es':num->(int^2^2->R)->int^2^2->R`;
    `ms':num->((int^2^2->R)->int^2^2->R)->bool`; `i0':num`;
    `pik':((int^2^2->R)->int^2^2->R)->K`;
    `mlrsq_up (O:R ring) N q (ring_module O) ((e:mlrsq_xt->int^2^2->R) x)`]
      THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLRSQ_CARD_TWO THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `pl:R->K`; `sp:num->bool`; `thetabar:num+int->K`;
      `thetabar':num+int->K`; `n:num`;
      `es:num->(int^2^2->R)->int^2^2->R`;
      `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
      `pik:((int^2^2->R)->int^2^2->R)->K`; `n':num`;
      `ms':num->((int^2^2->R)->int^2^2->R)->bool`;
      `pik':((int^2^2->R)->int^2^2->R)->K`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN
    UNDISCH_TAC `~((e:mlrsq_xt->int^2^2->R) x = group_id (FST (cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N))) (ring_module (O:R
      ring)))))` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MLRSQ_UP_INJECTIVE_CORNER THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `pl:R->K`; `sp:num->bool`; `thetabar:num+int->K`; `n:num`;
      `es:num->(int^2^2->R)->int^2^2->R`;
      `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
      `pik:((int^2^2->R)->int^2^2->R)->K`; `l0:num`; `q:num`] THEN
    ASM_REWRITE_TAC[]]);;


remove_type_abbrev "mlrsq_xt";;
remove_type_abbrev "mlrsq_th";;
the_interface := ml_aut_rungsq_saved_interface;;
type_invention_error := ml_aut_rungsq_saved_tie;;
