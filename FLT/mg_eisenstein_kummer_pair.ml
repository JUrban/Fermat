(* ========================================================================= *)
(* THE KUMMER PAIR OF A GOOD RATIONAL CLASS IN THE EISENSTEIN PART OF J_0(p).*)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, J = jzero k h p, p and q  *)
(* primes, q other than p, n = q EXP m, W the Eisenstein part of J[n] away   *)
(* from {p,q} (FLT/mg_eisenstein_part.ml), (vp,mp) a place of k over p       *)
(* and (vq,mq) one over q, and x a rational class in the Eisenstein part     *)
(* modulo n-th powers that is divisible among the classes fixed by the       *)
(* inertia group at (vp,mp). JZERO_EISENSTEIN_KUMMER_PAIR gives rational     *)
(* classes y, w with x / y = w^n, a class z with z^n = y, and the pair       *)
(* (dz, 1), dz the coboundary a |-> a z / z, in the pairs of the count       *)
(* (FLT/mg_selmer_pair.ml): dz is a cocycle with values in W, trivial        *)
(* on the inertia groups away from p and q and on the one at (vp,mp), with   *)
(* values among the inertia displacements at (vq,mq), flat at q, and with    *)
(* divisible values on the decomposition group at mp.                        *)
(* Proof: z1 a divisible n-th root of x (X0GOOD_ROOTS, iterated), a the      *)
(* projector of JZERO_EISENSTEIN_PROJECTOR for the length that x has,        *)
(* y = a x, z = a z1: a z / z = a (a z1 / z1) for every automorphism a of k, *)
(* and a z1 / z1 is killed by n.                                             *)
(* It uses two theorems: the triviality of the displacements of q-power      *)
(* order by the inertia groups at the primes other than p and q              *)
(* (X0_DOOR_UNRAMIFIED, used at z), and the flatness of the Kummer extension *)
(* of J[n] by a rational class (JZERO_KUMMER_FLAT_GALOIS_MODULE of           *)
(* FLT/mg_acl_kummer.ml, used at y, z; JZERO_KUMMER_FLAT carries it          *)
(* from J[n] to W by SELMER_FLAT_COCYCLES_SUBGROUP).                         *)
(* Numeral priority: num, pinned after the needs lines; the interface is     *)
(* restored at the end. The file FLT/mg_selmer_pair_flat.ml is needed        *)
(* last, under the order real, int, complex: the order of its own first      *)
(* load.                                                                     *)
(* ========================================================================= *)

let mg_eisenstein_kummer_pair_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_acl_kummer.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvelocalplaces.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Library/agm.ml";;
needs "FLT/modcurve_affinebaseint.ml";;
needs "FLT/modcurve_coeffprim_state.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_x0door_end.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_eisenstein_kummer_base.ml";;
type_invention_error := false;;
needs "FLT/mg_x0good_group.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_selmer_pair_flat.ml";;

let mg_eisenstein_kummer_pair_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let MG_INERTIA_DECOMPOSITION_IN_GALOIS_GROUP = prove
 (`(!(k:A ring) (l:B ring) (h:A->B) b Q a.
        a IN group_carrier(inertia_group (k,l) h b Q)
        ==> a IN group_carrier(galois_group (k,l) h)) /\
   (!(k:A ring) (l:B ring) (h:A->B) Q a.
        a IN group_carrier(decomposition_group (k,l) h Q)
        ==> a IN group_carrier(galois_group (k,l) h))`,
  REWRITE_TAC[inertia_group; decomposition_group] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The automorphisms of k on J; the classes divisible among the classes      *)
(* fixed by an inertia group.                                                *)
(* ------------------------------------------------------------------------- *)

let JZERO_ABELIAN_GROUP_ACTION = prove
 (`!(k:A ring) (h:real->A) p.
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h
        ==> abelian_group_action
              (galois_group (subfield_generated k {},k) I)
              (jzero k h p) (mg_jzero_act k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abelian_group_action] THEN
  MATCH_MP_TAC X0GOOD_JZERO_FACTS THEN ASM_REWRITE_TAC[]);;

let JZERO_INERTIA_DIVISIBLE_FIXED = prove
 (`!(k:A ring) (h:real->A) p v m q x a.
        x IN jzero_inertia_divisible k h p (v,m) q /\
        a IN group_carrier
              (inertia_group (subfield_generated k {},k) I
                             (subring_generated k v) m)
        ==> x IN group_carrier (jzero k h p) /\ mg_jzero_act k a x = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_JZERO_INERTIA_DIVISIBLE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `0`)) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[EXP] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:mg_jzero_class` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `x:mg_jzero_class = y` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[GROUP_POW_1]; ASM_SIMP_TAC[]]);;

let JZERO_INERTIA_DIVISIBLE_HECKE = prove
 (`!(k:A ring) (h:real->A) p v m q b x.
        field k /\ ring_homomorphism (rational_field,k) h /\
        b IN ring_carrier hecke_alg /\
        x IN jzero_inertia_divisible k h p (v,m) q
        ==> hecke_module_bar k h p b x IN
            jzero_inertia_divisible k h p (v,m) q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jzero_inertia_divisible] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_HECKE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       LABEL_TAC "comm" (last(CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`jzero (k:A ring) (h:real->A) p`; `mg_jzero_act (k:A ring)`;
    `group_carrier
      (inertia_group (subfield_generated (k:A ring) {},k) I
                     (subring_generated k v) m)`;
    `q:num`; `hecke_module_bar (k:A ring) (h:real->A) p b`]
   GROUP_FIXED_DIVISIBLE_STABLE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`hecke_alg`; `jzero (k:A ring) (h:real->A) p`;
        `hecke_module_bar (k:A ring) (h:real->A) p`; `b:(num->num)->int`]
       GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A->A`; `y:mg_jzero_class`] THEN STRIP_TAC THEN
      EXISTS_TAC `a:A->A` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP
       (CONJUNCT1 MG_INERTIA_DECOMPOSITION_IN_GALOIS_GROUP))];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let JZERO_INERTIA_DIVISIBLE_ROOT_POW = prove
 (`!(k:A ring) (h:real->A) p q vp mp.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
    valuation_lies_over k (vp,mp) p
    ==> !m x. x IN jzero_inertia_divisible k h p (vp,mp) q
              ==> ?z. z IN jzero_inertia_divisible k h p (vp,mp) q /\
                      group_pow (jzero k h p) z (q EXP m) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  X_GEN_TAC `x:mg_jzero_class` THEN DISCH_TAC THENL
   [EXISTS_TAC `x:mg_jzero_class` THEN ASM_REWRITE_TAC[EXP] THEN
    MATCH_MP_TAC GROUP_POW_1 THEN
    UNDISCH_TAC `x IN jzero_inertia_divisible (k:A ring) h p (vp,mp) q` THEN
    SIMP_TAC[IN_JZERO_INERTIA_DIVISIBLE];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:mg_jzero_class`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:mg_jzero_class` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`; `mp:A->bool`;
      `z:mg_jzero_class`] X0GOOD_ROOTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:mg_jzero_class` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:mg_jzero_class` THEN ASM_REWRITE_TAC[EXP] THEN
    SUBGOAL_THEN `y IN group_carrier (jzero (k:A ring) h p)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `y IN jzero_inertia_divisible (k:A ring) h p (vp,mp) q` THEN
      SIMP_TAC[IN_JZERO_INERTIA_DIVISIBLE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The displacements of an n-th root of a rational class and of its image    *)
(* under an element of hecke_alg.                                            *)
(* ------------------------------------------------------------------------- *)

let JZERO_KUMMER_DISPLACEMENT = prove
 (`!(k:A ring) (h:real->A) p n ep x z1 a.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        ep IN ring_carrier hecke_alg /\
        x IN jzero_rational_classes k h p /\
        z1 IN group_carrier (jzero k h p) /\
        group_pow (jzero k h p) z1 n = x /\
        a IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> group_div (jzero k h p) (mg_jzero_act k a z1) z1 IN
            group_carrier (jzero k h p) /\
            group_pow (jzero k h p)
              (group_div (jzero k h p) (mg_jzero_act k a z1) z1) n =
            group_id (jzero k h p) /\
            group_div (jzero k h p)
              (mg_jzero_act k a (hecke_module_bar k h p ep z1))
              (hecke_module_bar k h p ep z1) =
            hecke_module_bar k h p ep
              (group_div (jzero k h p) (mg_jzero_act k a z1) z1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_HECKE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_JZERO_RATIONAL_CLASSES]) THEN
  SUBGOAL_THEN
   `mg_jzero_act (k:A ring) a z1 IN group_carrier (jzero k h p) /\
    group_homomorphism (jzero k h p,jzero k h p) (mg_jzero_act k a)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_DIV];
    REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th);
                   GSYM GROUP_INV_POW; GROUP_MUL_RINV]);
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_DIV th)) THEN
    ASM_REWRITE_TAC[]]);;

let JZERO_KUMMER_GOOD_ROOT = prove
 (`!(k:A ring) (h:real->A) p q vp mp n ep x z1.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
    valuation_lies_over k (vp,mp) p /\
    ep IN ring_carrier hecke_alg /\
    x IN jzero_rational_classes k h p /\
    z1 IN jzero_inertia_divisible k h p (vp,mp) q /\
    group_pow (jzero k h p) z1 n = x
    ==> (!a. a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                                  (subring_generated k vp) mp)
             ==> mg_jzero_act k a (hecke_module_bar k h p ep z1) =
                 hecke_module_bar k h p ep z1) /\
        (!a. a IN group_carrier
                   (decomposition_group (subfield_generated k {},k) I mp)
             ==> group_div (jzero k h p)
                   (mg_jzero_act k a (hecke_module_bar k h p ep z1))
                   (hecke_module_bar k h p ep z1) IN
                 jzero_inertia_divisible k h p (vp,mp) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `z1 IN group_carrier (jzero (k:A ring) h p)` ASSUME_TAC THENL
   [UNDISCH_TAC `z1 IN jzero_inertia_divisible (k:A ring) h p (vp,mp) q` THEN
    SIMP_TAC[IN_JZERO_INERTIA_DIVISIBLE];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `a:A->A` THEN DISCH_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP
     (CONJUNCT1 MG_INERTIA_DECOMPOSITION_IN_GALOIS_GROUP)) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
      JZERO_GALOIS_HECKE_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`a:A->A`; `ep:(num->num)->int`; `z1:mg_jzero_class`] o
     last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `vp:A->bool`; `mp:A->bool`; `q:num`;
      `z1:mg_jzero_class`; `a:A->A`] JZERO_INERTIA_DIVISIBLE_FIXED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP
     (CONJUNCT2 MG_INERTIA_DECOMPOSITION_IN_GALOIS_GROUP)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `n:num`; `ep:(num->num)->int`;
      `x:mg_jzero_class`; `z1:mg_jzero_class`; `a:A->A`]
     JZERO_KUMMER_DISPLACEMENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC JZERO_INERTIA_DIVISIBLE_HECKE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`; `mp:A->bool`]
     X0GOOD_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The coboundary of an n-th root z of a rational class y is flat at q for   *)
(* the Eisenstein part, when its values lie there: the Kummer extension of   *)
(* J[n] by y is flat, the two actions agree on the Galois group, and a flat  *)
(* cocycle with values in a stable subgroup is flat for that subgroup.       *)
(* ------------------------------------------------------------------------- *)

let JZERO_KUMMER_FLAT = prove
 (`!(k:A ring) (h:real->A) p q m S0 y z.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        prime p /\ prime q /\ ~(q = p) /\
        y IN jzero_rational_classes k h p /\
        z IN group_carrier (jzero k h p) /\
        group_pow (jzero k h p) z (q EXP m) = y /\
        (!a. a IN group_carrier (galois_group (subfield_generated k {},k) I)
             ==> group_div (jzero k h p) (mg_jzero_act k a z) z IN
                 jzero_eisenstein_part k h p S0 (q EXP m))
        ==> group_action_coboundary
              (galois_group (subfield_generated k {},k) I)
              (jzero k h p) (mg_jzero_act k) z IN
            selmer_flat_cocycles
              (subring_generated k (rat_localized_at k q),k) (\c. c)
              (subgroup_generated (jzero k h p)
                (jzero_eisenstein_part k h p S0 (q EXP m)))
              (mg_jzero_act k) (q EXP m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_HECKE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_ABELIAN_GROUP_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `S0:num->bool`; `q EXP m`]
   JZERO_EISENSTEIN_PART_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `{z | z IN group_carrier (jzero (k:A ring) h p) /\
         group_pow (jzero k h p) z (q EXP m) = group_id (jzero k h p)}
    subgroup_of jzero k h p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`hecke_alg`; `jzero (k:A ring) (h:real->A) p`;
      `hecke_module_bar (k:A ring) (h:real->A) p`; `q EXP m`]
     SUBMODULE_GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group_action
     (galois_group (subfield_generated (k:A ring) {},k) I)
     (subgroup_generated (jzero k h p)
       {z | z IN group_carrier (jzero k h p) /\
            group_pow (jzero k h p) z (q EXP m) = group_id (jzero k h p)})
     (mg_jzero_act k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_ACTION_SUBGROUP THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A->A`; `u:mg_jzero_class`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `group_homomorphism (jzero (k:A ring) h p,jzero k h p)
                         (mg_jzero_act k a)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `jzero_eisenstein_part (k:A ring) h p S0 (q EXP m) subgroup_of
    subgroup_generated (jzero k h p)
     {z | z IN group_carrier (jzero k h p) /\
          group_pow (jzero k h p) z (q EXP m) = group_id (jzero k h p)}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_JZERO_EISENSTEIN_PART] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated
     (subgroup_generated (jzero (k:A ring) h p)
       {z | z IN group_carrier (jzero k h p) /\
            group_pow (jzero k h p) z (q EXP m) = group_id (jzero k h p)})
     (jzero_eisenstein_part k h p S0 (q EXP m)) =
    subgroup_generated (jzero k h p)
     (jzero_eisenstein_part k h p S0 (q EXP m))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_JZERO_EISENSTEIN_PART] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action_coboundary
      (galois_group (subfield_generated (k:A ring) {},k) I)
      (jzero k h p) (mg_jzero_act k) z IN
    group_action_cocycles
      (galois_group (subfield_generated k {},k) I)
      (subgroup_generated (jzero k h p)
        (jzero_eisenstein_part k h p S0 (q EXP m)))
      (mg_jzero_act k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ACTION_COCYCLES_SUBGROUP;
                 GROUP_ACTION_COBOUNDARY_IN_COCYCLES;
                 GROUP_ACTION_COBOUNDARY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action_coboundary
      (galois_group (subfield_generated (k:A ring) {},k) I)
      (jzero k h p) (mg_jzero_act k) z IN
    selmer_flat_cocycles
      (subring_generated k (rat_localized_at k q),k) (\c. c)
      (subgroup_generated (jzero k h p)
        {z | z IN group_carrier (jzero k h p) /\
             group_pow (jzero k h p) z (q EXP m) = group_id (jzero k h p)})
      (mg_jzero_act k) (q EXP m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_SELMER_FLAT_COCYCLES] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`;
      `y:mg_jzero_class`; `z:mg_jzero_class`]
        JZERO_KUMMER_FLAT_GALOIS_MODULE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME;
                   GALOIS_GROUP_RATIONAL] THEN
      REWRITE_TAC[GSYM mg_jzero_act] THEN
      UNDISCH_TAC `y IN jzero_rational_classes (k:A ring) h p` THEN
      SIMP_TAC[IN_JZERO_RATIONAL_CLASSES];
      REWRITE_TAC[GSYM mg_jzero_act]] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
     (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c ==> d <=> b ==> a /\ c ==> d`]
        FLAT_GALOIS_MODULE_ACTION_EQ) th)) THEN
    SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
             RING_MONOMORPHISM_INCLUSION] THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; cocycle_extension_action] THEN
    ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) (rat_localized_at k q)`; `k:A ring`;
    `\c:A. c`;
    `subgroup_generated (jzero (k:A ring) h p)
      {z | z IN group_carrier (jzero k h p) /\
           group_pow (jzero k h p) z (q EXP m) = group_id (jzero k h p)}`;
    `mg_jzero_act (k:A ring)`; `q EXP m`;
    `jzero_eisenstein_part (k:A ring) h p S0 (q EXP m)`;
    `group_action_coboundary
      (galois_group (subfield_generated (k:A ring) {},k) I)
      (jzero k h p) (mg_jzero_act k) (z:mg_jzero_class)`]
   SELMER_FLAT_COCYCLES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`] RAT_LOCALIZED_AT_DVR) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `q:num`] RAT_LOCALIZED_AT_DESCENT) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A->A`; `u:mg_jzero_class`] THEN STRIP_TAC THEN
    MATCH_MP_TAC JZERO_EISENSTEIN_PART_GALOIS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer pair.                                                          *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_KUMMER_PAIR = prove
 (`!(k:A ring) (h:real->A) p q vp mp vq mq m x.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
    valuation_lies_over k (vp,mp) p /\ valuation_lies_over k (vq,mq) q /\
    x IN jzero_eisenstein_classes k h p {p,q} (q EXP m) /\
    x IN jzero_inertia_divisible k h p (vp,mp) q
    ==> ?y z t w.
          y IN jzero_rational_classes k h p /\
          w IN jzero_rational_classes k h p /\
          group_div (jzero k h p) x y = group_pow (jzero k h p) w (q EXP m) /\
          z IN group_carrier (jzero k h p) /\
          group_pow (jzero k h p) z (q EXP m) = y /\
          (group_action_coboundary
            (galois_group(subfield_generated k {},k) I)
            (jzero k h p) (mg_jzero_act k) z,t) IN
          selmer_pair_cocycles
           (galois_group(subfield_generated k {},k) I)
           (group_carrier
             (inertia_group (subfield_generated k {},k) I
                            (subring_generated k vp) mp),
            group_carrier
             (decomposition_group (subfield_generated k {},k) I mp))
           (subgroup_generated (jzero k h p)
             (jzero_eisenstein_part k h p {p,q} (q EXP m)))
           (mg_jzero_act k)
           (jzero_eisenstein_part k h p {p,q} (q EXP m) INTER
            jzero_inertia_divisible k h p (vp,mp) q)
           (selmer_typed_condition
             (galois_inertia_away k {p,q},
              group_carrier
               (inertia_group (subfield_generated k {},k) I
                              (subring_generated k vq) mq))
             (subgroup_generated (jzero k h p)
               (jzero_eisenstein_part k h p {p,q} (q EXP m)))
             (jzero_eisenstein_part k h p {p,q} (q EXP m) INTER
              jzero_inertia_displacements k h p (vq,mq))
             (selmer_flat_cocycles
               (subring_generated k (rat_localized_at k q),k) (\c. c)
               (subgroup_generated (jzero k h p)
                 (jzero_eisenstein_part k h p {p,q} (q EXP m)))
               (mg_jzero_act k) (q EXP m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_HECKE_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_JZERO_EISENSTEIN_CLASSES]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `d:num` (LABEL_TAC "dx"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_JZERO_RATIONAL_CLASSES]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`; `mp:A->bool`]
   JZERO_INERTIA_DIVISIBLE_ROOT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num`; `x:mg_jzero_class`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:mg_jzero_class` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `z1 IN group_carrier (jzero (k:A ring) h p)` ASSUME_TAC THENL
   [UNDISCH_TAC `z1 IN jzero_inertia_divisible (k:A ring) h p (vp,mp) q` THEN
    SIMP_TAC[IN_JZERO_INERTIA_DIVISIBLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `{p:num,q}`; `q EXP m`; `d:num`]
   JZERO_EISENSTEIN_PROJECTOR) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; EXP_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `ep:(num->num)->int` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "into") (CONJUNCTS_THEN2 (K ALL_TAC)
     (LABEL_TAC "tr"))))) THEN
  REMOVE_THEN "tr" (MP_TAC o SPEC `x:mg_jzero_class`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:mg_jzero_class` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier
              (galois_group (subfield_generated (k:A ring) {},k) I)
        ==> group_div (jzero k h p)
              (mg_jzero_act k a (hecke_module_bar k h p ep z1))
              (hecke_module_bar k h p ep z1) IN
            jzero_eisenstein_part k h p {p,q} (q EXP m)`
  (LABEL_TAC "cw") THENL
   [X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `q EXP m`; `ep:(num->num)->int`;
      `x:mg_jzero_class`; `z1:mg_jzero_class`; `a:A->A`]
     JZERO_KUMMER_DISPLACEMENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    USE_THEN "into" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`; `mp:A->bool`;
    `q EXP m`; `ep:(num->num)->int`; `x:mg_jzero_class`; `z1:mg_jzero_class`]
   JZERO_KUMMER_GOOD_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fixp") (LABEL_TAC "good")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `{p:num,q}`; `q EXP m`]
   JZERO_EISENSTEIN_PART_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_ABELIAN_GROUP_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_RATIONAL_CLASSES_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [submodule]) THEN
  SUBGOAL_THEN
   `hecke_module_bar (k:A ring) h p ep x IN jzero_rational_classes k h p /\
    hecke_module_bar k h p ep z1 IN group_carrier (jzero k h p) /\
    group_pow (jzero k h p) (hecke_module_bar k h p ep z1) (q EXP m) =
    hecke_module_bar k h p ep x`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MODULE_ASM_SIMP_TAC[];
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SMUL_POW th)])];
    ALL_TAC] THEN
  ABBREV_TAC `y = hecke_module_bar (k:A ring) h p ep x` THEN
  ABBREV_TAC `z = hecke_module_bar (k:A ring) h p ep z1` THEN
  MAP_EVERY EXISTS_TAC
   [`y:mg_jzero_class`; `z:mg_jzero_class`;
    `group_id (jzero (k:A ring) h p)`; `w:mg_jzero_class`] THEN
  ASM_REWRITE_TAC[IN_SELMER_PAIR_COCYCLES] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_ACTION_COCYCLES_SUBGROUP;
                 GROUP_ACTION_COBOUNDARY_IN_COCYCLES;
                 GROUP_ACTION_COBOUNDARY];
    REWRITE_TAC[selmer_typed_condition; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `a:A->A` THEN
      REWRITE_TAC[IN_GALOIS_INERTIA_AWAY; IN_INSERT; NOT_IN_EMPTY;
                  DE_MORGAN_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `v:A->bool`
       (X_CHOOSE_THEN `mm:A->bool` STRIP_ASSUME_TAC))) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP
       (CONJUNCT1 MG_INERTIA_DECOMPOSITION_IN_GALOIS_GROUP)) THEN
      ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY; CONJUNCT2 SUBGROUP_GENERATED] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `r:num`; `v:A->bool`;
        `mm:A->bool`; `a:A->A`; `z:mg_jzero_class`; `m:num`]
       X0_DOOR_UNRAMIFIED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        USE_THEN "cw" (MP_TAC o SPEC `a:A->A`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        SIMP_TAC[IN_JZERO_EISENSTEIN_PART];
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP
       (CONJUNCT1 MG_INERTIA_DECOMPOSITION_IN_GALOIS_GROUP)) THEN
      ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY; IN_INTER] THEN
      REWRITE_TAC[jzero_inertia_displacements] THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
        MAP_EVERY X_GEN_TAC [`b:A->A`; `u:mg_jzero_class`] THEN
        STRIP_TAC THEN MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(ACCEPT_TAC o MATCH_MP
         (CONJUNCT1 MG_INERTIA_DECOMPOSITION_IN_GALOIS_GROUP));
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [`a:A->A`; `z:mg_jzero_class`] THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC JZERO_KUMMER_FLAT THEN
      EXISTS_TAC `y:mg_jzero_class` THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_SUBGROUP_ID];
    X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP
     (CONJUNCT1 MG_INERTIA_DECOMPOSITION_IN_GALOIS_GROUP)) THEN
    REWRITE_TAC[GROUP_ACTION_COBOUNDARY_SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY; GROUP_DIV_REFL; GROUP_ID];
    X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP
     (CONJUNCT2 MG_INERTIA_DECOMPOSITION_IN_GALOIS_GROUP)) THEN
    REWRITE_TAC[GROUP_ACTION_COBOUNDARY_SUBGROUP_GENERATED;
                GROUP_DIV_SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY; GROUP_DIV_REFL; GROUP_ID;
                 IN_INTER] THEN
    SUBGOAL_THEN
     `group_div (jzero (k:A ring) h p)
        (group_div (jzero k h p) (mg_jzero_act k a z) z)
        (group_id (jzero k h p)) =
      group_div (jzero k h p) (mg_jzero_act k a z) z`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_div; GROUP_INV_ID] THEN
      MATCH_MP_TAC GROUP_MUL_RID THEN
      REWRITE_TAC[GSYM group_div] THEN MATCH_MP_TAC GROUP_DIV THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;

the_interface := mg_eisenstein_kummer_pair_saved_interface;;
type_invention_error := mg_eisenstein_kummer_pair_saved_tie;;
